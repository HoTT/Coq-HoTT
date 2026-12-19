"""Render an fcc document with Rocq .glob links in the source, not the goals."""

from bisect import bisect_right
from dataclasses import dataclass, field
from functools import cache
from hashlib import md5
from html import escape, unescape
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent.parent / 'alectryon'))
from alectryon import cli, core, html, pygments, transforms


# Match Rocqdoc's sanitize_name so the copied index and our links agree.
@cache
def anchor(name):
    if re.fullmatch(r'''[a-zA-Z0-9._:<>&'"-]+''', name):
        return name
    return md5(name.encode(), usedforsecurity=False).hexdigest()


def qualified(path, name):
    return '.'.join(part for part in (path, name) if part != '<>')


def definitions(lines):
    # Several names (e.g. automatically generated induction schemes) can
    # refer to the same source location. Prefer declarations over sections.
    result = {}
    for line in lines:
        if not line.startswith('R'):
            kind, span, path, name = line.split()
            key = qualified(path, name)
            if key not in result or result[key][0] == 'sec':
                result[key] = kind, span
    return result


@cache
def imported(module):
    root, *parts = module.split('.')
    directory = {'HoTT': 'theories', 'HoTT_Contrib': 'contrib'}.get(root)
    if not directory:
        return {}
    path = Path(directory, *parts).with_suffix('.glob')
    with path.open(encoding='utf-8') as f:
        next(f)  # digest
        next(f)  # module
        return definitions(f)


@dataclass
class Mark:
    stop: int
    ids: list[str] = field(default_factory=list)
    href: str = ''

    def wrap(self, text, first):
        if self.href:
            text = f'<a href="{escape(self.href)}">{text}</a>'
        if first:
            for name in self.ids:
                text = f'<span id="{escape(name)}">{text}</span>'
        return text


def target_name(targets, path, name, kind):
    key = qualified(path, name)
    if key not in targets and kind != 'var':
        # References inside a declaration can carry a binder serial.
        key = re.sub(r':\d+$', '', key)
    if key not in targets and kind == 'constr' and name.startswith('Build_'):
        # Rocq doesn't emit a declaration for implicit record constructors.
        key = qualified(path, name.removeprefix('Build_'))
    return key if key in targets else None


def marks(glob, source):
    _, header, *lines = glob.read_text(encoding='utf-8').splitlines()
    current = header.removeprefix('F')
    local = definitions(lines)
    result = {}
    for name, (_, span) in local.items():
        start, last = map(int, span.split(':'))
        result.setdefault(start, Mark(last + 1)).ids.append(anchor(name))

    for line in lines:
        if not line.startswith('R'):
            continue
        span, module, path, name, kind = line.split()
        if not module.startswith(('HoTT.', 'HoTT_Contrib.')):
            continue
        start, last = map(int, span[1:].split(':'))
        # Notation ranges may include whitespace, delimiters or even other
        # expressions. Link only an actual token of the notation.
        token = source[start:last + 1].strip()
        if not token or re.search(rb'\s', token):
            continue
        if kind == 'not' and f"'{token.decode()}'" not in name:
            continue
        start = source.index(token, start, last + 1)
        if start in result and result[start].href:
            continue
        page = module.replace('HoTT_Contrib.', 'HoTT.Contrib.') + '.html'
        if path != '<>' or name != '<>':
            targets = local if module == current else imported(module)
            key = target_name(targets, path, name, kind)
            if key is None:
                continue
            page += '#' + anchor(key)
        # A class name can simultaneously introduce an anonymous binder.
        stop = start + len(token)
        mark = result.setdefault(start, Mark(stop))
        mark.stop = stop
        mark.href = page
    return result


class LinkedHtml(html.HtmlGenerator):
    def __init__(self, module, links):
        super().__init__(pygments.make_highlighter('html', 'coq'), module)
        self.links = links
        self.starts = sorted(links)

    def link_text(self, data, base):
        offset, end = base, base + len(data)
        while offset < end:
            idx = bisect_right(self.starts, offset)
            stop = min(end, self.starts[idx]) if idx < len(self.starts) else end
            start = self.starts[idx - 1] if idx else None
            mark = self.links.get(start)
            active = mark and offset < mark.stop
            if active:
                stop = min(stop, mark.stop)
            text = escape(data[offset - base:stop - base].decode())
            yield mark.wrap(text, offset == start) if active else text
            offset = stop

    def highlight_enriched(self, code):
        highlighted = super().highlight_enriched(code)
        if 'source_offset' not in code.props:
            return highlighted
        offset = code.props['source_offset']
        # Pygments emits escaped text interleaved with syntax spans. Split
        # only text nodes so a link can never cross a tag or wrap goal HTML.
        chunks = re.split(r'(<[^>]+>)', highlighted.text)
        for i in range(0, len(chunks), 2):
            data = unescape(chunks[i]).encode()
            chunks[i] = ''.join(self.link_text(data, offset))
            offset += len(data)
        highlighted.text = ''.join(chunks)
        return highlighted


def render(glob, document, output):
    fragments, = cli.decode_json(json.loads(document.read_bytes()))
    source = bytearray()
    enriched = list(transforms.enrich_sentences(fragments))
    for raw, fr in zip(fragments, enriched):
        if isinstance(fr, core.RichSentence):
            fr.input.props['source_offset'] = len(source)
        source.extend(raw.contents.encode())
    renderer = LinkedHtml(output.stem, marks(glob, source))
    snippets = renderer.gen(cli.apply_transforms([enriched], 'coq'))
    html.ADDITIONAL_HEADS.append('''<style>
.alectryon-input a { color: inherit; text-decoration: none; }
.alectryon-input a:hover, .alectryon-input a:focus { text-decoration: underline; }
.alectryon-input :target { background: #ffe599; scroll-margin-top: 4em; }
</style>''')
    page = cli.dump_html_standalone(
        snippets, document.name, 'centered', html_minification=False,
        include_banner=True, assets=[], html_classes=[], body_only=False,
        ctx=dict(fpath=str(document), driver_configs={}, include_vernums=False))
    output.write_text(page, encoding='utf-8')


if __name__ == '__main__':
    render(*map(Path, sys.argv[1:]))
