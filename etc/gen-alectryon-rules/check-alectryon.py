"""Smoke-test extraction and linking using documents already built by @alectryon."""

import json
import sys
from pathlib import Path

source, hartogs, yoneda, overture, paths, hartogs_html = map(Path, sys.argv[1:])
fragments, = json.loads(hartogs.read_bytes())

# Initialization feedback must not duplicate the first command.
assert ''.join(f['contents'] for f in fragments).encode() == source.read_bytes()

sentences = [f for f in fragments if f['_type'] == 'sentence']
# A non-BMP character must not shift the sentence boundary.
assert any('𝒫' in s['contents'] and s['contents'].endswith(': Hartogs.')
           for s in sentences)

# Check the state after the declaration, not just the presence of some goals.
power_inj = next(s for s in sentences if s['contents'].startswith('Definition power_inj '))
goal, = power_inj['goals']
assert goal['conclusion'] == 'C -> HProp'
assert any(h['names'] == ['p'] and h['type'] == 'C -> HProp'
           for h in goal['hypotheses'])

# Printing some coyoneda terms requires the raw printer fallback.
assert b'printer failed!' not in yoneda.read_bytes()

# Rocqdoc's index uses these same anchors. Check both local and imported names.
assert 'id="concat">concat</span>' in overture.read_text(encoding='utf-8')
page = paths.read_text(encoding='utf-8')
assert 'href="HoTT.Basics.Overture.html#concat">concat</a>' in page
assert 'href="HoTT.Basics.PathGroupoids.html#concat_l">concat_l</a>' in page
assert 'id="concat_l">concat_l</span>' in page

# An anonymous instance binder and its class reference share a byte offset.
assert 'href="HoTT.Basics.Overture.html#PropResizing">PropResizing</a>' in hartogs_html.read_text(encoding='utf-8')
