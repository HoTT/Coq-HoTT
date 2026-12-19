# Alectryon Rules Generator

This tool generates Dune rules for parallel Alectryon documentation of the Rocq sources.

## Overview

The generator creates two independently cached Dune rules per `.v` file in
`theories/` and `contrib/`:

1. `fcc` (Flèche Coq Compiler from coq-lsp) checks the file with the local
   `hott-alectryon` plugin and writes Alectryon JSON directly.
2. [The renderer](render-alectryon.py) combines that JSON with Rocq's `.glob`
   cross-references and renders HTML using the Alectryon Python API.

## Why fcc instead of coq-lsp?

Alectryon normally uses coq-lsp to extract proof states, but this is slow
because coq-lsp is designed for interactive editing with incremental
compilation. For batch documentation generation, `fcc` is much faster as it's
optimized for single-pass compilation.

The [plugin](hott-alectryon/hott_alectryon.ml) registers a Flèche document
completion hook. It uses byte offsets to split the original source into
commands and intervening text, and attaches the focused goals after each
command. This avoids serializing the AST or converting an intermediate goal
dump. Dune passes the output path in `ALECTRYON_OUTPUT` and gives `fcc` the
local findlib search path via `--ocamlpath`. No plugin installation is needed.

## Definition links

The renderer uses `.glob` byte ranges rather than matching names in the
highlighted text. It adds Rocqdoc-compatible IDs to declarations so the
copied index links directly to them. References in source commands link to
local or imported declarations. Names without a known target are left as
plain text. Proof states have no source ranges and are not linked.

Each rendering rule depends on its own `.glob` and those of its transitive
imports, so the renderer can check link targets even across re-exports.
Changes to the renderer do not invalidate the `fcc` results.

## Generated Files

For each `.v` file, the rules produce:
- `<name>.html` - The Alectryon HTML documentation
- `<name>.v.alectryon.json` - Source fragments and proof states
- `<name>.v.fcc.log` - Log output from fcc (useful for debugging)

Files are output to `alectryon-html/` with flattened names (e.g.,
`theories/WildCat/Core.v` becomes `HoTT.WildCat.Core.html`).

## Usage

```bash
# Initialize the documentation submodule once
git submodule update --init etc/alectryon

# Build all documentation
dune build @alectryon

# Build documentation for a single file
dune build alectryon-html/HoTT.WildCat.Core.html

# Run the extraction and linking smoke test (also included in @alectryon)
dune build @etc/gen-alectryon-rules/alectryon
```

## Dependencies

- `fcc` and the OCaml libraries for coq-lsp, Rocq and Yojson from the same
  toolchain (see the `rocq_9_2` Nix shell)
- Python 3 with Alectryon's dependencies and the initialized `etc/alectryon/` submodule

## How It Works

The rules are generated dynamically using dune's `dynamic_include` feature:

1. `rocq dep` writes the dependencies between the library files to
   `alectryon_deps.txt`
2. `gen_alectryon_rules.exe` scans `theories/` and `contrib/` for `.v` files
   and reads `alectryon_deps.txt`
3. It outputs dune rules in S-expression format to `alectryon_rules.sexp`
4. The main `dune` file includes these rules via `(dynamic_include
   ../alectryon_rules.sexp)` in the `alectryon-html` subdirectory

Each `fcc` rule depends on the source, `_CoqProject`, the plugin and the
`.vo` files in the transitive closure of the source's imports. This lets
`fcc` start before unrelated modules have compiled. Changes to the plugin
or `_CoqProject` invalidate all extractions.

Each extraction rule uses `(sandbox always)` to isolate `fcc` and ensure
that the rule declares every `.vo` file it uses. The plugin is a private,
optional Dune library; building HoTT itself does not require coq-lsp.
