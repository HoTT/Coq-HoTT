"""Smoke-test the fcc plugin using documents already built by @alectryon."""

import json
import sys
from pathlib import Path

source, hartogs, yoneda = map(Path, sys.argv[1:])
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
