#!/usr/bin/env python3
"""refused.py [GLEAN]: the laws and worlds that have to be refused, through glean.

refused.lean and refused_worlds.lean beside this file are glean 0.7.0's own. every law and every world in them that has a
line of words above it has to be refused where it stands, in those words, and nothing else may be said."""
import json, re, subprocess, sys
from pathlib import Path

here = Path(__file__).resolve().parent
glean = sys.argv[1] if len(sys.argv) > 1 else 'glean'
bad = 0
for name in ('refused.lean', 'refused_worlds.lean'):
    text = (here / name).read_text().splitlines()
    out = subprocess.run([glean, '--json', name], cwd=here, capture_output=True, text=True).stdout
    rows = [json.loads(x) for x in out.splitlines() if x.startswith('{')]
    said = {r['pos']['line']: r['data'] for r in rows if r['severity'] == 'error'}
    due = [n for n, line in enumerate(text, 1) if line.startswith(('law ', 'world ')) and text[n - 2].startswith('-- ')]
    kept = 0
    for n in due:
        why = text[n - 2][3:]
        ok = why in said.get(n, '')
        kept += ok
        kind, who = re.split(r'[ (]', text[n - 1])[:2]
        print(f"{'refused' if ok else 'NOT REFUSED'}: {kind} {who}: {why}")
    other = len(said) - len(due)
    bad += (kept != len(due)) + (other != 0)
    print(f"{name}: {len(due)} to be refused, {kept} refused in the words above them, {other} other things said")
sys.exit(1 if bad else 0)
