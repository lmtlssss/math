#!/usr/bin/env python3
"""Offline check of the distributed proof inventory and plate data."""
from pathlib import Path
import re, json, subprocess, sys
root=Path(__file__).resolve().parents[1]
manifest=[line.split()[-1] for line in (root/'lean/Audit.lean').read_text().splitlines() if line.startswith('#print axioms ')]
reports=(root/'evidence/lean_axioms.txt').read_text().splitlines()
if len(manifest)!=901 or len(set(manifest))!=901 or len(reports)!=901:
    sys.exit('Unexpected inventory size')
for name,line in zip(manifest,reports):
    m=re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not m or name!=m[1] or (m[2] and set(m[2].split(', '))-{'Classical.choice','propext','Quot.sound'}):
        sys.exit(line)
for n in ['brunnian','localized','arbitrary_order','distinguish_set','nondemolition','pairwise_coin','pair_local','pulsar_lift','coin_decoder','Law.escape','Orbit.zero','Rays.three_entrances','Rays.exact_readout','Rays.nominal','Qbit.restore','Exposure.unbounded_source','Load.independent','Load.independent_critical','Load.independent_balanced','SearchCost.lower_bound','Exposure.retuned_limit','Load.strong_start']:
    if 'Thread.'+n not in manifest: sys.exit('Missing '+n)
assert len(list((root/'lean').glob('*.lean')))==62
e=json.loads((root/'visual/evidence.json').read_text())
assert len(e['exact_data'])==8
assert {tuple(d['ports']) for d in e['exact_data']}=={(a,b,c) for a in (0,1) for b in (0,1) for c in (0,1)}
for d in e['exact_data']:
    a,b,c=d['ports']
    assert d['stages']==[c,c^a,c^a^b,c^a,c] and d['answer']==a^b^c
print('901 public reports checked. All eight plate paths verified.')
