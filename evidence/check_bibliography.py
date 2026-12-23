#!/usr/bin/env python3
"""Fail if any Zenodo DOI in the tree is absent from the audit TSV,
or if a concept DOI is quoted with a version number on the same line."""
import os, re, sys, csv
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tsv = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bibliography-audit-2026-12-23.tsv")
known, concepts = set(), set()
for row in csv.DictReader(open(tsv), delimiter="\t"):
    concepts.add(row["concept_doi"].rsplit(".", 1)[-1])
    known.add(row["concept_doi"].rsplit(".", 1)[-1])
    known.update(re.findall(r"zenodo\.(\d+)", row["versions_in_repo"]))
pat = re.compile(r"10\.5281/zenodo\.(\d+)")
bad = []
for dp, dn, fn in os.walk(root):
    dn[:] = [d for d in dn if d != ".git"]
    for f in fn:
        p = os.path.join(dp, f)
        try: lines = open(p, encoding="utf-8", errors="ignore").read().splitlines()
        except OSError: continue
        for i, line in enumerate(lines, 1):
            for m in pat.finditer(line):
                if m.group(1) not in known:
                    bad.append(f"{os.path.relpath(p, root)}:{i} unknown DOI zenodo.{m.group(1)}")
                elif m.group(1) in concepts and re.search(r"[Vv]ersion \d", line) and "oncept" not in line and "ll versions" not in line:
                    bad.append(f"{os.path.relpath(p, root)}:{i} concept DOI zenodo.{m.group(1)} quoted with a version")
print("\n".join(bad) if bad else "bibliography check: OK")
sys.exit(1 if bad else 0)
