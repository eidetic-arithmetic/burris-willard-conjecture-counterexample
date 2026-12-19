#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
mkdir -p .build
python3 -B checks/centralizer.py > .build/centralizer.txt
diff -u checks/centralizer-report.txt .build/centralizer.txt
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=.build paper.tex
python3 -B lean/verify.py
python3 -B checks/incidences.py .build/tables.csv
cp .build/axioms.txt .build/.verified.tmp
mv .build/.verified.tmp .build/.verified
printf "%s\n" "Checks passed."
