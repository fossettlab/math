#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
shasum -a 256 -c SHA256SUMS
sh build.sh
for study in search gain certify ceiling ledger verify_gap margins; do
    echo "$study"
    "${PYTHON:-python3}" -B "$study.py"
done
