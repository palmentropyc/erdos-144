#!/bin/sh
set -eu

# Reproduce all exact verifications for Erdős Problem #144.
# Pure Python 3 stdlib only; redirects to logs/ before cat so exit codes are never masked.
PY="${PYTHON:-python3}"

mkdir -p logs certificates

echo "Using Python: $PY"

echo "=== Method 1: verify_all.py ==="
"$PY" verify_all.py > logs/verify_all.log 2>&1
cat logs/verify_all.log

echo "=== Method 2: verify_independent.py ==="
"$PY" verify_independent.py > logs/verify_independent.log 2>&1
cat logs/verify_independent.log

echo "=== All checks passed ==="
