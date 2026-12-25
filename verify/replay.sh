#!/usr/bin/env bash
# One-command replay: exact Python verifier + Lean 4 compile + strict Lean audit.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== 1. Exact Python verifier (7! x 2^6 enumeration, isomorphisms, extremality, 9 controls) =="
python3 -B verify/verify_g7.py

echo ""
echo "== 2. Standalone Lean 4 compile =="
lean --version
lean lean/DeBiasioG7Counterexample.lean

echo ""
echo "== 3. Strict Lean 4 audit (forbidden tokens, autoImplicit, exhaustive #print axioms) =="
python3 -B verify/audit_lean.py lean/DeBiasioG7Counterexample.lean --strict-warnings --require-autoimplicit-false

echo ""
echo "ALL REPLAY CHECKS PASSED"
