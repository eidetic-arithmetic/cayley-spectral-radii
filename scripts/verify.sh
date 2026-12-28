#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
sha256sum --check --strict --quiet SHA256SUMS
(cd formal && sha256sum --check --strict --quiet SHA256SUMS)
python3 scripts/check_proof_map.py
python3 scripts/check_axioms.py
python3 papers/01-spectral-radii-in-every-degree/experiments/all_degrees_check.py
python3 formal/adversarial.py
if [[ ${1:-} == --checks-only ]]; then echo "Static checks complete. Lean skipped."; exit 0; fi
cd formal
chmod +x verify.sh inspect.sh
lake exe cache get $(cat mathlib-imports)
FRESH=1 ./inspect.sh
