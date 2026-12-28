#!/usr/bin/env bash
# Rebuild the axiom report and compare it with the archived run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
export LC_ALL=C
mkdir -p .build
sha256sum -c SHA256SUMS --quiet
read -ra order < modules
printf '%s.lean\n' "${order[@]}" | sort >.build/expected
printf '%s\n' *.lean | sort >.build/present
diff -u .build/expected .build/present
./verify.sh | tee .build/checked.log
awk '/ theorem declarations / && !seen[$1]++' .build/checked.log >.build/actual
{
    printf 'import %s\n' "${order[@]}"
    echo 'run_cmd do'
    echo '  for n in (← Lean.getEnv).header.moduleNames do IO.println s!"IMPORT {n}"'
    for t in Marking.all_degrees_exact \
             Marking.prescribed_degree \
             Marking.all_degrees \
             Marking.universal \
             Marking.cubic \
             Marking.quartic \
             Marking.continuum \
             prescribed \
             kassabov_pak \
             V.iff_virtual \
             V.iff_virtual_quotient \
             Walk.radius_eq_norm \
             Diagonal.strong \
             criteria \
             middle_preserving \
             ordered_interval \
             norm_interval \
             Coding.strict \
             Coding.least_name_degree \
             RationalLaw.value_degree \
             RationalLaw.prescribed \
             Window.Data.interval \
             Window.Data.value_degree \
             Window.Data.prescribed; do
        echo "#print axioms Cayley.$t"
    done
} >.build/Named.lean
if [[ -f "$here/../../../../tools/lean/lean-toolchain" ]]; then
    cd "$here/../../../../tools/lean"
fi
export LEAN_PATH="$here/.build:$(lake env printenv LEAN_PATH)"
runner=()
if command -v leancap-run >/dev/null; then runner=(leancap-run); fi
"${runner[@]}" "$(lake env which lean)" -DwarningAsError=true "$here/.build/Named.lean" >"$here/.build/inspection.log"
cd "$here"
sed -n 's/^IMPORT //p' .build/inspection.log | sort -u >.build/closure
comm -23 .build/closure <(printf '%s\n' "${order[@]}" | sort) >.build/external
diff -u IMPORTS.txt .build/external
sed '/^IMPORT /d' .build/inspection.log >>.build/actual
diff -u AXIOMS.txt .build/actual
echo 'All sources and axiom reports match.'
