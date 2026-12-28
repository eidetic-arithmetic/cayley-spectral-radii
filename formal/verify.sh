#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out="$here/.build"
mkdir -p "$out"
shared="$here/../../../../tools/lean"
if [[ -f "$shared/lean-toolchain" ]]; then
    cd "$shared"
else
    cd "$here"
fi
cmp lean-toolchain "$here/lean-toolchain"
cmp lake-manifest.json "$here/lake-manifest.json"
run_checked() {
    if command -v leancap-run >/dev/null; then leancap-run "$@"; else "$@"; fi
}
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
leanbin=$(lake env which lean)
checker=$(lake env which leanchecker)
read -ra modules < "$here/modules"
if [[ $# -gt 0 ]]; then modules=("$@"); fi
for m in "${modules[@]}"; do
    src="$here/$m.lean"
    obj="$out/$m.olean"
    stamp="$out/$m.verified"
    needs=false
    for dep in "$src" "$here/lean-toolchain" "$here/lake-manifest.json" "$here/verify.sh"; do
        if [[ ! -f "$obj" || "$dep" -nt "$obj" ]]; then needs=true; fi
    done
    while read -r imp; do
        found=false
        IFS=: read -ra paths <<< "$LEAN_PATH"
        for p in "${paths[@]}"; do
            d="$p/${imp//.//}.olean"
            if [[ -f "$d" ]]; then
                if [[ "$d" -nt "$obj" ]]; then needs=true; fi
                found=true
                break
            fi
        done
        if ! "$found"; then echo "Missing import $imp" >&2; exit 1; fi
    done < <(awk '$1=="import"{print $2}' "$src")
    if "$needs"; then
        echo "Elaborating $m"
        run_checked "$leanbin" -DwarningAsError=true -R "$here" -o "$obj.$$.tmp" "$src"
        mv "$obj.$$.tmp" "$obj"
    fi
    if [[ ! -f "$stamp" || "$obj" -nt "$stamp" ]]; then
        run_checked "$checker" --verbose "$m"
        touch "$stamp"
    fi
done
{
    printf 'import %s\n' "${modules[@]}"
    printf 'import Lean\nopen Lean in\nrun_cmd do\n  let mods : List Name := ['
    printf '`%s, ' "${modules[@]}"
    echo ']'
    cat <<'LEAN'
  let env ← getEnv
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let mut count : Nat := 0
    let mut used : Array Name := #[]
    for n in env.header.moduleData[idx.toNat]!.constNames do
      for a in ← collectAxioms n do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{n} uses forbidden axiom {a}"
        if !used.contains a then used := used.push a
      if let some (.thmInfo _) := env.find? n then count := count + 1
    if count == 0 then throwError "no theorem found in {m}"
    logInfo m!"{m}   {count} theorem declarations (including generated)   {used}"
LEAN
} > "$out/Axioms.lean"
run_checked "$leanbin" "$out/Axioms.lean"
if [[ "${FRESH:-0}" == 1 ]]; then
    run_checked "$leanbin" -R "$out" -o "$out/Axioms.olean.$$.tmp" "$out/Axioms.lean"
    mv "$out/Axioms.olean.$$.tmp" "$out/Axioms.olean"
    run_checked "$checker" --verbose --fresh Axioms
fi
