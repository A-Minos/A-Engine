#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
src=experiments/first-lock
out=target/first-lock
mkdir -p "$out"

proofs() {
    local module audit
    lean=${LEAN:-lean}
    if [[ -z ${LEAN:-} ]] && ! command -v lean >/dev/null; then
        lean=../../Teronya/.scratch/lean-4.8-tool/lean-4.8.0-linux/bin/lean
    fi
    "$lean" --version
    if grep -En '\b(sorry|admit|axiom|native_decide)\b' "$src"/*.lean; then
        echo 'Unexpected proof escape or axiom' >&2
        exit 1
    fi
    export LEAN_PATH="$out"
    for module in Controls Search Space Binary Geometry Physics Handling Start Check Replay; do
        "$lean" -DwarningAsError=true --root="$src" -o "$out/$module.olean" "$src/$module.lean"
    done
    audit=$("$lean" -DwarningAsError=true --root="$src" "$src/Audit.lean")
    printf '%s\n' "$audit"
    awk -v expected="$(grep -c '^#print axioms ' "$src/Audit.lean")" '
        / depends on axioms: / {
            sub(/^.*depends on axioms: /, ""); gsub(/[][ ,]/, " ")
            for (i=1;i<=NF;i++) if ($i!="propext" && $i!="Quot.sound" && $i!="Classical.choice") bad=1
            count++; next
        }
        / does not depend on any axioms/ {count++; next}
        NF {bad=1}
        END {exit bad || !expected || count!=expected}
    ' <<<"$audit"
}

generate() {
    cargo run --release --locked --offline --example first-lock -- "$1"
}

case ${1:-} in
    lean)
        proofs
        generate closure | "$lean" --run "$src/Replay.lean" -- --full
        ;;
    replay)
        proofs
        generate replay > "$out/replay.jsonl"
        "$lean" --run "$src/Replay.lean" < "$out/replay.jsonl"
        node "$src/replay.mjs" "${FIRST_LOCK_PROBE:-../../Teronya/.scratch/v110-waiting-investigation/official-probe.mjs}" < "$out/replay.jsonl"
        ;;
    bench) generate bench ;;
    *) echo "usage: bash $src/verify.sh {lean|replay|bench}" >&2; exit 2 ;;
esac
