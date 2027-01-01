#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
src=experiments/first-lock
out=target/first-lock
mkdir -p "$out"

proofs() {
    local module
    local -a sources=()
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
    for module in Controls Search Space Binary Rounding Height Drift Geometry Physics Projection \
                  Handling Start Charge Clock Orbit Terminal Check Spatial Flight Pressure Gates Boundary \
                  Micro Band Travel Buttons Dominance KickSources TurnHistory TurnMask TurnRate TurnRows TurnPhase \
                  TurnTravel TurnQueue PhaseCell PhaseRate PhaseMotion Phase Natural FreeRow SharedFall Agenda \
                  FirstCut Cuts Suffix Approach KickBand Layer Crown Ingress RouteRows ApproachHeight ApproachRate \
                  LastWait Route Admission SliceDrift MinElapsed ForcedClock Schedule Propagate Replay; do
        "$lean" -DwarningAsError=true --root="$src" -o "$out/$module.olean" \
            -c "$out/$module.c" "$src/$module.lean"
        sources+=("$out/$module.c")
    done
    # These modules bound search work; the replay executable needs no
    # runtime code for proof-only encodings or accounting traces.
    for module in Blocks CounterRange PoseRange RawPose HeightRange TimerPrecision ResetClock \
                  TimerRange Ramp Impact Lifetime Inherited Altitude ContactHistory VisitCost \
                  MaskedVisit JointRange SpinRange Capacity PassVisits ConeCost ApproachCost \
                  QueryCost ReverseCost WorstCase StageCost SpanSpeed Overrun BoundaryFlight \
                  Aperture Carry RawLaunch OrbitEntry OrbitFeeder OrbitSchedule OrbitFrame RowBudget \
                  CreditGrid CreditPath CreditPack CoastLine CoastPrefix CoastSplit CoastOpening \
                  CoastWave CoastMotion CoastEntry SwingDrift SwingReach SwingTable SwingEntry \
                  GateLoss GateLedger GateHeight GateStep GateRoom GatePath \
                  DeclinePrice DeclineBound DeclinePath LeakageStep Leakage LeakageYoung LeakagePath \
                  LeakageLane LeakageLimit \
                  Three AirFloor AirStart OpeningPressure Coast Buried; do
        "$lean" -DwarningAsError=true --root="$src" -o "$out/$module.olean" "$src/$module.lean"
    done
    audit Audit
    "$("$lean" --print-prefix)/bin/leanc" -O2 -o "$out/validate" "${sources[@]}"
}

audit() {
    local file="$src/$1.lean" report
    report=$("$lean" -DwarningAsError=true --root="$src" "$file") || {
        printf '%s\n' "$report" >&2
        return 1
    }
    printf '%s\n' "$report"
    awk -v expected="$(grep -c '^#print axioms ' "$file")" '
        / depends on axioms: / {
            sub(/^.*depends on axioms: /, ""); gsub(/[][ ,]/, " ")
            for (i=1;i<=NF;i++) if ($i!="propext" && $i!="Quot.sound" && $i!="Classical.choice") bad=1
            count++; next
        }
        / does not depend on any axioms/ {count++; next}
        NF {bad=1}
        END {exit bad || !expected || count!=expected}
    ' <<<"$report"
}

generate() {
    cargo run --release --locked --offline --example first-lock -- "$1"
}

case ${1:-} in
    lean)
        proofs
        generate closure > "$out/closure.jsonl"
        "$out/validate" --timeline < "$out/closure.jsonl"
        audit Kernel
        ;;
    replay)
        proofs
        generate replay > "$out/replay.jsonl"
        "$out/validate" < "$out/replay.jsonl"
        node "$src/replay.mjs" "${FIRST_LOCK_PROBE:-../../Teronya/.scratch/v110-waiting-investigation/official-probe.mjs}" < "$out/replay.jsonl"
        ;;
    check)
        proofs
        generate check | "$out/validate" --full
        ;;
    bench) generate bench ;;
    *) echo "usage: bash $src/verify.sh {lean|replay|check|bench}" >&2; exit 2 ;;
esac
