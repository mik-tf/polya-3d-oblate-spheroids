#!/usr/bin/env bash
# Build every C99 program of this paper (3D oblate Polya) at -O0 and -O2 with the pinned floating
# point flags, check that no fused multiply add instruction was emitted, run them at both levels
# and require bit-identical output.
#
# Usage:  code/build_certs.sh <out_dir> [--quick | --pillars | --verify | --seam | --all]
#   <out_dir>  scratch directory for binaries and outputs (created; never inside code/).
#   --quick    (default) build the 6 C99 sources; run the ball transfer and pancake certificates
#              (stdout compared byte for byte with results/), the --selftest modes of the
#              oscillatory and total variation certifiers, the exact verifier over all 28 A100
#              compact certificates, and the seam coverage script on a copy of the inputs (its
#              output is compared, after parsing, with the pinned copy). Minutes.
#   --pillars  the part of --quick for the five pillar sources: builds, FMA checks, the ball
#              transfer, pancake and selftest runs, O0==O2 and the pinned comparisons.
#   --verify   the part of --quick for the exact verifier: build, FMA check and the run over
#              all 28 compact certificates at O0 and O2.
#   --seam     the part of --quick for the seam: the coverage script --full and its comparison.
#              --pillars, --verify and --seam together check exactly what --quick checks.
#   --all      the --quick set plus the full oscillatory and total variation certificates; the
#              regenerated JSONs are compared, after parsing, with the pinned copies in results/.
#
# Flags: -std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma
# The GPU kernel (polya_3d_oblate_fast_compact_cuda.cu) is not rebuilt here; its output is the 28
# certificates, which the exact verifier rechecks against results/sha256_a100_certs.json.
# Exit 0 only if every build succeeds, every vfmadd/vfmsub/vfnmadd count is 0, every run exits 0,
# every -O0 output equals its -O2 output byte for byte and every pinned comparison matches.
#
# Signed-by: mik-tf <mik-tf@noreply.invalid>
set -euo pipefail
OUT="${1:?usage: build_certs.sh <out_dir> [--quick | --pillars | --verify | --seam | --all]}"
MODE="${2:---quick}"
DO_PIL=1; DO_VER=1; DO_SEAM=1
case "$MODE" in
  --quick) ;;
  --pillars) DO_VER=0; DO_SEAM=0 ;;
  --verify) DO_PIL=0; DO_SEAM=0 ;;
  --seam) DO_PIL=0; DO_VER=0 ;;
  --all|--heavy) MODE="--all" ;;
  *) echo "unknown mode $MODE (use --quick, --pillars, --verify, --seam or --all)"; exit 2 ;;
esac
SRC="$(cd "$(dirname "$0")" && pwd)"
RES="$(cd "$SRC/../results" && pwd)"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"
CC="${CC:-gcc}"
FLAGS="-std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma"
OMP_SRCS="polya_3d_oblate_osc_cert polya_3d_oblate_tv_cert polya_3d_oblate_fast_compact_bench"
PIL_SRCS="polya_3d_oblate_ball_transfer_cert polya_3d_oblate_pancake_cert polya_3d_oblate_osc_cert \
polya_3d_oblate_tv_cert polya_3d_oblate_fast_compact_bench"
ALL=""
if [ "$DO_PIL" = "1" ]; then ALL="$PIL_SRCS"; fi
if [ "$DO_VER" = "1" ]; then ALL="$ALL verify_compact_cert"; fi
PINNED="polya_3d_oblate_ball_transfer_cert polya_3d_oblate_pancake_cert"
fail=0
CERTS=$(cd "$RES" && ls a100_cert_*.json | sort -V | sed "s|^|$RES/|" | tr '\n' ' ')
NC=$(echo $CERTS | wc -w)
echo "certificates found: $NC"
[ "$NC" = "28" ] || fail=1
cd "$OUT"
if [ "$DO_PIL" = "1" ] || [ "$DO_VER" = "1" ]; then
"$CC" --version | head -1
for s in $ALL; do
  extra=""
  case " $OMP_SRCS " in *" $s "*) extra="-fopenmp";; esac
  for O in O0 O2; do
    "$CC" $FLAGS -$O $extra -I"$SRC" "$SRC/$s.c" -o "$OUT/$s.$O" -lm
    n=$(objdump -d "$OUT/$s.$O" | grep -cE 'vf(n)?m(add|sub)' || true)
    echo "build $s -$O fma_count=$n"
    [ "$n" = "0" ] || fail=1
  done
done
RUNS=()
if [ "$DO_PIL" = "1" ]; then
  RUNS+=("polya_3d_oblate_ball_transfer_cert|")
  RUNS+=("polya_3d_oblate_pancake_cert|")
  RUNS+=("polya_3d_oblate_osc_cert|--selftest")
  RUNS+=("polya_3d_oblate_tv_cert|--selftest")
fi
if [ "$DO_VER" = "1" ]; then RUNS+=("verify_compact_cert|$CERTS"); fi
if [ "$MODE" = "--all" ]; then
  RUNS+=("polya_3d_oblate_osc_cert|osc.json")
  RUNS+=("polya_3d_oblate_tv_cert|tv.json")
fi
for r in "${RUNS[@]}"; do
  s="${r%%|*}"; a="${r#*|}"
  case "$s" in verify_compact_cert) tag="verify_compact_cert_28";; *) tag="$s$(echo " $a" | tr ' ./-' '____')";; esac
  for O in O0 O2; do
    mkdir -p "run_$O"
    ( cd "run_$O" && OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}" "../$s.$O" $a > "$tag.out" 2> "$tag.err" ) \
      || { echo "run $tag -$O FAILED"; fail=1; }
  done
  # Strip the absolute results path so the record does not depend on where the repo lives.
  for O in O0 O2; do sed -i "s#$RES/##g" "run_$O/$tag.out"; done
  h0=$(sha256sum < "run_O0/$tag.out" | cut -d' ' -f1)
  h2=$(sha256sum < "run_O2/$tag.out" | cut -d' ' -f1)
  if [ "$h0" = "$h2" ]; then
    echo "run $tag O0==O2 stdout sha256 identical $h2 ($(wc -c < "run_O2/$tag.out") bytes)"
  else
    echo "run $tag O0 and O2 stdout sha256 DIFFER ($h0 vs $h2)"; fail=1
  fi
done
if [ "$DO_VER" = "1" ]; then
  echo "verify_compact_cert -O2 summary:"
  tail -n 3 run_O2/verify_compact_cert_28.out | sed -E 's#[^ ]*/([^/ ]+\.json)#\1#g'
fi
for f in run_O2/*.json; do
  [ -e "$f" ] || continue
  b=$(basename "$f")
  h0=$(sha256sum < "run_O0/$b" 2>/dev/null | cut -d' ' -f1); h2=$(sha256sum < "$f" | cut -d' ' -f1)
  if [ -e "run_O0/$b" ] && [ "$h0" = "$h2" ]; then echo "file $b O0==O2 sha256 identical $h2"; else echo "file $b O0 and O2 sha256 DIFFER"; fail=1; fi
done
if [ "$DO_PIL" = "1" ]; then PIN_LIST="$PINNED"; else PIN_LIST=""; fi
for s in $PIN_LIST; do
  got="run_O2/${s}_.out"
  if [ -e "$RES/$s.json" ] && cmp -s "$got" "$RES/$s.json"; then
    echo "pinned $s stdout == results/$s.json"
  else
    echo "pinned $s stdout != results/$s.json"; fail=1
  fi
done
fi
if [ "$DO_SEAM" = "1" ]; then
mkdir -p seam_res
for j in ball_transfer pancake osc tv hf_iv; do cp "$RES/polya_3d_oblate_${j}_cert.json" seam_res/; done
cp "$RES"/a100_cert_*.json "$RES/sha256_a100_certs.json" seam_res/
# The stored seam file was written with --full (exact rational recheck of every
# rectangle of all 28 compact certificates), so the seam step always runs --full.
if python3 -I "$SRC/polya_3d_oblate_seam_verify.py" --full "$OUT/seam_res" > seam.out 2>&1; then
  echo "seam coverage script --full exit 0"
  grep -E "full exact recheck|^P4 |^COMPLETE PROOF" seam.out
  if python3 -I -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])) == json.load(open(sys.argv[2])) else 1)' \
       seam_res/polya_3d_oblate_seam_coverage.json "$RES/polya_3d_oblate_seam_coverage.json"; then
    echo "repro seam coverage == results/polya_3d_oblate_seam_coverage.json (parsed JSON identical)"
  else
    echo "repro seam coverage != results/polya_3d_oblate_seam_coverage.json DIFFERS"; fail=1
  fi
else
  echo "seam coverage script FAILED"; fail=1
fi
fi
if [ "$MODE" = "--all" ]; then
  for pair in "osc.json|polya_3d_oblate_osc_cert.json" "tv.json|polya_3d_oblate_tv_cert.json"; do
    g="${pair%%|*}"; p="${pair#*|}"
    if python3 -I -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])) == json.load(open(sys.argv[2])) else 1)' \
         "run_O2/$g" "$RES/$p" 2>/dev/null; then
      echo "repro $g == results/$p (parsed JSON identical)"
    else
      echo "repro $g != results/$p DIFFERS"; fail=1
    fi
  done
fi
[ "$fail" = "0" ] && echo "BUILD_CERTS ($MODE): ALL PASS" || echo "BUILD_CERTS ($MODE): FAIL"
exit "$fail"
