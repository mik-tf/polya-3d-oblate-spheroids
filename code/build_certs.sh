#!/usr/bin/env bash
# Deterministic build, zero-FMA audit, zero-libm transcendental audit, -O0 == -O2
# byte-identity check, and independent seam verification for all 8 C99 programs
# (16 binaries across -O0 and -O2) of Pólya's Conjecture for 3D Oblate Spheroids (v2.0).
#
# Usage:
#   bash code/build_certs.sh <workdir>
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PAPER_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
WORK="${1:-${PAPER_DIR}/build_work}"
mkdir -p "$WORK"

CFLAGS="-std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin"

cmp_eq() {
    if ! cmp -s "$1" "$2"; then
        echo "ERROR: output mismatch between $1 and $2" >&2
        diff -u "$1" "$2" | head -n 20 >&2 || true
        exit 1
    fi
}

build_and_audit() {
    local name="$1"
    local extra="${2:-}"
    local check_libm="${3:-1}"
    local short="${name#polya_3d_oblate_}"
    for opt in O0 O2; do
        local bin="$WORK/${short}_${opt}"
        gcc $CFLAGS $extra -"$opt" "$SCRIPT_DIR/${name}.c" -o "$bin" -lm
        local fma
        fma=$(objdump -d "$bin" | grep -cE 'vfmadd|vfmsub|vfnmadd|vfnmsub' || true)
        printf "FMA %s_%s: %s\n" "$name" "$opt" "$fma"
        if [ "$fma" -ne 0 ]; then
            echo "ERROR: FMA instruction detected in ${name}_${opt}" >&2
            exit 1
        fi
        if [ "$check_libm" -eq 1 ]; then
            local libm_hits
            libm_hits=$(nm -u "$bin" | grep -cE '\b(sin|cos|tan|asin|acos|atan|atan2|sinh|cosh|tanh|asinh|acosh|atanh|exp|log|log10|pow|cbrt|hypot)@' || true)
            if [ "$libm_hits" -ne 0 ]; then
                echo "ERROR: libm transcendental symbol detected in ${name}_${opt}" >&2
                nm -u "$bin" | grep -E '\b(sin|cos|tan|asin|acos|atan|atan2|sinh|cosh|tanh|asinh|acosh|atanh|exp|log|log10|pow|cbrt|hypot)@' >&2
                exit 1
            fi
        fi
    done
}

build_and_audit polya_3d_oblate_ball_transfer_cert "" 1
build_and_audit polya_3d_oblate_pancake_cert "" 1
build_and_audit polya_3d_oblate_osc_cert "-fopenmp" 1
build_and_audit polya_3d_oblate_tv_cert "-fopenmp" 1
build_and_audit polya_3d_oblate_tail_cert "" 1
build_and_audit polya_3d_oblate_bridge_cert "" 1
build_and_audit polya_3d_oblate_lowk_cert "" 1
build_and_audit polya_3d_oblate_exact_probe "" 0

# 1. Ball transfer (full regeneration, mu_top=80000): -O0 == -O2 == pinned
"$WORK/ball_transfer_cert_O0" > "$WORK/bt_O0.json"
"$WORK/ball_transfer_cert_O2" > "$WORK/bt_O2.json"
cmp_eq "$WORK/bt_O0.json" "$WORK/bt_O2.json"
cmp_eq "$WORK/bt_O0.json" "$PAPER_DIR/results/polya_3d_oblate_ball_transfer_cert.json"
printf "ball_transfer -O0 == -O2 == pinned SHA-256: %s\n" "$(sha256sum "$WORK/bt_O0.json" | awk '{print $1}')"

# 2. Cylinder floor & pancake slicing (full regeneration): -O0 == -O2 == pinned
"$WORK/pancake_cert_O0" > "$WORK/pk_O0.json"
"$WORK/pancake_cert_O2" > "$WORK/pk_O2.json"
cmp_eq "$WORK/pk_O0.json" "$WORK/pk_O2.json"
cmp_eq "$WORK/pk_O0.json" "$PAPER_DIR/results/polya_3d_oblate_pancake_cert.json"
printf "pancake_cert -O0 == -O2 == pinned SHA-256: %s\n" "$(sha256sum "$WORK/pk_O0.json" | awk '{print $1}')"

# 3. Osc & TV certifiers (--selftest): -O0 == -O2
OMP_NUM_THREADS=4 "$WORK/osc_cert_O0" --selftest > "$WORK/osc_O0.txt"
OMP_NUM_THREADS=4 "$WORK/osc_cert_O2" --selftest > "$WORK/osc_O2.txt"
cmp_eq "$WORK/osc_O0.txt" "$WORK/osc_O2.txt"
printf "osc_cert_selftest -O0 == -O2 SHA-256: %s\n" "$(sha256sum "$WORK/osc_O0.txt" | awk '{print $1}')"

OMP_NUM_THREADS=4 "$WORK/tv_cert_O0" --selftest > "$WORK/tv_O0.txt"
OMP_NUM_THREADS=4 "$WORK/tv_cert_O2" --selftest > "$WORK/tv_O2.txt"
cmp_eq "$WORK/tv_O0.txt" "$WORK/tv_O2.txt"
printf "tv_cert_selftest -O0 == -O2 SHA-256: %s\n" "$(sha256sum "$WORK/tv_O0.txt" | awk '{print $1}')"

# 4. Low-k interior closure (full 18 strips [0.08, 0.92] x (0, 20]): -O0 == -O2 == pinned
cat > "$WORK/lowk_jobs.txt" <<'EOF'
0.0800 0.1000 0.0 20.0 4.0
0.1000 0.1250 0.0 20.0 4.0
0.1250 0.1600 0.0 20.0 4.0
0.1600 0.2000 0.0 20.0 4.0
0.2000 0.2500 0.0 20.0 4.0
0.2500 0.2850 0.0 20.0 4.0
0.2850 0.3250 0.0 20.0 4.0
0.3250 0.3700 0.0 20.0 4.0
0.3700 0.4200 0.0 20.0 4.0
0.4200 0.4750 0.0 20.0 4.0
0.4750 0.5350 0.0 20.0 4.0
0.5350 0.6000 0.0 20.0 4.0
0.6000 0.6700 0.0 20.0 4.0
0.6700 0.7200 0.0 20.0 4.0
0.7200 0.7700 0.0 20.0 4.0
0.7700 0.8200 0.0 20.0 4.0
0.8200 0.8700 0.0 20.0 4.0
0.8700 0.9200 0.0 20.0 4.0
EOF
"$WORK/lowk_cert_O0" batch "$WORK/lowk_jobs.txt" > "$WORK/lk_O0.txt"
"$WORK/lowk_cert_O2" batch "$WORK/lowk_jobs.txt" > "$WORK/lk_O2.txt"
cmp_eq "$WORK/lk_O0.txt" "$WORK/lk_O2.txt"
cmp_eq "$WORK/lk_O0.txt" "$PAPER_DIR/results/lowk_interior_O0.txt"
printf "lowk_interior_18 -O0 == -O2 == pinned SHA-256: %s\n" "$(sha256sum "$WORK/lk_O0.txt" | awk '{print $1}')"

# 5. Lifted-Prufer tail spot check on [0.98, 0.99] R0=450: -O0 == -O2
"$WORK/tail_cert_O0" 0.9800 0.9900 450 10 180 > "$WORK/tail_O0.txt"
"$WORK/tail_cert_O2" 0.9800 0.9900 450 10 180 > "$WORK/tail_O2.txt"
cmp_eq "$WORK/tail_O0.txt" "$WORK/tail_O2.txt"
printf "tail_980_990 -O0 == -O2 SHA-256: %s\n" "$(sha256sum "$WORK/tail_O0.txt" | awk '{print $1}')"

# 6. Carlson lifted-Prufer bridge spot check on [0.986667, 0.990000] k in [145, 450]: -O0 == -O2
"$WORK/bridge_cert_O0" cover 0.986667 0.990000 145.0 450.0 1280 > "$WORK/br_O0.txt"
"$WORK/bridge_cert_O2" cover 0.986667 0.990000 145.0 450.0 1280 > "$WORK/br_O2.txt"
cmp_eq "$WORK/br_O0.txt" "$WORK/br_O2.txt"
printf "bridge_9867_9900 -O0 == -O2 SHA-256: %s\n" "$(sha256sum "$WORK/br_O0.txt" | awk '{print $1}')"

# 7. Exact-spectrum probe spot check at (g=0.50, k=40): -O0 == -O2
"$WORK/exact_probe_O0" 0.50 40 > "$WORK/pr_O0.txt"
"$WORK/exact_probe_O2" 0.50 40 > "$WORK/pr_O2.txt"
cmp_eq "$WORK/pr_O0.txt" "$WORK/pr_O2.txt"
printf "exact_probe_50_40 -O0 == -O2 SHA-256: %s\n" "$(sha256sum "$WORK/pr_O0.txt" | awk '{print $1}')"

# 8. Independent seam, SHA-256, -O0 == -O2, exact-probe, and Lean table verification
python3 "$SCRIPT_DIR/verify_all_seams.py"
echo "BUILD_CERTS_ALL_PASS"
