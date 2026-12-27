#!/usr/bin/env bash
# Self-contained build, binary rigor audit (FMA=0, libm=0), and -O0 == -O2
# byte-identity verification script for all 14 C99 certifiers in code/.
#
# Usage:
#   bash code/build_and_verify.sh --quick   # Build all 14 at -O0/-O2, audit FMA=0 & libm=0,
#                                           # run fast certifiers + selftest + global seam stitcher
#                                           # + exact Mathieu cross-check, and check SHA-256 manifest.
#   bash code/build_and_verify.sh --full    # Also re-run all sharded sweeps from scratch at -O0 & -O2.
set -euo pipefail

MODE="${1:---quick}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
WORK_DIR="$SCRIPT_DIR/work"
BIN_DIR="$WORK_DIR/bin"
OUT_O0="$WORK_DIR/out_o0"
OUT_O2="$WORK_DIR/out_o2"
RES_DIR="$ROOT_DIR/results"

CFLAGS="-std=c99 -Wall -ffp-contract=off -frounding-math -fno-fast-math -mno-fma"

ZERO_LIBM_CERTS=(
  radial_turning_constants_cert
  radial_dirichlet_constants_cert
  radial_first_zero_cert
  thin_radial_offset_cert
  thin_strip_cert
  outer_low_h_cert
  outer_halfplane_cert
  angular_highk_cert
  angular_allk_cert
  global_ktail_cert
  outer_mu2_closure_cert
  core_ktail_cert
  core_closure_cert
)

mkdir -p "$BIN_DIR" "$OUT_O0" "$OUT_O2"
REPORT="$SCRIPT_DIR/verify_report.txt"
: > "$REPORT"

echo "=== 1. Compile all 14 C99 programs at -O0 and -O2 and audit FMA=0, libm=0 ==="
for name in "${ZERO_LIBM_CERTS[@]}"; do
  for opt in O0 O2; do
    gcc "-$opt" $CFLAGS "$SCRIPT_DIR/${name}.c" -o "$BIN_DIR/${name}_${opt}"
    fma=$(objdump -d "$BIN_DIR/${name}_${opt}" | grep -cE '\bv?fn?m(add|sub)' || true)
    libm=$(ldd "$BIN_DIR/${name}_${opt}" | grep -c libm || true)
    needed=$(readelf -d "$BIN_DIR/${name}_${opt}" | awk '/NEEDED/{print $NF}' | tr '\n' ' ')
    printf "%-36s -%-2s FMA=%d libm=%d NEEDED=%s\n" "$name" "$opt" "$fma" "$libm" "$needed" | tee -a "$REPORT"
    test "$fma" -eq 0
    test "$libm" -eq 0
  done
done

for opt in O0 O2; do
  gcc "-$opt" $CFLAGS "$SCRIPT_DIR/exact_mathieu_crosscheck.c" -lm -o "$BIN_DIR/exact_mathieu_crosscheck_${opt}"
  fma=$(objdump -d "$BIN_DIR/exact_mathieu_crosscheck_${opt}" | grep -cE '\bv?fn?m(add|sub)' || true)
  printf "%-36s -%-2s FMA=%d (independent RK4+Sturm crosscheck)\n" "exact_mathieu_crosscheck" "$opt" "$fma" | tee -a "$REPORT"
  test "$fma" -eq 0
done

echo "=== 2. Run fast certifiers, selftest, exact Mathieu crosscheck, and global seam stitcher (-O0 vs -O2) ==="
for opt in o2 o0; do
  O=$(echo "$opt" | tr a-z A-Z)
  OD="$WORK_DIR/out_${opt}"
  "$BIN_DIR/radial_turning_constants_cert_$O"   > "$OD/radial_turning_constants.txt"
  "$BIN_DIR/radial_dirichlet_constants_cert_$O" > "$OD/radial_dirichlet_constants.txt"
  "$BIN_DIR/radial_first_zero_cert_$O" cover    > "$OD/radial_first_zero_cover.txt"
  "$BIN_DIR/radial_first_zero_cert_$O" probe    > "$OD/radial_first_zero_probe.txt"
  "$BIN_DIR/angular_highk_cert_$O" 1.32         > "$OD/angular_highk.txt"
  "$BIN_DIR/angular_allk_cert_$O"               > "$OD/angular_allk.txt"
  "$BIN_DIR/core_closure_cert_$O" --selftest    > "$OD/core_selftest.txt"
  "$BIN_DIR/exact_mathieu_crosscheck_$O"        > "$OD/exact_mathieu_crosscheck.txt"
  "$BIN_DIR/core_closure_cert_$O" --stitch-all \
      "$RES_DIR/global_ktail.txt" \
      "$RES_DIR/outer_circ_all.txt" \
      "$RES_DIR/outer_conf_all.txt" \
      "$RES_DIR/core_ktail.txt" \
      "$RES_DIR/core_slices_all.txt" > "$OD/stitch_all.txt"
done

for f in \
  radial_turning_constants.txt \
  radial_dirichlet_constants.txt \
  radial_first_zero_cover.txt \
  radial_first_zero_probe.txt \
  angular_highk.txt \
  angular_allk.txt \
  core_selftest.txt \
  exact_mathieu_crosscheck.txt \
  stitch_all.txt; do
  h0=$(sha256sum "$OUT_O0/$f" | awk '{print $1}')
  h2=$(sha256sum "$OUT_O2/$f" | awk '{print $1}')
  test "$h0" = "$h2"
  cmp -s "$OUT_O0/$f" "$OUT_O2/$f"
  printf "BYTE_IDENTICAL -O0 == -O2  %s  sha256=%s\n" "$f" "$h2" | tee -a "$REPORT"
  if grep -qE '\bFAIL\b|AUDIT FAIL|nfail=[1-9]|fail=[1-9]|g_bad=[1-9]' "$OUT_O2/$f"; then
    echo "ERROR: failure marker found in $f" >&2
    exit 1
  fi
done

if [ "$MODE" = "--full" ]; then
  echo "=== 3. Full sharded re-verification at -O0 and -O2 ==="
  for opt in o2 o0; do
    O=$(echo "$opt" | tr a-z A-Z)
    OD="$WORK_DIR/out_${opt}"
    mkdir -p "$OD"/{thin_l1,fz,thin,gkt,ckt,circ,conf,core}

    "$BIN_DIR/thin_radial_offset_cert_$O" 0.40 30 128 0.20 1 > "$OD/thin_l1/s0.txt" &
    "$BIN_DIR/thin_radial_offset_cert_$O" 0.40 30 128 0.20 2 > "$OD/thin_l1/s1.txt" &
    "$BIN_DIR/thin_radial_offset_cert_$O" 0.40 30 128 0.20 8 > "$OD/thin_l1/s2.txt" &
    for ip in 0 1 2 3 4; do
      "$BIN_DIR/thin_radial_offset_cert_$O" 0.40 30 128 0.20 4 5 "$ip" > "$OD/thin_l1/s$((ip+3)).txt" &
    done
    wait
    cat "$OD/thin_l1"/s*.txt > "$OD/thin_radial_offset.txt"

    for s in 0 1 2 3 4 5 6 7; do
      "$BIN_DIR/radial_first_zero_cert_$O" run 2353775 "$s" 8 > "$OD/fz/s$s.txt" &
    done
    wait
    cat "$OD/fz"/s*.txt > "$OD/radial_first_zero_shards.txt"

    "$BIN_DIR/thin_strip_cert_$O" 0.00 0.25 50 5e-4 0.40 0.18 > "$OD/thin/strip0.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 0.25 0.50 50 5e-4 0.40 0.18 > "$OD/thin/strip1.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 0.50 0.75 50 5e-4 0.40 0.18 > "$OD/thin/strip2.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 0.75 1.00 50 5e-4 0.40 0.18 > "$OD/thin/strip3.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 1.00 1.50 50 5e-4 0.40 0.18 > "$OD/thin/strip4.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 1.50 2.50 50 5e-4 0.40 0.18 > "$OD/thin/strip5.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 2.50 4.00 30 5e-4 0.40 0.18 > "$OD/thin/strip6.txt" &
    "$BIN_DIR/thin_strip_cert_$O" 4.00 0.00  1 5e-4 0.40 0.18 > "$OD/thin/strip7.txt" &
    wait
    cat "$OD/thin"/p*.txt > "$OD/thin_strip.txt"

    for s in 0 1 2 3 4 5 6 7; do
      "$BIN_DIR/global_ktail_cert_$O" --shard "$s" 8 > "$OD/gkt/s$s.txt" &
    done
    wait
    cat "$OD/gkt"/s*.txt > "$OD/global_ktail.txt"

    for s in 0 1 2 3 4 5 6 7; do
      "$BIN_DIR/core_ktail_cert_$O" --shard "$s" 8 > "$OD/ckt/s$s.txt" &
    done
    wait
    cat "$OD/ckt"/s*.txt > "$OD/core_ktail.txt"

    for s in 0 1 2 3 4 5 6 7; do
      "$BIN_DIR/outer_mu2_closure_cert_$O" --circ 240 3300 "$s" 8 > "$OD/circ/s$s.txt" &
    done
    wait
    cat "$OD/circ"/s*.txt > "$OD/outer_circ_all.txt"

    for s in 0 1 2 3 4 5 6 7; do
      "$BIN_DIR/outer_mu2_closure_cert_$O" --conf "$s" 8 > "$OD/conf/s$s.txt" &
    done
    wait
    cat "$OD/conf"/s*.txt > "$OD/outer_conf_all.txt"

    for s in 0 1 2 3 4 5 6 7; do
      "$BIN_DIR/core_closure_cert_$O" --core "$s" 8 > "$OD/core/s$s.txt" &
    done
    wait
    cat "$OD/core"/s*.txt > "$OD/core_slices_all.txt"
  done

  for f in thin_radial_offset.txt radial_first_zero_shards.txt thin_strip.txt global_ktail.txt core_ktail.txt outer_circ_all.txt outer_conf_all.txt core_slices_all.txt; do
    h0=$(sha256sum "$OUT_O0/$f" | awk '{print $1}')
    h2=$(sha256sum "$OUT_O2/$f" | awk '{print $1}')
    test "$h0" = "$h2"
    cmp -s "$OUT_O0/$f" "$OUT_O2/$f"
    printf "BYTE_IDENTICAL -O0 == -O2  %s  sha256=%s\n" "$f" "$h2" | tee -a "$REPORT"
  done
fi

echo "=== 4. Cross-check SHA-256 manifest ==="
python3 "$SCRIPT_DIR/crosscheck_manifest.py"
echo "BUILD_AND_VERIFY_PASS FMA=0 libm=0 -O0 == -O2" | tee -a "$REPORT"
