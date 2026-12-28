#!/usr/bin/env bash
# Reproduce the C builds and self-tests (gcc instead of clang, no Nix/MPFR needed).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
ART="$ROOT/artifacts"
mkdir -p "$ART"

cd "$ROOT/code/fixed-point-c"
make clean >/dev/null 2>&1 || true
CC=gcc LD=gcc make -j4 CC=gcc LD=gcc \
  CFLAGS='-Wall -Wextra -Wshadow -Wundef -O3 -g -DFALCON_FPR_MODE=2' \
  > "$ART/build_fixed_point_c.log" 2>&1
./build/test_falcon > "$ART/test_fixed_point_c.log" 2>&1
echo "fixed-point-c: OK"

cd "$ROOT/code/c-fn-dsa-fx32.64"
make clean >/dev/null 2>&1 || true
make -j4 CC=gcc LD=gcc > "$ART/build_c_fn_dsa_fx3264.log" 2>&1
./test_fndsa > "$ART/test_c_fn_dsa_fx3264.log" 2>&1
echo "c-fn-dsa-fx32.64: OK"

cd "$ROOT/code/Falcon-FxP-M4"
make clean >/dev/null 2>&1 || true
make CC=gcc BACKEND=fxp32.64 test_fndsa -j4 > "$ART/build_Falcon_FxP_M4.log" 2>&1
./test_fndsa > "$ART/test_Falcon_FxP_M4.log" 2>&1
echo "Falcon-FxP-M4: OK"
