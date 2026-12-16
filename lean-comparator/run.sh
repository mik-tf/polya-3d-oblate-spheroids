#!/bin/bash
# Runs `lake comparator` for the Polya 3D oblate Lean project in a scratch copy with real files (lean/ is not touched).
# usage: run.sh <scratch_dir> <timeout_s>   (run from this directory)
set -u
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$HOME/.elan/bin:$PATH
C=$1
H=$(pwd)
rm -rf "${C:?}"; mkdir -p "$C"
cp -a ../lean/lakefile.toml ../lean/lean-toolchain ../lean/Polya3DOblate.lean ../lean/Polya3DOblate "$C/"
cp -a Challenge Challenge.lean Solution.lean comparator.json "$C/"
printf '\n[[lean_lib]]\nname = "Challenge"\n\n[[lean_lib]]\nname = "Solution"\n' >> "$C/lakefile.toml"
cd "$C"
lake build Challenge Solution Polya3DOblate >/dev/null 2>&1 || echo "PREBUILD_FAILED"
echo "COMPARATOR_HOST $(hostname)"; lean --version
echo "COMPARATOR_START $(date -u +%FT%TZ)"
export LEAN_NUM_THREADS=4
/usr/bin/time -v timeout "$2" nice -n 19 lake comparator --config comparator.json 2>&1
echo "COMPARATOR_RC=$?"
echo "COMPARATOR_END $(date -u +%FT%TZ)"
