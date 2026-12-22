#!/usr/bin/env bash
# Clean build with warnings as errors, then compare statements and axioms with audit.txt.
#   LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PACKAGE_DIR:?set LEAN_PACKAGE_DIR to the .lake/packages folder with Mathlib}"
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern' Sixteenth/*.lean; then
  echo "found a disallowed shortcut" >&2; exit 1
fi
python3 gen.py && git diff --exit-code --stat -- 'Sixteenth/Data*.lean'
rm -rf .lake/direct
mkdir -p .lake
make -j"${JOBS:-2}" WERROR=1 | tee .lake/build.log
grep -vE '^built ' .lake/build.log | diff -u audit.txt -
echo PASS
