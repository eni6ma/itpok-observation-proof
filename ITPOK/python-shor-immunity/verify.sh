#!/bin/bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "[INFO] Running finite-model Shor-immunity Python verification suite"
if python3 -m unittest discover -s "$SCRIPT_DIR/tests" -v; then
  echo "[PASS] ITPOK python-shor-immunity unittest suite passed"
else
  echo "[FAIL] ITPOK python-shor-immunity unittest suite failed"
  exit 1
fi
