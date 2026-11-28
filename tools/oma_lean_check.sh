#!/usr/bin/env bash
# lean_check.sh against the lefttosolve.com checkout (so `import OMAStatements.S_…` / `OMAReductions.R_…` resolve).
FRONTIER_REPO="$(cd "$(dirname "$0")/../oma/.oma/formal-conjectures" && pwd)" exec "$(dirname "$0")/lean_check.sh" "$@"
