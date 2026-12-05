#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for script in check_*.py; do
  python3 "$script"
done
