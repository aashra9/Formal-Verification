#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: $0 <example> [task]" >&2
  exit 2
fi

example="$1"
task="${2:-}"

if [ -n "$task" ]; then
  exec make formal EXAMPLE="$example" TASK="$task"
fi

exec make formal EXAMPLE="$example"
