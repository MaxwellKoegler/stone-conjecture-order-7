#!/bin/bash
# usage: ./build.sh  -> lake build, show only errors (and sorry warnings)
export PATH=$HOME/.elan/bin:$PATH
cd "$(dirname "$0")"
lake build "$@" 2>&1 | grep -v "module system\|^trace:\|^✔\|^⚠\|Note: This linter\|consider restructuring\|omit \[" | grep -A12 "error\|sorry" | head -${LINES_MAX:-60}
echo "BUILD EXIT: ${PIPESTATUS[0]}"
