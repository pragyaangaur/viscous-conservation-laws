#!/bin/bash
# Run from anywhere in the checkout. Compiled artifacts stay in a temporary directory.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../lean"
lake build ViscosityML.Nesterov
work=$(mktemp -d)
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cmd=$(lake env which lean)
cd "$src"
"$cmd" -o "$work/Schedule.olean" "$src/Schedule.lean"
"$cmd" "$src/Trajectory.lean"
