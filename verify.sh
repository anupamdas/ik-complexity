#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Examples.lean
lake env lean Audit.lean
echo 'Replaying safe declarations against a fresh Std environment'
lake env lean --run Replay.lean IK
echo 'All checks passed.'
