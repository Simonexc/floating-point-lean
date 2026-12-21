#!/usr/bin/env bash
# Installs the pinned torch wheel ONCE, into a fresh virtual environment, before any probe or gate
# (round-3 item B9). The wheel is fetched by URL with its sha256 (pip refuses a file with another
# hash); its dependencies come from the package index. Usage: ci/arm/install_torch.sh VENV_DIR
# PLANT (round-4 self-test): this comment is not recorded.
# Prints the venv's bin directory; callers put it first on PATH.
set -euo pipefail
venv=${1:?venv dir}
WHEEL_URL="https://download.pytorch.org/whl/cpu/torch-2.16.0%2Bcpu-cp312-cp312-manylinux_2_28_aarch64.whl#sha256=674cea895e38e9fe44baeb95554083576266e5a3aaa8edf67d2b1d89439dc03e"
[ ! -e "$venv" ] || { echo "install_torch: $venv already exists (a fresh venv is required)" >&2; exit 1; }
python3 -m venv "$venv"
"$venv/bin/python" -m pip install --quiet --no-cache-dir "torch @ $WHEEL_URL" >&2
"$venv/bin/python" -c "import torch; print('installed torch', torch.__version__, torch.version.git_version)" >&2
echo "$venv/bin"
