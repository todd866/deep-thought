#!/bin/sh
# Root-first discovery resolves atlas as the package. Some legacy tests also
# import siblings directly, so keep the atlas directory on the search path.
set -eu
cd "$(dirname "$0")/.."
PYTHONPATH="$PWD/atlas${PYTHONPATH:+:$PYTHONPATH}" \
  python3 -B -m unittest discover -s atlas -t . "$@"
