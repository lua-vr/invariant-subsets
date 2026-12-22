#!/usr/bin/env bash
# Serves _out/site/ on localhost:8001 and rebuilds it on every change.
# Arguments are passed to `blueprint`, e.g. `./blueprint.sh convex` renders only the Convex blueprint.
# Lake builds the executable (on the remote host, with the lake wrapper's remote mode); it runs
# locally, since the HTML it writes to _out/ is not synced back.
set -u
cd "$(dirname "$0")"

PORT=8001

render() {
  lake build blueprint && LAKE_REMOTE=0 lake env .lake/build/bin/blueprint "$@"
}

cleanup() { kill "$SERVER_PID" 2>/dev/null || true; }
trap cleanup EXIT

mkdir -p _out/site
# The port goes before `-w`, which would take it as a pattern to watch.
(cd _out/site && exec uvx reloadserver "$PORT" -w >/dev/null 2>&1) &
SERVER_PID=$!

render "$@"

kill -0 "$SERVER_PID" 2>/dev/null || { echo "reloadserver exited: is port $PORT in use?" >&2; exit 1; }

while inotifywait -r --exclude "_out/|\.lake/|\.git/|\.jj/" -e close_write .; do
  render "$@"
  curl -X POST "localhost:$PORT/api-reloadserver/trigger-reload"
done
