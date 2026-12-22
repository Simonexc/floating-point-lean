#!/usr/bin/env python3
"""A local stand-in for the GitHub Actions API, for the ci/model_markers.py fixtures.

Usage: mock_actions_api.py SCENARIO PORTFILE. Serves /repos/o/r/actions/artifacts?per_page=100&page=N and
/repos/o/r/actions/runs/ID for the named scenario; writes the port it listens on to PORTFILE.
"""
import json, sys, http.server, urllib.parse

H = sys.argv[3] if len(sys.argv) > 3 else "0" * 40
REPO = "o/r"


def art(name, sha, run, expired=False):
    return {"name": name, "expired": expired, "workflow_run": {"id": run, "head_sha": sha}}


def run(rid, sha, path=".github/workflows/ci.yml", event="push", repo=REPO, head=REPO):
    return {"id": rid, "head_sha": sha, "path": path, "event": event,
            "repository": {"full_name": repo}, "head_repository": {"full_name": head}}


OTHER = "1" * 40
S = {
    "valid": ([[art("model-full-ok-" + H, H, 1)]], {1: run(1, H)}),
    "empty": ([[]], {}),
    "name_sha_mismatch": ([[art("model-full-ok-" + H, OTHER, 1)]], {1: run(1, OTHER)}),
    "other_workflow": ([[art("model-full-ok-" + H, H, 1)]], {1: run(1, H, path=".github/workflows/evil.yml")}),
    "pull_request": ([[art("model-full-ok-" + H, H, 1)]], {1: run(1, H, event="pull_request")}),
    "fork": ([[art("model-full-ok-" + H, H, 1)]], {1: run(1, H, head="evil/r")}),
    "expired": ([[art("model-full-ok-" + H, H, 1, expired=True)]], {1: run(1, H)}),
    # 101 artifacts over two pages; the only marker is on page 2
    "paginated": ([[art("other-%d" % k, OTHER, 9) for k in range(100)], [art("model-full-ok-" + H, H, 1)]], {1: run(1, H)}),
    # total_count says 2 but the second page is empty
    "short_pages": ([[art("model-full-ok-" + H, H, 1)], []], {1: run(1, H)}),
    "server_error": (None, {}),
    "not_json": ("garbage", {}),
}
pages, runs = S[sys.argv[1]]


class Hd(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send(self, code, body):
        b = body.encode() if isinstance(body, str) else json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)

    def do_GET(self):
        u = urllib.parse.urlparse(self.path)
        if pages is None:
            return self.send(500, {"message": "planted server error"})
        if pages == "garbage":
            return self.send(200, "not json")
        if u.path == "/repos/%s/actions/artifacts" % REPO:
            p = int(urllib.parse.parse_qs(u.query).get("page", ["1"])[0])
            total = 2 if sys.argv[1] == "short_pages" else sum(len(x) for x in pages)
            return self.send(200, {"total_count": total, "artifacts": pages[p - 1] if p <= len(pages) else []})
        if u.path.startswith("/repos/%s/actions/runs/" % REPO):
            rid = int(u.path.rsplit("/", 1)[1])
            return self.send(200, runs[rid]) if rid in runs else self.send(404, {"message": "Not Found"})
        self.send(404, {"message": "Not Found"})


srv = http.server.HTTPServer(("127.0.0.1", 0), Hd)
open(sys.argv[2], "w").write(str(srv.server_address[1]))
srv.serve_forever()
