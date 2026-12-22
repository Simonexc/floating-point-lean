#!/usr/bin/env python3
"""Verified commits for ci/model_deps_changed.sh, from workflow-run artifacts (Checkpoint 1, decision 12).

The CI job `model-full-mark` uploads an artifact named `model-full-ok-<sha>` after every shard of the full
model regeneration passed on a push of <sha>. Unlike a branch, such an artifact can only be created by a
workflow run; a `git push` (this VM's deploy key, or anyone's) cannot create one.

This script lists the repository's artifacts through the Actions API (`GET /repos/{repo}/actions/artifacts`,
paginated, with the job's GITHUB_TOKEN, `actions: read`) and prints, one per line, the <sha> of every artifact
that passes ALL of:
  - its name is `model-full-ok-<40 hex>`;
  - <sha> equals the artifact's `workflow_run.head_sha`;
  - it is not expired;
  - its run (`GET /repos/{repo}/actions/runs/{id}`) belongs to this repository, ran the workflow file
    `.github/workflows/ci.yml`, was triggered by `push` (so a pull request from a fork, whose run could
    upload artifacts from a modified workflow, does not count), from this repository (not a fork), and has
    the same head_sha.
Artifacts failing a check are reported on stderr and ignored.

Fails closed: any API or network error, a non-JSON or malformed answer, or a pagination that does not deliver
`total_count` artifacts exits nonzero (CI then runs the full regeneration). An empty result is not an error;
it prints nothing, and model_deps_changed.sh then selects the full regeneration.

Residual: whoever can edit .github/workflows/ci.yml and push controls what CI's token uploads; marker trust is
bounded by review of workflow changes, as for every CI gate (TRUSTED.md, "CI trust").

Environment: GITHUB_REPOSITORY (owner/name), GITHUB_TOKEN, GITHUB_API_URL (default https://api.github.com).
"""
import json
import os
import re
import sys
import urllib.error
import urllib.request

WORKFLOW = ".github/workflows/ci.yml"
NAME = re.compile(r"^model-full-ok-([0-9a-f]{40})$")


def die(msg):
    print(f"model markers: ERROR: {msg}", file=sys.stderr)
    sys.exit(1)


def get(url, token):
    req = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": f"Bearer {token}",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "model-markers",
    })
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            if r.status != 200:
                die(f"{url}: HTTP {r.status}")
            body = r.read()
    except (urllib.error.URLError, OSError) as e:
        die(f"{url}: {e}")
    try:
        return json.loads(body)
    except ValueError as e:
        die(f"{url}: not JSON ({e})")


def main():
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    token = os.environ.get("GITHUB_TOKEN", "")
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com").rstrip("/")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        die(f"GITHUB_REPOSITORY '{repo}' malformed")
    if not token:
        die("GITHUB_TOKEN empty")
    arts, page, total = [], 1, None
    while True:
        d = get(f"{api}/repos/{repo}/actions/artifacts?per_page=100&page={page}", token)
        if not isinstance(d, dict) or not isinstance(d.get("artifacts"), list) or not isinstance(d.get("total_count"), int):
            die(f"artifact list page {page} malformed")
        if total is None:
            total = d["total_count"]
        elif d["total_count"] != total:
            die("total_count changed while paginating")
        arts += d["artifacts"]
        if len(arts) >= total:
            break
        if not d["artifacts"]:
            die(f"pagination stopped at {len(arts)} of {total} artifacts")
        page += 1
    if len(arts) != total:
        die(f"got {len(arts)} artifacts, total_count {total}")
    runs, out = {}, []
    for a in arts:
        try:
            name, expired, wr = a["name"], a["expired"], a["workflow_run"]
        except (KeyError, TypeError):
            die("artifact entry malformed")
        m = NAME.match(name) if isinstance(name, str) else None
        if not m:
            continue                                  # not a marker
        sha = m.group(1)
        why = None
        if expired is not False:
            why = "expired"
        elif not isinstance(wr, dict) or wr.get("head_sha") != sha:
            why = "name sha differs from the run's head_sha"
        else:
            rid = wr.get("id")
            if not isinstance(rid, int):
                die(f"artifact {name}: run id malformed")
            if rid not in runs:
                runs[rid] = get(f"{api}/repos/{repo}/actions/runs/{rid}", token)
            r = runs[rid]
            if not isinstance(r, dict):
                die(f"run {rid} malformed")
            if (r.get("repository") or {}).get("full_name") != repo:
                why = f"run {rid} belongs to another repository"
            elif (r.get("head_repository") or {}).get("full_name") != repo:
                why = f"run {rid} is from a fork"
            elif r.get("path") != WORKFLOW:
                why = f"run {rid} ran '{r.get('path')}', not {WORKFLOW}"
            elif r.get("event") != "push":
                why = f"run {rid} was triggered by '{r.get('event')}', not push"
            elif r.get("head_sha") != sha:
                why = f"run {rid} head_sha differs"
        if why:
            print(f"model markers: ignoring artifact {name}: {why}", file=sys.stderr)
        else:
            out.append(sha)
    for s in sorted(set(out)):
        print(s)
    print(f"model markers: {len(set(out))} verified commit(s) from {total} artifact(s)", file=sys.stderr)


if __name__ == "__main__":
    main()
