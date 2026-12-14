#!/usr/bin/env python3
"""Check graph structure and recorded evidence. Run Lean and experiments separately.

Frontmatter uses a YAML subset: one key per line with a JSON value. Use inline
relative links in Connected nodes and INDEX. Fragments are left to the reader.
"""

import json
import re
import sys
from datetime import date
from functools import cache
from pathlib import Path
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
EDGES = ("depends_on", "enables", "refuted_by")
CHOICES = {
    "state": "S0 G0 SD S1 S2 S3 S4 S5 S6 S7 S8".split(),
    "track": "sea direct oracle hybrid causeway anchor".split(),
    "status": "verified partial conjectural refuted hook".split(),
}
CODE = re.compile(r"^(`{3,}|~{3,}).*?^\1[ \t]*$|`[^`\n]*`", re.M | re.S)
LEAN_TRIVIA = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
COMMENT_DELIMITER = re.compile(r"/-|-/")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def text(value):
    return isinstance(value, str) and bool(value.strip())


def frontmatter(raw):
    match = re.match(r"---\n(.+?)\n---(?:\n|$)", raw, re.S)
    require(match, "missing frontmatter")
    meta = {}
    for line in match[1].splitlines():
        key, sep, value = line.partition(":")
        require(sep and re.fullmatch(r"\w+", key) and key not in meta,
                f"invalid or duplicate field {key!r}")
        meta[key] = json.loads(value)

    for key in ("id", "title"):
        require(text(meta[key]), f"invalid {key}")
    for key, allowed in CHOICES.items():
        require(meta[key] in allowed, f"invalid {key} {meta[key]!r}")
    budget = meta["branch_budget_remaining"]
    require(budget is None or (type(budget) is int and budget >= 0), "invalid budget")
    require(date.fromisoformat(meta["created"]) <= date.fromisoformat(meta["updated"]),
            "updated precedes created")
    for key in (*EDGES, "extension_hooks"):
        values = meta[key]
        require(isinstance(values, list) and all(map(text, values))
                and len(set(values)) == len(values), f"invalid {key}")
    return meta, raw[match.end():]


def links(path, body):
    # Inline links (including <paths with spaces>) and reference definitions.
    targets = set()
    pattern = r"(?:\[[^\]\n]*\]\(\s*|^ {0,3}\[[^\]\n]+\]:\s*)(?:<([^>\n]+)>|([^\s)]+))"
    for angled, plain in re.findall(pattern, body, re.M):
        dest = urlsplit(angled or plain)
        if dest.scheme in ("http", "https"):
            continue
        target = Path(unquote(dest.path))
        require(not dest.scheme and not dest.netloc and not target.is_absolute(),
                f"expected relative link {dest.geturl()}")
        if dest.path:
            resolved = (path.parent / target).resolve()
            require(resolved.is_relative_to(ROOT) and resolved.exists(),
                    f"broken or nonlocal link {dest.geturl()}")
            targets.add(resolved)
    return targets


@cache
def lean_source(path):
    """Mask strings, line comments and nested Lean block comments."""
    raw = path.read_text(encoding="utf-8")
    parts, start = [], 0
    while token := LEAN_TRIVIA.search(raw, start):
        parts.append(raw[start:token.start()])
        start = token.end()
        if token[0] == "/-":
            depth = 1
            for edge in COMMENT_DELIMITER.finditer(raw, start):
                depth += 1 if edge[0] == "/-" else -1
                if depth == 0:
                    start = edge.end()
                    break
            require(depth == 0, f"unclosed comment in {path}")
    return " ".join([*parts, raw[start:]])


def check_proof(path, seen):
    if path in seen:
        return
    seen.add(path)
    source = lean_source(path)
    unsafe = re.search(r"\b(sorry|admit|axiom|native_decide)\b", source)
    if unsafe:
        raise ValueError(f"{unsafe[0]} in verified source {path.relative_to(ROOT)}")
    for line in re.findall(r"^[ \t]*import[ \t]+(.+)$", source, re.M):
        for module in line.split():
            local = ROOT / "lean" / (module.replace(".", "/") + ".lean")
            if local.is_file():
                check_proof(local, seen)


def check_artifacts(meta, audits):
    verified = meta["status"] == "verified"
    passed = False
    artifacts = meta["artifacts"]
    for kind, suffix in (("python", ".py"), ("lean", ".lean")):
        require(isinstance(artifacts[kind], list), f"invalid {kind} artifacts")
        for record in artifacts[kind]:
            name = record["path"]
            path = (ROOT / name).resolve()
            require(not Path(name).is_absolute() and path.is_relative_to(ROOT)
                    and path.is_file() and path.suffix == suffix, f"invalid artifact {name}")
            if kind == "python":
                require(text(record["command"]) and type(record["last_exit_code"]) is int,
                        f"invalid execution record for {name}")
                passed |= record["last_exit_code"] == 0
                continue

            source = lean_source(path)
            count = len(re.findall(r"\bsorry\b", source))
            require(type(record["sorry_count"]) is int and record["sorry_count"] == count,
                    f"{name} has sorry_count {count}")
            claims, checked = record["theorems"], record["axioms_checked"]
            require(isinstance(claims, list) and all(map(text, claims))
                    and type(checked) is bool, f"invalid theorem metadata for {name}")
            if verified:
                check_proof(path, set())
                require(checked or not claims, f"unchecked axioms for {name}")
            declared = re.findall(r"\b(?:theorem|lemma)\s+([\w.']+)", source)
            names = {decl.split(".")[-1] for decl in declared}
            for claim in claims:
                require(claim.split(".")[-1] in names, f"missing {claim} in {name}")
                if checked:
                    require(audits, "missing lean/Audit/*.lean")
                    for audit, printed in audits.items():
                        require(claim in printed, f"{audit} lacks #print axioms {claim}")
            passed |= checked and bool(claims) and count == 0
    require(not verified or passed, "verified without passing evidence")


def validate():
    lean_source.cache_clear()
    audits = {
        p.name: set(re.findall(r"^\s*#print\s+axioms\s+(\S+)\s*$", lean_source(p), re.M))
        for p in (ROOT / "lean/Audit").glob("*.lean")
    }
    nodes = {}
    guides = [ROOT / f"{name}.md" for name in ("INDEX", "HOOKS", "FRONTIER", "README")]
    files = [p for folder in ("anchors", "nodes", "causeways")
             for p in sorted((ROOT / folder).rglob("*.md"))]
    require(files, "empty graph")
    for path in guides + files:
        try:
            body = path.read_text(encoding="utf-8")
            if path not in guides:
                meta, body = frontmatter(body)
            body = CODE.sub("", body)
            targets = links(path, body)
            if path in guides:
                require(targets, "expected a relative link")
                if path.name == "INDEX.md":
                    require(set(files) <= targets, f"unindexed nodes {set(files) - targets}")
                continue
            node = meta["id"]
            require(node not in nodes, f"duplicate node id {node}")
            check_artifacts(meta, audits)
            section = re.search(r"^##[ \t]+connected nodes[ \t]*$(.*?)(?=^##? |\Z)",
                                body, re.I | re.M | re.S)
            require(section, "missing Connected nodes section")
            nodes[node] = path, meta, links(path, section[1])
        except (KeyError, TypeError, ValueError, OSError) as err:
            raise ValueError(f"{path.relative_to(ROOT)}: {err}") from err

    for node, (_, meta, connected) in nodes.items():
        for key in EDGES:
            inverse = ("enables", "refuted_by") if key == "depends_on" else ("depends_on",)
            for peer in meta[key]:
                require(peer in nodes and peer != node, f"{node}: invalid {key} {peer}")
                path, other, _ = nodes[peer]
                require(path in connected, f"{node}: missing Connected nodes link to {peer}")
                require(any(node in other[k] for k in inverse),
                        f"{node}: {key} {peer} lacks reciprocal metadata")
    edges = sum(len(m["depends_on"]) for _, m, _ in nodes.values())
    return {"nodes": len(nodes), "dependencies": edges}


if __name__ == "__main__":
    try:
        print(json.dumps({"status": "pass", **validate()}))
    except (OSError, ValueError) as error:
        sys.exit(f"graph validation failed: {error}")
