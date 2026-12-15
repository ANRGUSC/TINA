#!/usr/bin/env python3
"""Clean build, axiom audit, independent experiments and graph validation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from validate_graph import lean_source, validate

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
SCRIPTS = ["scripts/experiments/tree_remote.py",
           "scripts/experiments/tree_oracle.py",
           "scripts/experiments/tree_hard.py",
           "scripts/experiments/tree_clk.py",
           "scripts/experiments/tree_rate.py",
           "scripts/experiments/tree_depth.py",
           "scripts/experiments/tree_silence.py",
           "scripts/experiments/tree_cross.py",
           "scripts/experiments/tree_ack.py",
           "scripts/experiments/tree_fix.py",
           "scripts/experiments/tree_sweep.py",
           "scripts/experiments/tree_detect.py",
           "scripts/experiments/tree_lag.py",
           "anchors/scripts/tree_anchors.py",
           "scripts/experiments/tree_sim.py",
           "scripts/experiments/tree_kernel.py",
           "scripts/experiments/age_joint.py",
           "scripts/experiments/age_log.py",
           "scripts/experiments/age_scale.py",
           "scripts/experiments/age_receipt.py",
           "scripts/experiments/age_robust.py",
           "scripts/experiments/age_mask.py",
           "scripts/experiments/age_refresh.py",
           "scripts/experiments/age_many.py",
           "scripts/experiments/age_series.py",
           "scripts/experiments/age_payoff.py",
           "scripts/experiments/age_structure.py",
           "scripts/experiments/age_census.py",
           "scripts/experiments/age_transfer.py",
           "scripts/experiments/return_delay.py",
           "scripts/experiments/return_flag.py",
           "scripts/experiments/return_completion.py",
           "scripts/experiments/return_oracle.py",
           "scripts/experiments/return_frontier.py",
           "scripts/experiments/return_gap.py",
           "scripts/experiments/return_low.py",
           "anchors/scripts/return_anchors.py",
           "scripts/experiments/multi_history.py",
           "scripts/experiments/multi_mixed.py",
           "scripts/experiments/multi_plot.py",
           "scripts/experiments/multi_complete.py",
           "scripts/experiments/multi_alarm.py",
           "scripts/experiments/multi_oracle.py",
           "scripts/experiments/multi_cross.py",
           "scripts/experiments/multi_four.py",
           "scripts/experiments/multi_limit.py",
           "scripts/experiments/multi_twin.py",
           "anchors/scripts/multi_anchors.py",
           "scripts/experiments/spare_joint.py",
           "scripts/experiments/spare_plot.py",
           "scripts/experiments/spare_plateau.py",
           "scripts/experiments/spare_policy.py",
           "scripts/experiments/held_spare.py",
           "scripts/experiments/spare_frontier.py",
           "scripts/experiments/side.py",
           "scripts/experiments/spare_corr.py",
           "scripts/experiments/spare_silent.py",
           "scripts/experiments/spare_oracle.py",
           "scripts/experiments/circuits.py",
           "anchors/scripts/spare_anchors.py",
           "scripts/experiments/rate_plot.py",
           "scripts/experiments/aged_graph.py",
           "scripts/experiments/matching_held.py",
           "scripts/experiments/matching_queue.py",
           "scripts/experiments/idle.py",
           "scripts/experiments/sharp_fixed.py",
           "scripts/experiments/rate_frontier.py",
           "scripts/experiments/queue_rate.py",
           "scripts/experiments/price_cross.py",
           "scripts/experiments/price_oracle.py",
           "scripts/experiments/slow_short.py",
           "scripts/experiments/slow_limit.py",
           "scripts/experiments/fixed_early.py",
           "scripts/experiments/fixed_rate.py",
           "scripts/experiments/queue_support.py",
           "scripts/experiments/rate_oracle.py",
           "scripts/experiments/rate_frozen.py",
           "scripts/experiments/held_rate.py",
           "scripts/experiments/rate_general.py",
           "scripts/experiments/held_support.py",
           "anchors/scripts/rate_anchors.py",
           "scripts/experiments/rare_plot.py",
           "scripts/experiments/stability.py",
           "scripts/experiments/slow.py",
           "scripts/experiments/rare_crossing.py",
           "scripts/experiments/rare_certificate.py",
           "scripts/experiments/growing.py",
           "scripts/experiments/rare_law.py",
           "scripts/experiments/rare_held.py",
           "scripts/experiments/rare_oracle.py",
           "scripts/experiments/general.py",
           "scripts/experiments/rare_local.py",
           "anchors/scripts/rare_anchors.py",
           "scripts/experiments/compare_epochs.py",
           "scripts/experiments/efficiency_epochs.py",
           "scripts/experiments/tail_epochs.py",
           "scripts/experiments/visibility.py",
           "scripts/experiments/epochs_plot.py",
           "scripts/experiments/horizon.py",
           "scripts/experiments/epoch_memory.py",
           "scripts/experiments/segments.py",
           "scripts/experiments/queue_epochs.py",
           "scripts/experiments/epoch_oracle.py",
           "anchors/scripts/epoch_anchors.py",
           "scripts/experiments/persistence.py",
           "scripts/review.py --self-check",
           "scripts/experiments/curves.py --verify-plot",
           "scripts/experiments/calendar_oracle.py",
           "scripts/experiments/relay_hold.py",
           "scripts/experiments/burst_oracle.py",
           "scripts/experiments/age_oracle.py",
           "anchors/scripts/mixed_anchors.py",
           "scripts/experiments/valuecheck.py",
           "scripts/flowplan.py --self-check",
           "scripts/experiments/fixed.py",
           "scripts/plan.py", "scripts/plan.py --reverse", "scripts/experiments/multisource.py",
           "scripts/experiments/distance.py", "scripts/experiments/paths.py",
           "anchors/scripts/graph_anchors.py", "scripts/experiments/graph_oracle.py",
           "anchors/scripts/anchors.py", "scripts/experiments/falsify.py",
           "scripts/experiments/tandem.py", "scripts/experiments/estimator.py",
           "scripts/experiments/network.py --check", "scripts/experiments/endpoints.py"]


def run(args, cwd=ROOT):
    print("+", *args, file=sys.stderr, flush=True)
    result = subprocess.run(args, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(result.stdout)
    return result.stdout


def check_proofs(clean):
    if clean:
        run(["lake", "clean"], LEAN)
    version = run(["lake", "env", "lean", "--version"], LEAN).strip()
    expected = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {expected}," not in version:
        raise SystemExit("Unexpected toolchain " + version)
    result = run(["lake", "build"], LEAN)
    if "warning:" in result.lower():
        raise SystemExit(result)
    code = [p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts]
    for path in code:
        if re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", lean_source(path)):
            raise SystemExit(f"Unchecked declaration or tactic in {path}")
    audit = LEAN / "Audit" / "All.lean"
    targets = re.findall(r"^#print axioms (\S+)", audit.read_text(), re.M)
    count = sum(len(re.findall(r"^(?:@\[.*?\] )?(?:theorem|lemma)\s",
                               lean_source(p), re.M)) for p in code)
    if not count or len(targets) != count or len(set(targets)) != count:
        raise SystemExit("Audit list must cover all public theorem declarations")
    output = run(["lake", "env", "lean", "-DwarningAsError=true", "Audit/All.lean"], LEAN)
    used = set()
    for name in targets:
        match = re.search("'" + re.escape(name) +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                          output)
        if not match:
            raise SystemExit("Missing audit for " + name)
        axioms = {x.strip() for x in (match[1] or "").split(",")} - {""}
        if axioms - ALLOW:
            raise SystemExit(f"{name} has unexpected axioms {axioms - ALLOW}")
        used |= axioms
    return dict(version=version, audited=count, axioms=sorted(used), placeholders=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clean", action="store_true", help="remove local Lake build cache first")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Enable Python assertions")
    report = {"lean": check_proofs(args.clean), "experiments": {}}
    for entry in SCRIPTS:
        output = run([sys.executable, *entry.split()])
        if "--check" in entry:
            if "PASS:" not in output:
                raise SystemExit(output)
            evidence = (ROOT / "scripts/experiments/network-results.json").read_bytes()
        else:
            evidence = json.dumps(json.loads(output), sort_keys=True).encode()
        report["experiments"][entry] = hashlib.sha256(evidence).hexdigest()
    report["graph"] = validate()
    report["status"] = "pass"
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
