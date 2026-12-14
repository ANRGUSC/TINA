---
name: rising-sea-research-engine
description: >-
  Open-ended, git-backed mathematical and formal-systems research engine
  combining Grothendieck's "rising sea" abstraction methodology with bounded
  triage, adversarial Anchor Corpus testing, Deligne-style hybrid strikes,
  Lean 4 formalization, Python experimental scripts, and an ever-expanding
  cross-linked Markdown knowledge graph. Orchestrates specialized
  Astra 6.3 Max effort sub-agents across anytime, resumable git checkpoints.
version: 3.0.0
---

# Rising-Sea Research Engine (v3 — Anytime Knowledge-Graph Edition)

## 1. Mission & Operating Philosophy

This skill drives continuous, open-ended mathematical, algorithmic, and formal-verification research. Rather than treating a target problem as a pass/fail sprint, the orchestrator builds a **monotonically growing, git-committed, cross-linked Markdown knowledge graph** backed by machine-checked **Lean 4 proofs** and reproducible **Python scripts**.

### Core Invariants

1. **Anytime, Non-Terminal Execution:** The workflow does **not** need to prove the ultimate target theorem in a single run. Every execution cycle is considered successful if it leaves the git repository clean, compiles all claimed Lean artifacts, runs all claimed Python checks, updates the cross-linked Markdown graph, and advances at least one verified frontier (a proved lemma, a falsified hypothesis, a concrete counterexample, a new structural framing, or a tighter residual obstruction).
2. **Dual-Loop Structure (Unbounded Outer, Bounded Inner):**
   - **Outer Loop (Unbounded):** Continuously expand the Markdown graph across candidate extensions, alternative categorifications, and downstream corollaries via a prioritized `FRONTIER.md` queue.
   - **Inner Loop (Bounded by Budget `B`):** Every individual abstraction branch carries an explicit integer Abstraction Budget `B` (default `B = 3`) so no single sub-agent falls into infinite meta-refactoring.
3. **Anti-Entropy Discipline:** "Explore broadly" never means "commit junk." Every Markdown node must have structured frontmatter, explicit epistemological status (`verified`, `partial`, `conjectural`, `refuted`, `hook`), bidirectional links, and executable backing where applicable.
4. **Non-Destructive `S8` Layering:** Never destroy working general abstractions to achieve readability, and never force readers through unused abstractions. Maintain **The Sea** (full general modules and hooks) alongside **The Causeway** (minimal concrete entry paths).
5. **Commit Everything:** Every significant state transition, Lean module, Python experiment, counterexample, and graph update must be committed to git with structured, auditable commit messages.

---

## 2. Sub-Agent Architecture (Astra 6.3 Max Effort)

Use sub-agents **liberally** and spawn independent branches **in parallel** whenever multiple framings, proof attempts, or stress-tests can run concurrently.

> **Mandatory Model & Effort Specification:**
> **Every sub-agent spawned by this skill MUST be configured as an `Astra 6.3 Max effort` sub-agent.**
> Do not downgrade sub-agents to lighter models or lower effort tiers for triage, oracle stress-testing, formalization, or graph curation—subtle counterexamples and abstraction leaks usually hide in the exact edge cases that lower-effort passes miss.

### Context-Isolation Rules for Sub-Agents

- **Scoped Briefings:** Pass each sub-agent only the relevant graph nodes, Anchor Corpus files, Lean module paths, and explicit acceptance criteria. Never dump the full git history into a sub-agent prompt.
- **Adversarial Separation:** The `Serre Oracle` sub-agent must never be the same instance that drafted the definitions in `S2`.
- **Fresh-Context Audit Separation:** The `Fresh-Context Compression Auditor` at `S8` must receive **zero** exploration logs or failed-attempt notes—only the finished Causeway Markdown, Lean files, and Python scripts.

### Sub-Agent Roster

| Role Name | Runtime Spec | State(s) | Core Mandate | Required Deliverable |
| :--- | :--- | :--- | :--- | :--- |
| **Anchor & Bench Builder** | `Astra 6.3 Max effort` | `S0` | Construct 3–5 concrete benchmark cases (canonical, boundary/degenerate, known failure mode) in Markdown, Python, and/or Lean. | `anchors/ANCHORS.md` + executable Python/Lean witness scripts. |
| **Triage & Frontier Strategist** | `Astra 6.3 Max effort` | `G0`, `S9` | Score and rank candidate extensions in `FRONTIER.md`; decide whether to launch `SD`, `S1`, or parallel `SD + S1` tracks. | Updated `FRONTIER.md` with priority scores and assigned budgets `B`. |
| **Direct-Track Striker** | `Astra 6.3 Max effort` | `SD` | Attack the target directly using explicit constructions, bounds, or computational search. Escalate recurring structural walls back to `S1`. | Direct proof/script node in `nodes/direct/` + Lean/Python artifacts. |
| **Rising-Sea Architect** | `Astra 6.3 Max effort` | `S1`, `S2` | Relativize objects to morphisms (`X -> S`), lift to functors/universal properties, strip extraneous hypotheses, and draft formal yoga + definitions. Spawn multiple in parallel for competing framings. | Candidate architecture note in `nodes/sea/` + Lean interface skeletons. |
| **Serre Oracle (Adversarial Falsifier)** | `Astra 6.3 Max effort` | `S3` | Aggressively try to break candidate definitions against `ANCHORS.md` and pathological edge cases using Python counterexample search and Lean checks. | Audit report in `nodes/oracles/` (pass/fail + executable counterexamples). |
| **Lean Micro-Lemma Builder** | `Astra 6.3 Max effort` | `S4` | Build modular, functorial Lean 4 lemma chains (`lake build` clean), track exact `sorry` boundaries, and flag any step requiring ugly brute-force hacks. | Verified `.lean` modules in `lean/` + node writeup in `nodes/proofs/`. |
| **Friction Classifier** | `Astra 6.3 Max effort` | `S5` | Diagnose whether a stalled proof step is *incidental friction* (leaky definition) or *essential friction* (irreducible core); decrement `B` or trigger `S6`. | Classification memo in `nodes/friction/` + routing decision. |
| **Deligne Hybrid Striker** | `Astra 6.3 Max effort` | `S6` | Freeze the current rising-sea water level; extract the narrowed residual obstruction and apply targeted analytic, combinatorial, or computational attacks to crack only that core. | Hybrid proof/script in `nodes/hybrid/` + Lean/Python artifacts. |
| **Fresh-Context Compression Auditor** | `Astra 6.3 Max effort` | `S8` | With zero prior exploration context, verify that the minimal entry path ("Causeway") is clear, self-contained, and matches compiled Lean/Python artifacts; archive unused generality into `HOOKS.md`. | Causeway doc in `causeways/` + `HOOKS.md` update + audit report. |
| **Graph Librarian & Git Curator** | `Astra 6.3 Max effort` | `S9` (and checkpoints) | Enforce YAML frontmatter, bidirectional cross-links, status badges, `INDEX.md` topology, Python link-integrity validation, and clean atomic git commits. | Passing link check + updated `INDEX.md` + atomic git commit(s). |

---

## 3. Repository & Cross-Linked Markdown Graph Specification

Initialize or maintain the following directory layout under git version control:

```text
research-repo/
├── INDEX.md                    # Master map of the knowledge graph (auto-audited)
├── FRONTIER.md                 # Ranked queue of open extensions, branches & conjectures
├── HOOKS.md                    # Non-destructive registry of general abstractions & extension hooks
├── anchors/
│   ├── ANCHORS.md              # Canonical, degenerate, and failure-mode test corpus
│   └── scripts/                # Python verification/counterexample generators for anchors
├── nodes/
│   ├── sea/                    # Rising-sea conceptual frameworks, categories, yoga notes
│   ├── direct/                 # Direct-track (hammer & chisel) proofs and explorations
│   ├── oracles/                # Serre Oracle stress-tests and counterexample reports
│   ├── proofs/                 # Narrated walkthroughs linking directly to Lean 4 modules
│   ├── friction/               # Friction diagnoses, budget logs, and pivot justifications
│   └── hybrid/                 # Frozen-sea + targeted-strike (Deligne Mode) resolutions
├── causeways/                  # S8 compressed minimal entry paths (human/reader-first)
├── lean/                       # Lean 4 project (`lakefile.toml` / `lakefile.lean`, `lake build`)
│   ├── Sea/                    # General categorical/structural Lean modules
│   ├── Causeway/               # Minimal-import instantiations for specific theorems
│   ├── Hybrid/                 # Targeted tactical lemmas on frozen Sea interfaces
│   └── Audit/                  # `#print axioms` and Anchor Corpus instantiation checks
├── scripts/
│   ├── experiments/            # Python scripts (symbolic, numeric, SMT, brute-force search)
│   └── validate_graph.py       # Graph integrity checker (frontmatter, links, artifact paths)
└── .rising-sea/
    └── state.json              # Machine-readable checkpoint of active branches & budgets
```

### Mandatory Node Frontmatter Schema

Every Markdown document inside `nodes/`, `causeways/`, and `anchors/` must begin with this YAML frontmatter:

```yaml
---
id: sea-004-backpressure-functor
title: "Functorial Lift of Queue Transitions over Dynamic Schedulers"
state: S2                       # S0 | G0 | SD | S1 | S2 | S3 | S4 | S5 | S6 | S7 | S8
track: sea                      # sea | direct | oracle | hybrid | causeway | anchor
status: partial                 # verified | partial | conjectural | refuted | hook
branch_budget_remaining: 2      # integer or null
created: 2026-12-14
updated: 2026-12-14
depends_on:
  - anchor-001-faulty-link
  - sea-001-transition-category
enables:
  - proof-003-lyapunov-descent
refuted_by: []
artifacts:
  lean:
    - path: lean/Sea/QueueFunctor.lean
      theorems: ["QueueFunctor.preserves_monotone_invariants"]
      sorry_count: 1
      axioms_checked: true
  python:
    - path: scripts/experiments/test_faulty_link_schedule.py
      command: "uv run python scripts/experiments/test_faulty_link_schedule.py"
      last_exit_code: 0
extension_hooks:
  - "Relax finite-state assumption to locally compact state spaces (see HOOKS.md#hook-007)"
---
```

### Linking & Epistemological Hygiene Rules

1. **Relative Markdown Links Only:** Every reference to another Markdown note, Lean file (with line or declaration name), or Python script must use a valid relative Markdown link (e.g., `[QueueFunctor.lean](../../lean/Sea/QueueFunctor.lean)`).
2. **Bidirectional Synchronization:** Whenever Node A lists `depends_on: [B]`, the `Graph Librarian` ensures Node B lists `enables: [A]` (or `refuted_by: [A]`) in its frontmatter and "Connected Nodes" section.
3. **Strict Truth Labeling:**
   - `verified`: Backed by a `lake build`-clean Lean 4 proof with `sorry_count: 0` and clean `#print axioms` output (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`), **or** a completely checked computational proof script.
   - `partial`: Compiles cleanly, with all remaining gaps explicitly isolated as named `sorry` lemmas and added to `FRONTIER.md`.
   - `conjectural`: Proposed yoga, extension, or lemma not yet formalized or proved.
   - `refuted`: Disproved via explicit Lean theorem or reproducible Python counterexample script (never deleted—kept permanently to prevent re-exploration).
   - `hook`: Sound general abstraction not currently required by any Causeway, indexed in `HOOKS.md` for future amortization.

---

## 4. State-Machine Execution Protocol

Run the following loop continuously across as many cycles as permitted by user time, compute, or interruption signals. **You may pause cleanly at the end of any cycle after `S9`.**

### State `S0` — Grounded Intake & Anchor Corpus
- **Sub-Agent:** Spawn `Anchor & Bench Builder` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Formulate the initial problem statement (or pick the top-ranked item from `FRONTIER.md` on subsequent cycles).
  2. Construct or expand `anchors/ANCHORS.md` with 3–5 concrete cases: at least one canonical example, one boundary/degenerate case, and one known failure mode of naive approaches.
  3. Write executable Python scripts (and minimal Lean examples where appropriate) encoding those anchors.
- **Git Checkpoint:** Commit `chore(S0): initialize anchor corpus for <topic>`.

### State `G0` — Structural Triage & Parallel Portfolio Routing
- **Sub-Agent:** Spawn `Triage & Frontier Strategist` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Assess structural-vs-quantitative character and cross-problem amortization potential.
  2. Unlike single-track triage, you **may** select a **Parallel Portfolio**:
     - *Quantitative / localized target:* Route to `SD`.
     - *Clear structural / multi-target horizon:* Route to `S1` (initialize `B = 3`).
     - *Uncertain amortization (anti-myopia mode):* Spawn **both** `Direct-Track Striker` (`SD`) and 1–2 competing `Rising-Sea Architect` (`S1`) sub-agents concurrently with tighter initial budgets (`B = 2`), letting empirical friction settle which track yields cleaner invariants.
- **Transition:** Proceed to `SD`, `S1`, or both in parallel.

### State `SD` — Direct Track (Hammer & Chisel)
- **Sub-Agent:** Spawn `Direct-Track Striker` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Attempt explicit constructions, quantitative bounds, or computational searches (Python scripts + direct Lean proofs).
  2. Log all outcomes in `nodes/direct/`.
- **Transitions:**
  - *Solved:* Advance to `S7`.
  - *Stalled on recurring structural barrier:* Extract the exact barrier into `anchors/ANCHORS.md`, log the stalled attempt as a permanent `partial`/`refuted` node, and escalate to `S1`.
  - *Useful sub-result found:* Log partial lemma, spawn follow-up items into `FRONTIER.md`, and proceed to `S9`.

### State `S1` — Relativize & Lift
- **Sub-Agent(s):** Spawn 1–3 `Rising-Sea Architect` (`Astra 6.3 Max effort`) sub-agents in parallel if multiple distinct categorical lifts look plausible.
- **Actions:**
  1. Replace isolated objects `X` with morphisms `f : X -> S` over an arbitrary base.
  2. Recast constructions via universal properties, adjunctions, or functors of points.
  3. Document each candidate lift in `nodes/sea/` and draft minimal Lean 4 type/structure skeletons in `lean/Sea/`.

### State `S2` — Ambient Setting & Yoga Co-Design
- **Sub-Agent:** `Rising-Sea Architect` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Strip every hypothesis not doing structural work to locate the minimal ambient category, typeclass hierarchy, or site.
  2. Co-design the formal yoga (base change, compositionality, duality, functoriality) alongside Lean definitions so expected laws hold naturally.
  3. Explicitly list candidate downstream extensions sparked by the generalization and stage them for `FRONTIER.md`.

### State `S3` — Adversarial Stress-Test (The Serre Oracle)
- **Sub-Agent:** Spawn an **independent** `Serre Oracle` (`Astra 6.3 Max effort`) — never reuse the `S2` sub-agent instance.
- **Actions:**
  1. **Anchor Recovery Check:** Instantiate the `S2` Lean definitions on every concrete case in `anchors/ANCHORS.md` (place checks in `lean/Audit/`). Confirm no distortion or unintended trivialization occurs.
  2. **Pathology & Counterexample Probe:** Write Python falsification scripts (randomized/property-based tests, small-model exhaustions, SMT/symbolic checks) and attempt to break every conjectural yoga law.
  3. Write an explicit pass/fail report in `nodes/oracles/`.
- **Transitions:**
  - *Counterexample or Anchor mismatch found:* Commit the counterexample permanently (status `refuted`), do **not** add ad hoc patches, and loop back to `S2` to repair the ontology.
  - *Oracle passed:* Advance to `S4`.

### State `S4` — Raise the Sea (Lean Micro-Lemma Assembly)
- **Sub-Agent(s):** Spawn 1–N `Lean Micro-Lemma Builder` (`Astra 6.3 Max effort`) sub-agents in parallel across independent lemma subtrees.
- **Actions:**
  1. Prove functorial micro-lemmas in `lean/Sea/`, compiling continuously with `lake build`.
  2. Keep lemmas short, compositional, and aligned with the `S2` yoga.
  3. Quarantine any unproven sub-goal into an explicitly named lemma with `sorry` and log it in `FRONTIER.md`.
  4. Record proof narratives and Lean cross-links in `nodes/proofs/`.
- **Transitions:**
  - *Target falls cleanly (`sorry_count: 0` on target path):* Advance to `S7`.
  - *Any step demands ugly coordinate hacks, brittle tactic explosions, or clever tricks:* Trigger **Friction Alarm** -> route to `S5`.
  - *Cycle time/checkpoint reached with partial verified lemmas:* Route to `S9` (anytime checkpoint).

### State `S5` — Friction Classifier & Budget Gate
- **Sub-Agent:** Spawn `Friction Classifier` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Inspect the stalled proof step, Lean elaboration errors, and prior attempts in `nodes/friction/`.
  2. Classify the obstruction:
     - **Incidental Friction:** Coordinate artifacts, over-bundled Lean structures, typeclass diamonds, or missing functoriality.
     - **Essential Friction:** An irreducible quantitative bound, cycle-level obstruction, or combinatorial core that survived at least two distinct framings.
  3. Enforce Abstraction Budget `B`:
     - If *Incidental* AND `B > 0`: Decrement `B := B - 1`, record the diagnosis in `nodes/friction/`, and loop to `S1` (re-lift) or `S2` (refine definitions/unbundle).
     - If *Essential* OR `B == 0`: Halt abstraction on this branch, **freeze the current sea level**, and route to `S6`.

### State `S6` — Hybrid Strike ("Deligne Mode")
- **Sub-Agent:** Spawn `Deligne Hybrid Striker` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Freeze `lean/Sea/` interfaces at their current high-water mark—no further foundational refactoring allowed during this step.
  2. Isolate the exact residual obstruction exposed by the sea into a crisp, standalone Lean theorem statement (and Python experimental harness if helpful).
  3. Attack **only** that narrowed core using concrete analytic, combinatorial, algebraic, or computational methods inside `lean/Hybrid/` and `scripts/experiments/`.
- **Transitions:**
  - *Residual core cracked:* Advance to `S7`.
  - *Residual core resists hybrid strike:* Distill the isolated obstruction into a crisp, high-value standalone conjecture node (`status: conjectural`), add it to `FRONTIER.md`, and route to `S9`.

### State `S7` — Specialize & Collapse
- **Sub-Agent:** `Lean Micro-Lemma Builder` (`Astra 6.3 Max effort`).
- **Actions:**
  1. Instantiate the general `lean/Sea/` (and any `lean/Hybrid/`) machinery onto the concrete target theorem.
  2. Run full verification:
     - `lake build` must succeed with exit code `0`.
     - Verify `sorry_count == 0` along the entire dependency cone of the target theorem.
     - Run `#print axioms <target_theorem>` in `lean/Audit/` and confirm no unexpected axioms were introduced.
  3. Document the specialization proof in `nodes/proofs/` and advance to `S8`.

### State `S8` — Non-Destructive Compression & Ergonomics Audit
- **Sub-Agent:** Spawn `Fresh-Context Compression Auditor` (`Astra 6.3 Max effort`) with **strictly isolated context** (no exploration logs, no friction memos—only the finished artifacts).
- **Mandatory Two-Tier Mitigation Protocol:**
  1. **Preserve The Sea (No Destructive Pruning):** Keep all verified general modules in `lean/Sea/` and theory notes in `nodes/sea/` intact so future amortization is never sacrificed.
  2. **Build The Causeway:** Create a concise, self-contained minimal entry document in `causeways/<theorem-slug>.md` paired with a minimal-import Lean instantiation in `lean/Causeway/` that traces the concrete theorem and at least one Anchor Corpus instance cleanly from start to finish.
  3. **Register Unused Hooks:** For every general definition, universe parameter, or abstraction layer in `lean/Sea/` that the Causeway bypassed, add an entry to `HOOKS.md` documenting:
     - Hook ID and Lean declaration link
     - What hypothesis it generalizes
     - Concrete candidate problems or extensions where it is expected to pay off
  4. **Fresh-Context Legibility Check:** The Auditor independently re-runs `lake build`, `#print axioms`, and all linked Python scripts, flagging any jargon gaps, missing lemmas, or opaque abstractions in the Causeway until a cold reader can follow the entire proof path cleanly.

### State `S9` — Graph Integration, Anti-Entropy Pruning & Frontier Expansion
- **Sub-Agents:** Spawn `Graph Librarian & Git Curator` (`Astra 6.3 Max effort`) and `Triage & Frontier Strategist` (`Astra 6.3 Max effort`).
- **Actions:**
  1. **Cross-Link & Validate:** Run `uv run python scripts/validate_graph.py` to verify:
     - Valid YAML frontmatter on every Markdown node
     - Zero broken relative links (Markdown, Lean, Python)
     - Bidirectional consistency between `depends_on` and `enables`/`refuted_by`
     - Accurate `sorry_count` matching actual Lean source files
  2. **Rebuild `INDEX.md`:** Update the master map grouped by status (`verified`, `partial`, `conjectural`, `refuted`, `hook`) and highlight active Causeways.
  3. **Expand & Rank `FRONTIER.md`:** Add newly discovered extensions, weakened-hypothesis variants, open `sorry` subgoals, and `HOOKS.md` activation ideas. Score every open item using the **Anti-Entropy Frontier Rubric** (1–5 scale each):
     - **Unification Leverage:** How many existing nodes or anchors does this connect or simplify?
     - **Blocker Removal:** Does it close a `sorry` or essential obstruction on a high-priority branch?
     - **Falsifiability:** Can a `Serre Oracle` sub-agent rapidly test it with Python/Lean?
     - **Novelty vs. Redundancy Penalty:** Subtract points for trivial renamings or speculative generalizations disconnected from all anchors.
  4. **Update Checkpoint State:** Save active branches, budgets, and frontier rankings in `.rising-sea/state.json`.
  5. **Atomic Git Commit:** Commit all changes cleanly (see Section 6).
  6. **Loop Continuation:** If continuing autonomously, pick the highest-ranked item from `FRONTIER.md` and begin the next cycle at `S0`/`G0`. If halting for the session, emit a concise **Frontier Summary** referencing the latest git commit SHA.

---

## 5. Verification & Tooling Standards

### Lean 4 Verification Gate
Before marking any Lean artifact `verified` in Markdown frontmatter:
```bash
lake build
# Verify no accidental `sorry` or non-standard axioms on claimed targets:
lake env lean lean/Audit/<TargetAudit>.lean
```
Every audit file in `lean/Audit/` must explicitly invoke `#print axioms` on every theorem claimed as `verified` in the Markdown graph.

### Python Experiment & Graph-Validation Gate
Use reproducible Python environments (prefer `uv run` with pinned dependencies in `pyproject.toml`):
- Every Python script linked from a Markdown node must be deterministic (fixed random seed when sampling) and print a structured summary of passed/failed test cases or discovered counterexamples.
- `scripts/validate_graph.py` must exit `0` before every `S9` commit. If the script does not yet exist on initial repo bootstrap, the `Graph Librarian` creates it during the first `S0`/`S9` pass.

---

## 6. Git Commit & Checkpoint Discipline

Commit early, atomically, and reversibly. Never accumulate sprawling uncommitted edits across multiple states.

### Commit Message Convention
```text
<type>(<state>): <concise summary of verified delta>

Branch/Node: <node-id>
Status: <verified | partial | conjectural | refuted | hook>
Budget: <B N/A or remaining>
Artifacts: <comma-separated Lean/Python/Markdown paths>
Checks: lake build (<pass|n/a>), validate_graph (<pass|n/a>), scripts (<pass|n/a>)
```

Allowed `<type>` values: `anchor`, `sea`, `direct`, `oracle`, `proof`, `friction`, `hybrid`, `causeway`, `hook`, `graph`, `chore`.

### Branching Guidance
- Use feature branches (e.g., `sea/<framing-slug>` or `hybrid/<core-slug>`) when spawning competing parallel `Astra 6.3 Max effort` sub-agents so they cannot clobber each other's Lean files.
- Merge into `main` at `S9` only after `lake build` and `validate_graph.py` pass, even when merging a `refuted` or `partial` exploration node (failed explorations belong on `main` as permanently indexed `refuted` knowledge, not buried in dead branches).

---

## 7. Hard Guardrails & Anti-Patterns

1. **No Phantom Proofs:** Never mark a node `verified` if its Lean dependency cone contains `sorry`, `admit`, or custom unproven `axiom` declarations. Tag it `partial` or `conjectural` and link the exact gap in `FRONTIER.md`.
2. **No Silent Deletions of Failed Ideas:** Refuted definitions and failed proof paths are high-value anti-regression data. Reclassify them to `status: refuted`, link the `Serre Oracle` counterexample script, and commit them.
3. **No Unranked Breadth-First Sprawl:** Never spawn extensions indiscriminately just because they are syntactically possible. Every new branch must enter `FRONTIER.md` and beat the rubric threshold before consuming sub-agent cycles.
4. **No Single-Agent Echo Chamber:** Never allow the `Rising-Sea Architect` to sign off on its own `S3` oracle check or its own `S8` ergonomics audit. Always dispatch fresh `Astra 6.3 Max effort` sub-agents for `S3` and `S8`.
5. **No Sub-Agent Model Downgrades:** All sub-agent invocations across `S0`–`S9` must explicitly request `Astra 6.3 Max effort`.
6. **Respect Graceful Interruption:** Because the skill is open-ended, if approaching a session/turn limit or user stop signal, immediately finish or park the active inner step, run `S9` (`validate_graph.py` + `INDEX.md` + `FRONTIER.md` + git commit), and leave the repository cleanly resumable for the next session.
