# Repeated proof patterns

A pattern paid for three times is stated once, not copied a fourth time. The shared lemmas,
simp sets and tactics that came out of this are listed in
[`shared_lemmas.md`](shared_lemmas.md), by when to use them, and in
[`tactic_patterns.md`](tactic_patterns.md), with the pattern each one replaces and the
candidates still open. MPS-specific tactics (`mpv_ext`, `transfer_simp`) live in
`TNLean/MPS/Tensor/Tactic.lean`, general ones in `TNLean/Tactic/`.

- Look there before writing out a proof block by hand.
- Abstract a pattern once it occurs three times in at least two files, or twice when it is
  five lines or longer and more uses are clearly coming. Below that, leave it: a premature
  abstraction has its own cost.
- Rewrite the known call sites in the same change, without changing theorem statements, and
  add the result to both lists.
- Delete an abstraction that has lost its call sites.

## Choosing the abstraction

Prefer the weakest mechanism that removes the duplication, in this order:

1. **A lemma.** Most "repeated tactic blocks" are a missing lemma. If the
   block proves the same *statement shape* each time, state that shape once
   and `exact`/`apply` it. Scout Mathlib first (`exact?`, `rw?`, grep
   `.lake/packages/mathlib/Mathlib/`) — the lemma may already exist.
2. **A simp set** (`register_simp_attr`). When the block is a fixed list of
   rewrites (`simp only [a, b, c, ...]` repeated verbatim), tag the lemmas
   with a custom attribute and replace the list with the set. Existing set:
   `mps_transfer`.
3. **`@[grind]` annotations + `grind`.** When the block *closes* a goal
   (rather than normalizing it) by combining hypotheses, case-splitting, and
   arithmetic, try the core `grind` tactic before writing any custom tactic.
   Like a simp set, its power is declarative and cumulative: tagging project
   lemmas `@[grind]` / `@[grind =]` / `@[grind →]` teaches it a theory once
   and every later leaf goal in that theory benefits. See
   [Using `grind`](#using-grind) below.
4. **A macro** (`macro "name" : tactic => ...`). Thin sugar over a fixed
   tactic sequence. Cheap to write, transparent to review, easy to inline
   away if it ages badly.
5. **An elab tactic** (`elab "name" : tactic => ...`). Only when the pattern
   needs goal inspection or branching (like `mpv_ext`). These cost the most
   to review and maintain; the ledger entry must say why a macro is not
   enough.

## Using `grind`

The core `grind` tactic (congruence closure, E-matching over annotated
lemmas, case splitting, linear-arithmetic and commutative-ring solvers) is
available on this toolchain. The worked usage examples moved to the
companion QICLean library in the quantum-channel extraction
(`QICLean/Channel/Convexity/OperatorJensenAux.lean`,
`QICLean/Channel/Convexity/LiebConcavity.lean`); there it serves chiefly as a
side-condition discharger, e.g. `fun_prop (disch := grind)` and
spectrum-membership arithmetic, and the same patterns apply here. It
produces ordinary kernel-checked proofs, so none of the proof-integrity
blocker concerns (the `lean-conventions` skill's PROOF_INTEGRITY reference)
apply (it is *not* in the `native_decide` class).

Where it fits in this project:

- **Leaf goals, not normalization.** `grind` either closes a goal or fails;
  it does not leave a usable normal form. Use it as a terminal discharger
  after the structural steps (`ext`, `mpv_ext`, …) have
  exposed a first-order goal. The "no search" rule below therefore also
  means: never wrap `grind` inside a promoted normalization tactic; call it
  explicitly at the leaf so failures are local and visible.
- **Annotate theories, not proofs.** The sustainable win is tagging the
  project's characterizing lemmas (`@[grind =]` for defining equations,
  `@[grind →]` for implications) in the file that proves them, exactly as
  simp-set membership is declared. A candidate ledger entry whose block is
  "combine these three lemmas and split cases" is often better discharged by
  annotating those lemmas than by a macro.
- **Known limits.** Binder-heavy goals (`Finset.sum`/`prod` congruence with
  function arguments), noncommutative-ring identities (matrix algebra — its
  ring solver is commutative), and instance-synthesis problems are outside
  its reach; those stay on the lemma/simp-set/macro path.
- **Budget.** `grind` searches, so it costs elaboration time. If a call
  needs a `maxHeartbeats` bump (a warning in the skill's PROOF_INTEGRITY
  reference), write
  the explicit proof instead. When an explicit 2-3 line proof is stable and
  fast, prefer it; `grind` earns its keep on goals whose explicit proofs are
  long, brittle, or repeated.
- **Record it.** When `grind` closes a ledger candidate outright, resolve
  the entry as *promoted* with abstraction "`grind` (+ the annotations
  added)" so the pattern is not re-proposed as a macro later.

## Design rules for promoted tactics

These extend the design notes in `TNLean/MPS/Tensor/Tactic.lean`:

- **No search.** Promoted tactics normalize or discharge a *known* pattern.
  When the pattern does not apply they must fail fast or leave clear unsolved
  goals — never silently try alternatives. (Search belongs in interactive
  scouting with `exact?`/`apply?`, not in committed proofs.)
- **Docstring states the pattern.** Every promoted tactic's docstring shows
  the tactic block it replaces, so `grep` on the old pattern leads to the
  replacement.
- **Named per Mathlib conventions** (the skill's MATHLIB_naming reference):
  tactics and
  simp attributes are `snake_case`; MPS-specific sets carry the `mps_` prefix.
- **One file per topic.** Keep MPS-specific tactics in `TNLean/MPS/Tactic/`,
  cross-cutting ones in `TNLean/Tactic/`; do not scatter `register_simp_attr`
  calls through content files.
- **Simp-set hygiene.** A lemma enters a custom simp set via
  `attribute [mps_foo] lemma_name` next to the lemma (or `@[mps_foo]` at the
  declaration), and the set's registration docstring lists its intended
  normal form.
