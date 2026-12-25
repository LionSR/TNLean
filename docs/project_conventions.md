# TNLean-local convention addenda

The canonical convention documents live in the `lean-conventions` skill of
[texra-ai/texra-lean-skills](https://github.com/texra-ai/texra-lean-skills)
(auto-installed for Claude Code sessions via `.claude/settings.json`; other
agents: `npx skills add texra-ai/texra-lean-skills`). This file holds only
TNLean's project-local facts — it restates no shared rule, and shared rules
never move here.

## Style (MATHLIB_style)

TNLean does not promise a stable public Lean API. A declaration may be removed
without a deprecation or transition period when all non-`Archive` uses are
migrated, no blueprint `\lean{...}` tag cites the old name, and the PR body plus
an audit note name the removed declaration and its replacement. This local
policy applies to definitions, structures, abbreviations, and theorems alike;
do not retain an otherwise dead declaration solely as a compatibility alias.

### Mathlib structures before local ones

Group cohomology (SPT 2-cocycles, anomaly 3-cocycles, L-symbols), projective
representations, coalgebras, bialgebras and Hopf algebras, monoidal and
fusion categories, and fusion rings are built on Mathlib's structures, not on
local parallels. When Mathlib has the notion, TNLean deletes its own
definition and states every downstream declaration on Mathlib's type; it
keeps no parallel type and no bridge or equivalence lemmas between the two.
When Mathlib lacks the notion, TNLean adds the thinnest layer over the closest
Mathlib class, stated so that the standard case is literally Mathlib's
instance. Tracker: #8315.

### Toolchain and Mathlib upgrades

Every Lean/Mathlib bump ships a dated replacement audit,
`docs/audits/<YYYY-MM-DD>_mathlib_<version>_replacement_audit.md`, covering the Mathlib
range from the old pin to the new one. Besides local lemmas that new Mathlib
declarations replace, each audit rechecks Mathlib's coverage of the areas in
the previous subsection and of matrix-algebra semisimplicity:
- group cohomology: a multiplicative degree-3 API, universe polymorphism,
  projective representations, twisted group algebras, and the comparison of
  circle-valued with complex-unit coefficients;
- weak and pre-bialgebras, and C\*-structures on Hopf algebras;
- rigid, pivotal, spherical, fusion and module categories, and Frobenius–Perron
  dimensions;
- fusion (based) rings and NIM-reps;
- semisimplicity of star-closed matrix algebras, which QICLean proves locally
  in `QICLean/Algebra/StarSubalgebra/StarClosedSemisimple.lean`.

Every local layer that Mathlib has since covered is then migrated by deleting
the local definition as above, either in the bump PR or in a follow-up PR. The
audit lists each layer it defers, with an issue linked to tracker #8315, and
every deferred migration lands before the next bump PR is opened.

## Proof integrity (PROOF_INTEGRITY)

### No axioms

There are no sanctioned axiom declarations in this repository; any new
`axiom` declaration is a blocker.

### No test fixtures

Do not write Lean test fixtures: no `TNLeanTest/` directory, no per-theorem
`#print axioms` files pinned with `#guard_msgs`, no standalone Lean check files
under `scripts/`, and no example files whose only purpose is to show that a
theorem's hypotheses can hold together. Check a
new theorem's axioms locally with `#print axioms` while writing it, and delete
the command before committing. A worked example that is itself mathematics
belongs in the library (for instance under `TNLean/MPS/Examples/`) with a
blueprint entry.

### Quantifiers in existence statements

A statement about an algorithm names the program, or chooses it before the
instance: a program chosen after the Hamiltonian may simply write down the
answer. A constant is chosen before the system size and before every quantity on
which it should not depend, and every parameter chosen after the instance has a
bound. When a theorem gives an operator, its conclusion relates the operator to
the data, so that a multiple of the identity does not satisfy it. See
`docs/audits/2026-12-25_statement_quantifiers.md` for the statements that were
checked and the ones that still have to be strengthened.

## Prose (prose_style)

- The designated migrated docstring region is `TNLean/MPS/ParentHamiltonian`:
  inline mathematics there uses `\(...\)`, never backtick code spans.
- The formula-completeness rule bites hardest in the MPS canonical-form and
  fundamental-theorem chapters; prose there must carry the full formulas and
  tuples, not name them away.
