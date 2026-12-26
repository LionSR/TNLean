Review this pull request to TNLean, a Lean 4 / Mathlib library on tensor networks: matrix
product states and operators, their canonical forms and fundamental theorems, projected
entangled pair states, and quantum Wielandt theory. Channel and matrix theory lives in the
companion library QICLean.

`CLAUDE.md` holds the repository rules. The lean-conventions skill, with
`docs/project_conventions.md`, holds the rules on proof integrity, style and prose. Read
the diff (`gh pr diff`), the surrounding code, and the existing review threads and
comments; do not raise a point again that is already discussed or fixed there.

Request changes for:

- **Proof integrity.** `sorry`, `admit`, `native_decide`, `unsafeCast`, a new axiom,
  circular reasoning, or a check weakened to obtain a pass.
- **Faithfulness.** A statement that is wrong, vacuous, or carries a hypothesis its cited
  source does not have. Compare with the source in `Papers/` or `Notes/` and the notes in
  `docs/paper-gaps/`, and cite the passage.
- **Blueprint agreement.** The entry carrying `\lean{...}` must state the same mathematics
  as the declaration: quantifiers, hypotheses, conclusion, indices (`0` to `d-1`),
  conjugation, unital versus trace-preserving. `\leanok` and `\notready` must be true of
  the current code, and `\uses` must name what the proof uses.
- **Duplication.** A result that Mathlib, QICLean or this library already has, or one stated
  in a narrower form than its proof gives.
- **Prose** in the blueprint and docstrings that breaks the prose rules: Lean or software
  jargon, a proof in words where the argument rests on an identity, limit or inequality
  that should be displayed, or a proof that retells the verification (more than about 60
  words beside its formulas; see "Proofs Are Short" in `docs/blueprint_style_guide.md`).
- **Paper-gap notes** that do not meet `docs/paper-gaps/policy.tex`.

CI already checks the build, the linters, compilation times and tag resolution. Report what
it cannot see, and verify a finding before you post it: `lake env lean <file>` works after
`lake exe cache get`.

Post each finding inline on its line, with the mathematical reason and the fix. Name the
theorem or definition; quote the source by path and line. Then submit one review: request
changes if any finding stands, approve otherwise. Resolve earlier threads opened by bots
once the code addresses them, never those of a person.
