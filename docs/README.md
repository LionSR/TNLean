# Documentation Files

This directory contains TNLean-owned project policy and the TNLean-local
addenda to the shared Lean conventions. The shared convention text itself
is not stored here. Keep those roles separate.

## Shared conventions

The canonical convention documents (Mathlib style, naming, documentation,
PR review, proof integrity, prose style) are the references of the
`lean-conventions` skill in
[texra-ai/texra-lean-skills](https://github.com/texra-ai/texra-lean-skills),
installed automatically through `.claude/settings.json`; edits to them belong
upstream.

TNLean-specific additions to the shared conventions go only in
[`project_conventions.md`](project_conventions.md), one section per shared
reference.

The MATHLIB references also track mathlib's own documentation and style
conventions; changes reconciling them with mathlib belong upstream too.

## TNLean-owned policy

The following files are maintained by this project and may record TNLean-specific
rules, blueprint conventions, GitHub workflow, and source-faithfulness
requirements.

- `CONTRIBUTING.md`
- `blueprint_dependency_graphs.md`
- `blueprint_style_guide.md`
- `ci-automation.md`
- `circuit_channel_architecture.md`
- `counterexamples.md`
- `deploy.md`
- `getting_started.md`
- `glossary.md`
- `import_structure.md`
- `lake_build_cache.md`
- `library_layers.md`
- `many_body_circuit_architecture.md`
- `open_problems.md`
- `paper-gaps/`
- `pr_review_management.md`
- `project_conventions.md`
- `proof_debt.md`
- `related_libraries.md`
- `shared_lemmas.md`
- `tactic_development.md`
- `tensor_type_unification.md`

When a TNLean rule concerns Lean docstrings or blueprint prose, put it in
the prose section of [`project_conventions.md`](project_conventions.md) or
in `blueprint_style_guide.md`; shared rules belong upstream in the skill.

## Audit memos

`audits/` keeps only the dated memos that something still cites: a Lean
docstring, a blueprint entry, a paper-gap note, a live document of this
directory, or an open issue. Memos whose findings have landed are removed;
git history keeps them. Name a new memo `<YYYY-MM-DD>_<topic>.md` and cite it
by its `docs/audits/...` path.

`formalization/` holds the scope notes that the glossary, a paper-gap note or
a module docstring cites, and three notes with paper proofs that are only partly
formalized: [`affine-qubit-ground-projector.md`](formalization/affine-qubit-ground-projector.md)
(a square lattice with superlinear ground-projector mutual information),
[`two-qubit-ground-space-cut-rank.md`](formalization/two-qubit-ground-space-cut-rank.md)
(cut rank of two-body frustration-free qubit ground spaces) and
[`toric-code-boundary-gibbs.md`](formalization/toric-code-boundary-gibbs.md)
(boundary interactions of the toric code with string tension). Their finite checks are
`scripts/check_affine_ground_projector.py` and `scripts/check_peps_boundary_gibbs.py`. `campaign/` holds the data of the daily campaign
boards (see `campaign/README.md`).
