# Local Lake builds

**Never build Mathlib from source.** Fetch its prebuilt artifacts first; the wrapper does.

```bash
scripts/lake_build_locked.sh                       # fetch the cache, then build everything
scripts/lake_build_locked.sh TNLean.Path.To.File   # the same for one module
scripts/lake_build_locked.sh -- COMMAND [ARGS...]  # any command, without the fetch
```

The wrapper holds one lock for all worktrees of the repository, so only one build runs at a
time. A direct `lake` command bypasses it.

`lake build` applies the options of `lakefile.toml`, including Mathlib's standard linters, and
prints a module's warnings again when it replays the module.
`lake env lean TNLean/Path/To/File.lean` is faster but applies none of these options.

## Seeding a fresh worktree

```bash
git worktree add -b my-branch ../my-branch origin/main
scripts/seed_lake_build.sh ../my-branch [SOURCE_WORKTREE]
```

This clones the `.lake` of a built worktree, by default the primary one, copy-on-write. Both
must have the same toolchain, manifest and lakefile. TNLean's own build comes along only when
both are at the same commit; otherwise only the packages do, and TNLean is rebuilt.

## Slow modules

Lake prints the time of each module it builds. Pull-request CI fails when a changed module
takes 50 seconds or more. To list the slowest modules of a build:

```bash
scripts/lake_build_locked.sh | tee build.log
grep -oE 'Built TNLean[^ ]* \([0-9.]+s\)' build.log | sort -t'(' -k2 -rn | head -20
```

To see where one module spends its time, elaborate it with
`-Dtrace.profiler=true -Dtrace.profiler.threshold=500`. Patterns that recur among the slow steps:

- `congr 1` on `c * ∑ x, f x = c * ∑ x, g x` first tries to unify the two sums. Name the
  function instead: `refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)`.
- `linarith` and `nlinarith` read the whole context. In a long proof use
  `linarith only [h₁, h₂]`.
- `simp` with a failing side condition such as `Nonempty` or `IsEmpty` on a configuration type
  searches for that instance at each use. Use `simp only [...]`.
- `change` and `rfl` through `Matrix.mulVec`, `applyGauge` or a site map unfold the entries. Use
  the `_apply` lemma, or keep the definition folded with `attribute [local irreducible]`.
