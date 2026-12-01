# W-State Unconditional Cubic Bound Declaration Migration (2026-12-01)

This audit note records the removal of the superseded quintic all-length W-state
wrapper in PR #11109 (#2947), in accordance with `docs/project_conventions.md`.

## Removed Declaration and Replacement

| Removed declaration | Replacement | Reason |
|---|---|---|
| `MPSTensor.lt_eighteen_mul_pow_five_of_mpv_eq_smul_wIndicator` | `MPSTensor.lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator` | Smallest-sector cyclic propagation sharpened `MPSTensor.periodicWordSpanBound D` from `3 * D ^ 4` to `6 * D ^ 2`, improving the unconditional all-length bound from `N < 18 * D ^ 5` to `N < 36 * D ^ 3` (`D = Ω(N^{1/3})`), strictly beating arXiv:2011.12127's `D^3 log D = Ω(N)`. All blueprint (`ch15_examples_w_state.tex`), paper-gap (`docs/paper-gaps/rmp_w_state_ti_bound.tex`), and glossary (`docs/glossary.md`) references have been migrated. |
