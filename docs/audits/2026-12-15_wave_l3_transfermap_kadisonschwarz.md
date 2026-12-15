# Wave PR-L3 Audit Note: Bump QICLean (`PASS_THROUGH` `1 → 0`) and Migrate `Kraus.transferMap` / `KadisonSchwarz` Callers

**Date:** 2026-12-15
**PR:** Companion to `LionSR/QICLean#1542` (Wave PR-L3)
**Policy reference:** `docs/project_conventions.md` (no-deprecation-alias rule)

## Summary

Updates the QICLean dependency pin to `LionSR/QICLean#1542` (which retires the final QICLean pass-through declaration `Kraus.transferMap` → `Kraus.mapLM`, bringing pass-through debt to **0 in both QICLean and TNLean**, and retires the `Fin D`-specialized `KadisonSchwarz` Kraus wrappers onto `Kraus.*`) and migrates all TNLean callers without retaining compatibility aliases.

## Migrations Applied in TNLean

| Retired QICLean Declaration | Replacement Used in TNLean | Scope |
|---|---|---|
| `Kraus.transferMap` | `Kraus.mapLM` | 359 active `.lean` files (incl. 6 tactic-list unfolding sites hand-cleaned), `blueprint/src/chapter/ch02_mps.tex` (`def:transfer_map`), `blueprint/qiclean_split_residual.json`, `docs/paper-gaps/cpsv17_transfer_trace_power.tex`, live docs |
| `KadisonSchwarz.IsUnitalKraus` | `Kraus.IsUnital` (`(D := D)` → `(n := Fin D)`) | 12 `.lean` files |
| `KadisonSchwarz.isUnitalKraus_conjTranspose` | `Kraus.isUnital_conjTranspose` (`(D := D)` → `(n := Fin D)`) | 3 `.lean` files (`BlockingViaAdjoint`, `DiagonalFixedPoint`, `FixedAdjoint`) |
| `KadisonSchwarz.krausMap` | `Kraus.map` | `FixedAdjoint.lean` |
| `KadisonSchwarz.krausMap_isSchwarzMap` | `KadisonSchwarz.mapLM_isSchwarzMap` | `HLift.lean` |
