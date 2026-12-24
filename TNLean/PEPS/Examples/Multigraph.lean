/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.Multigraph.HoneycombBrickWall
public import TNLean.PEPS.Examples.Multigraph.SquareSimpleModels
public import TNLean.PEPS.Examples.Multigraph.SquareSpinModels

/-!
# Small-torus multigraph PEPS examples and honeycomb brick wall

The Appendix A and Section IV two-dimensional PEPS examples of Cirac, Pérez-García, Schuch,
Verstraete 2021 (arXiv:2011.12127), formulated on finite directed multigraphs via
`TNLean.Network.DependentBondNetwork.network`, removing the simple-graph `width, height ≥ 3`
scope restriction recorded in `docs/paper-gaps/rmp_peps_examples_small_torus.tex`:

* `TNLean.PEPS.Examples.Multigraph.SquareSimpleModels`: GHZ, cluster, CZX, and classical Gibbs
  states on `TorusLabelledBond width height` for all positive `width, height ≥ 1` (retaining
  parallel bonds at period `2` and both incidences of self-loops at period `1`), plus agreement
  with the simple-graph torus PEPS for `width, height ≥ 3` and square-torus cluster stabilizer
  uniqueness for all `width, height ≥ 2`.
* `TNLean.PEPS.Examples.Multigraph.SquareSpinModels`: AKLT, oriented and translation-invariant
  RVB, and dual quantum-double states on `TorusLabelledBond width height` for all positive
  `width, height ≥ 1`, including the `2 × 2` AKLT nonvanishing witness and the `2 × 3` RVB
  contrast (vanishing of the simple-graph and translation-invariant states versus explicit
  amplitude `8 ≠ 0` under consistent horizontal singlet orientations).
* `TNLean.PEPS.Examples.Multigraph.HoneycombBrickWall`: general directed-multigraph graph-state
  PEPS (copy tensor plus bond Hadamard matrix) and the three-regular labelled brick-wall honeycomb
  multigraph `HoneycombLabelledBond width height` for all even `height ≥ 2` and positive `width`
  (including `width = 2` and `height = 2`), with commuting stabilizers, unique ground state of the
  parent Hamiltonian for all `width ≥ 2` and even `height ≥ 2`, and agreement with
  `honeycombClusterPEPS` for `width ≥ 3`.
-/
