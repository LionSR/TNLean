/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.QuantumDouble.QuantumDouble
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleBondAverage
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleBondParent
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleGlobalRenormalization
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeGauge
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeHamiltonian
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLocalConstraint
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleParentComparison
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoublePlaquetteConstraint
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleRenormalization
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleSpinHamiltonian
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTensor
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusHolonomy
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusKernel

/-!
# Quantum double models

Kitaev's quantum double models for a finite group `G` (arXiv:quant-ph/9707021, lines 662–690)
as PEPS: the primal tensor of the review arXiv:2011.12127 (Appendix A, lines 2450–2467), which
carries the four edge spins of a plaquette and has virtual labels fusing to the identity; the
dual tensor, with plaquette colors on the bonds and every spin the difference of two adjacent
colors; and the blocked tensor `K(p,q,r,s) = |pq⁻¹, qr⁻¹, rs⁻¹, sp⁻¹⟩` of SCP10
(arXiv:1001.3807, equation (7.10), lines 2858–2923). The modules prove that the dual tensor is
`G`-injective and `G`-isometric with factor `|G|` for the right-regular color shift, that the
primal tensor absorbs `π(t) π(r) π(b)⁻¹ π(l)⁻¹` for every representation `π`, string
deformation for both tensors on the torus, and that the dual torus network is the equal-weight
superposition, with weight `|G|`, of the Gauss-law configurations of trivial holonomy. For `K`
they place all three commuting families of local, bond, and four-block plaquette projectors on
the `w × h` torus (`w, h ≥ 3`), identify their common kernel with the span of commuting
`G`-closures of dimension `Nat.card (CommutingPairConjugacyClass G)` (and `|G|²` for abelian
`G`), equate that kernel with the generic `G`-isometric PEPS parent Hamiltonian kernel
(yielding stripe local equivalence and simply connected topological entropy), and establish
both one-block and global `(2w) × (2h)` torus checkerboard renormalization from elementary
tensors `T` to `K` for arbitrary finite groups `G` and all `w, h ≥ 1`. For `w, h ≥ 3` the same
unitary takes the Hamiltonian on the original spins to that of `K`. The normalizations and
the right-regular convention are Local fixes
(`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`,
`docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex`); the native simple-torus period
restriction `w, h ≥ 3` is tracked in `docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

## General theorems instantiated

* `TNLean.PEPS.IsGInjective` and `TNLean.PEPS.IsGIsometric` (`G`-injectivity and
  `G`-isometry): the dual tensor satisfies both for the right-regular representation on its
  legs, with factor `|G|`; SCP10, arXiv:1001.3807, Definitions `def:2d-Ug-inj` and
  `def:iso:isopeps`.
* `TNLean.PEPS.IsGInjective.torusBondNetwork_westSouthOperatorString_eq` (string deformation
  for `G`-injective tensors): strings of right-regular `R_g` on the dual torus network move
  across every rectangle of sites; arXiv:1001.3807, equation `eq:2d:move-strings` and the Lemma
  "Deformations of the string", lines 2199–2214.
* `TNLean.PEPS.sum_smul_torusWestSouthString_eq` (virtual strings through a torus PEPS): the
  string of `π(g)` of the primal tensor is pulled through every rectangle of the contracted
  network; arXiv:2011.12127, line 2465.
* `TNLean.PEPS.stateCoeff_torusSiteTensor` (contraction of a torus site-tensor PEPS): the dual
  torus coefficient as a count of colorings; arXiv:2011.12127, Appendix A, line 2415.
* `TNLean.PEPS.exists_isTorusParallelSection_iff` and `TNLean.PEPS.card_isTorusParallelSection`
  (parallel sections on the torus): colorings with prescribed differences exist exactly under
  the Gauss law and trivial holonomy, and then number `|G|`, which gives the support and the
  weight of the dual state.
* `Matrix.isStarProjection_inv_card_smul_sum` (finite-group averages): the normalized bond
  average of `K` is an orthogonal projector; arXiv:2502.20257, lines 457–461.
-/
