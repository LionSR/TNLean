/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ToricCode.IsingBoundaryInteraction
public import TNLean.PEPS.Examples.ToricCode.KitaevCheckerboardBlocking
public import TNLean.PEPS.Examples.ToricCode.KitaevGlobalCheckerboardBlocking
public import TNLean.PEPS.Examples.ToricCode.KitaevGlobalPhysicalSupportTiling
public import TNLean.PEPS.Examples.ToricCode.KitaevNativeBoundaryCNOT
public import TNLean.PEPS.Examples.ToricCode.KitaevNativeCheckerboardBlocking
public import TNLean.PEPS.Examples.ToricCode.KitaevNativeGlobalBlocking
public import TNLean.PEPS.Examples.ToricCode.KitaevPhysicalSupportReduction
public import TNLean.PEPS.Examples.ToricCode.KitaevUnblockedState
public import TNLean.PEPS.Examples.ToricCode.ToricCodeFluxBasis
public import TNLean.PEPS.Examples.ToricCode.ToricCodePrimal
public import TNLean.PEPS.Examples.ToricCode.ToricCodeTorusAmplitudes
public import TNLean.PEPS.Examples.ToricCode.ToricCodeTorusSectors

/-!
# The toric code

The toric code, the quantum double of `ℤ₂` (Kitaev, arXiv:quant-ph/9707021, lines 189–226), in
two PEPS forms: the primal tensor of the review arXiv:2011.12127 (Appendix A, equation
`eq:app:tcode-rep-primal`, lines 2451–2465) and Kitaev's binary tensor of SCP10
(arXiv:1001.3807, equations `eq:ex:kitaev-tens` and `eq:ex:kitaev-colordiff-rep`,
lines 2718–2827), whose network on the unblocked torus is a ground state of Kitaev's Hamiltonian.
The primal tensor `P` satisfies `P†P = 2 Π_even` for the virtual parity
`Z^{⊗4}`, so it is `ℤ₂`-isometric with factor `2`; on every positive rectangular torus its four
closures with `I` or `Z` on the two seams have explicit seam-parity amplitudes and are linearly
independent. The four-site checkerboard blocking of Kitaev's tensor is computed exactly on one
block, on one native plaquette of the torus, and globally on the torus of doubled periods, where
it is the network of the dual quantum-double tensor; boundary CNOTs and a physical parity
permutation reduce a block to its color support. On every doubled-period torus `(2w) × (2h)`
(`w, h ≥ 1`), the global twisted-sector blocking extends to all four seam twists `(g, h) ∈ ℤ₂²`,
and the depth-1 tiled parity unitary disentangles `wh` zero-state ancillas out of the `4wh` fine
qubits with exact norm scaling `2^{wh/2}` and pairwise orthogonal overlaps `2^{2wh+1} δ`. For
`w, h ≥ 2`, this disentangler maps the four-dimensional fine twisted-sector span isometrically onto
`(ker H_coarse) ⊗ ℂ |0⟩^{⊗ wh}` and conjugates the orthogonal ground-space projectors for every
complete positive labelled plaquette parent Hamiltonian of the reduced coarse color tensor. The
factor `2` is kept rather than normalized (Local fix,
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`); odd fine periods and non-binary groups
remain outside this binary checkerboard reduction.

## General theorems instantiated

* `TNLean.PEPS.IsGIsometric` (`G`-isometry, SCP10, arXiv:1001.3807, Definition
  `def:iso:isopeps`): the primal tensor is `ℤ₂`-injective and `ℤ₂`-isometric with factor `2`.
* `Representation.isSemiRegular_of_linearIndependent` (semi-regular representations): the bond
  representation `g ↦ I, Z` is semi-regular, the hypothesis of SCP10, Theorem 5.9; the converse
  criterion to SCP10, Definition 4.5 and Lemma 4.6.
* `TNLean.PEPS.IsGInjective.linearIndependent_torusGClosureClass_commuting_of_isSemiRegular`
  and `TNLean.PEPS.IsGInjective.finrank_span_torusGClosureClass_commuting_of_isSemiRegular`
  (torus sectors of `G`-injective PEPS): the four closures `TNLean.PEPS.torusGClosure` are
  linearly independent and span a space of dimension four; SCP10, Definition 5.6 and
  Theorem 5.9, lines 1582–1621.
* `TNLean.PEPS.card_commutingPairConjugacyClass_of_commGroup` (closure labels): the sectors are
  labelled by the `|ℤ₂|² = 4` commuting pair classes.
* `TNLean.PEPS.graphOpenRegionNetwork_eq_sum_internal` (open-region contraction): the actual
  contraction on a native torus plaquette `TNLean.PEPS.torusPlaquetteRegion` is the four-site
  checkerboard block; SCP10, lines 1765–1920.
* `TNLean.PEPS.card_regionBoundaryEdge_torusRectangle` (crossing bonds of rectangles): the eight
  crossing bonds of a native block are enumerated, so the boundary CNOTs act on every boundary
  configuration; SCP10, Corollary 6.10.
* `TNLean.PEPS.kitaevPeriodicTilingEquiv` and `TNLean.PEPS.torusBondNetwork_one` (periodic
  checkerboard tiling and torus networks): the elementary checkerboard PEPS on the doubled-period
  torus is the dual network on the coarse torus, both untwisted and across all four seam twists
  `(g, h) ∈ ℤ₂²`; SCP10, Section 7.1.
* `TNLean.PEPS.IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan` (parent
  ground-space characterization): for `w, h ≥ 2`, the depth-1 parity disentangler maps the
  four-dimensional fine twisted-sector span isometrically onto `(ker H_coarse) ⊗ ℂ |0⟩^{⊗ wh}`
  and conjugates the ground-space orthogonal projectors; SCP10, Theorems 5.7, 5.9, and Section 7.1.
-/
