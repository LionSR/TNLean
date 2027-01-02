/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
public import TNLean.MPS.FundamentalTheorem.Periodic.EqualCase
import TNLean.MPS.CanonicalForm.Periodic.NormalCanonicalPeriodOne
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Periodic.Proportional

/-!
# The Fundamental Theorem on presentations by bases of normal tensors

The Fundamental Theorem of matrix product vectors (arXiv:1606.00608, Theorem 2.10 and
Corollary 2.11, lines 349--361) is stated for tensors in canonical form, with no gauge
condition on their normal blocks. Normal tensors are the irreducible tensors of spectral radius
one and period one, and the elements of a basis of normal tensors are pairwise non-repeated, so
the theorem is the case of period one of the theorem for irreducible forms
(arXiv:1708.00029, theorems `thm:bd` and `thm:bdequal`). The roots of unity `Z` of the periodic
equal case are then equal to one.

If the basis tensors are left-canonical, the similarities are unitary
(arXiv:1606.00608, Corollary A.6, lines 1197--1199).

## Main results

* `fundamentalTheorem_proportional_of_isBNTSectorPresentation`: the proportional case,
  arXiv:1606.00608, Theorem 2.10.
* `fundamentalTheorem_equal_of_isBNTSectorPresentation`: the equal case, with the matched copies
  and weights, arXiv:1606.00608, Corollary 2.11 and Appendix A, lines 1182--1192.
* `fundamentalTheorem_proportional_canonicalForm_unitary`,
  `fundamentalTheorem_equal_canonicalForm_unitary`: the two cases with unitary similarities.

**Local fix (nonzero coefficients):** The canonical-form data used throughout this module list only
nonzero block coefficients, following the convention documented in
`docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix
open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α] {D D₁ D₂ : ℕ}

/-! ### Normal tensors as periodic tensors of period one -/

/-- The basis tensors of a presentation have period one. -/
theorem IsBNTSectorPresentation.isSpectrallyPeriodic_one {A : MPTensor α (Fin D)}
    {P : SectorDecomposition α} (hP : IsBNTSectorPresentation A P) (j : Fin P.basisCount) :
    IsSpectrallyPeriodic 1 (P.basis j) :=
  isSpectrallyPeriodic_one_iff.2 (hP.basis_normal j)

/-- Distinct basis tensors of a presentation are not repeated blocks. -/
theorem IsBNTSectorPresentation.not_hetRepeatedBlocks {A : MPTensor α (Fin D)}
    {P : SectorDecomposition α} (hP : IsBNTSectorPresentation A P) (i j : Fin P.basisCount)
    (hij : i ≠ j) : ¬ HetRepeatedBlocks (P.basis i) (P.basis j) :=
  fun ⟨h, hr⟩ => hP.blocks_not_gaugePhaseEquiv i j hij h hr.toGaugePhaseEquiv

/-- Left-canonical basis tensors are periodic tensors of period one. -/
theorem IsLeftCanonicalBNTPresentation.isPeriodic_one {P : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (j : Fin P.basisCount) : IsPeriodic 1 (P.basis j) :=
  have h := hP.toIsBNTSectorPresentation.isSpectrallyPeriodic_one j
  ⟨h.irreducible, hP.basis_left_canonical j, h.period_pos, h.peripheral_eq⟩

omit [Fintype α] in
/-- For blocks of period one the relations of the equal case lose the roots of unity: the
multiplicities of matched blocks agree up to a reordering and the phase, and the two tensors are
similar. -/
theorem IsEqualCaseGauge.of_period_one {P Q : SectorDecomposition α}
    {perm : Fin P.basisCount ≃ Fin Q.basisCount} {ξ : Fin P.basisCount → ℂ}
    {z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ}
    {Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ}
    {Y' : Matrix (Fin Q.totalDim) (Fin P.totalDim) ℂ}
    (h : IsEqualCaseGauge P Q (fun _ => 1) perm ξ z Y Y') :
    (∀ j, ∃ τ : Fin (P.copies j) ≃ Fin (Q.copies (perm j)),
      ∀ q, ξ j * P.weight j q = Q.weight (perm j) (τ q)) ∧
    ∀ i, P.toTensor i = Y * Q.toTensor i * Y' := by
  obtain rfl : z = fun _ _ => 1 := funext₂ fun j q => by simpa using h.pow_period j q
  refine ⟨fun j => by simpa using h.weight j, fun i => ?_⟩
  have h1 : P.multiplicityGauge (fun _ _ => 1) = 1 := by
    simp [SectorDecomposition.multiplicityGauge, blockScalarMatrix]
  simpa [h1] using h.conj i

variable {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {P Q : SectorDecomposition α}

/-! ### The Fundamental Theorem -/

/-- **Fundamental Theorem of matrix product vectors, proportional case**
(arXiv:1606.00608, Theorem 2.10, lines 349--352; arXiv:2011.12127, Theorem 4.4).

Let `A` and `B` be presented by bases of normal tensors `P` and `Q`, with no gauge condition
on the basis tensors and no normalization of the copy weights.  If `A` and `B` generate
eventually proportional nonzero matrix product vectors, the two bases have the same number of
elements, and after a bijection `β` every basis tensor of `Q` is a phase of unit modulus times
a similarity transform of the matched basis tensor of `P`. -/
theorem fundamentalTheorem_proportional_of_isBNTSectorPresentation
    (hP : IsBNTSectorPresentation A P) (hQ : IsBNTSectorPresentation B Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ),
      (∀ k, ‖ζ k‖ = 1) ∧ ∀ k, ScalarGaugeEquiv (ζ k) (Q.basis k) (P.basis (β k)) := by
  have hQP : EventuallyNonzeroProportionalMPV₂ Q.toTensor P.toTensor := by
    filter_upwards [hProp.symm, eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hN
    exact ⟨c, hc, fun σ => by rw [← hP.sameMPV₂Pos N hN σ, ← hQ.sameMPV₂Pos N hN σ, hEq σ]⟩
  obtain ⟨β, h⟩ := fundamentalTheorem_periodic_proportional_sectorDecomposition Q P
    _ _ hQ.isSpectrallyPeriodic_one hP.isSpectrallyPeriodic_one hQ.not_hetRepeatedBlocks
    hP.not_hetRepeatedBlocks hQP
  choose ζ hζ hS using fun k => hetRepeatedBlocks_iff_exists_scalarGaugeEquiv.1 (h k).2
  exact ⟨β, ζ, hζ, hS⟩

/-- **Fundamental Theorem of matrix product vectors, equal case**
(arXiv:1606.00608, Corollary 2.11, lines 354--361, and Appendix A, lines 1182--1192).

Let `A` and `B` be presented by bases of normal tensors `P` and `Q`, with no gauge condition on
the basis tensors and no normalization of the copy weights. If `A` and `B` generate the same
matrix product vectors at every positive length, then a bijection `β`, unit phases `ζ_k` and
similarities match the basis tensors, bijections `τ_k` match the copies with
`ν_{k,q} = ζ_k⁻¹ μ_{β k, τ_k q}`, and the assembled tensors are related by one global similarity. -/
theorem fundamentalTheorem_equal_of_isBNTSectorPresentation
    (hP : IsBNTSectorPresentation A P) (hQ : IsBNTSectorPresentation B Q)
    (hEqual : SameMPV₂Pos A B) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k))),
      (∀ k, ‖ζ k‖ = 1) ∧ (∀ k, ScalarGaugeEquiv (ζ k) (Q.basis k) (P.basis (β k))) ∧
      (∀ k q, Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
      ScalarGaugeEquiv 1 Q.toTensor P.toTensor := by
  obtain ⟨β, ζ, hζ, hS⟩ := fundamentalTheorem_proportional_of_isBNTSectorPresentation hP hQ
    hEqual.toNonzeroProportionalMPV₂.eventually
  choose X X' hXX' hX'X hX using id hS
  obtain ⟨z, Y, Y', hY, -⟩ := SectorDecomposition.exists_isEqualCaseGauge
    hQ.isSpectrallyPeriodic_one hQ.not_hetRepeatedBlocks β hζ X X' hXX' hX'X hX
    (hQ.sameMPV₂Pos.symm.trans (hEqual.symm.trans hP.sameMPV₂Pos))
  choose τ hτ using hY.of_period_one.1
  exact ⟨β, ζ, τ, hζ, hS, fun k q => by
    rw [← hτ, inv_mul_cancel_left₀ (Complex.ne_zero_of_norm_eq_one (hζ k))],
    Y, Y', hY.mul_inv, hY.inv_mul, fun i => by rw [one_smul, hY.of_period_one.2]⟩

/-! ### Unitary similarities -/

/-- **Proportional case with unitary similarities** (arXiv:1606.00608, Corollary A.6, lines
1197--1199).

Let the basis tensors of `P` be left-canonical normal tensors, pairwise non-repeated, and likewise
for `Q`; this holds for every `IsLeftCanonicalBNTPresentation`, and the empty basis is allowed. If
`P` and `Q` generate eventually proportional nonzero matrix product vectors, their basis tensors are
matched by a bijection, unit phases and unitary similarities. At every large length `N` the
coefficients of matched sectors agree up to the powers of the phases and the proportionality
constant `c` of the two vectors, which is common to all sectors (lines 1167--1170).

This is the complete conclusion on coefficients. In general `c` is not of the form `ξ ^ N`: if `C`
is a normalized normal tensor, then `P = C ⊕ (1/2) C` and `Q = C ⊕ (1/3) C` have proportional
matrix product vectors with `c = (1 + 2⁻ᴺ) / (1 + 3⁻ᴺ)`, and the copy weights do not match; see
`docs/paper-gaps/cpsv16_proportional_length_scalar_gap.tex`.

arXiv:2011.12127, line 1905, normalizes `∑ i, A i * (A i)ᴴ = 1` instead of `∑ i, (A i)ᴴ * A i = 1`.
Transposing all matrices exchanges the two and reverses the chain, so the statements agree. -/
theorem fundamentalTheorem_proportional_canonicalForm_unitary
    (hP : ∀ j, IsPeriodic 1 (P.basis j)) (hQ : ∀ k, IsPeriodic 1 (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ),
      (∀ k, ‖ζ k‖ = 1) ∧ (∀ k, UnitaryScalarGaugeEquiv (ζ k) (Q.basis k) (P.basis (β k))) ∧
      ∀ᶠ N in atTop, ∃ c : ℂ, c ≠ 0 ∧ ∀ k, P.coeff N (β k) = c * ζ k ^ N * Q.coeff N k := by
  obtain ⟨β, ζ, hζ, -, hU⟩ := fundamentalTheorem_periodic_proportional_leftCanonical Q P
    hQ hP hNonRepQ hNonRepP hProp.symm
  obtain ⟨N₀, hN₀⟩ := SectorDecomposition.exists_forall_coeff_eq_of_matched_basis
    (fun k => (hQ k).isSpectrallyPeriodic) hNonRepQ β hζ fun k =>
      (hU k).imp fun _ h => ⟨_, h⟩
  refine ⟨β, ζ, hζ, hU, ?_⟩
  filter_upwards [hProp.symm, eventually_ge_atTop N₀] with N ⟨c, hc, hEq⟩ hN
  refine ⟨c⁻¹, inv_ne_zero hc, fun k => ?_⟩
  rw [mul_assoc, hN₀ N hN c hEq k (one_dvd N), inv_mul_cancel_left₀ hc]

/-- **Equal case with unitary similarities** (arXiv:1606.00608, Corollary A.6, lines 1197--1199,
with the direct-sum similarity of lines 1189--1192).

Under the hypotheses of `fundamentalTheorem_proportional_canonicalForm_unitary` on the basis
tensors, if `P` and `Q` generate the same matrix product vectors at every positive length, the
sectors, copies and weights are matched as in
`fundamentalTheorem_equal_of_isBNTSectorPresentation`, with unitary similarities, and the assembled
tensors are related by one unitary similarity. -/
theorem fundamentalTheorem_equal_canonicalForm_unitary
    (hP : ∀ j, IsPeriodic 1 (P.basis j)) (hQ : ∀ k, IsPeriodic 1 (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k))),
      (∀ k, ‖ζ k‖ = 1) ∧ (∀ k, UnitaryScalarGaugeEquiv (ζ k) (Q.basis k) (P.basis (β k))) ∧
      (∀ k q, Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
      UnitaryScalarGaugeEquiv 1 Q.toTensor P.toTensor := by
  obtain ⟨β, ζ, z, Y, hζ, -, hU, hY⟩ := fundamentalTheorem_periodic_equalCase_leftCanonical Q P
    hQ hP hNonRepQ hNonRepP
    hEqual.symm
  choose τ hτ using hY.of_period_one.1
  exact ⟨β, ζ, τ, hζ, hU, fun k q => by
    rw [← hτ, inv_mul_cancel_left₀ (Complex.ne_zero_of_norm_eq_one (hζ k))],
    Y, hY.mul_inv, hY.inv_mul, fun i => by rw [one_smul, hY.of_period_one.2]⟩

end MPSTensor
