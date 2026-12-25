/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.PhaseClassSectorData
public import TNLean.MPS.CanonicalForm.Definitions
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.BNT.Basic
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapInjective
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# Characterization of a basis of normal tensors

This module proves the characterization of a basis of normal tensors from
arXiv:1606.00608, Proposition 2.7 (`prop:char-BNT`, lines 271--280 and
1135--1146). For a tensor in canonical form, a finite candidate family is a
basis of normal tensors if and only if every candidate is normal, every
canonical-form summand is gauge-phase equivalent to one member of the family,
and distinct members are not gauge-phase equivalent.

The canonical-form hypotheses below record the context of the source
proposition: the displayed summands are normal with nonzero coefficients, and
their weighted direct sum generates the same positive-length matrix product
vectors as the original tensor. Positive bond dimensions are implicit in the
source's matrix algebras and are made explicit through typeclass assumptions.

## Existence of a basis of normal tensors

This module constructs a basis of normal tensors from literal CPSV canonical-form data by
choosing one representative from each MPV phase-equivalence class of the displayed blocks.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ} {A : MPTensor α (Fin D)}

/-- **Matching by comparison of coefficients.** Let the basis tensors of a sector decomposition `P`
and the tensors `B k` be normal, with no two basis tensors of `P` and no two of the `B k` related
by a gauge and a scalar. If the vectors of `P` are combinations of those of the `B k` at all large
lengths, then every basis tensor of `P` is phase equivalent to some `B k`.

A basis tensor of `P` equivalent to no `B k` would be linearly independent of the others at large
lengths, and its coefficient, a sum of powers of nonzero weights, does not vanish eventually.

Source: arXiv:1606.00608, Proposition 2.7 and Appendix A, lines 1135--1148 and 1182. -/
theorem SectorDecomposition.exists_mpvBlockPhaseEquiv_of_mpvState_eq_sum
    {κ : Type*} [Fintype κ] {dimB : κ → ℕ} {P : SectorDecomposition α}
    {B : (k : κ) → MPTensor α (Fin (dimB k))}
    (hP : ∀ j, IsNormalTensor (P.basis j)) (hPd : BlocksNotGaugePhaseEquiv P.basis)
    (hB : ∀ k, IsNormalTensor (B k)) (hBd : BlocksNotGaugePhaseEquiv B)
    (h : ∀ᶠ N in atTop, ∃ b : κ → ℂ, mpvState P.toTensor N = ∑ k, b k • mpvState (B k) N)
    (j : Fin P.basisCount) : ∃ k, MPVBlockPhaseEquiv (P.basis j) (B k) := by
  refine P.exists_rel_of_mpvState_eq_sum (p := 1)
    (fun j k => MPVBlockPhaseEquiv (P.basis j) (B k)) (fun N k => mpvState (B k) N)
    (fun j k ⟨ζ, hζ, hmpv⟩ N hN => ⟨(ζ ^ N)⁻¹, PiLp.ext fun σ => ?_⟩) one_pos ?_ h j
  · simp only [mpvState_apply, PiLp.smul_apply, smul_eq_mul, hmpv N hN σ,
      inv_mul_cancel_left₀ (pow_ne_zero N hζ)]
  · exact (eventually_linearIndependent_of_two_family_overlap_tendsto_orthonormal
      (fun j : {j // ∀ k, ¬ MPVBlockPhaseEquiv (P.basis j) (B k)} => P.basis j) B
      (fun j => (hP j).selfOverlap_tendsto_one)
      (fun i j hij => (hP i).mpvOverlap_tendsto_zero (hP j)
        (hPd i j fun h => hij (Subtype.ext h)))
      (fun k => (hB k).selfOverlap_tendsto_one)
      (fun k l hkl => (hB k).mpvOverlap_tendsto_zero (hB l) (hBd k l hkl))
      (fun j k => overlap_tendsto_zero_of_not_mpvBlockPhaseEquiv (hP j) (hB k)
        (j.property k))).mono fun _ h _ => h

/-- **Uniqueness of the basis tensors.** If two sector decompositions with normal, pairwise
gauge-phase inequivalent basis tensors generate eventually proportional nonzero matrix product
vectors, then a bijection matches their basis tensors up to phase equivalence.

Source: arXiv:1606.00608, Proposition 2.7, lines 1135--1148, and the proof of Theorem 2.10 at
line 1182. -/
theorem SectorDecomposition.exists_equiv_mpvBlockPhaseEquiv {P Q : SectorDecomposition α}
    (hP : ∀ j, IsNormalTensor (P.basis j)) (hPd : BlocksNotGaugePhaseEquiv P.basis)
    (hQ : ∀ k, IsNormalTensor (Q.basis k)) (hQd : BlocksNotGaugePhaseEquiv Q.basis)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ β : Fin Q.basisCount ≃ Fin P.basisCount, ∀ k,
      MPVBlockPhaseEquiv (P.basis (β k)) (Q.basis k) := by
  have hsum : ∀ {P Q : SectorDecomposition α},
      EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor → ∀ᶠ N in atTop,
        ∃ b : Fin Q.basisCount → ℂ, mpvState P.toTensor N = ∑ k, b k • mpvState (Q.basis k) N :=
    fun {P Q} h => h.mono fun N ⟨c, _, hEq⟩ => ⟨fun k => c * Q.coeff N k, by
      have h : mpvState P.toTensor N = c • mpvState Q.toTensor N :=
        PiLp.ext fun σ => by simpa using hEq σ
      simp only [h, Q.mpvState_toTensor_eq_sum_coeff, Finset.smul_sum, smul_smul]⟩
  have hinj : ∀ {R : SectorDecomposition α}, (∀ j, IsNormalTensor (R.basis j)) →
      BlocksNotGaugePhaseEquiv R.basis → ∀ {i j}, MPVBlockPhaseEquiv (R.basis i) (R.basis j) →
        i = j := by
    intro R hR hRd i j h
    by_contra hne
    obtain ⟨hdim, h⟩ := h.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor (hR i) (hR j)
    exact hRd i j hne hdim h
  exact exists_equiv_of_forall_exists_rel
    (R := fun k j => MPVBlockPhaseEquiv (P.basis j) (Q.basis k))
    (fun k => (exists_mpvBlockPhaseEquiv_of_mpvState_eq_sum hQ hQd hP hPd (hsum hProp.symm) k).imp
      fun _ h => h.symm)
    (exists_mpvBlockPhaseEquiv_of_mpvState_eq_sum hP hPd hQ hQd (hsum hProp))
    (fun h₁ h₂ => hinj hQ hQd (h₁.symm.trans h₂)) (fun h₁ h₂ => hinj hP hPd (h₁.trans h₂.symm))

/-- Characterization of a basis of normal tensors by coverage of the normal
canonical-form summands and minimality under gauge-phase equivalence.

This is arXiv:1606.00608, Proposition 2.7 (`prop:char-BNT`, lines 271--280
and 1135--1146).  The canonical-form coefficients are nonzero, as in the
construction at lines 214--225; candidate normality, which is part of the BNT
definition at lines 271--274, is stated on the characterized side of the iff. -/
theorem isBasisOfNormalTensors_iff_canonicalForm_covered_and_minimal
    {r g : ℕ} {dimCF : Fin r → ℕ} {dimB : Fin g → ℕ}
    [∀ k, NeZero (dimCF k)] [∀ j, NeZero (dimB j)]
    (A : MPTensor α (Fin D)) (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor α (Fin (dimCF k)))
    (basis : (j : Fin g) → MPTensor α (Fin (dimB j)))
    (hBlocksNormal : ∀ k, IsNormalTensor (blocks k))
    (hμne : ∀ k, μ k ≠ 0)
    (hCF : SameMPV₂Pos A (toTensorFromBlocks (α := α) μ blocks)) :
    IsBasisOfNormalTensors A (fun j => ⟨dimB j, basis j⟩) ↔
      (∀ j, IsNormalTensor (basis j)) ∧
      (∀ k : Fin r, ∃ j : Fin g, ∃ hdim : dimB j = dimCF k,
        ∃ X : GL (Fin (dimCF k)) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          ∀ i, blocks k i = ζ •
            ((X : Matrix (Fin (dimCF k)) (Fin (dimCF k)) ℂ) *
              (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) (basis j)) i *
              (↑(X⁻¹) : Matrix (Fin (dimCF k)) (Fin (dimCF k)) ℂ))) ∧
      (∀ j k : Fin g, j ≠ k → ∀ hdim : dimB j = dimB k,
        ¬ ∃ X : GL (Fin (dimB k)) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          ∀ i, basis k i = ζ •
            ((X : Matrix (Fin (dimB k)) (Fin (dimB k)) ℂ) *
              (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) (basis j)) i *
              (↑(X⁻¹) : Matrix (Fin (dimB k)) (Fin (dimB k)) ℂ))) := by
  classical
  constructor
  · intro hBNT
    have hN := hBNT.blocks_normal
    have hD := hBNT.blocks_not_gaugePhaseEquiv
    refine ⟨hN, fun k => ?_, fun j k hjk hdim ⟨X, ζ, hζ, hrel⟩ =>
      hD j k hjk hdim ⟨X, ζ, Complex.ne_zero_of_norm_eq_one hζ, hrel⟩⟩
    -- The representative of the phase class of `blocks k` is a basis tensor up to phase.
    let classes := mpvPhaseClassData blocks
    let P := collapsedBntSectorDecomp (α := α) μ blocks hμne
    have : ∀ j, NeZero (P.basisDim j) := fun j => inferInstanceAs (NeZero (dimCF (classes.repr j)))
    obtain ⟨l, q, rfl⟩ := classes.exists_enum_eq k
    obtain ⟨j, hj⟩ := SectorDecomposition.exists_mpvBlockPhaseEquiv_of_mpvState_eq_sum (P := P)
      (fun j => hBlocksNormal (classes.repr j)) classes.blocks_not_equiv hN hD
      ((eventually_gt_atTop 0).mono fun N hN => (hBNT.spans_mpv N hN).imp fun c hc =>
        mpvState_eq_sum_of_decomp P.toTensor basis c fun σ =>
          (((collapsedBntSectorDecomp_sameMPV₂Pos μ blocks hμne).trans hCF.symm) N hN σ).trans
            (hc σ)) l
    have hjk : MPVBlockPhaseEquiv (basis j) (blocks (classes.enum l q)) :=
      hj.symm.trans (classes.enum_phase l q)
    obtain ⟨hdim, X, ζ, -, hrel⟩ :=
      hjk.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor (hN j) (hBlocksNormal _)
    exact ⟨j, hdim, X, ζ, norm_eq_one_of_gaugePhase_cast_of_isNormalTensor (hN j)
      (hBlocksNormal _) hdim hrel, hrel⟩
  · rintro ⟨hN, hCover, hMin⟩
    choose jOf hdim X ζ hζ hrel using hCover
    choose ξ _ hξ using fun k => MPVBlockPhaseEquiv.of_gaugePhaseEquiv_cast (basis (jOf k))
      (blocks k) (hdim k) ⟨X k, ζ k, Complex.ne_zero_of_norm_eq_one (hζ k), hrel k⟩
    refine
      { blocks_normal := hN
        spans_mpv := fun N hNpos =>
          ⟨fun j => ∑ k, if jOf k = j then (μ k * ξ k) ^ N else 0, fun σ => ?_⟩
        eventually_li := exists_eventually_linearIndependent_of_isNormal basis
          (fun j => (hN j).isNormal) fun j k hjk hdim ⟨X, ζ, _, hrel⟩ => hMin j k hjk hdim
            ⟨X, ζ, norm_eq_one_of_gaugePhase_cast_of_isNormalTensor (hN j) (hN k) hdim hrel,
              hrel⟩ }
    rw [hCF N hNpos σ, mpv_toTensorFromBlocks_eq_sum]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hξ k N hNpos σ, smul_eq_mul, mul_pow,
      mul_assoc]

/-- Characterization of a basis of normal tensors for literal CPSV canonical-form data.

This specializes arXiv:1606.00608, Proposition 2.7 (`prop:char-BNT`, lines
271--301 and 1137--1148), to the data of eq. `II_CF1`. -/
theorem _root_.MPTensor.CanonicalFormData.isBasisOfNormalTensors_iff_covered_and_minimal
    {g : ℕ} {dimB : Fin g → ℕ} [∀ j, NeZero (dimB j)]
    (data : CanonicalFormData A)
    (basis : (j : Fin g) → MPTensor α (Fin (dimB j))) :
    IsBasisOfNormalTensors A (fun j ↦ ⟨dimB j, basis j⟩) ↔
      (∀ j, IsNormalTensor (basis j)) ∧
      (∀ k : Fin data.r,
        ∃ j : Fin g, ∃ hdim : dimB j = data.dim k,
        ∃ X : GL (Fin (data.dim k)) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          ∀ i, data.blocks k i = ζ •
            ((X : Matrix (Fin (data.dim k)) (Fin (data.dim k)) ℂ) *
              (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) (basis j)) i *
              (↑(X⁻¹) : Matrix (Fin (data.dim k)) (Fin (data.dim k)) ℂ))) ∧
      (∀ j k : Fin g, j ≠ k → ∀ hdim : dimB j = dimB k,
        ¬ ∃ X : GL (Fin (dimB k)) ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
          ∀ i, basis k i = ζ •
            ((X : Matrix (Fin (dimB k)) (Fin (dimB k)) ℂ) *
              (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) (basis j)) i *
              (↑(X⁻¹) : Matrix (Fin (dimB k)) (Fin (dimB k)) ℂ))) := by
  let : ∀ k, NeZero (data.dim k) := fun k ↦ ⟨Nat.ne_of_gt (data.dim_pos k)⟩
  exact isBasisOfNormalTensors_iff_canonicalForm_covered_and_minimal
    A data.weights data.blocks basis data.blocks_normal data.weights_ne_zero
      data.sameMPV₂Pos_toTensorFromBlocks

end MPSTensor

end

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ} {A : MPTensor α (Fin D)}

/-- Literal CPSV canonical-form data admit a basis of normal tensors obtained by
choosing one representative from each MPV phase-equivalence class.

The conclusion is the existence part of the construction underlying
arXiv:1606.00608, Proposition `prop:char-BNT`, lines 271--280 and 1137--1146. -/
theorem _root_.MPTensor.CanonicalFormData.exists_isBasisOfNormalTensors
    (data : CanonicalFormData A) :
    ∃ g : ℕ, ∃ dimB : Fin g → ℕ,
      ∃ basis : (j : Fin g) → MPTensor α (Fin (dimB j)),
        (∀ j, 0 < dimB j) ∧
        IsBasisOfNormalTensors A (fun j ↦ ⟨dimB j, basis j⟩) := by
  classical
  let : ∀ k, NeZero (data.dim k) :=
    fun k ↦ ⟨Nat.ne_of_gt (data.dim_pos k)⟩
  let classes := mpvPhaseClassData data.blocks
  let dimB : Fin classes.g → ℕ := fun j ↦ data.dim (classes.repr j)
  let basis : (j : Fin classes.g) → MPTensor α (Fin (dimB j)) :=
    fun j ↦ data.blocks (classes.repr j)
  have hdimB : ∀ j, 0 < dimB j := by
    intro j
    exact data.dim_pos (classes.repr j)
  let : ∀ j, NeZero (dimB j) := fun j ↦ ⟨Nat.ne_of_gt (hdimB j)⟩
  refine ⟨classes.g, dimB, basis, hdimB, ?_⟩
  apply (data.isBasisOfNormalTensors_iff_covered_and_minimal basis).2
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact data.blocks_normal (classes.repr j)
  · intro k
    obtain ⟨j, q, hEnum⟩ := classes.exists_enum_eq k
    have hPhase : MPVBlockPhaseEquiv (basis j) (data.blocks k) := by
      change MPVBlockPhaseEquiv (data.blocks (classes.repr j)) (data.blocks k)
      rw [← hEnum]
      exact classes.enum_phase j q
    obtain ⟨hdim, hGauge⟩ :=
      hPhase.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
        (data.blocks_normal (classes.repr j)) (data.blocks_normal k)
    obtain ⟨X, ζ, _hζ, hrel⟩ := hGauge
    refine ⟨j, hdim, X, ζ, ?_, hrel⟩
    exact norm_eq_one_of_gaugePhase_cast_of_isNormalTensor
      (data.blocks_normal (classes.repr j)) (data.blocks_normal k) hdim hrel
  · intro j k hjk hdim hUnit
    obtain ⟨X, ζ, hζnorm, hrel⟩ := hUnit
    apply classes.blocks_not_equiv j k hjk hdim
    exact ⟨X, ζ,
      Complex.ne_zero_of_norm_eq_one hζnorm, hrel⟩

end MPSTensor

end
