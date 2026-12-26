/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.ConjugateProjectiveRepresentation
public import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
public import QICLean.Kraus.Blocking
public import TNLean.MPS.Symmetry.OnSite.MixedSymmetry
import QICLean.Algebra.Word.OrderedProduct
import TNLean.Algebra.FiniteGroupCohomology
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.Tensor.Defs
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Blocking and the classes of on-site, time-reversal and reflection symmetry

If the symmetries act on a tensor by the phases `φ` and the unitary gauges `X`, they act on the
tensor of a block of `L` sites by the phases `φ ^ L` and the same gauges. A reflection also
reverses the order of the sites in the block. So the class in `H²` is unchanged by blocking, and
the class in `H¹` is multiplied by `L`; for a finite group it vanishes when `L` is a multiple of
the order of the group.

Source: arXiv:2011.12127, Section III.A, `Papers/2011.12127/TN-Review-main.tex`, line 1147.
-/

public section

open Matrix MPTensor SymmetryParity ConjugateProjectiveRepresentation groupCohomology

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The physical matrix of a symmetry on a block of `L` sites: the tensor power of the on-site
matrix, preceded by the reversal of the sites if the symmetry contains a reflection. -/
@[expose] def blockMixedMatrix (L : ℕ) (r : SymmetryParity) (U : Matrix α α ℂ) :
    Matrix (Fin L → α) (Fin L → α) ℂ :=
  fun σ τ => ∏ n, U (σ n) (if r = 1 then τ n else τ n.rev)

/-- A symmetry acts on the tensor of a block through its action on the letters. -/
theorem mixedTensorAction_block (A : MPTensor α (Fin D)) (U : Matrix α α ℂ)
    (t r : SymmetryParity) (L : ℕ) :
    mixedTensorAction (Kraus.block A L) (blockMixedMatrix L r U) t r =
      Kraus.block (mixedTensorAction A U t r) L := by
  funext σ
  have key (τ : Fin L → α) : symmetryLetter t r (Kraus.block A L τ) =
      (List.ofFn fun n => symmetryLetter t r (A (if r = 1 then τ n else τ n.rev))).prod := by
    rw [Kraus.block_apply, evalWord_ofFn_eq_prod, symmetryLetter_list_prod]
    split_ifs <;> simp [List.ofFn_reverse, List.map_ofFn, Function.comp_def]
  rw [Kraus.block_apply, evalWord_ofFn_eq_prod]
  simp only [mixedTensorAction, List.prod_ofFn_sum, List.prod_ofFn_smul, key, blockMixedMatrix]
  by_cases hr : r = 1
  · simp only [hr, ite_true]
  · simp only [hr, ite_false]
    exact (Equiv.arrowCongr (Fin.revPerm (n := L)) (Equiv.refl α)).sum_comp
      fun τ => (∏ n, U (σ n) (τ n)) • (List.ofFn fun n => symmetryLetter t r (A (τ n))).prod

/-- **Blocking of a symmetric tensor.** On a block of `L` sites the phases are `φ ^ L` and the
gauges are unchanged. Source: arXiv:2011.12127, line 1147. -/
theorem IsMixedSymmetric.block {G : Type*} {A : MPTensor α (Fin D)} {t r : G → SymmetryParity}
    {U : G → Matrix α α ℂ} {φ : G → ℂ} {X : G → Matrix (Fin D) (Fin D) ℂ}
    (h : IsMixedSymmetric A t r U φ X) (hX : ∀ g, X g ∈ Matrix.unitaryGroup (Fin D) ℂ) (L : ℕ) :
    IsMixedSymmetric (Kraus.block A L) t r (fun g => blockMixedMatrix L (r g) (U g))
      (fun g => φ g ^ L) X := by
  intro g σ
  rw [mixedTensorAction_block, funext (h g), Kraus.block_apply]
  let Y : GL (Fin D) ℂ := (unitaryGL ⟨X g, hX g⟩)⁻¹
  have h1 := evalWord_gaugePhase (A := A) (B := fun i => φ g • ((X g)ᴴ * A i * X g)) Y (φ g)
    (fun i => by rw [inv_inv]; rfl) (List.ofFn σ)
  rw [inv_inv, List.length_ofFn] at h1
  exact h1

/-- **The class in `H¹` is not stable under blocking.** Let a finite group act on a tensor by the
one-cocycle `φ` and the unitary gauges `X`. If the order of the group divides `L`, a multiple of
modulus one of the tensor of a block of `L` sites is invariant without any phase, with the same
gauges. Source: arXiv:2011.12127, line 1147. -/
theorem IsMixedSymmetric.exists_smul_block {G : Type} [Group G] [Finite G]
    {A : MPTensor α (Fin D)} {t : G →* SymmetryParity} {r : G → SymmetryParity}
    {U : G → Matrix α α ℂ} {φ : G → unitary ℂ} {X : G → Matrix (Fin D) (Fin D) ℂ}
    (h : IsMixedSymmetric A t r U (fun g => (φ g : ℂ)) X)
    (hX : ∀ g, X g ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hφ : letI := parityUnitaryAction t; IsMulCocycle₁ φ) {L : ℕ} (hL : Nat.card G ∣ L) :
    ∃ c : unitary ℂ, IsMixedSymmetric (fun σ => (c : ℂ) • Kraus.block A L σ) t r
      (fun g => blockMixedMatrix L (r g) (U g)) (fun _ => 1) X := by
  let := parityUnitaryAction t
  obtain ⟨m, rfl⟩ := hL
  obtain ⟨z, hz⟩ := TNLean.isMulCoboundary₁_pow_card hφ
  refine ⟨(z ^ m)⁻¹, fun g σ => ?_⟩
  have h1 : parityUnitary (t g) z / z = φ g ^ Nat.card G := hz g
  have h2 : parityUnitary (t g) (z ^ m)⁻¹ * φ g ^ (Nat.card G * m) = (z ^ m)⁻¹ := by
    have h0 : parityUnitary (t g) (z ^ m)⁻¹ = (parityUnitary (t g) z ^ m)⁻¹ := by
      change g • (z ^ m)⁻¹ = ((g • z) ^ m)⁻¹
      rw [smul_inv', smul_pow']
    rw [pow_mul, ← h1, div_pow, h0, div_eq_mul_inv, inv_mul_cancel_left]
  have h3 := h.block hX (Nat.card G * m) g σ
  have h4 : mixedTensorAction (fun σ => (((z ^ m)⁻¹ : unitary ℂ) : ℂ) •
      Kraus.block A (Nat.card G * m) σ) (blockMixedMatrix _ (r g) (U g)) (t g) (r g) σ =
      parityConj (t g) ((z ^ m)⁻¹ : unitary ℂ) •
        mixedTensorAction (Kraus.block A (Nat.card G * m)) (blockMixedMatrix _ (r g) (U g))
          (t g) (r g) σ := by
    simp only [mixedTensorAction, symmetryLetter_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _
  rw [h4, h3, smul_smul, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simpa only [Submonoid.coe_mul, parityUnitary_coe, SubmonoidClass.coe_pow] using
    congrArg (Subtype.val) h2

end MPSTensor
