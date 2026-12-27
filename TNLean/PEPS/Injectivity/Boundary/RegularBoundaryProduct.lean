/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySwap
public import QICLean.Channel.Entanglement.Separable
public import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Product decompositions in the boundary coordinates

QICLean's `Matrix.IsSeparable` uses numbered indices. We apply it in the chosen
finite bases, and unpack its witnesses when changing local coordinates. The last
lemma removes positive local weights on the support. It lets us use algebraic
matrix units without assuming the Wedderburn isomorphism preserves adjoints.

## References

* M. and P. Horodecki, arXiv:quant-ph/9708015 (isotropic states).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- QICLean separability in the finite bases of the two groups of registers. -/
def separable (ρ : Matrix (X × Y) (X × Y) ℂ) : Prop :=
  let e := Equiv.prodCongr (Fintype.equivFin X).symm (Fintype.equivFin Y).symm
  Matrix.IsSeparable (ρ.submatrix e e)

variable {ρ σ : Matrix (X × Y) (X × Y) ℂ}

theorem separable_iff :
    separable ρ ↔ ∃ (ι : Type) (_ : Fintype ι) (A : ι → Matrix X X ℂ)
      (B : ι → Matrix Y Y ℂ),
        (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧ ρ = ∑ i, A i ⊗ₖ B i := by
  constructor
  · rintro ⟨ι, _, A, B, h, he⟩
    let x := Fintype.equivFin X
    let y := Fintype.equivFin Y
    refine ⟨ι, inferInstance, fun i => (A i).submatrix x x, fun i => (B i).submatrix y y,
      fun i => ⟨(h i).1.submatrix x, (h i).2.submatrix y⟩, ?_⟩
    ext ⟨i, j⟩ ⟨k, l⟩
    have hh := congrArg (fun M => M (x i, y j) (x k, y l)) he
    simpa [x, y, Matrix.sum_apply, kroneckerMap_apply] using hh
  · rintro ⟨ι, _, A, B, h, rfl⟩
    let x := (Fintype.equivFin X).symm
    let y := (Fintype.equivFin Y).symm
    refine ⟨ι, inferInstance, fun i => (A i).submatrix x x, fun i => (B i).submatrix y y,
      fun i => ⟨(h i).1.submatrix x, (h i).2.submatrix y⟩, ?_⟩
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [x, y, Matrix.sum_apply, kroneckerMap_apply]

theorem separable.add (hρ : separable ρ) (hσ : separable σ) : separable (ρ + σ) :=
  Matrix.IsSeparable.add hρ hσ

theorem separable.smul (hρ : separable ρ) {c : ℝ} (hc : 0 ≤ c) :
    separable ((c : ℂ) • ρ) :=
  Matrix.IsSeparable.smul hρ hc

theorem separable_sum {ι : Type*} [Fintype ι] {A : ι → Matrix (X × Y) (X × Y) ℂ}
    (h : ∀ i, separable (A i)) : separable (∑ i, A i) := by
  unfold separable
  let e := Equiv.prodCongr (Fintype.equivFin X).symm (Fintype.equivFin Y).symm
  have he : (∑ i, A i).submatrix e e = ∑ i, (A i).submatrix e e := by
    ext
    simp [Matrix.sum_apply]
  change IsSeparable ((∑ i, A i).submatrix e e)
  rw [he]
  exact isSeparable_sum _ fun i _ => h i

theorem separable_prod {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : separable (A ⊗ₖ B) :=
  separable_iff.mpr ⟨Unit, inferInstance, fun _ => A, fun _ => B, fun _ => ⟨ha, hb⟩, by simp⟩

theorem separable.psd (h₀ : separable ρ) : ρ.PosSemidef := by
  obtain ⟨ι, _, A, B, h, rfl⟩ := separable_iff.mp h₀
  exact posSemidef_sum _ fun i _ => (h i).1.kronecker (h i).2

theorem separable.transpose (h₀ : separable ρ) : separable (partialTransposeLeft ρ) := by
  obtain ⟨ι, _, A, B, h, rfl⟩ := separable_iff.mp h₀
  refine separable_iff.mpr ⟨ι, inferInstance, fun i => (A i)ᵀ, B,
    fun i => ⟨(h i).1.transpose, (h i).2⟩, ?_⟩
  ext
  simp only [partialTransposeLeft_apply, Matrix.sum_apply, kroneckerMap_apply, transpose_apply]

theorem separable.sandwich (h₀ : separable ρ) (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) :
    separable ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) := by
  obtain ⟨ι, _, A, B, h, rfl⟩ := separable_iff.mp h₀
  simp only [Finset.mul_sum, Finset.sum_mul, conjTranspose_kronecker, ← mul_kronecker_mul]
  exact separable_sum fun i => separable_prod ((h i).1.mul_mul_conjTranspose_same U)
    ((h i).2.mul_mul_conjTranspose_same V)

open scoped Matrix.Norms.L2Operator in
/-- Remove a tensor product of local weights. Hermiticity of the weighted
product forces commutation, so the two inverse square roots can be applied
on opposite sides. No invertibility on the complement is needed. -/
theorem separable_of_weighted [DecidableEq X] [DecidableEq Y]
    {A : Matrix X X ℂ} {B : Matrix Y Y ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hρ : ρ.IsHermitian) (hs : (ha.supportProj ⊗ₖ hb.supportProj) * ρ = ρ)
    (hw : separable (ρ * (A ⊗ₖ B))) : separable ρ := by
  have hab := ha.kronecker hb
  have hc : Commute (A ⊗ₖ B) ρ := by
    have h := hw.psd.isHermitian.eq
    rw [conjTranspose_mul, hab.isHermitian.eq, hρ.eq] at h
    exact h
  have hd : Commute hab.supportInvSqrt ρ := by
    unfold PosSemidef.supportInvSqrt
    rw [← hab.isHermitian.cfc_eq]
    exact hc.cfc_real _
  have h := hw.sandwich ha.supportInvSqrt hb.supportInvSqrt
  rw [← ha.supportInvSqrt_kronecker hb, hab.supportInvSqrt_isHermitian.eq,
    ← Matrix.mul_assoc, hd.eq, Matrix.mul_assoc ρ, Matrix.mul_assoc ρ,
    hab.supportInvSqrt_mul_self_mul_supportInvSqrt] at h
  rw [← ha.supportProj_kronecker hb] at hs
  have hr := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul, hρ.eq, hab.supportProj_isHermitian.eq] at hr
  change separable (ρ * hab.supportProj) at h
  rwa [hr] at h

end TNLean.PEPS.RegularBoundary
