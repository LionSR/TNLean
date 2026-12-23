/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.CanonicalForm.VirtualUnitaryGauge
import TNLean.MPS.Operator.Unitary.Simple
import TNLean.MPS.Operator.Periodic.BondSimilarity

/-!
# The fundamental theorem of matrix product unitaries at the level of letters

Two matrix product unitary tensors in canonical form II generate the same periodic operators at
every length at least two if and only if they have the same bond dimension and their letters are
unitarily conjugate. The "only if" direction is
`IsMPUCanonicalFormII.exists_unitary_virtual_gauge_of_mpo_eq`;
the "if" direction is the cyclicity of the trace, `MPOTensor.mpo_eq_of_conj`.

This file also records the pulling-through identities of a simple tensor: closing two double-layer
letters by the left witness collapses the first letter to its trace character, and symmetrically on
the right.

Sources: CPSV17, arXiv:1703.09188, Theorem `FundamentalMPU` (lines 624--648) and the remark that
$z$ is unitary because both tensors are in canonical form II; Sahinoglu, Shukla, Bi, Chen,
arXiv:1704.01943, Corollary 1 of section III (pulling through).
-/

open scoped Matrix
open Matrix

namespace MPOTensor

/-- Letterwise unitary conjugation across an equality of bond dimensions leaves every periodic
operator unchanged. -/
theorem mpo_eq_of_unitary_conj {α : Type*} {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hdim : D₁ = D₂) (z : Matrix.unitaryGroup (Fin D₂) ℂ)
    (hV : ∀ i j : α,
      V (i, j) = (z : Matrix (Fin D₂) (Fin D₂) ℂ) *
        (cast (congrArg (fun D ↦ MPTensor (α × α) (Fin D)) hdim) U) (i, j) *
        (z : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ) (N : ℕ) :
    mpo U N = mpo V N := by
  subst hdim
  have hzz : (z : Matrix (Fin D₁) (Fin D₁) ℂ) * (z : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp z.property
  have hzz' : (z : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ * (z : Matrix (Fin D₁) (Fin D₁) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp z.property
  have heval : ∀ (w v : List α), w.length = v.length →
      evalWord V w v = (z : Matrix (Fin D₁) (Fin D₁) ℂ) * evalWord U w v *
        (z : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ := by
    intro w
    induction w with
    | nil =>
      intro v hv
      cases v with
      | nil => simp [evalWord_nil, hzz]
      | cons _ _ => simp at hv
    | cons a as ih =>
      intro v hv
      cases v with
      | nil => simp at hv
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hv
        rw [evalWord_cons, evalWord_cons, ih bs hv, hV a b]
        calc
          ((z : Matrix _ _ ℂ) * U (a, b) * (z : Matrix _ _ ℂ)ᴴ) *
              ((z : Matrix _ _ ℂ) * evalWord U as bs * (z : Matrix _ _ ℂ)ᴴ) =
            (z : Matrix _ _ ℂ) * U (a, b) *
              ((z : Matrix _ _ ℂ)ᴴ * (z : Matrix _ _ ℂ)) *
              evalWord U as bs * (z : Matrix _ _ ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
          _ = (z : Matrix _ _ ℂ) * (U (a, b) * evalWord U as bs) *
              (z : Matrix _ _ ℂ)ᴴ := by
            rw [hzz', Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  ext σ τ
  simp only [mpo_apply, mpoMatrixEntry]
  rw [heval (List.ofFn σ) (List.ofFn τ) (by simp), Matrix.trace_mul_cycle, hzz', Matrix.one_mul]

/-- **Fundamental theorem of matrix product unitaries, letters.** Two tensors in canonical form II
generate the same periodic operators at every length at least two if and only if they have the
same bond dimension and their letters are related by a unitary conjugation of the bond space.

Source: CPSV17, arXiv:1703.09188, Theorem `FundamentalMPU` (lines 624--648) together with the
remark (lines 647--648) that `z` is unitary because both tensors are in canonical form II. The
source prints no letter-level equivalence; this statement is the design choice recorded in the
milestone proposal (MA.tex, Remark on what the source states). -/
theorem IsMPUCanonicalFormII.mpo_eq_iff_exists_unitary_conj
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V) :
    (∀ N : ℕ, 1 < N → mpo U N = mpo V N) ↔
      ∃ hdim : D₁ = D₂, ∃ z : Matrix.unitaryGroup (Fin D₂) ℂ,
        ∀ i j : α,
          V (i, j) = (z : Matrix (Fin D₂) (Fin D₂) ℂ) *
            (cast (congrArg (fun D ↦ MPTensor (α × α) (Fin D)) hdim) U) (i, j) *
            (z : Matrix (Fin D₂) (Fin D₂) ℂ)ᴴ := by
  constructor
  · exact fun hEq => hU.exists_unitary_virtual_gauge_of_mpo_eq hV hEq
  · rintro ⟨hdim, z, hz⟩ N _
    exact mpo_eq_of_unitary_conj hdim z hz N

/-- **Pulling through.** For any pair of simplicity witnesses `a, b` of a tensor, closing two
double-layer letters on the left by `a` gives the trace character of the first letter times the
second letter closed by `a`; symmetrically on the right.

Source: Sahinoglu, Shukla, Bi, Chen, arXiv:1704.01943, Corollary 1 (pulling through), from the
separation and isometry equations, which are the simplicity identities of CPSV17. -/
theorem pulling_through_of_simple_witnesses {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)}
    {a b : Fin (D * D) → ℂ}
    (h1 : ∀ i j : α, a ⬝ᵥ (doubleLayerTensor U (i, j) *ᵥ b) = if i = j then 1 else 0)
    (h2 : ∀ i j k l : α,
      doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l) =
        doubleLayerTensor U (i, j) * vecMulVec b a * doubleLayerTensor U (k, l)) :
    (∀ i j k l : α,
      a ᵥ* (doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l)) =
        if i = j then a ᵥ* doubleLayerTensor U (k, l) else 0) ∧
    (∀ i j k l : α,
      (doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l)) *ᵥ b =
        if k = l then doubleLayerTensor U (i, j) *ᵥ b else 0) := by
  refine ⟨?_, ?_⟩
  · intro i j k l
    rw [h2 i j k l, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMulVec,
      ← Matrix.dotProduct_mulVec, h1 i j]
    split_ifs <;> simp
  · intro i j k l
    rw [h2 i j k l, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec,
      h1 k l]
    split_ifs <;> simp

/-- **Pulling through** for a simple tensor: there are witnesses `a, b` with the normalization
identity and both pulling-through identities (`pulling_through_of_simple_witnesses` applied to
any witnesses of simplicity). -/
theorem IsMPUSimple.exists_pulling_through {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)} (h : IsMPUSimple U) :
    ∃ a b : Fin (D * D) → ℂ,
      (∀ i j : α, a ⬝ᵥ (doubleLayerTensor U (i, j) *ᵥ b) = if i = j then 1 else 0) ∧
      (∀ i j k l : α,
        a ᵥ* (doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l)) =
          if i = j then a ᵥ* doubleLayerTensor U (k, l) else 0) ∧
      (∀ i j k l : α,
        (doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l)) *ᵥ b =
          if k = l then doubleLayerTensor U (i, j) *ᵥ b else 0) := by
  obtain ⟨a, b, h1, h2⟩ := h
  exact ⟨a, b, h1, (pulling_through_of_simple_witnesses h1 h2).1,
    (pulling_through_of_simple_witnesses h1 h2).2⟩

end MPOTensor
