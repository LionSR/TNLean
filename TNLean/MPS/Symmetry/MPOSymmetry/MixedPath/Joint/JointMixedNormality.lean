/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.PhysicalSimilarity
public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.PhysicalTwistAnomaly
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedMPO
import QICLean.Algebra.Matrix.MatrixSingleSpan
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Normality of the common operators of the mixed path

The common operator of two normal operator tensors with exact actions on two block families is
normal: its words span the full matrix algebra on the sum of the two operator bond spaces. Words
that stay in one endpoint sector give the diagonal corners, and a word that passes once through a
crossing letter gives the off-diagonal corners. A similarity of the physical space preserves
normality.

One-site injectivity, as asserted in the source, fails for these operators; see
`docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1684–1692.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {d χ : ℕ}

theorem similarPhysical_similarPhysical_inv {R : Matrix (Fin d) (Fin d) ℂ} (hR : R⁻¹ * R = 1)
    (T : MPOTensor d χ) : similarPhysical R⁻¹ (similarPhysical R T) = T := by
  refine ext_physicalSlice fun β α ↦ ?_
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp ⟨⟨R, R⁻¹,
    mul_eq_one_comm.mp hR, hR⟩, rfl⟩
  rw [physicalSlice_similarPhysical, physicalSlice_similarPhysical, Matrix.nonsing_inv_nonsing_inv
    R hdet]
  simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hR, Matrix.one_mul]

/-- A similarity of the physical space preserves normality. -/
theorem isNormal_similarPhysical {R : Matrix (Fin d) (Fin d) ℂ} (hR : R⁻¹ * R = 1)
    {T : MPOTensor d χ} (hT : Kraus.IsNormal T) : Kraus.IsNormal (similarPhysical R T) := by
  refine MPSTensor.isNormal_of_forall_mem_span (fun p ↦ ?_) hT
  have h : T p = similarPhysical R⁻¹ (similarPhysical R T) p := by
    rw [similarPhysical_similarPhysical_inv hR]
  rw [h, similarPhysical_eq_sum]
  exact Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q))

end MPOTensor

namespace MPSTensor.MPOSymmetry

private def blockLeftLM (n m : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ where
  toFun M := Matrix.fromBlocks M 0 0 0
  map_add' _ _ := by ext u v; cases u <;> cases v <;> simp [Matrix.fromBlocks]
  map_smul' _ _ := by ext u v; cases u <;> cases v <;> simp [Matrix.fromBlocks]

private theorem blockLeft_single_mem_wordSpan {α β : Type} {n k m N : ℕ}
    {S : MPTensor α (Fin n)} {T : MPTensor β (Fin m)} (e : Fin n ⊕ Fin k ≃ Fin m)
    (h1 : ∀ p, ∃ q, (blockLeftLM n k (S p)).submatrix e.symm e.symm = T q)
    (hN : 0 < N) (hIN : Kraus.IsNBlkInjective S N) (a b : Fin n) :
    Matrix.single (e (.inl a)) (e (.inl b)) 1 ∈ Kraus.wordSpan T N := by
  let φ := (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp (blockLeftLM n k)
  choose q hq using h1; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hmul (A B) : φ (A * B) = φ A * φ B := by simp [φ, blockLeftLM, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have hw (l : ℕ) : ∀ w : Fin (l + 1) → α,
      φ (Kraus.evalWord S (List.ofFn w)) = Kraus.evalWord T (List.ofFn (q ∘ w)) := by
    induction l with
    | zero => intro w; simpa [φ, Matrix.reindex_apply] using hq (w 0)
    | succ l ih =>
      intro w; rw [show Kraus.evalWord T (List.ofFn (q ∘ w)) = T (q (w 0)) * Kraus.evalWord T
        (List.ofFn (q ∘ fun i ↦ w i.succ)) by rw [List.ofFn_succ, Kraus.evalWord_cons]; rfl,
        List.ofFn_succ, Kraus.evalWord_cons, hmul, ih (fun i ↦ w i.succ)]
      congr 1; simpa [φ, Matrix.reindex_apply] using hq (w 0)
  have hle : Kraus.wordSpan S (j + 1) ≤ (Kraus.wordSpan T (j + 1)).comap φ := Submodule.span_le.mpr
    <| by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨q ∘ w, (hw j w).symm⟩
  rw [show Matrix.single (e (.inl a)) (e (.inl b)) (1 : ℂ) = φ (Matrix.single a b 1) by
    ext u v; obtain ⟨u, rfl⟩ := e.surjective u; obtain ⟨v, rfl⟩ := e.surjective v
    cases u <;> cases v <;> simp [φ, blockLeftLM, Matrix.single_apply, Matrix.fromBlocks]]
  exact hle (hIN.symm ▸ Submodule.mem_top)

private theorem exists_jointCross_entry_ne_zero {D₀x D₀y D₁x D₁y χ₀ χ₁ m : ℕ}
    {V₀ : Fin m → Matrix (Fin D₀y) (Fin (χ₀ * D₀x)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁y) (Fin (χ₁ * D₁x)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀x)) (Fin D₀y) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁x)) (Fin D₁y) ℂ} (hD₀y : 0 < D₀y) (hD₁y : 0 < D₁y)
    (hm : 0 < m) (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1) (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0) : ∃ r s' α k β l,
      (∑ μ, W₀ μ (finProdFinEquiv (α, k)) r * V₁ μ s' (finProdFinEquiv (β, l))) ≠ 0 := by
  let E0 : Matrix (Fin D₀y) (Fin D₁y) ℂ := Matrix.single ⟨0, hD₀y⟩ ⟨0, hD₁y⟩ 1
  let B := ∑ μ, W₀ μ * E0 * V₁ μ
  have ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
    by_contra h; push Not at h
    have hr : V₀ ⟨0, hm⟩ * B * W₁ ⟨0, hm⟩ = E0 := by
      rw [Matrix.mul_sum, Matrix.sum_mul]; simp_rw [Matrix.mul_assoc]
      rw [Fintype.sum_eq_single ⟨0, hm⟩ fun μ hμ ↦ by simp [← Matrix.mul_assoc, horth₀ _ μ hμ.symm]]
      simp [← Matrix.mul_assoc, hret₀, hret₁]
    rw [show B = 0 from Matrix.ext h, Matrix.mul_zero, Matrix.zero_mul] at hr
    simpa [E0] using congrArg (fun X ↦ X ⟨0, hD₀y⟩ ⟨0, hD₁y⟩) hr
  obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨⟨0, hD₀y⟩, ⟨0, hD₁y⟩, α, k, β, l, by simpa [B, E0, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.single_apply, Finset.sum_mul, ite_and] using hab⟩

/-- **Normality of `jointMixedMPO` from endpoint normality.** Source: GLM23, Section 5. -/
theorem isNormal_jointMixedMPO_of_isNormal {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hM : ∃ x y, 0 < M x y)
    (hT₀ : Kraus.IsNormal T₀) (hT₁ : Kraus.IsNormal T₁) (hret₀ : ∀ x y μ, V₀ x y μ * W₀ x y μ = 1)
    (hret₁ : ∀ x y μ, V₁ x y μ * W₁ x y μ = 1)
    (horth₀ : ∀ x y μ ν, μ ≠ ν → V₀ x y μ * W₀ x y ν = 0)
    (horth₁ : ∀ x y μ ν, μ ≠ ν → V₁ x y μ * W₁ x y ν = 0) :
    Kraus.IsNormal (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) := by
  classical
  obtain ⟨L₀, hL₀, hI₀⟩ := hT₀; obtain ⟨L₁, hL₁, hI₁⟩ := hT₁; obtain ⟨x, y, hMxy⟩ := hM
  let L := max L₀ L₁; have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left L₀ L₁)
  have hL₀' := Kraus.isNBlkInjective_of_le hL₀ hI₀ (le_max_left L₀ L₁)
  have hL₁' := Kraus.isNBlkInjective_of_le hL₁ hI₁ (le_max_right L₀ L₁)
  let T := jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁
  let E := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)
  have h00 (N : ℕ) (hN : 0 < N) (hIN : Kraus.IsNBlkInjective T₀ N) (a b) :=
    blockLeft_single_mem_wordSpan (T := T) finSumFinEquiv (fun p ↦ ⟨(E (.inl p.1), E (.inl p.2)), by
      ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases i <;> cases j <;> simp [T, E, blockLeftLM, jointMixedMPOLetter]⟩) hN hIN a b
  have h11 (N : ℕ) (hN : 0 < N) (hIN : Kraus.IsNBlkInjective T₁ N) (a b) :
      Matrix.single (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inr b)) 1 ∈ Kraus.wordSpan T N :=
    blockLeft_single_mem_wordSpan (T := T) ((Equiv.sumComm _ _).trans finSumFinEquiv) (fun p ↦
      ⟨(E (.inr (.inr (.inr p.1))), E (.inr (.inr (.inr p.2)))), by
        ext i j; obtain ⟨i, rfl⟩ := ((Equiv.sumComm _ _).trans finSumFinEquiv).surjective i
        obtain ⟨j, rfl⟩ := ((Equiv.sumComm _ _).trans finSumFinEquiv).surjective j
        cases i <;> cases j <;> simp [T, E, blockLeftLM, jointMixedMPOLetter]⟩) hN hIN a b
  have hsand (p) {a u v b} (hne : T p u v ≠ 0) (ha : Matrix.single a u 1 ∈ Kraus.wordSpan T L)
      (hb : Matrix.single v b 1 ∈ Kraus.wordSpan T L) :
      Matrix.single a b 1 ∈ Kraus.wordSpan T (L + 1 + L) := by
    have hm : Matrix.single a u 1 * T p * Matrix.single v b 1 ∈ Kraus.wordSpan T (L + 1 + L) := by
      rw [Kraus.wordSpan_add, Kraus.wordSpan_add]; exact Submodule.mul_mem_mul
        (Submodule.mul_mem_mul ha (Kraus.wordSpan_one T ▸ Submodule.subset_span ⟨p, rfl⟩)) hb
    simpa [Matrix.single_mul_mul_single, Matrix.smul_single, hne] using
      (Kraus.wordSpan T (L + 1 + L)).smul_mem (T p u v)⁻¹ hm
  obtain ⟨r₀, s₁, α₀, k₀, β₁, l₁, h₀₁⟩ := exists_jointCross_entry_ne_zero
    (hD₀ y) (hD₁ y) hMxy (hret₀ x y) (hret₁ x y) (horth₀ x y)
  obtain ⟨r₁, s₀, α₁, k₁, β₀, l₀, h₁₀⟩ := exists_jointCross_entry_ne_zero
    (hD₁ y) (hD₀ y) hMxy (hret₁ x y) (hret₀ x y) (horth₁ x y)
  refine ⟨L + 1 + L, by omega, Submodule.eq_top_of_forall_single_mem _ fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a; obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rcases a with a | a <;> rcases b with b | b
  · exact h00 _ (by omega) (Kraus.isNBlkInjective_of_le hL hL₀' (by omega)) a b
  · exact hsand (E (.inr (.inl ⟨y, r₀, s₁⟩)), E (.inr (.inl ⟨x, k₀, l₁⟩)))
      (by simpa [T, E, jointMixedMPOLetter] using h₀₁) (h00 L hL hL₀' a α₀) (h11 L hL hL₁' β₁ b)
  · exact hsand (E (.inr (.inr (.inl ⟨y, r₁, s₀⟩))), E (.inr (.inr (.inl ⟨x, k₁, l₀⟩))))
      (by simpa [T, E, jointMixedMPOLetter] using h₁₀) (h11 L hL hL₁' a α₁) (h00 L hL hL₀' β₀ b)
  · exact h11 _ (by omega) (Kraus.isNBlkInjective_of_le hL hL₁' (by omega)) a b

end MPSTensor.MPOSymmetry
