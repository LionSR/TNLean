/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointBlockActionGram

/-!
# Weighted multi-block slice-adjoint reciprocity matrices

Constructs the weighted reciprocity intertwiner
`weightedSliceAdjointM U W V' y x = √(D x / D y) • blockSliceAdjointM Uᴴ W V' y x` under
`IsBlockScalarPhysicalGram`, without assuming equal block bond dimensions (`D x = D y`):

* `weightedSliceAdjointM_frob`: proves the exact weighted Frobenius reciprocity identity with block
  weights `w x = (D x : ℝ)`.
* `weightedSliceAdjointM_conjTranspose_mul` and `weightedSliceAdjointM_mul_conjTranspose`: proves
  two-sided unitarity (`Mᴴ * M = 1`, `M * Mᴴ = 1`), obtaining the row isometry by transpose
  symmetry `weightedSliceAdjointM Uᵀ W' V x y = (weightedSliceAdjointM U W V' y x)ᵀ`.
* `card_action_dual_eq_of_blockScalarGram`: deduces `M y x = M' x y` automatically from two-sided
  unitarity.

## References
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 (`REsubmission.tex`,
  lines 1600--1631 and 1708--1724).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPOTensor (physicalAdjointTensor actTensor)

noncomputable section

namespace MPSTensor.MPOSymmetry

section WeightedSliceAdjoint

variable {d s χ χ' : ℕ} {D : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ}

/-- Weighted multi-block slice-adjoint reciprocity matrix
`√(D x / D y) • blockSliceAdjointM Uᴴ W V' y x`. Source: GLM23, Section 5. -/
def weightedSliceAdjointM (U : Matrix (Fin χ) (Fin χ') ℂ)
    (W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ)
    (V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ) (y x : Fin s) :
    Matrix (Fin (M y x)) (Fin (M' x y)) ℂ :=
  ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) • blockSliceAdjointM Uᴴ W V' y x

private theorem sum_pull2' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  simp_rw [show ∀ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, f a b c from fun _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

private theorem sum_pull3' {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  simp_rw [show ∀ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, f a b c d
    from fun a ↦ sum_pull2' (f a)]
  exact Finset.sum_comm

private theorem blockSliceAdjoint_sum_eq_of_blockScalarGram
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)) :
    ∑ μ : Fin (M y x),
        star (W y x μ (finProdFinEquiv (α, k)) u) * star (V y x μ v (finProdFinEquiv (β, l))) =
      (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) * ∑ ν : Fin (M' x y),
        (∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β) := by
  have hLHS :
      ∑ j : Fin d, star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
          A x j u v =
        (γ x : ℂ) * ∑ μ : Fin (M y x),
          star (W y x μ (finProdFinEquiv (α, k)) u) *
            star (V y x μ v (finProdFinEquiv (β, l))) := by
    have hstep (j : Fin d) :
        star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) * A x j u v =
          ∑ z : Fin s, ∑ μ : Fin (M y z), ∑ r : Fin (D z), ∑ s' : Fin (D z),
            (star (W y z μ (finProdFinEquiv (α, k)) r) *
              star (V y z μ s' (finProdFinEquiv (β, l)))) * (star (A z j r s') * A x j u v) := by
      have hj := congrFun (congrFun ((h y).letter j) (finProdFinEquiv (α, k)))
        (finProdFinEquiv (β, l))
      simp only [Matrix.sum_apply, Fintype.sum_sigma, Matrix.mul_apply, Finset.sum_mul] at hj
      rw [hj, star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm, star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_mul']; ring
    simp_rw [hstep]; rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      have hpush (r : Fin (D x)) :
          ∑ j : Fin d, ∑ s' : Fin (D x),
              (star (W y x μ (finProdFinEquiv (α, k)) r) *
                star (V y x μ s' (finProdFinEquiv (β, l)))) * (star (A x j r s') * A x j u v) =
            ∑ s' : Fin (D x), (star (W y x μ (finProdFinEquiv (α, k)) r) *
                star (V y x μ s' (finProdFinEquiv (β, l)))) *
                  (∑ j : Fin d, star (A x j r s') * A x j u v) :=
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      simp only [hpush, hGram.2 x x, ↓reduceDIte, mul_ite, mul_zero]
      rw [Finset.sum_eq_single u (fun _ _ hru ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hru])
        (by simp), Finset.sum_eq_single v (fun _ _ hsv ↦ by simp [hsv]) (by simp)]
      simp [mul_comm]
    · intro z _ hzx
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [← Finset.mul_sum, hGram.2 z x, dite_eq_right hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ _)).elim
  have hRHS :
      ∑ j : Fin d, star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
          A x j u v =
        (γ y : ℂ) * ∑ ν : Fin (M' x y),
          (∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β) := by
    have hact' (i : Fin d) (α' β' : Fin χ') :
        ∑ j : Fin d, T' (i, j) α' β' * A x j u v =
          ∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
            W' x w ν (finProdFinEquiv (α', u)) a * A w i a b *
              V' x w ν b (finProdFinEquiv (β', v)) := by
      have hi := congrFun (congrFun ((h' x).letter i) (finProdFinEquiv (α', u)))
        (finProdFinEquiv (β', v))
      have hl : actTensor T' (A x) i (finProdFinEquiv (α', u)) (finProdFinEquiv (β', v)) =
          ∑ j : Fin d, T' (i, j) α' β' * A x j u v := by
        simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
      rw [hl] at hi
      simp only [Matrix.sum_apply, Fintype.sum_sigma, Matrix.mul_apply, Finset.sum_mul] at hi
      exact hi.trans <|
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    calc ∑ j : Fin d,
            star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) * A x j u v
        = ∑ j : Fin d, ∑ i : Fin d,
            star (A y i k l) * (physicalAdjointTensor T (i, j) α β * A x j u v) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hact : actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l)) =
              ∑ i : Fin d, T (j, i) α β * A y i k l := by
            simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
          rw [hact, star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [star_mul', MPOTensor.physicalAdjointTensor_apply]; ring
      _ = ∑ i : Fin d, ∑ α' : Fin χ', ∑ β' : Fin χ',
            star (A y i k l) * U α α' * (∑ j : Fin d, T' (i, j) α' β' * A x j u v) * Uᴴ β' β := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hstep (j : Fin d) :
              star (A y i k l) * (physicalAdjointTensor T (i, j) α β * A x j u v) =
                ∑ α' : Fin χ', ∑ β' : Fin χ',
                  star (A y i k l) * U α α' * (T' (i, j) α' β' * A x j u v) * Uᴴ β' β := by
            have hTij := congrFun (congrFun (hT i j) α) β
            simp only [Matrix.mul_apply, Finset.sum_mul] at hTij
            rw [hTij, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hstep]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ α' : Fin χ', ∑ β' : Fin χ', ∑ w : Fin s, ∑ ν : Fin (M' x w),
            ∑ a : Fin (D w), ∑ b : Fin (D w),
              U α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                V' x w ν b (finProdFinEquiv (β', v)) * Uᴴ β' β *
                  (∑ i : Fin d, star (A y i k l) * A w i a b) := by
          simp_rw [hact']; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ ↦ ?_
          have hpull (i : Fin d) :
              star (A y i k l) * U α α' *
                (∑ w, ∑ ν, ∑ a, ∑ b, W' x w ν (finProdFinEquiv (α', u)) a * A w i a b *
                  V' x w ν b (finProdFinEquiv (β', v))) * Uᴴ β' β =
              ∑ w, ∑ ν, ∑ a, ∑ b, U α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                V' x w ν b (finProdFinEquiv (β', v)) * Uᴴ β' β *
                  (star (A y i k l) * A w i a b) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hpull]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = (γ y : ℂ) * ∑ ν : Fin (M' x y),
            (∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
              (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β) := by
          have hcol (α' β' : Fin χ') :
              ∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
                  U α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                    V' x w ν b (finProdFinEquiv (β', v)) * Uᴴ β' β *
                      (∑ i : Fin d, star (A y i k l) * A w i a b) =
                ∑ ν : Fin (M' x y), (γ y : ℂ) *
                  ((U α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
                    (V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β)) := by
            rw [Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun ν _ ↦ ?_
              simp only [hGram.2 y y, ↓reduceDIte, mul_ite, mul_zero]
              rw [Finset.sum_eq_single k (fun _ _ hak ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [Ne.symm hak]) (by simp),
                Finset.sum_eq_single l (fun _ _ hbl ↦ by simp [Ne.symm hbl]) (by simp)]
              simp; ring
            · intro w _ hwy
              refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ ?_
              rw [hGram.2 y w, dite_eq_right (Ne.symm hwy), mul_zero]
            · intro hy; exact (hy (Finset.mem_univ _)).elim
          simp_rw [hcol]; rw [sum_pull2', Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  have hEq := hLHS.symm.trans hRHS
  by_cases hM : 0 < M y x ∨ 0 < M' x y
  · have hγD : γ x * (D x : ℝ) = γ y * (D y : ℝ) := by
      rcases hM with hm | hm'
      · exact (actionGram_and_complete_of_blockScalarGram hD hGram hT_col h).1 y x hm
      · exact ((actionGram_and_complete_of_blockScalarGram hD hGram hT'_col h').1 x y hm').symm
    have hratio : (γ y : ℂ) = (γ x : ℂ) * (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) := by
      have h1 : γ y = γ x * ((D x : ℝ) / (D y : ℝ)) := by
        have hDy : (D y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD y).ne'
        field_simp [hDy]; linarith
      exact_mod_cast h1
    rw [hratio, mul_assoc] at hEq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hGram.1 x).ne') hEq
  · push Not at hM
    rw [← (finCongr (Nat.eq_zero_of_le_zero hM.1)).symm.sum_comp,
      ← (finCongr (Nat.eq_zero_of_le_zero hM.2)).symm.sum_comp]; simp

private theorem block_biorthogonal_trace_star' {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T : MPOTensor d χ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (y x : Fin s) (μ₁ μ₂ : Fin (M y x)) :
    ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
        star (V y x μ₁ v (finProdFinEquiv (β, l))) * star (W y x μ₂ (finProdFinEquiv (β, l)) v) =
      if μ₁ = μ₂ then (D x : ℂ) else 0 := by
  have hVW (v : Fin (D x)) :
      ∑ β : Fin χ, ∑ l : Fin (D y),
          star (V y x μ₁ v (finProdFinEquiv (β, l))) * star (W y x μ₂ (finProdFinEquiv (β, l)) v) =
        if μ₁ = μ₂ then 1 else 0 := by
    have hmul : (V y x μ₁ * W y x μ₂) v v = if μ₁ = μ₂ then 1 else 0 := by
      by_cases hμ : μ₁ = μ₂
      · subst hμ; simp [(h y).retract ⟨x, μ₁⟩]
      · simp [hμ, (h y).orthogonal ⟨x, μ₁⟩ ⟨x, μ₂⟩ (fun hq ↦ hμ (by simpa using hq))]
    have hs := congrArg star hmul
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, star_sum] at hs
    simp_rw [star_sum, star_mul'] at hs
    simpa only [apply_ite star, star_one, star_zero] using hs
  simp_rw [hVW]; by_cases hμ : μ₁ = μ₂ <;> simp [hμ]

/-- **Weighted Frobenius reciprocity identity for `weightedSliceAdjointM`:** holds with block
weights `w x = (D x : ℝ)` without assuming equal bond dimensions `D x = D y`.
Source: GLM23, Section 5. -/
theorem weightedSliceAdjointM_frob (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (μ₀ : Fin (M y x)) (α : Fin χ) (r' : Fin (D y)) (k : Fin (D x)) :
    star (W y x μ₀ (finProdFinEquiv (α, r')) k) =
      ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) *
        ∑ ν : Fin (M' x y), weightedSliceAdjointM U W V' y x μ₀ ν *
          ∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', k)) r' := by
  have hDxne : (D x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD x).ne'
  have hsq : ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) = (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  calc star (W y x μ₀ (finProdFinEquiv (α, r')) k)
      = (D x : ℂ)⁻¹ * ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
          (∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, r')) k) *
            star (V y x μ v (finProdFinEquiv (β, l)))) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) := by
        symm
        simp_rw [show ∀ v β l, (∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, r')) k) *
            star (V y x μ v (finProdFinEquiv (β, l)))) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) =
          ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, r')) k) *
            (star (V y x μ v (finProdFinEquiv (β, l))) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v)) from fun _ _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [sum_pull3']
        simp_rw [← Finset.mul_sum, block_biorthogonal_trace_star' h y x, mul_ite, mul_zero]
        rw [Finset.sum_eq_single μ₀ (fun _ _ hμ ↦ by simp [hμ]) (by simp)]
        simp only [↓reduceIte, mul_comm (D x : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hDxne, mul_one]
    _ = (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) * ∑ ν : Fin (M' x y),
          blockSliceAdjointM Uᴴ W V' y x μ₀ ν *
            ∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', k)) r' := by
        simp_rw [blockSliceAdjoint_sum_eq_of_blockScalarGram hD hGram hT_col hT'_col hT h h' y x]
        have h1 (v : Fin (D x)) (β : Fin χ) (l : Fin (D y)) :
            (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
                (∑ ν : Fin (M' x y),
                  (∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', k)) r') *
                    (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β)) *
                star (W y x μ₀ (finProdFinEquiv (β, l)) v) =
              (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
                ∑ ν : Fin (M' x y),
                  (∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', k)) r') *
                    (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * Uᴴ β' β *
                      star (W y x μ₀ (finProdFinEquiv (β, l)) v)) := by
          rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        simp_rw [h1, ← Finset.mul_sum]; rw [mul_left_comm]; congr 1
        rw [sum_pull3', Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [blockSliceAdjointM, mul_assoc]; congr 1
        simp_rw [← Finset.mul_sum]; rw [mul_comm]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_pull2']; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) *
          ∑ ν : Fin (M' x y), weightedSliceAdjointM U W V' y x μ₀ ν *
            ∑ α' : Fin χ', U α α' * W' x y ν (finProdFinEquiv (α', k)) r' := by
        simp only [weightedSliceAdjointM, Matrix.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, ← mul_assoc, hsq]

private theorem sum6_factor {α₁ α₂ α₃ β₁ β₂ β₃ ρ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype ρ]
    (F : ρ → α₁ → α₂ → α₃ → ℂ) (G : ρ → β₁ → β₂ → β₃ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, ∑ r, F r a₁ a₂ a₃ * G r b₁ b₂ b₃) =
      ∑ r, (∑ a₁, ∑ a₂, ∑ a₃, F r a₁ a₂ a₃) * (∑ b₁, ∑ b₂, ∑ b₃, G r b₁ b₂ b₃) := by
  have h1 (a₁ a₂ a₃ b₁ b₂) :
      (∑ b₃, ∑ r, F r a₁ a₂ a₃ * G r b₁ b₂ b₃) =
        ∑ r, ∑ b₃, F r a₁ a₂ a₃ * G r b₁ b₂ b₃ := Finset.sum_comm
  simp_rw [h1]
  have h2 (a₁ a₂ a₃) := sum_pull2' (fun b₁ b₂ r ↦ ∑ b₃, F r a₁ a₂ a₃ * G r b₁ b₂ b₃)
  simp_rw [h2]; rw [sum_pull3']
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- **Column isometry
`(weightedSliceAdjointM U W V' y x)ᴴ * weightedSliceAdjointM U W V' y x = 1`.**
Source: GLM23, Section 5. -/
theorem weightedSliceAdjointM_conjTranspose_mul (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ} (hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) :
    (weightedSliceAdjointM U W V' y x)ᴴ * weightedSliceAdjointM U W V' y x = 1 := by
  ext σ τ
  have hDx : (D x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD x).ne'
  have hDy : (D y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD y).ne'
  set sr : ℂ := ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) with hsr_def
  have hsq : sr * sr = (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) := by
    rw [hsr_def, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hU_entry (γ' δ' : Fin χ') : ∑ β : Fin χ, Uᴴ γ' β * U β δ' = if γ' = δ' then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU_hmul γ') δ'
  have hC (ρ₁ ρ₂ : Fin (M' x y)) :
      ∑ β : Fin χ, ∑ l : Fin (D y), ∑ v : Fin (D x),
          (∑ β' : Fin χ', V' x y ρ₁ l (finProdFinEquiv (β', v)) * Uᴴ β' β) *
            (∑ γ' : Fin χ', U β γ' * W' x y ρ₂ (finProdFinEquiv (γ', v)) l) =
        if ρ₁ = ρ₂ then (D y : ℂ) else 0 := by
    have hb (β l v) :
        (∑ β', V' x y ρ₁ l (finProdFinEquiv (β', v)) * Uᴴ β' β) *
            (∑ γ', U β γ' * W' x y ρ₂ (finProdFinEquiv (γ', v)) l) =
          ∑ β', ∑ γ', V' x y ρ₁ l (finProdFinEquiv (β', v)) * (Uᴴ β' β * U β γ') *
            W' x y ρ₂ (finProdFinEquiv (γ', v)) l := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hb]; rw [Finset.sum_comm]
    have hVW' (l : Fin (D y)) :
        ∑ β, ∑ v, ∑ β', ∑ γ', V' x y ρ₁ l (finProdFinEquiv (β', v)) * (Uᴴ β' β * U β γ') *
            W' x y ρ₂ (finProdFinEquiv (γ', v)) l = if ρ₁ = ρ₂ then 1 else 0 := by
      rw [Finset.sum_comm]
      have hstep (v : Fin (D x)) :
          ∑ β, ∑ β', ∑ γ', V' x y ρ₁ l (finProdFinEquiv (β', v)) * (Uᴴ β' β * U β γ') *
              W' x y ρ₂ (finProdFinEquiv (γ', v)) l =
            ∑ β', V' x y ρ₁ l (finProdFinEquiv (β', v)) *
              W' x y ρ₂ (finProdFinEquiv (β', v)) l := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [Finset.sum_comm]
        have h2 (γ' : Fin χ') :
            ∑ β, V' x y ρ₁ l (finProdFinEquiv (β', v)) * (Uᴴ β' β * U β γ') *
                W' x y ρ₂ (finProdFinEquiv (γ', v)) l =
              V' x y ρ₁ l (finProdFinEquiv (β', v)) * (if β' = γ' then 1 else 0) *
                W' x y ρ₂ (finProdFinEquiv (γ', v)) l := by
          rw [← hU_entry β' γ', Finset.mul_sum, Finset.sum_mul]
        simp_rw [h2]; rw [Finset.sum_eq_single β' (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
        simp
      simp_rw [hstep]; rw [Finset.sum_comm]
      have hm : (V' x y ρ₁ * W' x y ρ₂) l l = if ρ₁ = ρ₂ then 1 else 0 := by
        by_cases hρ : ρ₁ = ρ₂
        · subst hρ; simp [(h' x).retract ⟨y, ρ₁⟩]
        · simp [hρ, (h' x).orthogonal ⟨y, ρ₁⟩ ⟨y, ρ₂⟩ (fun hq ↦ hρ (by simpa using hq))]
      simpa only [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] using hm
    simp_rw [hVW']; by_cases hρ : ρ₁ = ρ₂ <;> simp [hρ]
  set P₁ : Fin χ → Fin (D y) → Fin (D x) → ℂ :=
    fun α k u ↦ ∑ α' : Fin χ', U α α' * W' x y σ (finProdFinEquiv (α', u)) k
  set P₂ : Fin χ → Fin (D y) → Fin (D x) → ℂ :=
    fun β l v ↦ ∑ β' : Fin χ', V' x y τ l (finProdFinEquiv (β', v)) * Uᴴ β' β
  set Q₁ : Fin (M' x y) → Fin χ → Fin (D y) → Fin (D x) → ℂ :=
    fun ρ α k u ↦ ∑ β' : Fin χ', V' x y ρ k (finProdFinEquiv (β', u)) * Uᴴ β' α
  set Q₂ : Fin (M' x y) → Fin χ → Fin (D y) → Fin (D x) → ℂ :=
    fun ρ β l v ↦ ∑ γ' : Fin χ', U β γ' * W' x y ρ (finProdFinEquiv (γ', v)) l
  have hstar (μ : Fin (M y x)) :
      (weightedSliceAdjointM U W V' y x)ᴴ σ μ =
        sr * (D x : ℂ)⁻¹ *
          ∑ α, ∑ k, ∑ u, P₁ α k u * star (V y x μ u (finProdFinEquiv (α, k))) := by
    have h1 : (weightedSliceAdjointM U W V' y x)ᴴ σ μ =
        sr * (D x : ℂ)⁻¹ * ∑ α, ∑ α', ∑ k, ∑ u,
          (U α α' * W' x y σ (finProdFinEquiv (α', u)) k) *
            star (V y x μ u (finProdFinEquiv (α, k))) := by
      simp only [Matrix.conjTranspose_apply, weightedSliceAdjointM, blockSliceAdjointM,
        Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum,
        Complex.conj_ofReal, hsr_def]
      rw [mul_assoc]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_))
      rw [hIso y x μ, hIso' x y σ]
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_conj]; ring
    rw [h1]; refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
  have hright (μ : Fin (M y x)) :
      weightedSliceAdjointM U W V' y x μ τ =
        sr * (D x : ℂ)⁻¹ *
          ∑ β, ∑ l, ∑ v, P₂ β l v * star (W y x μ (finProdFinEquiv (β, l)) v) := by
    simp only [weightedSliceAdjointM, blockSliceAdjointM, Matrix.smul_apply, smul_eq_mul, hsr_def]
    rw [← mul_assoc]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
  have hfac : (sr * (D x : ℂ)⁻¹) * (sr * (D x : ℂ)⁻¹) * (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) =
      ((D y : ℂ) * (D y : ℂ))⁻¹ := by
    have h1 : (sr * (D x : ℂ)⁻¹) * (sr * (D x : ℂ)⁻¹) =
        (sr * sr) * ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹) := by ring
    rw [h1, hsq, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp [hDx, hDy]
  rw [Matrix.mul_apply]
  have hM1 : (∑ μ : Fin (M y x), (weightedSliceAdjointM U W V' y x)ᴴ σ μ *
        weightedSliceAdjointM U W V' y x μ τ) =
      (sr * (D x : ℂ)⁻¹) * (sr * (D x : ℂ)⁻¹) *
        ∑ α, ∑ k, ∑ u, ∑ β, ∑ l, ∑ v, P₁ α k u * P₂ β l v *
          ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (β, l)) v) *
            star (V y x μ u (finProdFinEquiv (α, k))) := by
    have hstep (μ : Fin (M y x)) :
        (weightedSliceAdjointM U W V' y x)ᴴ σ μ * weightedSliceAdjointM U W V' y x μ τ =
          (sr * (D x : ℂ)⁻¹) * (sr * (D x : ℂ)⁻¹) *
            ∑ α, ∑ k, ∑ u, ∑ β, ∑ l, ∑ v, P₁ α k u * P₂ β l v *
              (star (W y x μ (finProdFinEquiv (β, l)) v) *
                star (V y x μ u (finProdFinEquiv (α, k)))) := by
      rw [hstar μ, hright μ, show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by
        intros; ring]
      congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  have hM2 : (∑ α, ∑ k, ∑ u, ∑ β, ∑ l, ∑ v, P₁ α k u * P₂ β l v *
        ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (β, l)) v) *
          star (V y x μ u (finProdFinEquiv (α, k)))) =
      (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) * ∑ ρ : Fin (M' x y),
        (∑ α, ∑ k, ∑ u, Q₁ ρ α k u * P₁ α k u) * (∑ β, ∑ l, ∑ v, P₂ β l v * Q₂ ρ β l v) := by
    have hinner (α k u β l v) :
        P₁ α k u * P₂ β l v *
          ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (β, l)) v) *
            star (V y x μ u (finProdFinEquiv (α, k))) =
          (((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
            ∑ ρ : Fin (M' x y), (Q₁ ρ α k u * P₁ α k u) * (P₂ β l v * Q₂ ρ β l v) := by
      rw [blockSliceAdjoint_sum_eq_of_blockScalarGram hD hGram hT_col hT'_col hT h h' y x β α l k
        v u]
      change P₁ α k u * P₂ β l v * ((((D x : ℝ) / (D y : ℝ) : ℝ) : ℂ) *
          ∑ ρ : Fin (M' x y), Q₂ ρ β l v * Q₁ ρ α k u) = _
      rw [mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner, ← Finset.mul_sum]; congr 1
    exact sum6_factor (fun ρ α k u ↦ Q₁ ρ α k u * P₁ α k u) (fun ρ β l v ↦ P₂ β l v * Q₂ ρ β l v)
  rw [hM1, hM2, ← mul_assoc, hfac]
  simp_rw [show ∀ ρ, ∑ α, ∑ k, ∑ u, Q₁ ρ α k u * P₁ α k u = if ρ = σ then (D y : ℂ) else 0
      from fun ρ ↦ hC ρ σ,
    show ∀ ρ, ∑ β, ∑ l, ∑ v, P₂ β l v * Q₂ ρ β l v = if τ = ρ then (D y : ℂ) else 0
      from fun ρ ↦ hC τ ρ, Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ; rw [Finset.sum_eq_single σ (fun _ _ hρ ↦ by simp [hρ]) (by simp)]
    simp only [↓reduceIte, inv_mul_cancel₀ (mul_ne_zero hDy hDy)]
  · rw [Finset.sum_eq_zero fun ρ _ ↦ by
      by_cases h1 : ρ = σ; · subst h1; simp [Ne.symm hστ]
      · simp [h1], mul_zero, ite_eq_right hστ]

/-- **Row isometry `weightedSliceAdjointM U W V' y x * (weightedSliceAdjointM U W V' y x)ᴴ = 1`**,
obtained by transpose symmetry
(`weightedSliceAdjointM Uᵀ W' V x y = (weightedSliceAdjointM U W V' y x)ᵀ`).
Source: GLM23, Section 5. -/
theorem weightedSliceAdjointM_mul_conjTranspose (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ} (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) :
    weightedSliceAdjointM U W V' y x * (weightedSliceAdjointM U W V' y x)ᴴ = 1 := by
  have hUT_hmul : (Uᵀ)ᴴ * Uᵀ = 1 := by
    rw [show (Uᵀ)ᴴ = U.map (starRingEnd ℂ) from rfl, show U.map (starRingEnd ℂ) = Uᴴᵀ from rfl,
      ← Matrix.transpose_mul, hU_mul, Matrix.transpose_one]
  have hT' : ∀ i j, physicalAdjointTensor T' (i, j) = Uᵀ * T (i, j) * (Uᵀ)ᴴ := fun i j ↦ by
    have h1 : T' (j, i) = Uᴴ * physicalAdjointTensor T (j, i) * U := by
      calc T' (j, i) = 1 * T' (j, i) * 1 := by simp
        _ = (Uᴴ * U) * T' (j, i) * (Uᴴ * U) := by rw [hU_hmul]
        _ = Uᴴ * (U * T' (j, i) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * physicalAdjointTensor T (j, i) * U := by rw [hT j i]
    have h2 : (T' (j, i)).map (starRingEnd ℂ) = Uᵀ * T (i, j) * (Uᵀ)ᴴ := by
      have hm := congrArg (Matrix.map · (starRingEnd ℂ)) h1
      rw [Matrix.map_mul, Matrix.map_mul] at hm
      have hP : (physicalAdjointTensor T (j, i)).map (starRingEnd ℂ) = T (i, j) := by
        ext u v; simp [MPOTensor.physicalAdjointTensor_apply]
      simpa only [hP, show Uᴴ.map (starRingEnd ℂ) = Uᵀ by ext; simp,
        show U.map (starRingEnd ℂ) = (Uᵀ)ᴴ from rfl] using hm
    exact (Matrix.ext fun u v ↦ by simp [MPOTensor.physicalAdjointTensor_apply]).trans h2
  have hDualIso := weightedSliceAdjointM_conjTranspose_mul hD hGram hT'_col hT_col hUT_hmul hT'
    h' h hIso' hIso x y
  have hTrEq : weightedSliceAdjointM Uᵀ W' V x y = (weightedSliceAdjointM U W V' y x)ᵀ := by
    ext ν μ
    simp only [weightedSliceAdjointM, blockSliceAdjointM, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    have hcoeff : ((Real.sqrt ((D y : ℝ) / (D x : ℝ)) : ℝ) : ℂ) * (D y : ℂ)⁻¹ =
        ((Real.sqrt ((D x : ℝ) / (D y : ℝ)) : ℝ) : ℂ) * (D x : ℂ)⁻¹ := by
      have hDx : (0 : ℝ) < D x := Nat.cast_pos.mpr (hD x)
      have hDy : (0 : ℝ) < D y := Nat.cast_pos.mpr (hD y)
      have hR : Real.sqrt ((D y : ℝ) / (D x : ℝ)) * (D y : ℝ)⁻¹ =
          Real.sqrt ((D x : ℝ) / (D y : ℝ)) * (D x : ℝ)⁻¹ := by
        rw [Real.sqrt_div hDy.le, Real.sqrt_div hDx.le]
        have hsx := (Real.sqrt_pos.mpr hDx).ne'; have hsy := (Real.sqrt_pos.mpr hDy).ne'
        have h1 : Real.sqrt (D y : ℝ) * (D y : ℝ)⁻¹ = (Real.sqrt (D y : ℝ))⁻¹ :=
          mul_right_cancel₀ hsy <| by
            rw [inv_mul_cancel₀ hsy, mul_right_comm, Real.mul_self_sqrt hDy.le,
              mul_inv_cancel₀ hDy.ne']
        have h2 : Real.sqrt (D x : ℝ) * (D x : ℝ)⁻¹ = (Real.sqrt (D x : ℝ))⁻¹ :=
          mul_right_cancel₀ hsx <| by
            rw [inv_mul_cancel₀ hsx, mul_right_comm, Real.mul_self_sqrt hDx.le,
              mul_inv_cancel₀ hDx.ne']
        calc Real.sqrt (D y : ℝ) / Real.sqrt (D x : ℝ) * (D y : ℝ)⁻¹
            = (Real.sqrt (D y : ℝ) * (D y : ℝ)⁻¹) / Real.sqrt (D x : ℝ) := by ring
          _ = (Real.sqrt (D y : ℝ))⁻¹ / Real.sqrt (D x : ℝ) := by rw [h1]
          _ = (Real.sqrt (D x : ℝ))⁻¹ / Real.sqrt (D y : ℝ) := by field_simp [hsx, hsy]
          _ = (Real.sqrt (D x : ℝ) * (D x : ℝ)⁻¹) / Real.sqrt (D y : ℝ) := by rw [h2]
          _ = Real.sqrt (D x : ℝ) / Real.sqrt (D y : ℝ) * (D x : ℝ)⁻¹ := by ring
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
        congrArg Complex.ofReal hR
    rw [hcoeff]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hIso y x μ, hIso' x y ν]
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]; ring
  rw [hTrEq] at hDualIso
  have ht := congrArg Matrix.transpose hDualIso
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
  simpa only [show (weightedSliceAdjointM U W V' y x)ᵀᴴᵀ = (weightedSliceAdjointM U W V' y x)ᴴ by
    ext; simp] using ht

/-- Automatic multiplicity duality `M y x = M' x y` from two-sided unitarity of
`weightedSliceAdjointM`. Source: GLM23, Section 5. -/
theorem card_action_dual_eq_of_blockScalarGram (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ}
    (hGram : IsBlockScalarPhysicalGram A γ) {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    (hT_col : ∀ i j, ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0)
    (hT'_col : ∀ i j, ∑ k, (T' (k, i))ᴴ * T' (k, j) = if i = j then 1 else 0)
    {U : Matrix (Fin χ) (Fin χ') ℂ} (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = U * T' (i, j) * Uᴴ)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (hIso : ∀ y x μ, V y x μ = (W y x μ)ᴴ) (hIso' : ∀ x y ν, V' x y ν = (W' x y ν)ᴴ)
    (y x : Fin s) : M y x = M' x y :=
  Nat.cast_injective (R := ℂ) <| by
    have htr := Matrix.trace_mul_comm (weightedSliceAdjointM U W V' y x)
      (weightedSliceAdjointM U W V' y x)ᴴ
    rw [weightedSliceAdjointM_mul_conjTranspose hD hGram hT_col hT'_col hU_mul hU_hmul hT h h' hIso
        hIso' y x,
      weightedSliceAdjointM_conjTranspose_mul hD hGram hT_col hT'_col hU_hmul hT h h' hIso hIso'
        y x] at htr
    simpa [Matrix.trace] using htr

end WeightedSliceAdjoint

end MPSTensor.MPOSymmetry
