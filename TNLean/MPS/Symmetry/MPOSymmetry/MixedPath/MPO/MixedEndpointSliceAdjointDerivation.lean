/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.PolarDeformation
public import TNLean.MPS.Operator.Boundary.BoundaryTransport
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
import TNLean.MPS.Tensor.Physical.BlockedPolar

/-!
# Constructive multi-block and single-endpoint derivation of slice-adjoint matrices

Whenever a multi-block MPS family `A : ∀ x : Fin s, MPSTensor d (D x)` satisfies the per-block
scalar physical Gram-sum orthogonality relation
`∑ i, star (A x i a b) * A y i u v = if h : x = y then ... else 0`
with per-block weights `lam : Fin s → ℂ`, any MPO bond similarity
`physicalAdjointTensor T = G * T' * H` together with exact biorthogonal action decompositions
`(V, W)` and `(V', W')` forces the weighted bilinear identity
`lam x * ∑ μ, star W ⊗ star V = lam y * ∑ ν, (G W'_ν) ⊗ (V'_ν H)`.

From any scaled bilinear sum identity with factor `c : ℂ`, the explicitly defined normalized
virtual-trace coupling matrices `blockSliceAdjointM` and `blockSliceAdjointN` satisfy the
gauge-covariant slice-adjoint equations and scaled two-sided transpose-invertibility:
`c • (N * Mᵀ) = 1`, and `Mᵀ * N = ((D x)⁻¹ * (D x)⁻¹ * c * (D y * D y)) • 1`
whenever `H * G = 1`.

Specializing to constant `lam ≠ 0` (`c = 1`) recovers the unweighted multi-block derivation, and
further specializing to `s = 1` recovers `sliceAdjointM`, `sliceAdjointN`, and all single-endpoint
scalar-Gram slice-adjoint theorems (where `polarIsometricTensor B` of any injective tensor `B`
satisfies the scalar physical Gram condition with `λ = 1`).

**Scope restriction (scalar physical Gram):** the scalar physical Gram condition is genuinely
load-bearing for deriving slice-adjoint identities without changing virtual coordinates:
`MixedEndpointAdjointObstruction.not_arbitraryMixedMPO_adjoint_closed` refutes adjoint
closure for a non-isometric injective endpoint even with `χ = 1`, `m = 1`, and all
L-symbols equal to `1`. Documented in
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`,
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`, and
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631 and 1708–1724.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor.MPOSymmetry

open MPOTensor

section MultiBlockGramSumCore

variable {d s χ χ' : ℕ} {D : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ}

theorem sum_pull2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  simp_rw [show ∀ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, f a b c from fun _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

theorem sum_pull3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  simp_rw [show ∀ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, f a b c d
    from fun a ↦ sum_pull2 (f a)]
  exact Finset.sum_comm

/-- Explicit multi-block multiplicity coupling matrix `M y x` extracted from the synthesis map
`W y x`, dual analysis map `V' x y`, and right bond intertwiner `H`.
Source: GLM23, Section 5, lines 1600–1631 and 1708–1724. -/
noncomputable def blockSliceAdjointM
    (H : Matrix (Fin χ') (Fin χ) ℂ)
    (W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ)
    (V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ)
    (y x : Fin s) : Matrix (Fin (M y x)) (Fin (M' x y)) ℂ :=
  fun μ ν ↦
    (D x : ℂ)⁻¹ *
      ∑ β : Fin χ, ∑ β' : Fin χ', ∑ l : Fin (D y), ∑ v : Fin (D x),
        V' x y ν l (finProdFinEquiv (β', v)) * H β' β *
          star (W y x μ (finProdFinEquiv (β, l)) v)

/-- Explicit multi-block multiplicity coupling matrix `N y x` extracted from the analysis map
`V y x`, dual synthesis map `W' x y`, and left bond intertwiner `G`.
Source: GLM23, Section 5, lines 1600–1631 and 1708–1724. -/
noncomputable def blockSliceAdjointN
    (G : Matrix (Fin χ) (Fin χ') ℂ)
    (V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ)
    (W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ)
    (y x : Fin s) : Matrix (Fin (M y x)) (Fin (M' x y)) ℂ :=
  fun μ ν ↦
    (D x : ℂ)⁻¹ *
      ∑ α : Fin χ, ∑ α' : Fin χ', ∑ k : Fin (D y), ∑ u : Fin (D x),
        star (V y x μ u (finProdFinEquiv (α, k))) * G α α' *
          W' x y ν (finProdFinEquiv (α', u)) k

private theorem block_biorthogonal_trace {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T' : MPOTensor d χ'}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (x y : Fin s) (σ τ : Fin (M' x y)) :
    ∑ u : Fin (D y), ∑ α' : Fin χ', ∑ k : Fin (D x),
        V' x y σ u (finProdFinEquiv (α', k)) *
          W' x y τ (finProdFinEquiv (α', k)) u =
      if σ = τ then (D y : ℂ) else 0 := by
  have hVW (u : Fin (D y)) :
      ∑ α' : Fin χ', ∑ k : Fin (D x),
          V' x y σ u (finProdFinEquiv (α', k)) * W' x y τ (finProdFinEquiv (α', k)) u =
        if σ = τ then 1 else 0 := by
    have hmul : (V' x y σ * W' x y τ) u u = if σ = τ then 1 else 0 := by
      by_cases hστ : σ = τ
      · subst hστ; simp [(h' x).retract ⟨y, σ⟩]
      · simp [hστ,
          (h' x).orthogonal ⟨y, σ⟩ ⟨y, τ⟩ (fun hq ↦ hστ (by simpa using hq))]
    rwa [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hmul
  simp_rw [hVW]; by_cases hστ : σ = τ <;> simp [hστ]

private theorem block_biorthogonal_trace_star {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T : MPOTensor d χ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (y x : Fin s) (μ₁ μ₂ : Fin (M y x)) :
    ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
        star (V y x μ₁ v (finProdFinEquiv (β, l))) *
          star (W y x μ₂ (finProdFinEquiv (β, l)) v) =
      if μ₁ = μ₂ then (D x : ℂ) else 0 := by
  have hs := congrArg star (block_biorthogonal_trace h y x μ₁ μ₂)
  simp only [star_sum, star_mul', apply_ite star, star_natCast, star_zero] at hs
  exact hs

private theorem blockSliceAdjoint_lhs_of_blockGramSum
    {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : Fin s → ℂ}
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam x else 0) else 0)
    {T : MPOTensor d χ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (y x : Fin s) (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)) :
    ∑ j : Fin d,
        star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
          A x j u v =
      lam x * ∑ μ : Fin (M y x),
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
    rw [hj]
    simp_rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [star_mul', star_mul']; ring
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
    simp only [hpush, hGramSum, ↓reduceDIte, mul_ite, mul_zero]
    rw [Finset.sum_eq_single u
        (fun _ _ hru ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hru]) (by simp),
      Finset.sum_eq_single v (fun _ _ hsv ↦ by simp [hsv]) (by simp)]
    simp [mul_comm]
  · intro z _ hzx
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [← Finset.mul_sum, hGramSum, dite_eq_right hzx, mul_zero]
  · intro hx; exact (hx (Finset.mem_univ _)).elim

/-- **Per-block multi-block slice-adjoint bilinear identity from a per-block scalar Gram sum.**
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem blockSliceAdjoint_mul_sum_eq_of_blockGramSum
    {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : Fin s → ℂ}
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam x else 0) else 0)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)) :
    lam x * ∑ μ : Fin (M y x),
        star (W y x μ (finProdFinEquiv (α, k)) u) *
          star (V y x μ v (finProdFinEquiv (β, l))) =
      lam y * ∑ ν : Fin (M' x y),
        (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) := by
  have hLHS := blockSliceAdjoint_lhs_of_blockGramSum hGramSum h y x α β k l u v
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
  have hRHS :
      ∑ j : Fin d,
          star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A x j u v =
        lam y * ∑ ν : Fin (M' x y),
          (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) := by
    calc ∑ j : Fin d,
          star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) * A x j u v
      _ = ∑ j : Fin d, ∑ i : Fin d,
            star (A y i k l) * (physicalAdjointTensor T (i, j) α β * A x j u v) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hact : actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l)) =
              ∑ i : Fin d, T (j, i) α β * A y i k l := by
            simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
          rw [hact, star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [star_mul', physicalAdjointTensor_apply]; ring
      _ = ∑ i : Fin d, ∑ α' : Fin χ', ∑ β' : Fin χ',
            star (A y i k l) * G α α' *
              (∑ j : Fin d, T' (i, j) α' β' * A x j u v) * H β' β := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hstep (j : Fin d) :
              star (A y i k l) * (physicalAdjointTensor T (i, j) α β * A x j u v) =
                ∑ α' : Fin χ', ∑ β' : Fin χ',
                  star (A y i k l) * G α α' * (T' (i, j) α' β' * A x j u v) * H β' β := by
            have hTij := congrFun (congrFun (hT i j) α) β
            simp only [Matrix.mul_apply, Finset.sum_mul] at hTij
            rw [hTij]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hstep]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ α' : Fin χ', ∑ β' : Fin χ', ∑ w : Fin s, ∑ ν : Fin (M' x w),
            ∑ a : Fin (D w), ∑ b : Fin (D w),
              G α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                V' x w ν b (finProdFinEquiv (β', v)) * H β' β *
                  (∑ i : Fin d, star (A y i k l) * A w i a b) := by
          simp_rw [hact']; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ ↦ ?_
          have hpull (i : Fin d) :
              star (A y i k l) * G α α' *
                (∑ w, ∑ ν, ∑ a, ∑ b, W' x w ν (finProdFinEquiv (α', u)) a * A w i a b *
                  V' x w ν b (finProdFinEquiv (β', v))) * H β' β =
              ∑ w, ∑ ν, ∑ a, ∑ b, G α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                V' x w ν b (finProdFinEquiv (β', v)) * H β' β *
                  (star (A y i k l) * A w i a b) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hpull]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = lam y * ∑ ν : Fin (M' x y),
            (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
              (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) := by
          have hcol (α' β' : Fin χ') :
              ∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
                  G α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                    V' x w ν b (finProdFinEquiv (β', v)) * H β' β *
                      (∑ i : Fin d, star (A y i k l) * A w i a b) =
                ∑ ν : Fin (M' x y), lam y *
                  ((G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
                    (V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) := by
            rw [Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun _ _ ↦ ?_
              simp only [hGramSum, ↓reduceDIte, mul_ite, mul_zero]
              rw [Finset.sum_eq_single k (fun _ _ hak ↦ Finset.sum_eq_zero fun _ _ ↦ by
                simp [Ne.symm hak]) (by simp),
                Finset.sum_eq_single l (fun _ _ hbl ↦ by simp [Ne.symm hbl]) (by simp)]
              simp; ring
            · intro w _ hwy
              refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ ?_
              rw [hGramSum, dite_eq_right (Ne.symm hwy), mul_zero]
            · intro hy; exact (hy (Finset.mem_univ _)).elim
          simp_rw [hcol]; rw [sum_pull2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  exact hLHS.symm.trans hRHS

/-- **Core multi-block slice-adjoint bilinear identity from a raw scalar Gram sum.**
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem blockSliceAdjoint_sum_eq_of_gramSum
    {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam else 0) else 0)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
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
        star (W y x μ (finProdFinEquiv (α, k)) u) *
          star (V y x μ v (finProdFinEquiv (β, l))) =
      ∑ ν : Fin (M' x y),
        (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) :=
  mul_left_cancel₀ hlam
    (blockSliceAdjoint_mul_sum_eq_of_blockGramSum (lam := fun _ ↦ lam)
      hGramSum hT h h' y x α β k l u v)

/-- **Constructive multi-block synthesis slice-adjoint identity from a scaled bilinear sum.**
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem star_blockActionSynthesis_eq_blockSliceAdjointM_of_sum_eq
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T : MPOTensor d χ}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (y x : Fin s) {c : ℂ}
    (hSum : ∀ (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)),
      ∑ μ : Fin (M y x),
          star (W y x μ (finProdFinEquiv (α, k)) u) *
            star (V y x μ v (finProdFinEquiv (β, l))) =
        c * ∑ ν : Fin (M' x y),
          (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β))
    (μ₀ : Fin (M y x)) (α : Fin χ) (r : Fin (D y)) (k : Fin (D x)) :
    star (W y x μ₀ (finProdFinEquiv (α, r)) k) =
      c * ∑ ν : Fin (M' x y),
        blockSliceAdjointM H W V' y x μ₀ ν *
          ∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r := by
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  calc star (W y x μ₀ (finProdFinEquiv (α, r)) k)
      = (D x : ℂ)⁻¹ * ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
          (∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, r)) k) *
            star (V y x μ v (finProdFinEquiv (β, l)))) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) := by
        symm
        simp_rw [show ∀ v β l,
            (∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, r)) k) *
              star (V y x μ v (finProdFinEquiv (β, l)))) *
                star (W y x μ₀ (finProdFinEquiv (β, l)) v) =
            ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, r)) k) *
              (star (V y x μ v (finProdFinEquiv (β, l))) *
                star (W y x μ₀ (finProdFinEquiv (β, l)) v))
          from fun _ _ _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [sum_pull3]
        simp_rw [← Finset.mul_sum, block_biorthogonal_trace_star h y x, mul_ite, mul_zero]
        rw [Finset.sum_eq_single μ₀ (fun _ _ hμ ↦ by simp [hμ]) (by simp)]
        simp only [↓reduceIte, mul_comm (D x : ℂ)⁻¹, mul_assoc,
          mul_inv_cancel₀ hDxne, mul_one]
    _ = c * ∑ ν : Fin (M' x y),
          blockSliceAdjointM H W V' y x μ₀ ν *
            ∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r := by
        simp_rw [hSum]
        have h1 (v : Fin (D x)) (β : Fin χ) (l : Fin (D y)) :
            c * (∑ ν : Fin (M' x y),
                (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r) *
                  (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) *
                star (W y x μ₀ (finProdFinEquiv (β, l)) v) =
              c * ∑ ν : Fin (M' x y),
                (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r) *
                  (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β *
                    star (W y x μ₀ (finProdFinEquiv (β, l)) v)) := by
          rw [mul_assoc, Finset.sum_mul]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        simp_rw [h1, ← Finset.mul_sum]; rw [mul_left_comm]; congr 1
        rw [sum_pull3, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [blockSliceAdjointM, mul_assoc]; congr 1
        simp_rw [← Finset.mul_sum]; rw [mul_comm]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_pull2]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Constructive multi-block synthesis slice-adjoint identity from a raw scalar Gram sum.** -/
theorem star_blockActionSynthesis_eq_blockSliceAdjointM_of_gramSum
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam else 0) else 0)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (μ₀ : Fin (M y x)) (α : Fin χ) (r : Fin (D y)) (k : Fin (D x)) :
    star (W y x μ₀ (finProdFinEquiv (α, r)) k) =
      ∑ ν : Fin (M' x y),
        blockSliceAdjointM H W V' y x μ₀ ν *
          ∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r := by
  simpa only [one_mul] using
    star_blockActionSynthesis_eq_blockSliceAdjointM_of_sum_eq hD h y x (c := 1)
      (fun α β k l u v ↦ by
        simpa only [one_mul] using
          blockSliceAdjoint_sum_eq_of_gramSum hlam hGramSum hT h h' y x α β k l u v)
      μ₀ α r k

/-- **Constructive multi-block analysis slice-adjoint identity from a raw scalar Gram sum.** -/
theorem star_blockActionAnalysis_eq_blockSliceAdjointN_of_gramSum
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam else 0) else 0)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (μ₀ : Fin (M y x)) (β : Fin χ) (l : Fin (D x)) (s' : Fin (D y)) :
    star (V y x μ₀ l (finProdFinEquiv (β, s'))) =
      ∑ ν : Fin (M' x y),
        blockSliceAdjointN G V W' y x μ₀ ν *
          ∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β := by
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  calc star (V y x μ₀ l (finProdFinEquiv (β, s')))
      = (D x : ℂ)⁻¹ * ∑ u : Fin (D x), ∑ α : Fin χ, ∑ k : Fin (D y),
          star (V y x μ₀ u (finProdFinEquiv (α, k))) *
            (∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, k)) u) *
              star (V y x μ l (finProdFinEquiv (β, s')))) := by
        symm
        simp_rw [show ∀ u α k,
            star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              (∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (α, k)) u) *
                star (V y x μ l (finProdFinEquiv (β, s')))) =
            ∑ μ : Fin (M y x), (star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              star (W y x μ (finProdFinEquiv (α, k)) u)) *
                star (V y x μ l (finProdFinEquiv (β, s')))
          from fun _ _ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [sum_pull3]
        simp_rw [← Finset.sum_mul, block_biorthogonal_trace_star h y x, ite_mul, zero_mul]
        rw [Finset.sum_eq_single μ₀ (fun _ _ hμ ↦ by simp [Ne.symm hμ]) (by simp)]
        simp only [↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hDxne, one_mul]
    _ = ∑ ν : Fin (M' x y),
          blockSliceAdjointN G V W' y x μ₀ ν *
            ∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β := by
        simp_rw [blockSliceAdjoint_sum_eq_of_gramSum hlam hGramSum hT h h' y x]
        have h1 (u : Fin (D x)) (α : Fin χ) (k : Fin (D y)) :
            star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              (∑ ν : Fin (M' x y),
                (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
                  (∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β)) =
            ∑ ν : Fin (M' x y),
              (∑ α' : Fin χ', star (V y x μ₀ u (finProdFinEquiv (α, k))) * G α α' *
                W' x y ν (finProdFinEquiv (α', u)) k) *
                  (∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← mul_assoc]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [h1]; rw [sum_pull3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [blockSliceAdjointN, mul_assoc]; congr 1
        simp_rw [← Finset.sum_mul]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_pull2]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Scaled left invertibility of multi-block constructive coupling matrices:**
from a scaled bilinear sum identity with factor `c`,
`c • (blockSliceAdjointN G V W' y x * (blockSliceAdjointM H W V' y x)ᵀ) = 1`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem blockSliceAdjointN_mul_blockSliceAdjointM_transpose_of_sum_eq
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T : MPOTensor d χ}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (y x : Fin s) {c : ℂ}
    (hSum : ∀ (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)),
      ∑ μ : Fin (M y x),
          star (W y x μ (finProdFinEquiv (α, k)) u) *
            star (V y x μ v (finProdFinEquiv (β, l))) =
        c * ∑ ν : Fin (M' x y),
          (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) :
    c • (blockSliceAdjointN G V W' y x * (blockSliceAdjointM H W V' y x)ᵀ) = 1 := by
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  ext μ₁ μ₂
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
  have htr :
      (D x : ℂ)⁻¹ *
          ∑ u : Fin (D x), ∑ α : Fin χ, ∑ k : Fin (D y),
            star (V y x μ₁ u (finProdFinEquiv (α, k))) *
              star (W y x μ₂ (finProdFinEquiv (α, k)) u) =
        if μ₁ = μ₂ then 1 else 0 := by
    rw [block_biorthogonal_trace_star h y x μ₁ μ₂, mul_ite, mul_zero, inv_mul_cancel₀ hDxne]
  rw [← htr]
  have h1 (u : Fin (D x)) (α : Fin χ) (k : Fin (D y)) :
      star (V y x μ₁ u (finProdFinEquiv (α, k))) *
        star (W y x μ₂ (finProdFinEquiv (α, k)) u) =
      c * ∑ ν : Fin (M' x y),
        (∑ α' : Fin χ',
          star (V y x μ₁ u (finProdFinEquiv (α, k))) * G α α' *
            W' x y ν (finProdFinEquiv (α', u)) k) *
          blockSliceAdjointM H W V' y x μ₂ ν := by
    rw [star_blockActionSynthesis_eq_blockSliceAdjointM_of_sum_eq hD h y x hSum μ₂ α k u,
      mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]; rw [mul_left_comm]; congr 1
  rw [sum_pull3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.transpose_apply, blockSliceAdjointN, mul_assoc]
  congr 1; simp_rw [← Finset.sum_mul]; congr 1; symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [sum_pull2]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Left invertibility of multi-block constructive coupling matrices from a raw scalar Gram sum:**
`blockSliceAdjointN G V W' y x * (blockSliceAdjointM H W V' y x)ᵀ = 1`. -/
theorem blockSliceAdjointN_mul_blockSliceAdjointM_transpose_of_gramSum
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam else 0) else 0)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) :
    blockSliceAdjointN G V W' y x * (blockSliceAdjointM H W V' y x)ᵀ = 1 := by
  simpa only [one_smul] using
    blockSliceAdjointN_mul_blockSliceAdjointM_transpose_of_sum_eq hD h y x (c := 1)
      (fun α β k l u v ↦ by
        simpa only [one_mul] using
          blockSliceAdjoint_sum_eq_of_gramSum hlam hGramSum hT h h' y x α β k l u v)

/-- **Scaled right invertibility of multi-block constructive coupling matrices:**
from `H * G = 1` and a scaled bilinear sum identity with factor `c`,
`(blockSliceAdjointM H W V' y x)ᵀ * blockSliceAdjointN G V W' y x =
  ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹ * c * ((D y : ℂ) * (D y : ℂ))) • 1`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem blockSliceAdjointM_transpose_mul_blockSliceAdjointN_of_sum_eq
    {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hHG : H * G = 1)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) {c : ℂ}
    (hSum : ∀ (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)),
      ∑ μ : Fin (M y x),
          star (W y x μ (finProdFinEquiv (α, k)) u) *
            star (V y x μ v (finProdFinEquiv (β, l))) =
        c * ∑ ν : Fin (M' x y),
          (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) :
    (blockSliceAdjointM H W V' y x)ᵀ * blockSliceAdjointN G V W' y x =
      ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹ * c * ((D y : ℂ) * (D y : ℂ))) • 1 := by
  ext σ τ
  have hHG_entry (γ δ : Fin χ') :
      ∑ α : Fin χ, H γ α * G α δ = if γ = δ then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG γ) δ
  have hcontract (σ' τ' : Fin (M' x y)) :
      ∑ β : Fin χ, ∑ l : Fin (D y), ∑ v : Fin (D x),
          (∑ β' : Fin χ', V' x y σ' l (finProdFinEquiv (β', v)) * H β' β) *
            (∑ γ : Fin χ', G β γ * W' x y τ' (finProdFinEquiv (γ, v)) l) =
        if σ' = τ' then (D y : ℂ) else 0 := by
    have hbody (β l v) :
        (∑ β' : Fin χ', V' x y σ' l (finProdFinEquiv (β', v)) * H β' β) *
          (∑ γ : Fin χ', G β γ * W' x y τ' (finProdFinEquiv (γ, v)) l) =
        ∑ β' : Fin χ', ∑ γ : Fin χ',
          V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
            W' x y τ' (finProdFinEquiv (γ, v)) l := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hbody]; rw [Finset.sum_comm]
    have h1 (l : Fin (D y)) :
        ∑ β : Fin χ, ∑ v : Fin (D x), ∑ β' : Fin χ', ∑ γ : Fin χ',
            V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
              W' x y τ' (finProdFinEquiv (γ, v)) l =
          ∑ β' : Fin χ', ∑ v : Fin (D x),
            V' x y σ' l (finProdFinEquiv (β', v)) * W' x y τ' (finProdFinEquiv (β', v)) l := by
      rw [Finset.sum_comm]
      have hv (v : Fin (D x)) :
          ∑ β : Fin χ, ∑ β' : Fin χ', ∑ γ : Fin χ',
              V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' x y τ' (finProdFinEquiv (γ, v)) l =
            ∑ β' : Fin χ',
              V' x y σ' l (finProdFinEquiv (β', v)) *
                W' x y τ' (finProdFinEquiv (β', v)) l := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hHG_entry]
        rw [Finset.sum_eq_single β' (fun _ _ hγ ↦ by simp [Ne.symm hγ]) (by simp)]; simp
      simp_rw [hv]; exact Finset.sum_comm
    simp_rw [h1]; exact block_biorthogonal_trace h' x y σ' τ'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let P (β : Fin χ) (l : Fin (D y)) (v : Fin (D x)) : ℂ :=
    ∑ β' : Fin χ', V' x y σ l (finProdFinEquiv (β', v)) * H β' β
  let Q (α : Fin χ) (k : Fin (D y)) (u : Fin (D x)) : ℂ :=
    ∑ α' : Fin χ', G α α' * W' x y τ (finProdFinEquiv (α', u)) k
  let Idx := Fin χ × Fin (D y) × Fin (D x)
  have hM (μ : Fin (M y x)) : blockSliceAdjointM H W V' y x μ σ = (D x : ℂ)⁻¹ *
      ∑ p : Idx, P p.1 p.2.1 p.2.2 * star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) := by
    rw [blockSliceAdjointM]; congr 1; simp only [Idx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
  have hN (μ : Fin (M y x)) : blockSliceAdjointN G V W' y x μ τ = (D x : ℂ)⁻¹ *
      ∑ q : Idx, Q q.1 q.2.1 q.2.2 * star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) := by
    rw [blockSliceAdjointN]; congr 1; simp only [Idx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∑ μ : Fin (M y x),
        (blockSliceAdjointM H W V' y x)ᵀ σ μ * blockSliceAdjointN G V W' y x μ τ
    _ = ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹) * ∑ p : Idx, ∑ q : Idx,
          P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
            ∑ μ : Fin (M y x),
              star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) := by
        have hprod (μ : Fin (M y x)) :
            (blockSliceAdjointM H W V' y x)ᵀ σ μ * blockSliceAdjointN G V W' y x μ τ =
              ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹) * ∑ p : Idx, ∑ q : Idx,
                P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
                  (star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                    star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1)))) := by
          rw [Matrix.transpose_apply, hM, hN, mul_mul_mul_comm]; congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hprod, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹) * (c * ∑ ν : Fin (M' x y),
          (if σ = ν then (D y : ℂ) else 0) * (if ν = τ then (D y : ℂ) else 0)) := by
        congr 1
        have hstep (p q : Idx) :
            P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
              ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                  star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) =
            c * ∑ ν : Fin (M' x y),
              (P p.1 p.2.1 p.2.2 *
                ∑ γ : Fin χ', G p.1 γ * W' x y ν (finProdFinEquiv (γ, p.2.2)) p.2.1) *
              ((∑ δ : Fin χ', V' x y ν q.2.1 (finProdFinEquiv (δ, q.2.2)) * H δ q.1) *
                Q q.1 q.2.1 q.2.2) := by
          rw [hSum p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2, mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hstep, ← Finset.mul_sum]; congr 1; rw [sum_pull2]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp only [Idx, Fintype.sum_prod_type]
        rw [hcontract σ ν, hcontract ν τ]
    _ = _ := by
        rw [Finset.sum_eq_single σ (fun _ _ hν ↦ by simp [Ne.symm hν]) (by simp)]
        by_cases hστ : σ = τ
        · subst hστ; simp only [↓reduceIte, mul_one]; ring
        · simp [hστ]

/-- **Right invertibility of multi-block constructive coupling matrices from a scalar Gram sum:**
whenever a non-empty transition preserves bond dimension (`0 < M' x y → D y = D x`),
`(blockSliceAdjointM H W V' y x)ᵀ * blockSliceAdjointN G V W' y x = 1`. -/
theorem blockSliceAdjointM_transpose_mul_blockSliceAdjointN_of_gramSum
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGramSum : ∀ {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)),
      ∑ i : Fin d, star (A x i a b) * A y i u v =
        if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam else 0) else 0)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hHG : H * G = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) ↦ A q.1) (fun q ↦ V y q.1 q.2) (fun q ↦ W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) ↦ A q.1) (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2))
    (y x : Fin s) (hDimEq : 0 < M' x y → D y = D x) :
    (blockSliceAdjointM H W V' y x)ᵀ * blockSliceAdjointN G V W' y x = 1 := by
  ext σ τ
  have hDyx : D y = D x := hDimEq (Nat.zero_lt_of_lt σ.isLt)
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  have hMN := blockSliceAdjointM_transpose_mul_blockSliceAdjointN_of_sum_eq hHG h' y x (c := 1)
    (fun α β k l u v ↦ by
      simpa only [one_mul] using
        blockSliceAdjoint_sum_eq_of_gramSum hlam hGramSum hT h h' y x α β k l u v)
  rw [show (D x : ℂ)⁻¹ * (D x : ℂ)⁻¹ * 1 * ((D y : ℂ) * (D y : ℂ)) = 1 by
    rw [hDyx]; field_simp [hDxne], one_smul] at hMN
  exact congrFun (congrFun hMN σ) τ

end MultiBlockGramSumCore

section SingleEndpointDerivation

variable {d D χ χ' m m' : ℕ}

/-- The polar isometric tensor of any injective MPS tensor has identity physical Gram
matrix `(physicalMatrix (polarIsometricTensor A))ᴴ * physicalMatrix (polarIsometricTensor A) = 1`.
Source: arXiv:1010.3732, Section II.C, `eq:1d-iso:polardec`. -/
theorem physicalMatrix_conjTranspose_mul_self_polarIsometricTensor
    {A : MPSTensor d D} (hA : Kraus.IsInjective A) :
    (physicalMatrix (polarIsometricTensor A))ᴴ *
        physicalMatrix (polarIsometricTensor A) = 1 := by
  rw [polarIsometricTensor, physicalMatrix_ofPhysicalMatrix]
  exact Matrix.isIsometry_polarIso_of_injective _
    (injective_physicalMatrix_mulVec_of_isInjective hA)

/-- Explicit multiplicity coupling matrix `M` extracted from the synthesis map `W`, dual
analysis map `V'`, and right bond intertwiner `H`.
Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, eq. `eq:mea_gauge_slices`. -/
noncomputable def sliceAdjointM
    (H : Matrix (Fin χ') (Fin χ) ℂ)
    (W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ)
    (V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ) :
    Matrix (Fin m) (Fin m') ℂ :=
  blockSliceAdjointM (s := 1) (D := fun _ ↦ D) (M := fun _ _ ↦ m) (M' := fun _ _ ↦ m')
    H (fun _ _ ↦ W) (fun _ _ ↦ V') 0 0

/-- Explicit multiplicity coupling matrix `N` extracted from the analysis map `V`, dual
synthesis map `W'`, and left bond intertwiner `G`.
Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, eq. `eq:mea_gauge_slices`. -/
noncomputable def sliceAdjointN
    (G : Matrix (Fin χ) (Fin χ') ℂ)
    (V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ)
    (W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ) :
    Matrix (Fin m) (Fin m') ℂ :=
  blockSliceAdjointN (s := 1) (D := fun _ ↦ D) (M := fun _ _ ↦ m) (M' := fun _ _ ↦ m')
    G (fun _ _ ↦ V) (fun _ _ ↦ W') 0 0

private theorem scalarGram_sum_eq_single {A : MPSTensor d D} {lam : ℂ}
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    {x y : Fin 1} (r s' : Fin ((fun _ : Fin 1 ↦ D) x)) (u v : Fin ((fun _ : Fin 1 ↦ D) y)) :
    ∑ i : Fin d, star (A i r s') * A i u v =
      if h : x = y then (if h ▸ r = u ∧ h ▸ s' = v then lam else 0) else 0 := by
  have hxy : x = y := Subsingleton.elim x y; subst hxy
  have h := congrFun (congrFun hGram (r, s')) (u, v)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalMatrix,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Prod.mk.injEq, ↓reduceDIte] using h

private theorem isBiorthogonalDecomposition_sigmaUnit {B : MPSTensor d (χ * D)}
    {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition B (fun _ : Fin m ↦ A) V W) :
    IsBiorthogonalDecomposition B (fun _ : (_ : Fin 1) × Fin m ↦ A)
      (fun q ↦ V q.2) (fun q ↦ W q.2) :=
  ⟨fun q ↦ h.retract q.2,
   fun q₁ q₂ hne ↦ h.orthogonal q₁.2 q₂.2 fun h2 ↦
     hne (Sigma.ext (Subsingleton.elim _ _) (by simpa using h2)),
   fun i ↦ by simpa [Fintype.sum_sigma, Fintype.sum_unique] using h.letter i⟩

/-- **Core slice-adjoint bilinear identity.**
Source: GLM23, arXiv:2203.12563v3, Section 5, `REsubmission.tex`, lines 1600–1631. -/
theorem sliceAdjoint_sum_eq_of_scalarGram
    {A : MPSTensor d D} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ}
    {W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' ↦ A) V' W')
    (α β : Fin χ) (k l u v : Fin D) :
    ∑ μ : Fin m,
        star (W μ (finProdFinEquiv (α, k)) u) *
          star (V μ v (finProdFinEquiv (β, l))) =
      ∑ ν : Fin m',
        (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β) :=
  blockSliceAdjoint_sum_eq_of_gramSum (s := 1) (D := fun _ ↦ D) (M := fun _ _ ↦ m)
    (M' := fun _ _ ↦ m') (A := fun _ ↦ A) (V := fun _ _ ↦ V) (W := fun _ _ ↦ W)
    (V' := fun _ _ ↦ V') (W' := fun _ _ ↦ W') hlam (fun a b u' v' ↦
      scalarGram_sum_eq_single hGram a b u' v') hT (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h)
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h') 0 0 α β k l u v

/-- **Constructive synthesis slice-adjoint identity.**
Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, eq. `eq:mea_gauge_slices`. -/
theorem star_actionSynthesis_eq_sliceAdjointM
    (hD : 0 < D) {A : MPSTensor d D} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ}
    {W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' ↦ A) V' W')
    (μ₀ : Fin m) (α : Fin χ) (r k : Fin D) :
    star (W μ₀ (finProdFinEquiv (α, r)) k) =
      ∑ ν : Fin m',
        sliceAdjointM H W V' μ₀ ν *
          ∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r :=
  star_blockActionSynthesis_eq_blockSliceAdjointM_of_gramSum (s := 1) (D := fun _ ↦ D)
    (M := fun _ _ ↦ m) (M' := fun _ _ ↦ m') (A := fun _ ↦ A) (V := fun _ _ ↦ V)
    (W := fun _ _ ↦ W) (V' := fun _ _ ↦ V') (W' := fun _ _ ↦ W') (fun _ ↦ hD) hlam
    (fun a b u v ↦ scalarGram_sum_eq_single hGram a b u v) hT
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h)
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h') 0 0 μ₀ α r k

/-- **Constructive analysis slice-adjoint identity.**
Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, eq. `eq:mea_gauge_slices`. -/
theorem star_actionAnalysis_eq_sliceAdjointN
    (hD : 0 < D) {A : MPSTensor d D} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ}
    {W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' ↦ A) V' W')
    (μ₀ : Fin m) (β : Fin χ) (l s : Fin D) :
    star (V μ₀ l (finProdFinEquiv (β, s))) =
      ∑ ν : Fin m',
        sliceAdjointN G V W' μ₀ ν *
          ∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β :=
  star_blockActionAnalysis_eq_blockSliceAdjointN_of_gramSum (s := 1) (D := fun _ ↦ D)
    (M := fun _ _ ↦ m) (M' := fun _ _ ↦ m') (A := fun _ ↦ A) (V := fun _ _ ↦ V)
    (W := fun _ _ ↦ W) (V' := fun _ _ ↦ V') (W' := fun _ _ ↦ W') (fun _ ↦ hD) hlam
    (fun a b u v ↦ scalarGram_sum_eq_single hGram a b u v) hT
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h)
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h') 0 0 μ₀ β l s

/-- **Left invertibility of the constructive coupling matrices:** `N * Mᵀ = 1_m`. -/
theorem sliceAdjointN_mul_sliceAdjointM_transpose
    (hD : 0 < D) {A : MPSTensor d D} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ}
    {W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' ↦ A) V' W') :
    sliceAdjointN G V W' * (sliceAdjointM H W V')ᵀ = 1 :=
  blockSliceAdjointN_mul_blockSliceAdjointM_transpose_of_gramSum (s := 1) (D := fun _ ↦ D)
    (M := fun _ _ ↦ m) (M' := fun _ _ ↦ m') (A := fun _ ↦ A) (V := fun _ _ ↦ V)
    (W := fun _ _ ↦ W) (V' := fun _ _ ↦ V') (W' := fun _ _ ↦ W') (fun _ ↦ hD) hlam
    (fun a b u v ↦ scalarGram_sum_eq_single hGram a b u v) hT
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h)
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h') 0 0

/-- **Right invertibility of the constructive coupling matrices:** `Mᵀ * N = 1_{m'}`. -/
theorem sliceAdjointM_transpose_mul_sliceAdjointN
    (hD : 0 < D) {A : MPSTensor d D} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hHG : H * G = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ}
    {W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' ↦ A) V' W') :
    (sliceAdjointM H W V')ᵀ * sliceAdjointN G V W' = 1 :=
  blockSliceAdjointM_transpose_mul_blockSliceAdjointN_of_gramSum (s := 1) (D := fun _ ↦ D)
    (M := fun _ _ ↦ m) (M' := fun _ _ ↦ m') (A := fun _ ↦ A) (V := fun _ _ ↦ V)
    (W := fun _ _ ↦ W) (V' := fun _ _ ↦ V') (W' := fun _ _ ↦ W') (fun _ ↦ hD) hlam
    (fun a b u v ↦ scalarGram_sum_eq_single hGram a b u v) hHG hT
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h)
    (fun _ ↦ isBiorthogonalDecomposition_sigmaUnit h') 0 0 (fun _ ↦ rfl)

end SingleEndpointDerivation

end MPSTensor.MPOSymmetry
