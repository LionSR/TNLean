/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
import TNLean.MPS.Operator.BoundaryActionTreeEntries
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedParentCommutation
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointPolarSupport

/-!
# Multi-block slice-adjoint derivation from joint scalar physical Gram and action L-matrices

Generalizes `MixedEndpointSliceAdjointDerivation` and `MixedEndpointFusionAdjoint` to
multi-block MPS families `A : ∀ x : Fin s, MPSTensor d (D x)` whose joint physical matrix
has a scalar Gram matrix `(jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = λ • 1` (`λ ≠ 0`).

1. **Constructive multi-block coupling matrices:** `blockSliceAdjointM` and `blockSliceAdjointN`
   satisfy the exact gauge-covariant slice-adjoint identities `hW` and `hV` of
   `DualBlockEndpointGaugeData`, and satisfy `(M y x)ᵀ * N y x = 1` whenever non-empty
   transitions preserve the block bond dimension (`0 < M' x y → D y = D x`).
2. **Proportionality criterion:** `dualBlockEndpointGaugeData_of_jointScalarGram_of_smul`
   assembles `DualBlockEndpointGaugeData` whenever
   `blockSliceAdjointM₁ y x = c • blockSliceAdjointM₀ y x` for a single nonzero scalar `c` across
   all block pairs `(y, x)`.
3. **Unit-channel `actionLMatrix` identification:** `blockActionLMatrix_eq_smul_blockSliceAdjointM`
   shows that for proportional-to-adjoint action maps and a unit-channel fusion cap matching `Hᵀ`,
   the multi-block unit-channel `actionLMatrix` equals `(ρ * κ) * blockSliceAdjointM`, yielding
   `dualBlockEndpointGaugeData_of_blockActionLMatrix` directly from aligned action L-matrices.

**Scope restriction (joint scalar physical Gram, dimension-preserving transitions, and fusion-cap
alignment):** scalar physical Gram is load-bearing already for `s = 1`
(`MixedEndpointAdjointObstruction`); non-empty transitions between unequal block bond dimensions
change the trace normalization by `(D y / D x)²`; and arbitrary multiplicities use proportional-to-
adjoint action maps plus unit-channel fusion-cap compatibility. Documented in
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`.

Source context: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Section 5, `REsubmission.tex`,
lines 517–552, 1600–1631, and 1690–1777.
-/

open scoped Matrix BigOperators

namespace MPSTensor.MPOSymmetry

open MPOTensor

section MultiBlockSliceAdjoint

variable {d s χ χ' : ℕ} {D : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ}

private theorem sum_pull2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  have h : ∀ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, f a b c := fun _ => Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

private theorem sum_pull3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  have h : ∀ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, f a b c d :=
    fun a => sum_pull2 (f a)
  simp_rw [h]
  exact Finset.sum_comm

/-- Explicit multi-block multiplicity coupling matrix `M y x` extracted from the synthesis map
`W y x`, dual analysis map `V' x y`, and right bond intertwiner `H`.
Source: GLM23, Section 5, lines 1600–1631 and 1708–1724. -/
noncomputable def blockSliceAdjointM
    (H : Matrix (Fin χ') (Fin χ) ℂ)
    (W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ)
    (V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ)
    (y x : Fin s) : Matrix (Fin (M y x)) (Fin (M' x y)) ℂ :=
  fun μ ν =>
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
  fun μ ν =>
    (D x : ℂ)⁻¹ *
      ∑ α : Fin χ, ∑ α' : Fin χ', ∑ k : Fin (D y), ∑ u : Fin (D x),
        star (V y x μ u (finProdFinEquiv (α, k))) * G α α' *
          W' x y ν (finProdFinEquiv (α', u)) k

private theorem jointScalarGram_sum_eq {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ}
    (hGram : (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = lam • 1)
    {x y : Fin s} (a b : Fin (D x)) (u v : Fin (D y)) :
    ∑ i : Fin d, star (A x i a b) * A y i u v =
      if h : x = y then (if h ▸ a = u ∧ h ▸ b = v then lam else 0) else 0 := by
  have h := congrFun (congrFun hGram
    (finSigmaFinEquiv ⟨x, finProdFinEquiv (a, b)⟩))
    (finSigmaFinEquiv ⟨y, finProdFinEquiv (u, v)⟩)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, jointPhysicalMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [h]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq,
      true_and, Prod.mk.injEq]
  · simp [hxy]

private theorem block_biorthogonal_trace_star {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T : MPOTensor d χ}
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) => A q.1)
      (fun q => V y q.1 q.2) (fun q => W y q.1 q.2))
    (y x : Fin s) (μ₁ μ₂ : Fin (M y x)) :
    ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
        star (V y x μ₁ v (finProdFinEquiv (β, l))) *
          star (W y x μ₂ (finProdFinEquiv (β, l)) v) =
      if μ₁ = μ₂ then (D x : ℂ) else 0 := by
  have hVW : ∀ v : Fin (D x),
      ∑ β : Fin χ, ∑ l : Fin (D y),
          star (V y x μ₁ v (finProdFinEquiv (β, l))) *
            star (W y x μ₂ (finProdFinEquiv (β, l)) v) =
        if μ₁ = μ₂ then 1 else 0 := by
    intro v
    have hmul : (V y x μ₁ * W y x μ₂) v v = if μ₁ = μ₂ then 1 else 0 := by
      by_cases hμ : μ₁ = μ₂
      · subst hμ; simp [(h y).retract ⟨x, μ₁⟩]
      · simp [hμ, (h y).orthogonal ⟨x, μ₁⟩ ⟨x, μ₂⟩ (fun hq => hμ (by simpa using hq))]
    have hstar := congrArg star hmul
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, star_sum] at hstar
    simp_rw [star_sum, star_mul'] at hstar
    simpa only [apply_ite star, star_one, star_zero] using hstar
  simp_rw [hVW]
  by_cases hμ : μ₁ = μ₂ <;> simp [hμ]

private theorem block_biorthogonal_trace {A : ∀ x : Fin s, MPSTensor d (D x)}
    {T' : MPOTensor d χ'}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) => A q.1)
      (fun q => V' x q.1 q.2) (fun q => W' x q.1 q.2))
    (x y : Fin s) (σ τ : Fin (M' x y)) :
    ∑ u : Fin (D y), ∑ α' : Fin χ', ∑ k : Fin (D x),
        V' x y σ u (finProdFinEquiv (α', k)) *
          W' x y τ (finProdFinEquiv (α', k)) u =
      if σ = τ then (D y : ℂ) else 0 := by
  have hVW : ∀ u : Fin (D y),
      ∑ α' : Fin χ', ∑ k : Fin (D x),
          V' x y σ u (finProdFinEquiv (α', k)) *
            W' x y τ (finProdFinEquiv (α', k)) u =
        if σ = τ then 1 else 0 := by
    intro u
    have hmul : (V' x y σ * W' x y τ) u u = if σ = τ then 1 else 0 := by
      by_cases hστ : σ = τ
      · subst hστ; simp [(h' x).retract ⟨y, σ⟩]
      · simp [hστ, (h' x).orthogonal ⟨y, σ⟩ ⟨y, τ⟩ (fun hq => hστ (by simpa using hq))]
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hmul
    exact hmul
  simp_rw [hVW]
  by_cases hστ : σ = τ <;> simp [hστ]

/-- **Core multi-block slice-adjoint bilinear identity.**
Under a joint scalar physical Gram matrix on `A` and a virtual bond similarity
`physicalAdjointTensor T = G * T' * H`, contracting the conjugate action decomposition of `T` on
block `y` against block `x` identifies the conjugate outer-product sum `∑ μ, star W ⊗ star V`
with the gauge-transformed dual outer-product sum `∑ ν, (G W'_ν) ⊗ (V'_ν H)`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem blockSliceAdjoint_sum_eq_of_jointScalarGram
    {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) => A q.1)
      (fun q => V y q.1 q.2) (fun q => W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) => A q.1)
      (fun q => V' x q.1 q.2) (fun q => W' x q.1 q.2))
    (y x : Fin s) (α β : Fin χ) (k l : Fin (D y)) (u v : Fin (D x)) :
    ∑ μ : Fin (M y x),
        star (W y x μ (finProdFinEquiv (α, k)) u) *
          star (V y x μ v (finProdFinEquiv (β, l))) =
      ∑ ν : Fin (M' x y),
        (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) := by
  have hLHS :
      ∑ j : Fin d,
          star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A x j u v =
        lam * ∑ μ : Fin (M y x),
          star (W y x μ (finProdFinEquiv (α, k)) u) *
            star (V y x μ v (finProdFinEquiv (β, l))) := by
    have hstep : ∀ j : Fin d,
        star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
          A x j u v =
        ∑ z : Fin s, ∑ μ : Fin (M y z), ∑ r : Fin (D z), ∑ s' : Fin (D z),
          (star (W y z μ (finProdFinEquiv (α, k)) r) *
            star (V y z μ s' (finProdFinEquiv (β, l)))) * (star (A z j r s') * A x j u v) := by
      intro j
      have hj := congrFun (congrFun ((h y).letter j) (finProdFinEquiv (α, k)))
        (finProdFinEquiv (β, l))
      simp only [Matrix.sum_apply, Fintype.sum_sigma, Matrix.mul_apply, Finset.sum_mul] at hj
      rw [hj, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [star_mul', star_mul']; ring
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      have hpush : ∀ r : Fin (D x),
          ∑ j : Fin d, ∑ s' : Fin (D x),
              (star (W y x μ (finProdFinEquiv (α, k)) r) *
                star (V y x μ s' (finProdFinEquiv (β, l)))) * (star (A x j r s') * A x j u v) =
            ∑ s' : Fin (D x),
              (star (W y x μ (finProdFinEquiv (α, k)) r) *
                star (V y x μ s' (finProdFinEquiv (β, l)))) *
                  (∑ j : Fin d, star (A x j r s') * A x j u v) := fun r => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ => (Finset.mul_sum ..).symm
      simp only [hpush, jointScalarGram_sum_eq hGram, ↓reduceDIte, mul_ite, mul_zero]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp [mul_comm]
        · intro s' _ hsv; simp [hsv]
        · intro hv; exact (hv (Finset.mem_univ _)).elim
      · intro r _ hru; exact Finset.sum_eq_zero fun s' _ => by simp [hru]
      · intro hu; exact (hu (Finset.mem_univ _)).elim
    · intro z _ hzx
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [← Finset.mul_sum, jointScalarGram_sum_eq hGram, dite_eq_right hzx, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ _)).elim
  have hRHS :
      ∑ j : Fin d,
          star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A x j u v =
        lam * ∑ ν : Fin (M' x y),
          (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) := by
    have hact' : ∀ i : Fin d, ∀ α' β' : Fin χ',
        ∑ j : Fin d, T' (i, j) α' β' * A x j u v =
          ∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
            W' x w ν (finProdFinEquiv (α', u)) a * A w i a b *
              V' x w ν b (finProdFinEquiv (β', v)) := by
      intro i α' β'
      have hi := congrFun (congrFun ((h' x).letter i) (finProdFinEquiv (α', u)))
        (finProdFinEquiv (β', v))
      have hl : actTensor T' (A x) i (finProdFinEquiv (α', u)) (finProdFinEquiv (β', v)) =
          ∑ j : Fin d, T' (i, j) α' β' * A x j u v := by
        simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
      rw [hl] at hi
      simp only [Matrix.sum_apply, Fintype.sum_sigma, Matrix.mul_apply, Finset.sum_mul] at hi
      rw [hi]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc
      ∑ j : Fin d,
          star (actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A x j u v
        = ∑ j : Fin d, ∑ i : Fin d,
            star (A y i k l) * (physicalAdjointTensor T (i, j) α β * A x j u v) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hact : actTensor T (A y) j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l)) =
              ∑ i : Fin d, T (j, i) α β * A y i k l := by
            simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
          rw [hact, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_mul', physicalAdjointTensor_apply]; ring
      _ = ∑ i : Fin d, ∑ α' : Fin χ', ∑ β' : Fin χ',
            star (A y i k l) * G α α' *
              (∑ j : Fin d, T' (i, j) α' β' * A x j u v) * H β' β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hstep : ∀ j : Fin d,
              star (A y i k l) * (physicalAdjointTensor T (i, j) α β * A x j u v) =
                ∑ α' : Fin χ', ∑ β' : Fin χ',
                  star (A y i k l) * G α α' * (T' (i, j) α' β' * A x j u v) * H β' β := by
            intro j
            have hTij := congrFun (congrFun (hT i j) α) β
            simp only [Matrix.mul_apply, Finset.sum_mul] at hTij
            rw [hTij, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β' _ => by ring
          simp_rw [hstep]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ => by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ α' : Fin χ', ∑ β' : Fin χ', ∑ w : Fin s, ∑ ν : Fin (M' x w),
            ∑ a : Fin (D w), ∑ b : Fin (D w),
              G α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                V' x w ν b (finProdFinEquiv (β', v)) * H β' β *
                  (∑ i : Fin d, star (A y i k l) * A w i a b) := by
          simp_rw [hact']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ => ?_
          have hpull : ∀ i : Fin d,
              star (A y i k l) * G α α' *
                (∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
                  W' x w ν (finProdFinEquiv (α', u)) a * A w i a b *
                    V' x w ν b (finProdFinEquiv (β', v))) * H β' β =
              ∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
                G α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                  V' x w ν b (finProdFinEquiv (β', v)) * H β' β *
                    (star (A y i k l) * A w i a b) := by
            intro i
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
          simp_rw [hpull]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
      _ = lam * ∑ ν : Fin (M' x y),
            (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
              (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β) := by
          have hcol : ∀ (α' β' : Fin χ'),
              ∑ w : Fin s, ∑ ν : Fin (M' x w), ∑ a : Fin (D w), ∑ b : Fin (D w),
                  G α α' * W' x w ν (finProdFinEquiv (α', u)) a *
                    V' x w ν b (finProdFinEquiv (β', v)) * H β' β *
                      (∑ i : Fin d, star (A y i k l) * A w i a b) =
                ∑ ν : Fin (M' x y),
                  lam * ((G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
                    (V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) := by
            intro α' β'
            rw [Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun ν _ => ?_
              simp only [jointScalarGram_sum_eq hGram, ↓reduceDIte, mul_ite, mul_zero]
              rw [Finset.sum_eq_single k]
              · rw [Finset.sum_eq_single l]
                · simp; ring
                · intro b _ hbl; simp [Ne.symm hbl]
                · intro hl; exact (hl (Finset.mem_univ _)).elim
              · intro a _ hak; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hak]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · intro w _ hwy
              refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun a _ =>
                Finset.sum_eq_zero fun b _ => ?_
              rw [jointScalarGram_sum_eq hGram, dite_eq_right (Ne.symm hwy), mul_zero]
            · intro hy; exact (hy (Finset.mem_univ _)).elim
          simp_rw [hcol]
          rw [sum_pull2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  exact mul_left_cancel₀ hlam (hLHS.symm.trans hRHS)

/-- **Constructive multi-block synthesis slice-adjoint identity.** -/
theorem star_blockActionSynthesis_eq_blockSliceAdjointM
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) => A q.1)
      (fun q => V y q.1 q.2) (fun q => W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) => A q.1)
      (fun q => V' x q.1 q.2) (fun q => W' x q.1 q.2))
    (y x : Fin s) (μ₀ : Fin (M y x)) (α : Fin χ) (r : Fin (D y)) (k : Fin (D x)) :
    star (W y x μ₀ (finProdFinEquiv (α, r)) k) =
      ∑ ν : Fin (M' x y),
        blockSliceAdjointM H W V' y x μ₀ ν *
          ∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r := by
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  calc
    star (W y x μ₀ (finProdFinEquiv (α, r)) k)
      = (D x : ℂ)⁻¹ *
          ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
            (∑ μ : Fin (M y x),
              star (W y x μ (finProdFinEquiv (α, r)) k) *
                star (V y x μ v (finProdFinEquiv (β, l)))) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) := by
        symm
        have h1 : ∀ v β l,
            (∑ μ : Fin (M y x),
              star (W y x μ (finProdFinEquiv (α, r)) k) *
                star (V y x μ v (finProdFinEquiv (β, l)))) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) =
            ∑ μ : Fin (M y x),
              star (W y x μ (finProdFinEquiv (α, r)) k) *
                (star (V y x μ v (finProdFinEquiv (β, l))) *
                  star (W y x μ₀ (finProdFinEquiv (β, l)) v)) := fun v β l => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ => by ring
        simp_rw [h1]
        rw [sum_pull3]
        simp_rw [← Finset.mul_sum, block_biorthogonal_trace_star h y x, mul_ite, mul_zero]
        rw [Finset.sum_eq_single μ₀]
        · simp only [↓reduceIte, mul_comm (D x : ℂ)⁻¹, mul_assoc, mul_inv_cancel₀ hDxne, mul_one]
        · intro μ _ hμ; simp [hμ]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ = (D x : ℂ)⁻¹ *
          ∑ v : Fin (D x), ∑ β : Fin χ, ∑ l : Fin (D y),
            (∑ ν : Fin (M' x y),
              (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r) *
                (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) := by
        congr 1
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [blockSliceAdjoint_sum_eq_of_jointScalarGram hlam hGram hT h h' y x α β r l k v]
    _ = ∑ ν : Fin (M' x y),
          blockSliceAdjointM H W V' y x μ₀ ν *
            ∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r := by
        have h1 : ∀ v β l,
            (∑ ν : Fin (M' x y),
              (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r) *
                (∑ β' : Fin χ', V' x y ν l (finProdFinEquiv (β', v)) * H β' β)) *
              star (W y x μ₀ (finProdFinEquiv (β, l)) v) =
            ∑ ν : Fin (M' x y),
              (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', k)) r) *
                (∑ β' : Fin χ',
                  V' x y ν l (finProdFinEquiv (β', v)) * H β' β *
                    star (W y x μ₀ (finProdFinEquiv (β, l)) v)) := fun v β l => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        simp_rw [h1]
        rw [sum_pull3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [blockSliceAdjointM, mul_assoc]; congr 1
        simp_rw [← Finset.mul_sum]; rw [mul_comm]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [sum_pull2]; exact Finset.sum_congr rfl fun β' _ => Finset.sum_comm

/-- **Constructive multi-block analysis slice-adjoint identity.** -/
theorem star_blockActionAnalysis_eq_blockSliceAdjointN
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) => A q.1)
      (fun q => V y q.1 q.2) (fun q => W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) => A q.1)
      (fun q => V' x q.1 q.2) (fun q => W' x q.1 q.2))
    (y x : Fin s) (μ₀ : Fin (M y x)) (β : Fin χ) (l : Fin (D x)) (s' : Fin (D y)) :
    star (V y x μ₀ l (finProdFinEquiv (β, s'))) =
      ∑ ν : Fin (M' x y),
        blockSliceAdjointN G V W' y x μ₀ ν *
          ∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β := by
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  calc
    star (V y x μ₀ l (finProdFinEquiv (β, s')))
      = (D x : ℂ)⁻¹ *
          ∑ u : Fin (D x), ∑ α : Fin χ, ∑ k : Fin (D y),
            star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              (∑ μ : Fin (M y x),
                star (W y x μ (finProdFinEquiv (α, k)) u) *
                  star (V y x μ l (finProdFinEquiv (β, s')))) := by
        symm
        have h1 : ∀ u α k,
            star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              (∑ μ : Fin (M y x),
                star (W y x μ (finProdFinEquiv (α, k)) u) *
                  star (V y x μ l (finProdFinEquiv (β, s')))) =
            ∑ μ : Fin (M y x),
              (star (V y x μ₀ u (finProdFinEquiv (α, k))) *
                star (W y x μ (finProdFinEquiv (α, k)) u)) *
                star (V y x μ l (finProdFinEquiv (β, s'))) := fun u α k => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
        simp_rw [h1]
        rw [sum_pull3]
        simp_rw [← Finset.sum_mul, block_biorthogonal_trace_star h y x, ite_mul, zero_mul]
        rw [Finset.sum_eq_single μ₀]
        · simp only [↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hDxne, one_mul]
        · intro μ _ hμ; simp [Ne.symm hμ]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ = (D x : ℂ)⁻¹ *
          ∑ u : Fin (D x), ∑ α : Fin χ, ∑ k : Fin (D y),
            star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              (∑ ν : Fin (M' x y),
                (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
                  (∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β)) := by
        congr 1
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [blockSliceAdjoint_sum_eq_of_jointScalarGram hlam hGram hT h h' y x α β k s' u l]
    _ = ∑ ν : Fin (M' x y),
          blockSliceAdjointN G V W' y x μ₀ ν *
            ∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β := by
        have h1 : ∀ u α k,
            star (V y x μ₀ u (finProdFinEquiv (α, k))) *
              (∑ ν : Fin (M' x y),
                (∑ α' : Fin χ', G α α' * W' x y ν (finProdFinEquiv (α', u)) k) *
                  (∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β)) =
            ∑ ν : Fin (M' x y),
              (∑ α' : Fin χ',
                star (V y x μ₀ u (finProdFinEquiv (α, k))) * G α α' *
                  W' x y ν (finProdFinEquiv (α', u)) k) *
                (∑ β' : Fin χ', V' x y ν s' (finProdFinEquiv (β', l)) * H β' β) := fun u α k => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [← mul_assoc]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α' _ => by ring
        simp_rw [h1]
        rw [sum_pull3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [blockSliceAdjointN, mul_assoc]; congr 1
        simp_rw [← Finset.sum_mul]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sum_pull2]; exact Finset.sum_congr rfl fun α' _ => Finset.sum_comm

/-- **Right invertibility of the multi-block constructive coupling matrices:**
whenever a non-empty transition preserves bond dimension (`0 < M' x y → D y = D x`),
`(blockSliceAdjointM H W V' y x)ᵀ * blockSliceAdjointN G V W' y x = 1`. -/
theorem blockSliceAdjointM_transpose_mul_blockSliceAdjointN
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} {lam : ℂ} (hlam : lam ≠ 0)
    (hGram : (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A = lam • 1)
    {T : MPOTensor d χ} {T' : MPOTensor d χ'}
    {G : Matrix (Fin χ) (Fin χ') ℂ} {H : Matrix (Fin χ') (Fin χ) ℂ}
    (hHG : H * G = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    {V : ∀ y x, Fin (M y x) → Matrix (Fin (D x)) (Fin (χ * D y)) ℂ}
    {W : ∀ y x, Fin (M y x) → Matrix (Fin (χ * D y)) (Fin (D x)) ℂ}
    {V' : ∀ x y, Fin (M' x y) → Matrix (Fin (D y)) (Fin (χ' * D x)) ℂ}
    {W' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ' * D x)) (Fin (D y)) ℂ}
    (h : ∀ y, IsBiorthogonalDecomposition (actTensor T (A y))
      (fun q : (x : Fin s) × Fin (M y x) => A q.1)
      (fun q => V y q.1 q.2) (fun q => W y q.1 q.2))
    (h' : ∀ x, IsBiorthogonalDecomposition (actTensor T' (A x))
      (fun q : (y : Fin s) × Fin (M' x y) => A q.1)
      (fun q => V' x q.1 q.2) (fun q => W' x q.1 q.2))
    (y x : Fin s) (hDimEq : 0 < M' x y → D y = D x) :
    (blockSliceAdjointM H W V' y x)ᵀ * blockSliceAdjointN G V W' y x = 1 := by
  ext σ τ
  have hDyx : D y = D x := hDimEq (Nat.zero_lt_of_lt σ.isLt)
  have hDxne : (D x : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
  have hHG_entry : ∀ γ δ : Fin χ', ∑ α : Fin χ, H γ α * G α δ = if γ = δ then 1 else 0 := by
    intro γ δ
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG γ) δ
  have hcontract : ∀ σ' τ' : Fin (M' x y),
      ∑ β : Fin χ, ∑ l : Fin (D y), ∑ v : Fin (D x),
          (∑ β' : Fin χ', V' x y σ' l (finProdFinEquiv (β', v)) * H β' β) *
            (∑ γ : Fin χ', G β γ * W' x y τ' (finProdFinEquiv (γ, v)) l) =
        if σ' = τ' then (D y : ℂ) else 0 := by
    intro σ' τ'
    have hbody : ∀ β l v,
        (∑ β' : Fin χ', V' x y σ' l (finProdFinEquiv (β', v)) * H β' β) *
          (∑ γ : Fin χ', G β γ * W' x y τ' (finProdFinEquiv (γ, v)) l) =
        ∑ β' : Fin χ', ∑ γ : Fin χ',
          V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
            W' x y τ' (finProdFinEquiv (γ, v)) l := fun β l v => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hbody]
    rw [Finset.sum_comm]
    have h1 : ∀ l : Fin (D y),
        ∑ β : Fin χ, ∑ v : Fin (D x), ∑ β' : Fin χ', ∑ γ : Fin χ',
            V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
              W' x y τ' (finProdFinEquiv (γ, v)) l =
          ∑ β' : Fin χ', ∑ v : Fin (D x),
            V' x y σ' l (finProdFinEquiv (β', v)) * W' x y τ' (finProdFinEquiv (β', v)) l := by
      intro l
      have hsw : ∀ β,
          ∑ v : Fin (D x), ∑ β' : Fin χ', ∑ γ : Fin χ',
              V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' x y τ' (finProdFinEquiv (γ, v)) l =
            ∑ β' : Fin χ', ∑ v : Fin (D x), ∑ γ : Fin χ',
              V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' x y τ' (finProdFinEquiv (γ, v)) l := fun _ => Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      have hmul : ∀ γ : Fin χ',
          ∑ β : Fin χ,
              V' x y σ' l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' x y τ' (finProdFinEquiv (γ, v)) l =
            V' x y σ' l (finProdFinEquiv (β', v)) * (if β' = γ then 1 else 0) *
              W' x y τ' (finProdFinEquiv (γ, v)) l := fun γ => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hHG_entry]
      simp_rw [hmul]
      rw [Finset.sum_eq_single β']
      · simp
      · intro γ _ hγ; simp [Ne.symm hγ]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [h1]
    exact block_biorthogonal_trace h' x y σ' τ'
  rw [Matrix.mul_apply, Matrix.one_apply]
  let P (β : Fin χ) (l : Fin (D y)) (v : Fin (D x)) : ℂ :=
    ∑ β' : Fin χ', V' x y σ l (finProdFinEquiv (β', v)) * H β' β
  let Q (α : Fin χ) (k : Fin (D y)) (u : Fin (D x)) : ℂ :=
    ∑ α' : Fin χ', G α α' * W' x y τ (finProdFinEquiv (α', u)) k
  have hM : ∀ μ : Fin (M y x),
      blockSliceAdjointM H W V' y x μ σ =
        (D x : ℂ)⁻¹ * ∑ β : Fin χ, ∑ l : Fin (D y), ∑ v : Fin (D x),
          P β l v * star (W y x μ (finProdFinEquiv (β, l)) v) := fun μ => by
    rw [blockSliceAdjointM]; congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul ..).symm
  have hN : ∀ μ : Fin (M y x),
      blockSliceAdjointN G V W' y x μ τ =
        (D x : ℂ)⁻¹ * ∑ α : Fin χ, ∑ k : Fin (D y), ∑ u : Fin (D x),
          Q α k u * star (V y x μ u (finProdFinEquiv (α, k))) := fun μ => by
    rw [blockSliceAdjointN]; congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α' _ => by ring
  let Idx := Fin χ × Fin (D y) × Fin (D x)
  have hexp :
      ∑ μ : Fin (M y x), (blockSliceAdjointM H W V' y x)ᵀ σ μ * blockSliceAdjointN G V W' y x μ τ =
        ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹) * ∑ p : Idx, ∑ q : Idx,
            P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
              ∑ μ : Fin (M y x),
                star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                  star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) := by
    simp_rw [Matrix.transpose_apply, hM, hN]
    have hprod : ∀ μ : Fin (M y x),
        ((D x : ℂ)⁻¹ * ∑ β, ∑ l, ∑ v, P β l v * star (W y x μ (finProdFinEquiv (β, l)) v)) *
          ((D x : ℂ)⁻¹ * ∑ α, ∑ k, ∑ u, Q α k u * star (V y x μ u (finProdFinEquiv (α, k)))) =
        ((D x : ℂ)⁻¹ * (D x : ℂ)⁻¹) * ∑ p : Idx, ∑ q : Idx,
            P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
              (star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1)))) := fun μ => by
      rw [show ∀ (a b c d' : ℂ), (a * c) * (b * d') = (a * b) * (c * d') from
        fun _ _ _ _ => by ring]
      congr 1; simp only [Idx, Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hprod, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum ..).symm
  rw [hexp]
  have hsub :
      ∑ p : Idx, ∑ q : Idx, P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
            ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) =
        ∑ ν : Fin (M' x y),
          (if σ = ν then (D y : ℂ) else 0) * (if ν = τ then (D y : ℂ) else 0) := by
    have hstep : ∀ p q : Idx,
        P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
          ∑ μ : Fin (M y x), star (W y x μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
              star (V y x μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) =
        ∑ ν : Fin (M' x y),
          (P p.1 p.2.1 p.2.2 *
            ∑ γ : Fin χ', G p.1 γ * W' x y ν (finProdFinEquiv (γ, p.2.2)) p.2.1) *
          ((∑ δ : Fin χ', V' x y ν q.2.1 (finProdFinEquiv (δ, q.2.2)) * H δ q.1) *
            Q q.1 q.2.1 q.2.2) := fun p q => by
      rw [blockSliceAdjoint_sum_eq_of_jointScalarGram hlam hGram hT h h' y x p.1 q.1 p.2.1 q.2.1
        p.2.2 q.2.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hstep]; rw [sum_pull2]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Idx, Fintype.sum_prod_type]
    rw [hcontract σ ν, hcontract ν τ]
  rw [hsub, Finset.sum_eq_single σ]
  · by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte, hDyx]
      have h1 : (D x : ℂ)⁻¹ * (D x : ℂ) = 1 := inv_mul_cancel₀ hDxne
      calc
        (D x : ℂ)⁻¹ * (D x : ℂ)⁻¹ * ((D x : ℂ) * (D x : ℂ)) =
            ((D x : ℂ)⁻¹ * (D x : ℂ)) * ((D x : ℂ)⁻¹ * (D x : ℂ)) := by ring
        _ = 1 := by rw [h1, mul_one]
    · simp [hστ]
  · intro ν _ hν; simp [Ne.symm hν]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end MultiBlockSliceAdjoint

section DualBlockProportionalityAndLMatrix

variable {d₀ d₁ s χ₀ χ₀' χ₁ χ₁' : ℕ} {D₀ D₁ : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ}

/-- **Proportionality criterion for `DualBlockEndpointGaugeData`.**
When both multi-block endpoints satisfy the joint scalar physical Gram condition with
dimension-preserving non-empty transitions, and their constructive coupling matrices satisfy
`blockSliceAdjointM₁ y x = c • blockSliceAdjointM₀ y x` for a single nonzero scalar `c` across
all block pairs `(y, x)`, all fields of `DualBlockEndpointGaugeData` follow automatically. -/
noncomputable def dualBlockEndpointGaugeData_of_jointScalarGram_of_smul
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (jointPhysicalMatrix A₁)ᴴ * jointPhysicalMatrix A₁ = lam₁ • 1)
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ}
    {V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ}
    {V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    {V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ}
    {W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ}
    {W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ}
    (h₀ : ∀ y, IsBiorthogonalDecomposition (actTensor T₀ (A₀ y))
      (fun q : (x : Fin s) × Fin (M y x) => A₀ q.1)
      (fun q => V₀ y q.1 q.2) (fun q => W₀ y q.1 q.2))
    (h₀' : ∀ x, IsBiorthogonalDecomposition (actTensor T₀' (A₀ x))
      (fun q : (y : Fin s) × Fin (M' x y) => A₀ q.1)
      (fun q => V₀' x q.1 q.2) (fun q => W₀' x q.1 q.2))
    (h₁ : ∀ y, IsBiorthogonalDecomposition (actTensor T₁ (A₁ y))
      (fun q : (x : Fin s) × Fin (M y x) => A₁ q.1)
      (fun q => V₁ y q.1 q.2) (fun q => W₁ y q.1 q.2))
    (h₁' : ∀ x, IsBiorthogonalDecomposition (actTensor T₁' (A₁ x))
      (fun q : (y : Fin s) × Fin (M' x y) => A₁ q.1)
      (fun q => V₁' x q.1 q.2) (fun q => W₁' x q.1 q.2))
    {G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ} {H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ}
    {G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ} {H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ}
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁)
    (hDimEq₀ : ∀ y x, 0 < M' x y → D₀ y = D₀ x)
    (hDimEq₁ : ∀ y x, 0 < M' x y → D₁ y = D₁ x)
    {c : ℂ} (hc : c ≠ 0)
    (hMprop : ∀ y x,
      blockSliceAdjointM H₁ W₁ V₁' y x = c • blockSliceAdjointM H₀ W₀ V₀' y x) :
    DualBlockEndpointGaugeData T₀ T₀' T₁ T₁' V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁' where
  G₀ := G₀
  H₀ := H₀
  G₁ := G₁
  H₁ := H₁
  M₀ := blockSliceAdjointM H₀ W₀ V₀'
  N₀ := blockSliceAdjointN G₀ V₀ W₀'
  M₁ := blockSliceAdjointM H₁ W₁ V₁'
  N₁ := blockSliceAdjointN G₁ V₁ W₁'
  c := c
  hc := hc
  hGH₀ := hGH₀
  hHG₀ := hHG₀
  hGH₁ := hGH₁
  hHG₁ := hHG₁
  hT₀ := hT₀
  hT₁ := hT₁
  hW₀ := star_blockActionSynthesis_eq_blockSliceAdjointM hD₀ hlam₀ hGram₀ hT₀ h₀ h₀'
  hW₁ := star_blockActionSynthesis_eq_blockSliceAdjointM hD₁ hlam₁ hGram₁ hT₁ h₁ h₁'
  hV₀ := star_blockActionAnalysis_eq_blockSliceAdjointN hD₀ hlam₀ hGram₀ hT₀ h₀ h₀'
  hV₁ := star_blockActionAnalysis_eq_blockSliceAdjointN hD₁ hlam₁ hGram₁ hT₁ h₁ h₁'
  hMN₀₁ y x := by
    have h11 := blockSliceAdjointM_transpose_mul_blockSliceAdjointN hD₁ hlam₁ hGram₁ hHG₁
      hT₁ h₁ h₁' y x (hDimEq₁ y x)
    rw [hMprop y x, Matrix.transpose_smul, Matrix.smul_mul] at h11
    have hscaled := congrArg (fun X => c⁻¹ • X) h11
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hscaled
  hMN₁₀ y x := by
    have h00 := blockSliceAdjointM_transpose_mul_blockSliceAdjointN hD₀ hlam₀ hGram₀ hHG₀
      hT₀ h₀ h₀' y x (hDimEq₀ y x)
    rw [hMprop y x, Matrix.transpose_smul, Matrix.smul_mul, h00]

/-- **Multi-block unit-channel `actionLMatrix` equals a scalar multiple of `blockSliceAdjointM`.**
Source: GLM23, `arXiv:2203.12563v3`, `eq:F_symbol2`, `1Fsymbol` (lines 517–552), and
Section 5 (lines 1600–1631, 1708–1724). -/
theorem blockActionLMatrix_eq_smul_blockSliceAdjointM
    {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b e : Fin r) (he : χ e = 1) (x y : Fin s)
    (m_e : Fin (M e x x)) (k_e : Fin (N a b e))
    {H : Matrix (Fin (χ b)) (Fin (χ a)) ℂ} {ρ κ : ℂ}
    (hIso : ∀ μ r' β l,
      VA a y x μ r' (finProdFinEquiv (β, l)) =
        ρ * star (WA a y x μ (finProdFinEquiv (β, l)) r'))
    (hUnit : ∀ (u : Fin (χ e)) (k r' : Fin (D x)),
      WA e x x m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap : ∀ (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)),
      WF a b e k_e (finProdFinEquiv (β, β')) u = κ * H β' β)
    (μ : Fin (M a y x)) (ν : Fin (M b x y)) :
    MPOTensor.actionLMatrix WF VA WA a b x x ⟨y, μ, ν⟩ ⟨e, m_e, k_e⟩ =
      (ρ * κ) * blockSliceAdjointM H (WA a) (VA b) y x μ ν := by
  have huniq : ∀ u : Fin (χ e), u = ⟨0, by omega⟩ := fun u => Fin.ext (by omega)
  rw [MPOTensor.actionLMatrix, blockSliceAdjointM]
  change (D x : ℂ)⁻¹ * ∑ r' : Fin (D x), ∑ p : Fin (χ a * χ b * D x),
      MPOTensor.sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
      MPOTensor.fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' = _
  have htrace :
      ∑ r' : Fin (D x), ∑ p : Fin (χ a * χ b * D x),
          MPOTensor.sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
          MPOTensor.fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' =
        (ρ * κ) *
          ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ l : Fin (D y), ∑ v : Fin (D x),
            VA b x y ν l (finProdFinEquiv (β', v)) * H β' β *
              star (WA a y x μ (finProdFinEquiv (β, l)) v) := by
    have hreindex : ∀ r' : Fin (D x),
        ∑ p : Fin (χ a * χ b * D x),
            MPOTensor.sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
            MPOTensor.fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' =
          ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ k : Fin (D x),
            (∑ l : Fin (D y),
              VA a y x μ r' (finProdFinEquiv (β, l)) *
                VA b x y ν l (finProdFinEquiv (β', k))) *
            (∑ u : Fin (χ e),
              WF a b e k_e (finProdFinEquiv (β, β')) u *
                WA e x x m_e (finProdFinEquiv (u, k)) r') := fun r' => by
      rw [← Equiv.sum_comp (finProdFinEquiv : Fin (χ a * χ b) × Fin (D x) ≃ Fin (χ a * χ b * D x)),
        Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (finProdFinEquiv : Fin (χ a) × Fin (χ b) ≃ Fin (χ a * χ b)),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun β' _ =>
          Finset.sum_congr rfl fun k _ => ?_
      rw [MPOTensor.sequentialActionAnalysis_apply, MPOTensor.fusionThenActionSynthesis_apply]
    simp_rw [hreindex]
    have hcollapse : ∀ (r' : Fin (D x)) (β : Fin (χ a)) (β' : Fin (χ b)),
        ∑ k : Fin (D x),
            (∑ l : Fin (D y),
              VA a y x μ r' (finProdFinEquiv (β, l)) *
                VA b x y ν l (finProdFinEquiv (β', k))) *
            (∑ u : Fin (χ e),
              WF a b e k_e (finProdFinEquiv (β, β')) u *
                WA e x x m_e (finProdFinEquiv (u, k)) r') =
          (ρ * κ) *
            ∑ l : Fin (D y),
              VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                star (WA a y x μ (finProdFinEquiv (β, l)) r') := by
      intro r' β β'
      have hu : ∀ k : Fin (D x),
          ∑ u : Fin (χ e),
              WF a b e k_e (finProdFinEquiv (β, β')) u *
                WA e x x m_e (finProdFinEquiv (u, k)) r' =
            if k = r' then κ * H β' β else 0 := fun k => by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [hCap, hUnit]; split_ifs <;> simp
        · intro u _ hu; exact (hu (huniq u)).elim
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp_rw [hu, mul_ite, mul_zero]
      rw [Finset.sum_eq_single r']
      · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hIso μ r' β l]; ring
      · intro k _ hkr; simp [hkr]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hcollapse, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β' _ => Finset.sum_comm
  rw [htrace]; ring

/-- **Constructive `DualBlockEndpointGaugeData` for arbitrary multi-block multiplicities from
matching unit-channel `actionLMatrix`.** -/
noncomputable def dualBlockEndpointGaugeData_of_blockActionLMatrix
    {r d₀ d₁ s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (jointPhysicalMatrix A₁)ᴴ * jointPhysicalMatrix A₁ = lam₁ • 1)
    {O₀ : ∀ a, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)}
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (a b e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : ∀ x, Fin (M e x x)) (k_e : Fin (N a b e))
    (h₀a : ∀ y, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ y))
      (fun q : (x : Fin s) × Fin (M a y x) => A₀ q.1)
      (fun q => VA₀ a y q.1 q.2) (fun q => WA₀ a y q.1 q.2))
    (h₀b : ∀ x, IsBiorthogonalDecomposition (actTensor (O₀ b) (A₀ x))
      (fun q : (y : Fin s) × Fin (M b x y) => A₀ q.1)
      (fun q => VA₀ b x q.1 q.2) (fun q => WA₀ b x q.1 q.2))
    (h₁a : ∀ y, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ y))
      (fun q : (x : Fin s) × Fin (M a y x) => A₁ q.1)
      (fun q => VA₁ a y q.1 q.2) (fun q => WA₁ a y q.1 q.2))
    (h₁b : ∀ x, IsBiorthogonalDecomposition (actTensor (O₁ b) (A₁ x))
      (fun q : (y : Fin s) × Fin (M b x y) => A₁ q.1)
      (fun q => VA₁ b x q.1 q.2) (fun q => WA₁ b x q.1 q.2))
    {G₀ : Matrix (Fin (χ₀ a)) (Fin (χ₀ b)) ℂ} {H₀ : Matrix (Fin (χ₀ b)) (Fin (χ₀ a)) ℂ}
    {G₁ : Matrix (Fin (χ₁ a)) (Fin (χ₁ b)) ℂ} {H₁ : Matrix (Fin (χ₁ b)) (Fin (χ₁ a)) ℂ}
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ * O₀ b (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ * O₁ b (i, j) * H₁)
    (hDimEq₀ : ∀ y x, 0 < M b x y → D₀ y = D₀ x)
    (hDimEq₁ : ∀ y x, 0 < M b x y → D₁ y = D₁ x)
    {ρ₀ κ₀ ρ₁ κ₁ η : ℂ} (hρ₀ : ρ₀ ≠ 0) (hκ₀ : κ₀ ≠ 0)
    (hρ₁ : ρ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hη : η ≠ 0)
    (hIso₀ : ∀ y x μ r' β l,
      VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
        ρ₀ * star (WA₀ a y x μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ y x μ r' β l,
      VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
        ρ₁ * star (WA₁ a y x μ (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ x (u : Fin (χ₀ e)) (k r' : Fin (D₀ x)),
      WA₀ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ x (u : Fin (χ₁ e)) (k r' : Fin (D₁ x)),
      WA₁ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ (β : Fin (χ₀ a)) (β' : Fin (χ₀ b)) (u : Fin (χ₀ e)),
      WF₀ a b e k_e (finProdFinEquiv (β, β')) u = κ₀ * H₀ β' β)
    (hCap₁ : ∀ (β : Fin (χ₁ a)) (β' : Fin (χ₁ b)) (u : Fin (χ₁ e)),
      WF₁ a b e k_e (finProdFinEquiv (β, β')) u = κ₁ * H₁ β' β)
    (hLmatch : ∀ (y x : Fin s) (μ : Fin (M a y x)) (ν : Fin (M b x y)),
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e⟩ =
        η * MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e⟩) :
    DualBlockEndpointGaugeData (O₀ a) (O₀ b) (O₁ a) (O₁ b)
      (VA₀ a) (VA₀ b) (VA₁ a) (VA₁ b) (WA₀ a) (WA₀ b) (WA₁ a) (WA₁ b) := by
  have h1ne : ρ₁ * κ₁ ≠ 0 := mul_ne_zero hρ₁ hκ₁
  have h0ne : ρ₀ * κ₀ ≠ 0 := mul_ne_zero hρ₀ hκ₀
  let c : ℂ := (ρ₁ * κ₁)⁻¹ * (η * (ρ₀ * κ₀))
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero h1ne) (mul_ne_zero hη h0ne)
  refine dualBlockEndpointGaugeData_of_jointScalarGram_of_smul hD₀ hD₁ hlam₀ hlam₁
    hGram₀ hGram₁ h₀a h₀b h₁a h₁b hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁ hc fun y x => ?_
  ext μ ν
  have hL₀ := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₀ VA₀ WA₀ a b e he₀ x y
    (m_e x) k_e (hIso₀ y x) (hUnit₀ x) hCap₀ μ ν
  have hL₁ := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁ WA₁ a b e he₁ x y
    (m_e x) k_e (hIso₁ y x) (hUnit₁ x) hCap₁ μ ν
  have hEq := hLmatch y x μ ν
  rw [hL₁, hL₀] at hEq
  have hmul := congrArg (fun z => (ρ₁ * κ₁)⁻¹ * z) hEq
  simp only [← mul_assoc, inv_mul_cancel₀ h1ne, one_mul] at hmul
  rw [hmul, Matrix.smul_apply, smul_eq_mul]
  dsimp only [c]; ring

end DualBlockProportionalityAndLMatrix

end MPSTensor.MPOSymmetry
