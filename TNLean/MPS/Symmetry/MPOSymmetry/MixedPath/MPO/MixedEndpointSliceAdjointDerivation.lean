/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.GappedPath.PolarDeformation
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointGaugeAdjoint

/-!
# Constructive single-endpoint derivation of slice-adjoint matrices

Whenever an endpoint MPS tensor `A` (`0 < D`) has a scalar physical Gram matrix
`(physicalMatrix A)ᴴ * physicalMatrix A = λ • 1` (`λ ≠ 0`, satisfied with `λ = 1` by
`polarIsometricTensor B` of any injective tensor `B`), any invertible MPO bond
similarity `physicalAdjointTensor T = G * T' * H` together with exact biorthogonal
action decompositions `(V, W)` and `(V', W')` forces the gauge-covariant slice-adjoint
identities of `MixedEndpointGaugeAdjoint`.

The multiplicity coupling matrices `M = sliceAdjointM H W V'` and
`N = sliceAdjointN G V W'` are defined explicitly by normalized virtual traces and are
proved to be two-sided transposes-inverses: `N * Mᵀ = 1_m` and `Mᵀ * N = 1_{m'}`.

**Scope restriction (scalar physical Gram):** the scalar physical Gram condition
`(physicalMatrix A)ᴴ * physicalMatrix A = λ • 1` is genuinely load-bearing for deriving
slice-adjoint identities without changing virtual coordinates:
`MixedEndpointAdjointObstruction.not_arbitraryMixedMPO_adjoint_closed` refutes adjoint
closure for a non-isometric injective endpoint even with `χ = 1`, `m = 1`, and all
L-symbols equal to `1`. Documented in
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631.
-/

open scoped Matrix BigOperators

namespace MPSTensor.MPOSymmetry

open MPOTensor

section SingleEndpointDerivation

variable {d D χ χ' m m' : ℕ}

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
  fun μ ν =>
    (D : ℂ)⁻¹ *
      ∑ β : Fin χ, ∑ β' : Fin χ', ∑ l : Fin D, ∑ v : Fin D,
        V' ν l (finProdFinEquiv (β', v)) * H β' β *
          star (W μ (finProdFinEquiv (β, l)) v)

/-- Explicit multiplicity coupling matrix `N` extracted from the analysis map `V`, dual
synthesis map `W'`, and left bond intertwiner `G`.
Source: `docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, eq. `eq:mea_gauge_slices`. -/
noncomputable def sliceAdjointN
    (G : Matrix (Fin χ) (Fin χ') ℂ)
    (V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ)
    (W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ) :
    Matrix (Fin m) (Fin m') ℂ :=
  fun μ ν =>
    (D : ℂ)⁻¹ *
      ∑ α : Fin χ, ∑ α' : Fin χ', ∑ k : Fin D, ∑ u : Fin D,
        star (V μ u (finProdFinEquiv (α, k))) * G α α' *
          W' ν (finProdFinEquiv (α', u)) k

private theorem scalarGram_sum_eq {A : MPSTensor d D} {lam : ℂ}
    (hGram : (physicalMatrix A)ᴴ * physicalMatrix A = lam • 1)
    (r s u v : Fin D) :
    ∑ i : Fin d, star (A i r s) * A i u v =
      if r = u ∧ s = v then lam else 0 := by
  have h := congrFun (congrFun hGram (r, s)) (u, v)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalMatrix,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Prod.mk.injEq] using h

private theorem biorthogonal_trace_star {B : MPSTensor d (χ * D)} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition B (fun _ : Fin m => A) V W)
    (μ₁ μ₂ : Fin m) :
    ∑ v : Fin D, ∑ β : Fin χ, ∑ l : Fin D,
        star (V μ₁ v (finProdFinEquiv (β, l))) *
          star (W μ₂ (finProdFinEquiv (β, l)) v) =
      if μ₁ = μ₂ then (D : ℂ) else 0 := by
  have hVW : ∀ v : Fin D,
      ∑ β : Fin χ, ∑ l : Fin D,
          star (V μ₁ v (finProdFinEquiv (β, l))) *
            star (W μ₂ (finProdFinEquiv (β, l)) v) =
        if μ₁ = μ₂ then 1 else 0 := by
    intro v
    have hmul : (V μ₁ * W μ₂) v v = if μ₁ = μ₂ then 1 else 0 := by
      by_cases hμ : μ₁ = μ₂
      · subst hμ; simp [h.retract μ₁]
      · simp [hμ, h.orthogonal μ₁ μ₂ hμ]
    have hstar := congrArg star hmul
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, star_sum] at hstar
    simp_rw [star_sum, star_mul'] at hstar
    simpa only [apply_ite star, star_one, star_zero] using hstar
  simp_rw [hVW]
  by_cases hμ : μ₁ = μ₂ <;> simp [hμ]

private theorem biorthogonal_trace {B : MPSTensor d (χ' * D)} {A : MPSTensor d D}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ' * D)) ℂ}
    {W' : Fin m' → Matrix (Fin (χ' * D)) (Fin D) ℂ}
    (h' : IsBiorthogonalDecomposition B (fun _ : Fin m' => A) V' W')
    (σ τ : Fin m') :
    ∑ u : Fin D, ∑ α' : Fin χ', ∑ k : Fin D,
        V' σ u (finProdFinEquiv (α', k)) *
          W' τ (finProdFinEquiv (α', k)) u =
      if σ = τ then (D : ℂ) else 0 := by
  have hVW : ∀ u : Fin D,
      ∑ α' : Fin χ', ∑ k : Fin D,
          V' σ u (finProdFinEquiv (α', k)) *
            W' τ (finProdFinEquiv (α', k)) u =
        if σ = τ then 1 else 0 := by
    intro u
    have hmul : (V' σ * W' τ) u u = if σ = τ then 1 else 0 := by
      by_cases hστ : σ = τ
      · subst hστ; simp [h'.retract σ]
      · simp [hστ, h'.orthogonal σ τ hστ]
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hmul
    exact hmul
  simp_rw [hVW]
  by_cases hστ : σ = τ <;> simp [hστ]

/-- **Core slice-adjoint bilinear identity.**
Under a scalar physical Gram matrix on `A` and a virtual bond similarity
`physicalAdjointTensor T = G * T' * H`, contracting the conjugate action decomposition
of `T` against `A` identifies the conjugate outer-product sum `∑ μ, star W_μ ⊗ star V_μ`
with the gauge-transformed dual outer-product sum `∑ ν, (G W'_ν) ⊗ (V'_ν H)`.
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
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m => A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' => A) V' W')
    (α β : Fin χ) (k l u v : Fin D) :
    ∑ μ : Fin m,
        star (W μ (finProdFinEquiv (α, k)) u) *
          star (V μ v (finProdFinEquiv (β, l))) =
      ∑ ν : Fin m',
        (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
          (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β) := by
  have hLHS :
      ∑ j : Fin d,
          star (actTensor T A j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A j u v =
        lam * ∑ μ : Fin m,
          star (W μ (finProdFinEquiv (α, k)) u) *
            star (V μ v (finProdFinEquiv (β, l))) := by
    have hstep : ∀ j : Fin d,
        star (actTensor T A j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
          A j u v =
        ∑ μ : Fin m, ∑ r : Fin D, ∑ s : Fin D,
          (star (W μ (finProdFinEquiv (α, k)) r) *
            star (V μ s (finProdFinEquiv (β, l)))) * (star (A j r s) * A j u v) := by
      intro j
      have hj := congrFun (congrFun (h.letter j) (finProdFinEquiv (α, k)))
        (finProdFinEquiv (β, l))
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul] at hj
      rw [hj, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul', star_mul']; ring
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    have hpush : ∀ r : Fin D,
        ∑ j : Fin d, ∑ s : Fin D,
            (star (W μ (finProdFinEquiv (α, k)) r) *
              star (V μ s (finProdFinEquiv (β, l)))) * (star (A j r s) * A j u v) =
          ∑ s : Fin D,
            (star (W μ (finProdFinEquiv (α, k)) r) *
              star (V μ s (finProdFinEquiv (β, l)))) *
                (∑ j : Fin d, star (A j r s) * A j u v) := by
      intro r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    simp_rw [hpush, scalarGram_sum_eq hGram, mul_ite, mul_zero]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro s _ hsv; simp [hsv]
      · intro hv; exact (hv (Finset.mem_univ _)).elim
    · intro r _ hru
      exact Finset.sum_eq_zero fun s _ => by simp [hru]
    · intro hu; exact (hu (Finset.mem_univ _)).elim
  have hRHS :
      ∑ j : Fin d,
          star (actTensor T A j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A j u v =
        lam * ∑ ν : Fin m',
          (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β) := by
    have hact' : ∀ i : Fin d, ∀ α' β' : Fin χ',
        ∑ j : Fin d, T' (i, j) α' β' * A j u v =
          ∑ ν : Fin m', ∑ a : Fin D, ∑ b : Fin D,
            W' ν (finProdFinEquiv (α', u)) a * A i a b *
              V' ν b (finProdFinEquiv (β', v)) := by
      intro i α' β'
      have hi := congrFun (congrFun (h'.letter i) (finProdFinEquiv (α', u)))
        (finProdFinEquiv (β', v))
      have hl : actTensor T' A i (finProdFinEquiv (α', u)) (finProdFinEquiv (β', v)) =
          ∑ j : Fin d, T' (i, j) α' β' * A j u v := by
        simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
      rw [hl] at hi
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul] at hi
      rw [hi]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc
      ∑ j : Fin d,
          star (actTensor T A j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l))) *
            A j u v
        = ∑ j : Fin d, ∑ i : Fin d,
            star (A i k l) * (physicalAdjointTensor T (i, j) α β * A j u v) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hact : actTensor T A j (finProdFinEquiv (α, k)) (finProdFinEquiv (β, l)) =
              ∑ i : Fin d, T (j, i) α β * A i k l := by
            simp [actTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
          rw [hact, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_mul', physicalAdjointTensor_apply]; ring
      _ = ∑ i : Fin d, ∑ α' : Fin χ', ∑ β' : Fin χ',
            star (A i k l) * G α α' *
              (∑ j : Fin d, T' (i, j) α' β' * A j u v) * H β' β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hstep : ∀ j : Fin d,
              star (A i k l) * (physicalAdjointTensor T (i, j) α β * A j u v) =
                ∑ α' : Fin χ', ∑ β' : Fin χ',
                  star (A i k l) * G α α' * (T' (i, j) α' β' * A j u v) * H β' β := by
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
      _ = ∑ α' : Fin χ', ∑ β' : Fin χ', ∑ ν : Fin m', ∑ a : Fin D, ∑ b : Fin D,
            G α α' * W' ν (finProdFinEquiv (α', u)) a *
              V' ν b (finProdFinEquiv (β', v)) * H β' β *
                (∑ i : Fin d, star (A i k l) * A i a b) := by
          simp_rw [hact']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ => ?_
          have hpull : ∀ i : Fin d,
              star (A i k l) * G α α' *
                (∑ ν : Fin m', ∑ a : Fin D, ∑ b : Fin D,
                  W' ν (finProdFinEquiv (α', u)) a * A i a b *
                    V' ν b (finProdFinEquiv (β', v))) * H β' β =
              ∑ ν : Fin m', ∑ a : Fin D, ∑ b : Fin D,
                G α α' * W' ν (finProdFinEquiv (α', u)) a *
                  V' ν b (finProdFinEquiv (β', v)) * H β' β *
                    (star (A i k l) * A i a b) := by
            intro i
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
          simp_rw [hpull]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
      _ = lam * ∑ ν : Fin m',
            (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
              (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β) := by
          simp_rw [scalarGram_sum_eq hGram, mul_ite, mul_zero]
          have hcol : ∀ (α' β' : Fin χ') (ν : Fin m'),
              ∑ a : Fin D, ∑ b : Fin D,
                  (if k = a ∧ l = b then
                    G α α' * W' ν (finProdFinEquiv (α', u)) a *
                      V' ν b (finProdFinEquiv (β', v)) * H β' β * lam
                  else 0) =
                lam * ((G α α' * W' ν (finProdFinEquiv (α', u)) k) *
                  (V' ν l (finProdFinEquiv (β', v)) * H β' β)) := by
            intro α' β' ν
            rw [Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single l]
              · simp; ring
              · intro b _ hbl; simp [Ne.symm hbl]
              · intro hl; exact (hl (Finset.mem_univ _)).elim
            · intro a _ hak
              exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hak]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          simp_rw [hcol]
          rw [sum_pull2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  exact mul_left_cancel₀ hlam (hLHS.symm.trans hRHS)

/-- **Constructive synthesis slice-adjoint identity.**
Under a scalar physical Gram matrix on `A` (`0 < D`) and a bond similarity
`physicalAdjointTensor T = G * T' * H`, the synthesis map `W` automatically satisfies the
gauge-covariant slice-adjoint identity with `M = sliceAdjointM H W V'`.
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
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m => A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' => A) V' W')
    (μ₀ : Fin m) (α : Fin χ) (r k : Fin D) :
    star (W μ₀ (finProdFinEquiv (α, r)) k) =
      ∑ ν : Fin m',
        sliceAdjointM H W V' μ₀ ν *
          ∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r := by
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsum :
      (D : ℂ)⁻¹ *
          ∑ v : Fin D, ∑ β : Fin χ, ∑ l : Fin D,
            (∑ μ : Fin m,
              star (W μ (finProdFinEquiv (α, r)) k) *
                star (V μ v (finProdFinEquiv (β, l)))) *
              star (W μ₀ (finProdFinEquiv (β, l)) v) =
        (D : ℂ)⁻¹ *
          ∑ v : Fin D, ∑ β : Fin χ, ∑ l : Fin D,
            (∑ ν : Fin m',
              (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r) *
                (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β)) *
              star (W μ₀ (finProdFinEquiv (β, l)) v) := by
    congr 1
    refine Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun l _ => ?_
    rw [sliceAdjoint_sum_eq_of_scalarGram hlam hGram hT h h' α β r l k v]
  have hL :
      (D : ℂ)⁻¹ *
          ∑ v : Fin D, ∑ β : Fin χ, ∑ l : Fin D,
            (∑ μ : Fin m,
              star (W μ (finProdFinEquiv (α, r)) k) *
                star (V μ v (finProdFinEquiv (β, l)))) *
              star (W μ₀ (finProdFinEquiv (β, l)) v) =
        star (W μ₀ (finProdFinEquiv (α, r)) k) := by
    have h1 : ∀ v β l,
        (∑ μ : Fin m,
          star (W μ (finProdFinEquiv (α, r)) k) *
            star (V μ v (finProdFinEquiv (β, l)))) *
          star (W μ₀ (finProdFinEquiv (β, l)) v) =
        ∑ μ : Fin m,
          star (W μ (finProdFinEquiv (α, r)) k) *
            (star (V μ v (finProdFinEquiv (β, l))) *
              star (W μ₀ (finProdFinEquiv (β, l)) v)) := by
      intro v β l
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => by ring
    simp_rw [h1]
    rw [sum_pull3]
    simp_rw [← Finset.mul_sum, biorthogonal_trace_star h, mul_ite, mul_zero]
    rw [Finset.sum_eq_single μ₀]
    · simp only [↓reduceIte, mul_comm (D : ℂ)⁻¹, mul_assoc,
        mul_inv_cancel₀ hDne, mul_one]
    · intro μ _ hμ; simp [hμ]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hR :
      (D : ℂ)⁻¹ *
          ∑ v : Fin D, ∑ β : Fin χ, ∑ l : Fin D,
            (∑ ν : Fin m',
              (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r) *
                (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β)) *
              star (W μ₀ (finProdFinEquiv (β, l)) v) =
        ∑ ν : Fin m',
          sliceAdjointM H W V' μ₀ ν *
            ∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r := by
    have h1 : ∀ v β l,
        (∑ ν : Fin m',
          (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r) *
            (∑ β' : Fin χ', V' ν l (finProdFinEquiv (β', v)) * H β' β)) *
          star (W μ₀ (finProdFinEquiv (β, l)) v) =
        ∑ ν : Fin m',
          (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', k)) r) *
            (∑ β' : Fin χ',
              V' ν l (finProdFinEquiv (β', v)) * H β' β *
                star (W μ₀ (finProdFinEquiv (β, l)) v)) := by
      intro v β l
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
    simp_rw [h1]
    rw [sum_pull3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [sliceAdjointM, mul_assoc]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [mul_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [sum_pull2]
    refine Finset.sum_congr rfl fun β' _ => Finset.sum_comm
  exact hL.symm.trans (hsum.trans hR)

/-- **Constructive analysis slice-adjoint identity.**
Under a scalar physical Gram matrix on `A` (`0 < D`) and a bond similarity
`physicalAdjointTensor T = G * T' * H`, the analysis map `V` automatically satisfies the
gauge-covariant slice-adjoint identity with `N = sliceAdjointN G V W'`.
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
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m => A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' => A) V' W')
    (μ₀ : Fin m) (β : Fin χ) (l s : Fin D) :
    star (V μ₀ l (finProdFinEquiv (β, s))) =
      ∑ ν : Fin m',
        sliceAdjointN G V W' μ₀ ν *
          ∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β := by
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsum :
      (D : ℂ)⁻¹ *
          ∑ u : Fin D, ∑ α : Fin χ, ∑ k : Fin D,
            star (V μ₀ u (finProdFinEquiv (α, k))) *
              (∑ μ : Fin m,
                star (W μ (finProdFinEquiv (α, k)) u) *
                  star (V μ l (finProdFinEquiv (β, s)))) =
        (D : ℂ)⁻¹ *
          ∑ u : Fin D, ∑ α : Fin χ, ∑ k : Fin D,
            star (V μ₀ u (finProdFinEquiv (α, k))) *
              (∑ ν : Fin m',
                (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
                  (∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β)) := by
    congr 1
    refine Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun k _ => ?_
    rw [sliceAdjoint_sum_eq_of_scalarGram hlam hGram hT h h' α β k s u l]
  have hL :
      (D : ℂ)⁻¹ *
          ∑ u : Fin D, ∑ α : Fin χ, ∑ k : Fin D,
            star (V μ₀ u (finProdFinEquiv (α, k))) *
              (∑ μ : Fin m,
                star (W μ (finProdFinEquiv (α, k)) u) *
                  star (V μ l (finProdFinEquiv (β, s)))) =
        star (V μ₀ l (finProdFinEquiv (β, s))) := by
    have h1 : ∀ u α k,
        star (V μ₀ u (finProdFinEquiv (α, k))) *
          (∑ μ : Fin m,
            star (W μ (finProdFinEquiv (α, k)) u) *
              star (V μ l (finProdFinEquiv (β, s)))) =
        ∑ μ : Fin m,
          (star (V μ₀ u (finProdFinEquiv (α, k))) *
            star (W μ (finProdFinEquiv (α, k)) u)) *
            star (V μ l (finProdFinEquiv (β, s))) := by
      intro u α k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    simp_rw [h1]
    rw [sum_pull3]
    simp_rw [← Finset.sum_mul, biorthogonal_trace_star h, ite_mul, zero_mul]
    rw [Finset.sum_eq_single μ₀]
    · simp only [↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hDne, one_mul]
    · intro μ _ hμ; simp [Ne.symm hμ]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hR :
      (D : ℂ)⁻¹ *
          ∑ u : Fin D, ∑ α : Fin χ, ∑ k : Fin D,
            star (V μ₀ u (finProdFinEquiv (α, k))) *
              (∑ ν : Fin m',
                (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
                  (∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β)) =
        ∑ ν : Fin m',
          sliceAdjointN G V W' μ₀ ν *
            ∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β := by
    have h1 : ∀ u α k,
        star (V μ₀ u (finProdFinEquiv (α, k))) *
          (∑ ν : Fin m',
            (∑ α' : Fin χ', G α α' * W' ν (finProdFinEquiv (α', u)) k) *
              (∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β)) =
        ∑ ν : Fin m',
          (∑ α' : Fin χ',
            star (V μ₀ u (finProdFinEquiv (α, k))) * G α α' *
              W' ν (finProdFinEquiv (α', u)) k) *
            (∑ β' : Fin χ', V' ν s (finProdFinEquiv (β', l)) * H β' β) := by
      intro u α k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => by ring
    simp_rw [h1]
    rw [sum_pull3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [sliceAdjointN, mul_assoc]
    congr 1
    simp_rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [sum_pull2]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_comm
  exact hL.symm.trans (hsum.trans hR)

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
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m => A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' => A) V' W') :
    sliceAdjointN G V W' * (sliceAdjointM H W V')ᵀ = 1 := by
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  ext μ₁ μ₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have htr :
      (D : ℂ)⁻¹ *
          ∑ u : Fin D, ∑ α : Fin χ, ∑ k : Fin D,
            star (V μ₁ u (finProdFinEquiv (α, k))) *
              star (W μ₂ (finProdFinEquiv (α, k)) u) =
        if μ₁ = μ₂ then 1 else 0 := by
    rw [biorthogonal_trace_star h μ₁ μ₂, mul_ite, mul_zero, inv_mul_cancel₀ hDne]
  rw [← htr]
  have h1 : ∀ u α k,
      star (V μ₁ u (finProdFinEquiv (α, k))) *
        star (W μ₂ (finProdFinEquiv (α, k)) u) =
      ∑ ν : Fin m',
        (∑ α' : Fin χ',
          star (V μ₁ u (finProdFinEquiv (α, k))) * G α α' *
            W' ν (finProdFinEquiv (α', u)) k) *
          sliceAdjointM H W V' μ₂ ν := by
    intro u α k
    rw [star_actionSynthesis_eq_sliceAdjointM hD hlam hGram hT h h' μ₂ α k u,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α' _ => by ring
  simp_rw [h1]
  rw [sum_pull3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.transpose_apply, sliceAdjointN, mul_assoc]
  congr 1
  simp_rw [← Finset.sum_mul]
  congr 1
  symm
  calc
    ∑ u : Fin D, ∑ α : Fin χ, ∑ k : Fin D, ∑ α' : Fin χ',
        star (V μ₁ u (finProdFinEquiv (α, k))) * G α α' *
          W' ν (finProdFinEquiv (α', u)) k
      = ∑ α : Fin χ, ∑ u : Fin D, ∑ k : Fin D, ∑ α' : Fin χ',
          star (V μ₁ u (finProdFinEquiv (α, k))) * G α α' *
            W' ν (finProdFinEquiv (α', u)) k := Finset.sum_comm
    _ = ∑ α : Fin χ, ∑ α' : Fin χ', ∑ k : Fin D, ∑ u : Fin D,
          star (V μ₁ u (finProdFinEquiv (α, k))) * G α α' *
            W' ν (finProdFinEquiv (α', u)) k := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sum_pull2]
        exact Finset.sum_congr rfl fun α' _ => Finset.sum_comm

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
    (h : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m => A) V W)
    (h' : IsBiorthogonalDecomposition (actTensor T' A) (fun _ : Fin m' => A) V' W') :
    (sliceAdjointM H W V')ᵀ * sliceAdjointN G V W' = 1 := by
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hHG_entry : ∀ γ δ : Fin χ',
      ∑ α : Fin χ, H γ α * G α δ = if γ = δ then 1 else 0 := by
    intro γ δ
    have h1 := congrFun (congrFun hHG γ) δ
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h1
  have hcontract : ∀ σ τ : Fin m',
      ∑ β : Fin χ, ∑ l : Fin D, ∑ v : Fin D,
          (∑ β' : Fin χ', V' σ l (finProdFinEquiv (β', v)) * H β' β) *
            (∑ γ : Fin χ', G β γ * W' τ (finProdFinEquiv (γ, v)) l) =
        if σ = τ then (D : ℂ) else 0 := by
    intro σ τ
    have hbody : ∀ β l v,
        (∑ β' : Fin χ', V' σ l (finProdFinEquiv (β', v)) * H β' β) *
          (∑ γ : Fin χ', G β γ * W' τ (finProdFinEquiv (γ, v)) l) =
        ∑ β' : Fin χ', ∑ γ : Fin χ',
          V' σ l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
            W' τ (finProdFinEquiv (γ, v)) l := by
      intro β l v
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hbody]
    rw [Finset.sum_comm]
    have h1 : ∀ l : Fin D,
        ∑ β : Fin χ, ∑ v : Fin D, ∑ β' : Fin χ', ∑ γ : Fin χ',
            V' σ l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
              W' τ (finProdFinEquiv (γ, v)) l =
          ∑ β' : Fin χ', ∑ v : Fin D,
            V' σ l (finProdFinEquiv (β', v)) * W' τ (finProdFinEquiv (β', v)) l := by
      intro l
      have hsw : ∀ β,
          ∑ v : Fin D, ∑ β' : Fin χ', ∑ γ : Fin χ',
              V' σ l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' τ (finProdFinEquiv (γ, v)) l =
            ∑ β' : Fin χ', ∑ v : Fin D, ∑ γ : Fin χ',
              V' σ l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' τ (finProdFinEquiv (γ, v)) l := fun _ => Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      have hmul : ∀ γ : Fin χ',
          ∑ β : Fin χ,
              V' σ l (finProdFinEquiv (β', v)) * (H β' β * G β γ) *
                W' τ (finProdFinEquiv (γ, v)) l =
            V' σ l (finProdFinEquiv (β', v)) * (if β' = γ then 1 else 0) *
              W' τ (finProdFinEquiv (γ, v)) l := by
        intro γ
        rw [← Finset.sum_mul, ← Finset.mul_sum, hHG_entry]
      simp_rw [hmul]
      rw [Finset.sum_eq_single β']
      · simp
      · intro γ _ hγ; simp [Ne.symm hγ]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [h1]
    exact biorthogonal_trace h' σ τ
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  let P (β : Fin χ) (l v : Fin D) : ℂ :=
    ∑ β' : Fin χ', V' σ l (finProdFinEquiv (β', v)) * H β' β
  let Q (α : Fin χ) (k u : Fin D) : ℂ :=
    ∑ α' : Fin χ', G α α' * W' τ (finProdFinEquiv (α', u)) k
  have hM : ∀ μ : Fin m,
      sliceAdjointM H W V' μ σ =
        (D : ℂ)⁻¹ *
          ∑ β : Fin χ, ∑ l : Fin D, ∑ v : Fin D,
            P β l v * star (W μ (finProdFinEquiv (β, l)) v) := by
    intro μ
    rw [sliceAdjointM]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
  have hN : ∀ μ : Fin m,
      sliceAdjointN G V W' μ τ =
        (D : ℂ)⁻¹ *
          ∑ α : Fin χ, ∑ k : Fin D, ∑ u : Fin D,
            Q α k u * star (V μ u (finProdFinEquiv (α, k))) := by
    intro μ
    rw [sliceAdjointN]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α' _ => by ring
  have hexp :
      ∑ μ : Fin m, (sliceAdjointM H W V')ᵀ σ μ * sliceAdjointN G V W' μ τ =
        ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) *
          ∑ p : Fin χ × Fin D × Fin D, ∑ q : Fin χ × Fin D × Fin D,
            P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
              ∑ μ : Fin m,
                star (W μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                  star (V μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) := by
    simp_rw [Matrix.transpose_apply, hM, hN]
    have hmul4 : ∀ (a b x y : ℂ), (a * x) * (b * y) = (a * b) * (x * y) :=
      fun _ _ _ _ => by ring
    have hprod : ∀ μ : Fin m,
        ((D : ℂ)⁻¹ *
            ∑ β, ∑ l, ∑ v, P β l v * star (W μ (finProdFinEquiv (β, l)) v)) *
          ((D : ℂ)⁻¹ *
            ∑ α, ∑ k, ∑ u, Q α k u * star (V μ u (finProdFinEquiv (α, k)))) =
        ((D : ℂ)⁻¹ * (D : ℂ)⁻¹) *
          ∑ p : Fin χ × Fin D × Fin D, ∑ q : Fin χ × Fin D × Fin D,
            P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
              (star (W μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                star (V μ q.2.2 (finProdFinEquiv (q.1, q.2.1)))) := by
      intro μ
      rw [hmul4]
      congr 1
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hprod, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]
  rw [hexp]
  have hsub :
      ∑ p : Fin χ × Fin D × Fin D, ∑ q : Fin χ × Fin D × Fin D,
          P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
            ∑ μ : Fin m,
              star (W μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
                star (V μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) =
        ∑ ν : Fin m',
          (∑ p : Fin χ × Fin D × Fin D,
            P p.1 p.2.1 p.2.2 *
              ∑ γ : Fin χ', G p.1 γ * W' ν (finProdFinEquiv (γ, p.2.2)) p.2.1) *
          (∑ q : Fin χ × Fin D × Fin D,
            (∑ δ : Fin χ', V' ν q.2.1 (finProdFinEquiv (δ, q.2.2)) * H δ q.1) *
              Q q.1 q.2.1 q.2.2) := by
    have hstep : ∀ (p q : Fin χ × Fin D × Fin D),
        P p.1 p.2.1 p.2.2 * Q q.1 q.2.1 q.2.2 *
          ∑ μ : Fin m,
            star (W μ (finProdFinEquiv (p.1, p.2.1)) p.2.2) *
              star (V μ q.2.2 (finProdFinEquiv (q.1, q.2.1))) =
        ∑ ν : Fin m',
          (P p.1 p.2.1 p.2.2 *
            ∑ γ : Fin χ', G p.1 γ * W' ν (finProdFinEquiv (γ, p.2.2)) p.2.1) *
          ((∑ δ : Fin χ', V' ν q.2.1 (finProdFinEquiv (δ, q.2.2)) * H δ q.1) *
            Q q.1 q.2.1 q.2.2) := by
      intro p q
      rw [sliceAdjoint_sum_eq_of_scalarGram hlam hGram hT h h' p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hstep]
    rw [sum_pull2]
    refine Finset.sum_congr rfl fun ν _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsub]
  have hfactor : ∀ ν : Fin m',
      (∑ p : Fin χ × Fin D × Fin D,
          P p.1 p.2.1 p.2.2 *
            ∑ γ : Fin χ', G p.1 γ * W' ν (finProdFinEquiv (γ, p.2.2)) p.2.1) *
        (∑ q : Fin χ × Fin D × Fin D,
          (∑ δ : Fin χ', V' ν q.2.1 (finProdFinEquiv (δ, q.2.2)) * H δ q.1) *
            Q q.1 q.2.1 q.2.2) =
      (if σ = ν then (D : ℂ) else 0) * (if ν = τ then (D : ℂ) else 0) := by
    intro ν
    simp only [Fintype.sum_prod_type]
    rw [hcontract σ ν, hcontract ν τ]
  simp_rw [hfactor]
  rw [Finset.sum_eq_single σ]
  · by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte]
      have h1 : (D : ℂ)⁻¹ * (D : ℂ) = 1 := inv_mul_cancel₀ hDne
      calc
        (D : ℂ)⁻¹ * (D : ℂ)⁻¹ * ((D : ℂ) * (D : ℂ)) =
            ((D : ℂ)⁻¹ * (D : ℂ)) * ((D : ℂ)⁻¹ * (D : ℂ)) := by ring
        _ = 1 := by rw [h1, mul_one]
    · simp [hστ]
  · intro ν _ hν; simp [Ne.symm hν]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end SingleEndpointDerivation

end MPSTensor.MPOSymmetry
