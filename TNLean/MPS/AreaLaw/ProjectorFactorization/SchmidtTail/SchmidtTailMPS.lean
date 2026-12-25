/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.SequentialTruncation
public import QICLean.Spectral.Eigenvalue.KyFanNorm
import QICLean.Analysis.Real.PowerExponential
import QICLean.Entropy.VonNeumann.LeadingWeights
import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.ChainBootstrap
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Matrix product state approximation from the decay of the Schmidt tail

Suppose that at every internal cut of a chain of `L` sites the mass beyond the `n` largest
eigenvalues of the left marginal satisfies Hastings' geometric bound
`c e^{-2m/ξ}` once `n ≥ k₀ d^{2m}`. Truncating every cut onto the `k'` leading eigenvectors
then gives an open-boundary matrix product state `Φ` of bond dimension at most `k'` with
`‖Φ - ψ‖² ≤ (L - 1) c e^{2/ξ} (k'/k₀)^{-1/(ξ log d)}` for `L ≥ 2`.
For `L < 2`, no truncation is made and `Φ = ψ`. The approximant need not be normalized;
the error is the squared Hilbert-space norm.

Source: Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024v4,
section "Matrix Product States", lines 553–557. The source does not name the error measure;
its rate `N (k'/k₀)^{-1/(ξ' ln D)}` is the squared norm, through the squared error of
sequential truncation `‖Φ - ψ‖² ≤ ∑_k ε_k`. Documented in
`docs/paper-gaps/hastings07_mps_error_measure.tex`.

**Local fix (constant):** the constant `e^{2/ξ}` replaces the printed `e^{1/ξ'}`, because
the geometric tail bound is available only at even exponents. Documented in
<https://sirui-lu.com/QICLean/paper-gaps/hastings07_schmidt_tail_constant.pdf>.
-/

@[expose] public section

open Matrix Real
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ManyBody (cutMatrix interval)

namespace TNLean.MPS.AreaLaw.Hastings

open TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- **Matrix product state from the decay of the Schmidt tail.** If at every internal cut
`k` the mass beyond the `n` largest eigenvalues of the left marginal `ρ_k` of the unit
vector `ψ` is at most `c e^{-2m/ξ}` whenever `k₀ d^{2m} ≤ n`, then for every bond
dimension `k' ≥ k₀` the truncation `Φ` onto the `k'` leading eigenvectors at every cut is an
open-boundary matrix product state of bond dimension at most `k'` with
`‖Φ - ψ‖² ≤ (L - 1) c e^{2/ξ} (k'/k₀)^{-1/(ξ log d)}` for `L ≥ 2`.
For `L < 2`, no truncation is made and `Φ = ψ`. The approximant need not be normalized;
the error is the squared Hilbert-space norm.
Hastings, arXiv:0705.2024v4, lines 540–557, with the constant described in the module
docstring. -/
theorem isOpenMPS_norm_sub_sq_le_of_schmidtTail_geometric
    (ψ : EuclideanSpace ℂ (Fin L → Fin q)) (hψ : ‖ψ‖ = 1)
    {d ξ c k₀ : ℝ} (hd : 1 < d) (hξ : 0 < ξ) (hc : 0 ≤ c) (hk₀ : 0 < k₀)
    (hτ : ∀ k ∈ Finset.Ico 1 L, ∀ m n : ℕ, k₀ * d ^ (2 * m) ≤ n →
      1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
        ψ).kyFanNorm n ≤ c * exp (-(2 * m) / ξ))
    {k' : ℕ} (hk' : k₀ ≤ k') :
    let P : ∀ k : ℕ, LeftBlockMatrix L q k := fun k ↦
      (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
        ψ).leadingEigenprojection k'
    let Φ := sequentialTruncation P (L - 1) ψ
    IsOpenMPS L q k' (fun x ↦ Φ x) ∧
      ‖Φ - ψ‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
        (c * exp (2 / ξ) * ((k' : ℝ) / k₀) ^ (-1 / (ξ * log d))) := by
  intro P Φ
  refine ⟨(isOpenMPS_sequentialTruncation_leadingEigenprojection ψ hψ k').1, ?_⟩
  refine (norm_sequentialTruncation_leadingEigenprojection_sub_sq_le ψ hψ k').trans ?_
  calc ∑ k ∈ Finset.Ico 1 L, (1 -
        (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
          ψ).kyFanNorm k')
      ≤ ∑ _k ∈ Finset.Ico 1 L, c * exp (2 / ξ) * ((k' : ℝ) / k₀) ^ (-1 / (ξ * log d)) :=
        Finset.sum_le_sum fun k hk ↦
          Real.schmidtTail_le_rpow_of_geometric hd hξ hc hk₀ _ (hτ k hk) hk'
    _ = ((L - 1 : ℕ) : ℝ) * (c * exp (2 / ξ) * ((k' : ℝ) / k₀) ^ (-1 / (ξ * log d))) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- **Hastings' Schmidt-tail constraint on the chain.** Let `Ω` be a unit vector on the chain of
`L` sites, `j` a cut and `ρ` the marginal of `Ω` on the first `j` sites. Assume the approximate
factorization of Lemma 1 with constant `C₁` and length `ξ'`, and that the `k` largest
eigenvalues of `ρ` add up to at least `1/2`. Then for every scale `m` and every `n ≥ k q^{2m}`
the eigenvalues of `ρ` beyond the `n` largest add up to at most `4 C₁² e^{-2m/ξ'}`.

Hastings, arXiv:0705.2024v4, lines 536–544, eq. `constraint` with `P = 1/2`.

The form with `k ≥ exp(2 S(ρ))/2` in place of `hlead` is
`one_sub_kyFanNorm_le_of_factorization_of_entropy`. -/
theorem one_sub_kyFanNorm_le_of_factorization (hq : 1 ≤ q)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) (j : ℕ) {ξ' C₁ : ℝ}
    (hfact : ∀ m : ℕ, j + m ≤ L → ∃ (OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (SB SL SR : Finset (Fin L)),
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OB SB ∧ SB ⊆ interval L 0 (j + m) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL SL ∧ SL ⊆ interval L 0 j ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OR SR ∧ Disjoint SR (interval L 0 j) ∧
      ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
        C₁ * Real.exp (-(m / ξ')))
    {k : ℕ}
    (hlead : 1 / 2 ≤ (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j)
      Ω).kyFanNorm k)
    (m n : ℕ) (hn : k * q ^ (2 * m) ≤ n) :
    1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j) Ω).kyFanNorm n
      ≤ 4 * C₁ ^ 2 * Real.exp (-(2 * m) / ξ') := by
  classical
  set hρ := ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j) Ω
    with hρdef
  have hρpsd := ManyBody.regionState_posSemidef (X := fun _ ↦ Fin q) (interval L 0 j) Ω
  have hk : 1 ≤ k := by
    refine Nat.one_le_iff_ne_zero.2 fun h ↦ ?_
    norm_num [h, Matrix.IsHermitian.kyFanNorm_zero] at hlead
  set e := Real.exp (-(2 * m) / ξ') with he
  have he' : Real.exp (-(2 * (m : ℝ) / ξ')) = e := by rw [he, neg_div]
  have hmono : hρ.kyFanNorm (k * q ^ (2 * m)) ≤ hρ.kyFanNorm n := hρpsd.kyFanNorm_mono hn
  -- The single state `E Ω`, with `E` the projection onto the `k` leading eigenvectors.
  set E := hρ.leadingEigenprojection k with hEdef
  have hspec := hρ.leadingEigenprojection_spec k
  have hE : IsStarProjection E :=
    ⟨hspec.2.1, Matrix.isHermitian_iff_isSelfAdjoint.mp hspec.1⟩
  set ψ0 := toEuclideanLin (ManyBody.place (interval L 0 j) E) Ω with hψ0
  set P := ‖ψ0‖ ^ 2 with hPdef0
  have hPk : P = hρ.kyFanNorm k := by
    rw [hPdef0, hψ0, Entropy.norm_sq_toEuclideanLin_localLift_eq_trace hE]
    exact hspec.2.2.2.2.1
  have hP2 : 1 / 2 ≤ P := hPk ▸ hlead
  have hP : 0 < P := by linarith only [hρ, hlead, hPk]
  have hPP : Eᴴ * E = E := by
    have h := hE.isSelfAdjoint.star_eq
    rw [star_eq_conjTranspose] at h
    rw [h, hE.isIdempotentElem.eq]
  have hinner : ⟪ψ0, ψ0⟫_ℂ = ⟪Ω, ψ0⟫_ℂ := by
    rw [hψ0, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_mul_apply, ← ManyBody.place_conjTranspose,
      ← ManyBody.place_mul, hPP]
  have hov0 : ‖⟪ψ0, Ω⟫_ℂ‖ = P := by
    rw [norm_inner_symm, ← hinner, inner_self_eq_norm_sq_to_K, norm_pow]
    simp [hPdef0]
  -- The trivial case: the bound is at least one.
  by_cases hs : 2 * C₁ ^ 2 / P * Real.exp (-(2 * m / ξ')) < 1
  swap
  · push Not at hs
    have hc : 2 * C₁ ^ 2 / P ≤ 4 * C₁ ^ 2 := by
      rw [div_le_iff₀ hP]; nlinarith only [sq_nonneg C₁, hρ, hlead, hPk]
    have hK0 : 0 ≤ hρ.kyFanNorm n := hρpsd.kyFanNorm_nonneg n
    rw [he'] at hs
    nlinarith only [Real.exp_pos (-(2 * m) / ξ'), hρ, hs, hc, hK0]
  obtain ⟨r', w', ψ', hw', hrank', hpos', hov'⟩ :=
    exists_mixture_rank_cutMatrix_le_overlap_of_factorization hq hΩ j hfact hk
      (fun _ : Fin 1 ↦ 1 / P) (fun _ ↦ ψ0) (fun _ ↦ by positivity)
      (fun _ ↦ (rank_cutMatrix_localLift_le j E Ω).trans
        (hspec.2.2.2.1.trans_le (min_le_left _ _)))
      (by simp only [Finset.univ_unique, Finset.sum_singleton]; field_simp; exact hPdef0.symm) hP
      (by simp only [Finset.univ_unique, Finset.sum_singleton, hov0]; field_simp) hs
  -- Pass to the coefficient vector across the cut.
  set cv : EuclideanSpace ℂ (Fin L → Fin q) → _ := fun x ↦
    WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) x) with hcv
  have hdot : ∀ x y, star (cv x) ⬝ᵥ cv y = ⟪x, y⟫_ℂ := fun x y ↦ star_cutVector_dotProduct j x y
  have hnormsq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), (star (cv x) ⬝ᵥ cv x).re = ‖x‖ ^ 2 := by
    intro x
    rw [hdot, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hΨ : star (cv Ω) ⬝ᵥ cv Ω = 1 := by
    rw [hdot, inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have htail := Matrix.one_sub_kyFanNorm_le_of_schmidtRank_mixture (cv Ω) hΨ
    (η := 2 * C₁ ^ 2 / P * Real.exp (-(2 * m / ξ'))) (by positivity) w'
    (fun i ↦ cv (ψ' i)) hw' hrank' (by simp only [hnormsq]; exact hpos')
    (by simp only [hnormsq]; simp only [hdot]; exact hov')
  -- The marginal is `C Cᴴ` for the cut matrix `C`.
  have hρeq : ManyBody.regionState (X := fun _ ↦ Fin q) Ω (interval L 0 j) =
      cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ :=
    ManyBody.regionState_eq_cutMatrix_mul_conjTranspose Ω (interval L 0 j)
  have hkf : ∀ {A B : Matrix (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j))
      (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j)) ℂ} (_ : A = B)
      (hA : A.IsHermitian) (hB : B.IsHermitian), hA.kyFanNorm (k * q ^ (2 * m)) =
        hB.kyFanNorm (k * q ^ (2 * m)) := by
    rintro A B rfl hA hB; rfl
  have hkey : hρ.kyFanNorm (k * q ^ (2 * m)) = (posSemidef_self_mul_conjTranspose
      (schmidtCoeffMatrix (cv Ω))).isHermitian.kyFanNorm (k * q ^ (2 * m)) :=
    hkf hρeq _ _
  have hc : 2 * C₁ ^ 2 / P ≤ 4 * C₁ ^ 2 := by
    rw [div_le_iff₀ hP]; nlinarith only [sq_nonneg C₁, hρ, hlead, hPk]
  rw [he'] at htail
  nlinarith only [Real.exp_pos (-(2 * m) / ξ'), hρ, hmono, htail, hkey, hc]

/-- **Hastings' Schmidt-tail constraint from the entropy.** Under the approximate factorization
of Lemma 1, if `k ≥ exp(2 S)/2` for the entropy `S` of the first `j` sites, then the mass of
the marginal beyond the `n` largest eigenvalues is at most `4 C₁² e^{-2m/ξ'}` whenever
`n ≥ k q^{2m}`. Hastings, arXiv:0705.2024v4, lines 526–544 (eqs. `k0Ent`, `constraint`). -/
theorem one_sub_kyFanNorm_le_of_factorization_of_entropy (hq : 1 ≤ q)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) (j : ℕ) {ξ' C₁ : ℝ}
    (hfact : ∀ m : ℕ, j + m ≤ L → ∃ (OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (SB SL SR : Finset (Fin L)),
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OB SB ∧ SB ⊆ interval L 0 (j + m) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL SL ∧ SL ⊆ interval L 0 j ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OR SR ∧ Disjoint SR (interval L 0 j) ∧
      ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
        C₁ * Real.exp (-(m / ξ')))
    {k : ℕ}
    (hk : Real.exp (2 * ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j)) / 2 ≤
      k)
    (m n : ℕ) (hn : k * q ^ (2 * m) ≤ n) :
    1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j) Ω).kyFanNorm n
      ≤ 4 * C₁ ^ 2 * Real.exp (-(2 * m) / ξ') := by
  exact one_sub_kyFanNorm_le_of_factorization hq hΩ j hfact
    (one_half_le_kyFanNorm_of_exp_two_mul_vonNeumannEntropy_le
      (ManyBody.regionState_posSemidef (X := fun _ ↦ Fin q) (interval L 0 j) Ω)
      (ManyBody.trace_regionState_eq_one hΩ) hk) m n hn

end TNLean.MPS.AreaLaw.Hastings
