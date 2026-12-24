/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryTransport
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
public import Mathlib.LinearAlgebra.UnitaryGroup
import TNLean.Tactic.MatrixReciprocalSmul
import Mathlib.Analysis.Complex.Basic

/-!
# Allowed virtual renormalizations of endpoint action decompositions

This file characterizes which virtual gauge and normalization changes on
`IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ => A) V W` preserve
both the exact action decomposition and the gauge-covariant slice-adjoint
criterion of `MixedEndpointGaugeAdjoint`:

1. **MPO virtual bond similarity (`P * Q = 1`, `Q * P = 1`):** any invertible
   (not necessarily unitary) bond similarity `T ↦ P T Q`, `W ↦ (P ⊗ I) W`,
   `V ↦ V (Q ⊗ I)` preserves `IsBiorthogonalDecomposition` and preserves the
   gauge-covariant slice-adjoint criterion with updated bond gauges
   `(P.map conj * G * Q', P' * H * Q.map conj)` and unchanged multiplicity
   matrices `(M, N)`.
2. **Action multiplicity basis change (`R * Rinv = 1`, `Rinv * R = 1`):** any
   invertible mixing of the multiplicity index preserves
   `IsBiorthogonalDecomposition`, and preserves the cross-coupling equations
   whenever `Rinv₀ * R₁ = κ • 1` and `R'₀ * Rinv'₁ = κ' • 1` (covering matched
   endpoint multiplicity gauges and all independent `m = 1` scalar rescalings).
3. **MPS virtual gauge (`S = s • U`, `s ≠ 0`, `U` unitary):** unitary-up-to-scalar
   virtual gauges on `A` preserve both `IsBiorthogonalDecomposition` and the
   gauge-covariant slice-adjoint criterion with identical `(G, H, M, N)`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631; see
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

namespace MPSTensor.MPOSymmetry

open MPOTensor

/-! ### Allowed virtual renormalizations of `IsBiorthogonalDecomposition` -/

section VirtualRenormalization

variable {d D χ χ' m m' : ℕ}

/-- Conjugate an MPO tensor on its virtual bond by invertible matrices `P, Q`. -/
def mpoBondGaugeTensor (P : Matrix (Fin χ') (Fin χ) ℂ) (Q : Matrix (Fin χ) (Fin χ') ℂ)
    (T : MPOTensor d χ) : MPOTensor d χ' :=
  fun p => P * T p * Q

/-- Transport an analysis map under MPO virtual bond similarity `Q`. -/
def mpoBondGaugeAnalysis (Q : Matrix (Fin χ) (Fin χ') ℂ)
    (V : Matrix (Fin D) (Fin (χ * D)) ℂ) : Matrix (Fin D) (Fin (χ' * D)) ℂ :=
  V * Matrix.reindex finProdFinEquiv finProdFinEquiv (Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))

/-- Transport a synthesis map under MPO virtual bond similarity `P`. -/
def mpoBondGaugeSynthesis (P : Matrix (Fin χ') (Fin χ) ℂ)
    (W : Matrix (Fin (χ * D)) (Fin D) ℂ) : Matrix (Fin (χ' * D)) (Fin D) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * W

private theorem mpoBondGaugeAnalysis_apply (Q : Matrix (Fin χ) (Fin χ') ℂ)
    (V : Matrix (Fin D) (Fin (χ * D)) ℂ) (l : Fin D) (β : Fin χ') (s : Fin D) :
    mpoBondGaugeAnalysis Q V l (finProdFinEquiv (β, s)) =
      ∑ δ : Fin χ, V l (finProdFinEquiv (δ, s)) * Q δ β := by
  simp only [mpoBondGaugeAnalysis, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_eq_single s]
  · simp [Matrix.kroneckerMap_apply]
  · intro t _ ht; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ht]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem mpoBondGaugeSynthesis_apply (P : Matrix (Fin χ') (Fin χ) ℂ)
    (W : Matrix (Fin (χ * D)) (Fin D) ℂ) (α : Fin χ') (r k : Fin D) :
    mpoBondGaugeSynthesis P W (finProdFinEquiv (α, r)) k =
      ∑ γ : Fin χ, P α γ * W (finProdFinEquiv (γ, r)) k := by
  simp only [mpoBondGaugeSynthesis, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [Matrix.kroneckerMap_apply]
  · intro t _ ht; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ht)]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem reindex_finProdFinEquiv_mul {a b c d e f : ℕ}
    (M : Matrix (Fin a × Fin b) (Fin c × Fin d) ℂ)
    (N : Matrix (Fin c × Fin d) (Fin e × Fin f) ℂ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv M *
        Matrix.reindex finProdFinEquiv finProdFinEquiv N =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (M * N) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private theorem reindex_finProdFinEquiv_one {a b : ℕ} :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) =
      1 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- An arbitrary (not necessarily unitary) invertible MPO virtual bond similarity
preserves exact biorthogonal action decompositions. -/
theorem IsBiorthogonalDecomposition.mpoBondGauge
    {A : MPSTensor d D} {T : MPOTensor d χ}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin m => A) V W)
    {P : Matrix (Fin χ') (Fin χ) ℂ} {Q : Matrix (Fin χ) (Fin χ') ℂ} (hQP : Q * P = 1) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (mpoBondGaugeTensor P Q T) A) (fun _ : Fin m => A)
      (fun μ => mpoBondGaugeAnalysis Q (V μ)) (fun μ => mpoBondGaugeSynthesis P (W μ)) where
  retract μ := by
    simp only [mpoBondGaugeAnalysis, mpoBondGaugeSynthesis, Matrix.mul_assoc]
    have hmid :
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
            W μ) = W μ := by
      rw [← Matrix.mul_assoc, reindex_finProdFinEquiv_mul, ← Matrix.mul_kronecker_mul, hQP,
        Matrix.mul_one, Matrix.one_kronecker_one, reindex_finProdFinEquiv_one, Matrix.one_mul]
    rw [hmid, h.retract μ]
  orthogonal μ ν hμν := by
    simp only [mpoBondGaugeAnalysis, mpoBondGaugeSynthesis, Matrix.mul_assoc]
    have hmid :
        Matrix.reindex finProdFinEquiv finProdFinEquiv (Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
            W ν) = W ν := by
      rw [← Matrix.mul_assoc, reindex_finProdFinEquiv_mul, ← Matrix.mul_kronecker_mul, hQP,
        Matrix.mul_one, Matrix.one_kronecker_one, reindex_finProdFinEquiv_one, Matrix.one_mul]
    rw [hmid, h.orthogonal μ ν hμν]
  letter i := by
    have hact : MPOTensor.actTensor (mpoBondGaugeTensor P Q T) A i =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
          MPOTensor.actTensor T A i *
          Matrix.reindex finProdFinEquiv finProdFinEquiv (Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      simp only [MPOTensor.actTensor, mpoBondGaugeTensor, Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hact, h.letter i]
    simp only [mpoBondGaugeSynthesis, mpoBondGaugeAnalysis, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_assoc]

/-- Any invertible MPO virtual bond similarity (even non-unitary) preserves the
gauge-covariant slice-adjoint criterion, keeping the multiplicity matrices
`(M, N)` unchanged and updating `(G, H)` to `(P.map conj * G * Q', P' * H * Q.map conj)`. -/
theorem mpoBondGauge_preserves_slice_adjoint
    {χ₁ χ₁' : ℕ} {T : MPOTensor d χ} {T' : MPOTensor d χ₁}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ₁ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {W' : Fin m' → Matrix (Fin (χ₁ * D)) (Fin D) ℂ}
    {G : Matrix (Fin χ) (Fin χ₁) ℂ} {H : Matrix (Fin χ₁) (Fin χ) ℂ}
    {M N : Matrix (Fin m) (Fin m') ℂ}
    {P : Matrix (Fin χ') (Fin χ) ℂ} {Q : Matrix (Fin χ) (Fin χ') ℂ}
    {P' : Matrix (Fin χ₁') (Fin χ₁) ℂ} {Q' : Matrix (Fin χ₁) (Fin χ₁') ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP'Q' : P' * Q' = 1) (hQ'P' : Q' * P' = 1)
    (hGH : G * H = 1) (hHG : H * G = 1)
    (hT : ∀ i j, physicalAdjointTensor T (i, j) = G * T' (i, j) * H)
    (hW : ∀ μ α r k, star (W μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M μ ν * ∑ α', G α α' * W' ν (finProdFinEquiv (α', k)) r)
    (hV : ∀ μ β l s, star (V μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N μ ν * ∑ β', V' ν s (finProdFinEquiv (β', l)) * H β' β) :
    let Gtilde : Matrix (Fin χ') (Fin χ₁') ℂ := P.map (starRingEnd ℂ) * G * Q'
    let Htilde : Matrix (Fin χ₁') (Fin χ') ℂ := P' * H * Q.map (starRingEnd ℂ)
    Gtilde * Htilde = 1 ∧ Htilde * Gtilde = 1 ∧
      (∀ i j, physicalAdjointTensor (mpoBondGaugeTensor P Q T) (i, j) =
        Gtilde * mpoBondGaugeTensor P' Q' T' (i, j) * Htilde) ∧
      (∀ μ α r k, star (mpoBondGaugeSynthesis P (W μ) (finProdFinEquiv (α, r)) k) =
        ∑ ν, M μ ν * ∑ α', Gtilde α α' *
          mpoBondGaugeSynthesis P' (W' ν) (finProdFinEquiv (α', k)) r) ∧
      (∀ μ β l s, star (mpoBondGaugeAnalysis Q (V μ) l (finProdFinEquiv (β, s))) =
        ∑ ν, N μ ν * ∑ β',
          mpoBondGaugeAnalysis Q' (V' ν) s (finProdFinEquiv (β', l)) * Htilde β' β) := by
  dsimp only
  have hPQc : P.map (starRingEnd ℂ) * Q.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  have hQPc : Q.map (starRingEnd ℂ) * P.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (P.map (starRingEnd ℂ) * G * Q') * (P' * H * Q.map (starRingEnd ℂ))
        = P.map (starRingEnd ℂ) * G * (Q' * P') * H * Q.map (starRingEnd ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = P.map (starRingEnd ℂ) * (G * H) * Q.map (starRingEnd ℂ) := by
            rw [hQ'P', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hGH, Matrix.mul_one, hPQc]
  · calc (P' * H * Q.map (starRingEnd ℂ)) * (P.map (starRingEnd ℂ) * G * Q')
        = P' * H * (Q.map (starRingEnd ℂ) * P.map (starRingEnd ℂ)) * G * Q' := by
            simp only [Matrix.mul_assoc]
      _ = P' * (H * G) * Q' := by
            rw [hQPc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hHG, Matrix.mul_one, hP'Q']
  · intro i j
    have hmap : physicalAdjointTensor (mpoBondGaugeTensor P Q T) (i, j) =
        P.map (starRingEnd ℂ) * physicalAdjointTensor T (i, j) * Q.map (starRingEnd ℂ) := by
      ext α β
      simp only [physicalAdjointTensor_apply, mpoBondGaugeTensor, Matrix.mul_apply,
        Matrix.map_apply, star_sum, star_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => ?_
      simp only [starRingEnd_apply]
      ring
    rw [hmap, hT i j]
    calc P.map (starRingEnd ℂ) * (G * T' (i, j) * H) * Q.map (starRingEnd ℂ)
        = (P.map (starRingEnd ℂ) * G) * (Q' * P') * T' (i, j) * (Q' * P') *
            (H * Q.map (starRingEnd ℂ)) := by
            rw [hQ'P']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (P.map (starRingEnd ℂ) * G * Q') * (P' * T' (i, j) * Q') *
            (P' * H * Q.map (starRingEnd ℂ)) := by simp only [Matrix.mul_assoc]
  · intro μ α r k
    rw [mpoBondGaugeSynthesis_apply, star_sum]
    simp_rw [star_mul', hW, mpoBondGaugeSynthesis_apply]
    have hW'_rec (ν : Fin m') (γ' : Fin χ₁) :
        W' ν (finProdFinEquiv (γ', k)) r =
          ∑ α' : Fin χ₁', Q' γ' α' * ∑ δ : Fin χ₁, P' α' δ * W' ν (finProdFinEquiv (δ, k)) r := by
      calc W' ν (finProdFinEquiv (γ', k)) r
          = ∑ δ : Fin χ₁, (1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) γ' δ *
              W' ν (finProdFinEquiv (δ, k)) r := by simp [Matrix.one_apply]
        _ = ∑ δ : Fin χ₁, (∑ α' : Fin χ₁', Q' γ' α' * P' α' δ) *
              W' ν (finProdFinEquiv (δ, k)) r := by
            rw [← hQ'P']; simp only [Matrix.mul_apply]
        _ = ∑ α' : Fin χ₁', Q' γ' α' *
              ∑ δ : Fin χ₁, P' α' δ * W' ν (finProdFinEquiv (δ, k)) r := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun δ _ => by ring
    calc ∑ γ : Fin χ, star (P α γ) *
            ∑ ν : Fin m', M μ ν * ∑ γ' : Fin χ₁, G γ γ' * W' ν (finProdFinEquiv (γ', k)) r
        = ∑ ν : Fin m', M μ ν * ∑ γ : Fin χ, ∑ γ' : Fin χ₁,
            P.map (starRingEnd ℂ) α γ * G γ γ' * W' ν (finProdFinEquiv (γ', k)) r := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun γ _ =>
            Finset.sum_congr rfl fun γ' _ => by
              simp only [Matrix.map_apply, starRingEnd_apply]; ring
      _ = ∑ ν : Fin m', M μ ν * ∑ α' : Fin χ₁',
            (P.map (starRingEnd ℂ) * G * Q') α α' *
              ∑ δ : Fin χ₁, P' α' δ * W' ν (finProdFinEquiv (δ, k)) r := by
          refine Finset.sum_congr rfl fun ν _ => congrArg (M μ ν * ·) ?_
          have hsub : ∑ γ : Fin χ, ∑ γ' : Fin χ₁,
              P.map (starRingEnd ℂ) α γ * G γ γ' * W' ν (finProdFinEquiv (γ', k)) r =
              ∑ γ : Fin χ, ∑ γ' : Fin χ₁, ∑ α' : Fin χ₁',
                P.map (starRingEnd ℂ) α γ * G γ γ' *
                  (Q' γ' α' * ∑ δ : Fin χ₁, P' α' δ * W' ν (finProdFinEquiv (δ, k)) r) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
            rw [hW'_rec ν γ', Finset.mul_sum]
          rw [hsub, Finset.sum_comm]
          conv_lhs => arg 2; ext γ'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => by ring
  · intro μ β l s
    rw [mpoBondGaugeAnalysis_apply, star_sum]
    simp_rw [star_mul', hV, mpoBondGaugeAnalysis_apply]
    have hV'_rec (ν : Fin m') (δ' : Fin χ₁) :
        V' ν s (finProdFinEquiv (δ', l)) =
          ∑ β' : Fin χ₁', (∑ γ : Fin χ₁, V' ν s (finProdFinEquiv (γ, l)) * Q' γ β') *
            P' β' δ' := by
      calc V' ν s (finProdFinEquiv (δ', l))
          = ∑ γ : Fin χ₁, V' ν s (finProdFinEquiv (γ, l)) *
              (1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) γ δ' := by simp [Matrix.one_apply]
        _ = ∑ γ : Fin χ₁, V' ν s (finProdFinEquiv (γ, l)) *
              ∑ β' : Fin χ₁', Q' γ β' * P' β' δ' := by
            rw [← hQ'P']; simp only [Matrix.mul_apply]
        _ = ∑ β' : Fin χ₁', (∑ γ : Fin χ₁, V' ν s (finProdFinEquiv (γ, l)) * Q' γ β') *
              P' β' δ' := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun γ _ => by ring
    calc ∑ δ : Fin χ,
            (∑ ν : Fin m', N μ ν * ∑ δ' : Fin χ₁, V' ν s (finProdFinEquiv (δ', l)) * H δ' δ) *
              star (Q δ β)
        = ∑ ν : Fin m', N μ ν * ∑ δ : Fin χ, ∑ δ' : Fin χ₁,
            V' ν s (finProdFinEquiv (δ', l)) * (H δ' δ * Q.map (starRingEnd ℂ) δ β) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun δ' _ => by
            simp only [Matrix.map_apply, starRingEnd_apply]; ring
      _ = ∑ ν : Fin m', N μ ν * ∑ β' : Fin χ₁',
            (∑ γ : Fin χ₁, V' ν s (finProdFinEquiv (γ, l)) * Q' γ β') *
              (P' * H * Q.map (starRingEnd ℂ)) β' β := by
          refine Finset.sum_congr rfl fun ν _ => congrArg (N μ ν * ·) ?_
          have hsub : ∑ δ : Fin χ, ∑ δ' : Fin χ₁,
              V' ν s (finProdFinEquiv (δ', l)) * (H δ' δ * Q.map (starRingEnd ℂ) δ β) =
              ∑ δ : Fin χ, ∑ δ' : Fin χ₁, ∑ β' : Fin χ₁',
                ((∑ γ : Fin χ₁, V' ν s (finProdFinEquiv (γ, l)) * Q' γ β') * P' β' δ') *
                  (H δ' δ * Q.map (starRingEnd ℂ) δ β) := by
            refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => ?_
            rw [hV'_rec ν δ', Finset.sum_mul]
          rw [hsub, Finset.sum_comm]
          conv_lhs => arg 2; ext δ'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ =>
            Finset.sum_congr rfl fun γ _ => by ring

/-- Change of basis `R` on the action multiplicity index of analysis maps. -/
def multGaugeAnalysis (R : Matrix (Fin m) (Fin m) ℂ)
    (V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ) :
    Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ :=
  fun μ => ∑ ν, R μ ν • V ν

/-- Dual change of basis `Rinv` on the action multiplicity index of synthesis maps. -/
def multGaugeSynthesis (Rinv : Matrix (Fin m) (Fin m) ℂ)
    (W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ) :
    Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ :=
  fun μ => ∑ ν, Rinv ν μ • W ν

/-- An invertible change of basis on the action multiplicity index preserves
`IsBiorthogonalDecomposition`. -/
theorem IsBiorthogonalDecomposition.multGauge
    {A : MPSTensor d D} {T : MPOTensor d χ}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin m => A) V W)
    {R Rinv : Matrix (Fin m) (Fin m) ℂ} (hRR : R * Rinv = 1) (hRinvR : Rinv * R = 1) :
    IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin m => A)
      (multGaugeAnalysis R V) (multGaugeSynthesis Rinv W) where
  retract μ := by
    simp only [multGaugeAnalysis, multGaugeSynthesis, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ ν : Fin m, ∑ τ : Fin m, (Rinv τ μ * R μ ν) • (V ν * W τ)
        = ∑ ν : Fin m, (R μ ν * Rinv ν μ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_eq_single ν]
          · rw [h.retract ν, mul_comm]
          · intro τ _ hτ; rw [h.orthogonal ν τ (Ne.symm hτ), smul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      _ = (∑ ν : Fin m, R μ ν * Rinv ν μ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          rw [← Finset.sum_smul]
      _ = 1 := by
          have hdiag := congrFun (congrFun hRR μ) μ
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
          rw [hdiag, one_smul]
  orthogonal μ ρ hμρ := by
    simp only [multGaugeAnalysis, multGaugeSynthesis, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ ν : Fin m, ∑ τ : Fin m, (Rinv τ ρ * R μ ν) • (V ν * W τ)
        = ∑ ν : Fin m, (R μ ν * Rinv ν ρ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_eq_single ν]
          · rw [h.retract ν, mul_comm]
          · intro τ _ hτ; rw [h.orthogonal ν τ (Ne.symm hτ), smul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      _ = (∑ ν : Fin m, R μ ν * Rinv ν ρ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          rw [← Finset.sum_smul]
      _ = 0 := by
          have hoff := congrFun (congrFun hRR μ) ρ
          simp only [Matrix.mul_apply, Matrix.one_apply_ne hμρ] at hoff
          rw [hoff, zero_smul]
  letter i := by
    rw [h.letter i]
    simp only [multGaugeSynthesis, multGaugeAnalysis, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    calc ∑ ν : Fin m, W ν * A i * V ν
        = ∑ ν : Fin m, ∑ τ : Fin m, (Rinv * R) ν τ • (W ν * A i * V τ) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_eq_single ν]
          · rw [hRinvR, Matrix.one_apply_eq, one_smul]
          · intro τ _ hτ; rw [hRinvR, Matrix.one_apply_ne (Ne.symm hτ), zero_smul]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      _ = ∑ μ : Fin m, ∑ ν : Fin m, ∑ τ : Fin m, (Rinv ν μ * R μ τ) • (W ν * A i * V τ) := by
          simp only [Matrix.mul_apply, Finset.sum_smul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext ν; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ μ : Fin m, ∑ τ : Fin m, ∑ ν : Fin m, (R μ τ * Rinv ν μ) • (W ν * A i * V τ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ν _ => by
            rw [mul_comm (Rinv ν μ) (R μ τ)]

/-- Under invertible multiplicity basis changes `(R, Rinv)` and `(R', Rinv')`,
the slice-adjoint identities transform by `M ↦ (Rinv.map conj)ᵀ * M * (R')ᵀ`
and `N ↦ R.map conj * N * Rinv'`. -/
theorem multGauge_preserves_slice_adjoint
    {χ₁ : ℕ} {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ₁ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {W' : Fin m' → Matrix (Fin (χ₁ * D)) (Fin D) ℂ}
    {G : Matrix (Fin χ) (Fin χ₁) ℂ} {H : Matrix (Fin χ₁) (Fin χ) ℂ}
    {M N : Matrix (Fin m) (Fin m') ℂ}
    {R Rinv : Matrix (Fin m) (Fin m) ℂ} {R' Rinv' : Matrix (Fin m') (Fin m') ℂ}
    (hRinv'R' : Rinv' * R' = 1)
    (hW : ∀ μ α r k, star (W μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M μ ν * ∑ α', G α α' * W' ν (finProdFinEquiv (α', k)) r)
    (hV : ∀ μ β l s, star (V μ l (finProdFinEquiv (β, s))) =
      ∑ ν, N μ ν * ∑ β', V' ν s (finProdFinEquiv (β', l)) * H β' β) :
    let Mtilde := (Rinv.map (starRingEnd ℂ))ᵀ * M * (R')ᵀ
    let Ntilde := R.map (starRingEnd ℂ) * N * Rinv'
    (∀ μ α r k, star (multGaugeSynthesis Rinv W μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, Mtilde μ ν * ∑ α', G α α' *
        multGaugeSynthesis Rinv' W' ν (finProdFinEquiv (α', k)) r) ∧
    (∀ μ β l s, star (multGaugeAnalysis R V μ l (finProdFinEquiv (β, s))) =
      ∑ ν, Ntilde μ ν * ∑ β',
        multGaugeAnalysis R' V' ν s (finProdFinEquiv (β', l)) * H β' β) := by
  dsimp only
  constructor
  · intro μ α r k
    have hW'_rec (τ : Fin m') (α' : Fin χ₁) :
        W' τ (finProdFinEquiv (α', k)) r =
          ∑ ν : Fin m', R' ν τ * multGaugeSynthesis Rinv' W' ν (finProdFinEquiv (α', k)) r := by
      simp only [multGaugeSynthesis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single τ]
      · have hdiag := congrFun (congrFun hRinv'R' τ) τ
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, Finset.sum_congr rfl fun ν _ => mul_comm (R' ν τ) (Rinv' τ ν),
          hdiag, one_mul]
      · intro σ _ hσ
        have hoff := congrFun (congrFun hRinv'R' σ) τ
        simp only [Matrix.mul_apply, Matrix.one_apply_ne hσ] at hoff
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, Finset.sum_congr rfl fun ν _ => mul_comm (R' ν τ) (Rinv' σ ν),
          hoff, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    conv_lhs =>
      simp only [multGaugeSynthesis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
        star_mul', hW]
    calc ∑ ρ : Fin m, star (Rinv ρ μ) *
            ∑ τ : Fin m', M ρ τ * ∑ α' : Fin χ₁, G α α' * W' τ (finProdFinEquiv (α', k)) r
        = ∑ ρ : Fin m, ∑ τ : Fin m', ∑ ν : Fin m',
            (star (Rinv ρ μ) * M ρ τ * R' ν τ) *
              ∑ α' : Fin χ₁, G α α' *
                multGaugeSynthesis Rinv' W' ν (finProdFinEquiv (α', k)) r := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hsub : ∑ α' : Fin χ₁, G α α' * W' τ (finProdFinEquiv (α', k)) r =
              ∑ α' : Fin χ₁, ∑ ν : Fin m', G α α' *
                (R' ν τ * multGaugeSynthesis Rinv' W' ν (finProdFinEquiv (α', k)) r) := by
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [hW'_rec τ α', Finset.mul_sum]
          rw [hsub, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => by ring
      _ = ∑ ν : Fin m', ((Rinv.map (starRingEnd ℂ))ᵀ * M * R'ᵀ) μ ν *
            ∑ α' : Fin χ₁, G α α' *
              multGaugeSynthesis Rinv' W' ν (finProdFinEquiv (α', k)) r := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext τ; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp_rw [← Finset.sum_mul]
          congr 1
  · intro μ β l s
    have hV'_rec (τ : Fin m') (β' : Fin χ₁) :
        V' τ s (finProdFinEquiv (β', l)) =
          ∑ ν : Fin m', Rinv' τ ν * multGaugeAnalysis R' V' ν s (finProdFinEquiv (β', l)) := by
      simp only [multGaugeAnalysis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single τ]
      · have hdiag := congrFun (congrFun hRinv'R' τ) τ
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hdiag, one_mul]
      · intro σ _ hσ
        have hoff := congrFun (congrFun hRinv'R' τ) σ
        simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hσ)] at hoff
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hoff, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    conv_lhs =>
      simp only [multGaugeAnalysis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
        star_mul', hV]
    calc ∑ ρ : Fin m, star (R μ ρ) *
            ∑ τ : Fin m', N ρ τ * ∑ β' : Fin χ₁, V' τ s (finProdFinEquiv (β', l)) * H β' β
        = ∑ ρ : Fin m, ∑ τ : Fin m', ∑ ν : Fin m',
            (star (R μ ρ) * N ρ τ * Rinv' τ ν) *
              ∑ β' : Fin χ₁, multGaugeAnalysis R' V' ν s (finProdFinEquiv (β', l)) * H β' β := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hsub : ∑ β' : Fin χ₁, V' τ s (finProdFinEquiv (β', l)) * H β' β =
              ∑ β' : Fin χ₁, ∑ ν : Fin m',
                (Rinv' τ ν * multGaugeAnalysis R' V' ν s (finProdFinEquiv (β', l))) * H β' β := by
            refine Finset.sum_congr rfl fun β' _ => ?_
            rw [hV'_rec τ β', Finset.sum_mul]
          rw [hsub, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β' _ => by ring
      _ = ∑ ν : Fin m', (R.map (starRingEnd ℂ) * N * Rinv') μ ν *
            ∑ β' : Fin χ₁, multGaugeAnalysis R' V' ν s (finProdFinEquiv (β', l)) * H β' β := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext τ; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp_rw [← Finset.sum_mul]
          congr 1

/-- When endpoint multiplicity gauges satisfy `Rinv₀ * R₁ = κ • 1` and
`R'₀ * Rinv'₁ = κ' • 1` (for example, matched endpoint gauges `R₀ = R₁`,
`R'₀ = R'₁`, or any independent `m = 1` scalar rescalings), the transformed
multiplicity matrices still satisfy the cross-coupling equations. -/
theorem multGauge_preserves_coupling
    {M₀ N₀ M₁ N₁ : Matrix (Fin m) (Fin m') ℂ} {c κ κ' : ℂ}
    {R₀ Rinv₀ R₁ Rinv₁ : Matrix (Fin m) (Fin m) ℂ}
    {R'₀ Rinv'₀ R'₁ Rinv'₁ : Matrix (Fin m') (Fin m') ℂ}
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (hR₀ : R₀ * Rinv₀ = 1) (hR₁ : Rinv₁ * R₁ = 1)
    (hR'₀ : Rinv'₀ * R'₀ = 1) (hR'₁ : R'₁ * Rinv'₁ = 1)
    (hrel : Rinv₀ * R₁ = κ • 1) (hrel' : R'₀ * Rinv'₁ = κ' • 1)
    (hMN₀₁ : M₀ᵀ * N₁ = c⁻¹ • (1 : Matrix (Fin m') (Fin m') ℂ))
    (hMN₁₀ : M₁ᵀ * N₀ = c • (1 : Matrix (Fin m') (Fin m') ℂ)) :
    let ctilde := (star κ)⁻¹ * κ'⁻¹ * c
    ((Rinv₀.map (starRingEnd ℂ))ᵀ * M₀ * (R'₀)ᵀ)ᵀ * (R₁.map (starRingEnd ℂ) * N₁ * Rinv'₁) =
        ctilde⁻¹ • (1 : Matrix (Fin m') (Fin m') ℂ) ∧
      ((Rinv₁.map (starRingEnd ℂ))ᵀ * M₁ * (R'₁)ᵀ)ᵀ * (R₀.map (starRingEnd ℂ) * N₀ * Rinv'₀) =
        ctilde • (1 : Matrix (Fin m') (Fin m') ℂ) := by
  dsimp only
  have hrel_inv : Rinv₁ * R₀ = κ⁻¹ • 1 := by
    have h1 : (Rinv₁ * R₀) * (Rinv₀ * R₁) = 1 := by
      calc (Rinv₁ * R₀) * (Rinv₀ * R₁) = Rinv₁ * (R₀ * Rinv₀) * R₁ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR₀, Matrix.mul_one, hR₁]
    rw [hrel, Matrix.mul_smul, Matrix.mul_one] at h1
    calc Rinv₁ * R₀ = κ⁻¹ • (κ • (Rinv₁ * R₀)) := by
          rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
      _ = κ⁻¹ • 1 := by rw [h1]
  have hrel'_inv : R'₁ * Rinv'₀ = κ'⁻¹ • 1 := by
    have h1 : (R'₁ * Rinv'₀) * (R'₀ * Rinv'₁) = 1 := by
      calc (R'₁ * Rinv'₀) * (R'₀ * Rinv'₁) = R'₁ * (Rinv'₀ * R'₀) * Rinv'₁ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hR'₀, Matrix.mul_one, hR'₁]
    rw [hrel', Matrix.mul_smul, Matrix.mul_one] at h1
    calc R'₁ * Rinv'₀ = κ'⁻¹ • (κ' • (R'₁ * Rinv'₀)) := by
          rw [smul_smul, inv_mul_cancel₀ hκ', one_smul]
      _ = κ'⁻¹ • 1 := by rw [h1]
  have hmap_rel : Rinv₀.map (starRingEnd ℂ) * R₁.map (starRingEnd ℂ) = star κ • 1 := by
    rw [← Matrix.map_mul, hrel]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hmap_rel_inv : Rinv₁.map (starRingEnd ℂ) * R₀.map (starRingEnd ℂ) = (star κ)⁻¹ • 1 := by
    rw [← Matrix.map_mul, hrel_inv]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  constructor
  · calc ((Rinv₀.map (starRingEnd ℂ))ᵀ * M₀ * R'₀ᵀ)ᵀ * (R₁.map (starRingEnd ℂ) * N₁ * Rinv'₁)
        = R'₀ * M₀ᵀ * (Rinv₀.map (starRingEnd ℂ) * R₁.map (starRingEnd ℂ)) * N₁ * Rinv'₁ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = star κ • (R'₀ * (M₀ᵀ * N₁) * Rinv'₁) := by
            rw [hmap_rel]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.mul_assoc]
      _ = (star κ * c⁻¹ * κ') • 1 := by
            rw [hMN₀₁]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hrel',
              smul_smul]
            congr 1; ring
      _ = ((star κ)⁻¹ * κ'⁻¹ * c)⁻¹ • 1 := by
            congr 1; simp only [mul_inv, inv_inv]; ring
  · calc ((Rinv₁.map (starRingEnd ℂ))ᵀ * M₁ * R'₁ᵀ)ᵀ * (R₀.map (starRingEnd ℂ) * N₀ * Rinv'₀)
        = R'₁ * M₁ᵀ * (Rinv₁.map (starRingEnd ℂ) * R₀.map (starRingEnd ℂ)) * N₀ * Rinv'₀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (star κ)⁻¹ • (R'₁ * (M₁ᵀ * N₀) * Rinv'₀) := by
            rw [hmap_rel_inv]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.mul_assoc]
      _ = ((star κ)⁻¹ * c * κ'⁻¹) • 1 := by
            rw [hMN₁₀]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hrel'_inv,
              smul_smul]
            congr 1; ring
      _ = ((star κ)⁻¹ * κ'⁻¹ * c) • 1 := by congr 1; ring

/-- Transport an analysis map under an MPS virtual gauge `S` with inverse `Sinv`. -/
def mpsVirtualGaugeAnalysis (S Sinv : Matrix (Fin D) (Fin D) ℂ)
    (V : Matrix (Fin D) (Fin (χ * D)) ℂ) : Matrix (Fin D) (Fin (χ * D)) ℂ :=
  S * V * Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ Sinv)

/-- Transport a synthesis map under an MPS virtual gauge `S` with inverse `Sinv`. -/
def mpsVirtualGaugeSynthesis (S Sinv : Matrix (Fin D) (Fin D) ℂ)
    (W : Matrix (Fin (χ * D)) (Fin D) ℂ) : Matrix (Fin (χ * D)) (Fin D) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ S) * W * Sinv

private theorem mpsVirtualGaugeAnalysis_apply (S Sinv : Matrix (Fin D) (Fin D) ℂ)
    (V : Matrix (Fin D) (Fin (χ * D)) ℂ) (l : Fin D) (β : Fin χ) (s : Fin D) :
    mpsVirtualGaugeAnalysis S Sinv V l (finProdFinEquiv (β, s)) =
      ∑ a : Fin D, ∑ b : Fin D, S l a * V a (finProdFinEquiv (β, b)) * Sinv b s := by
  simp only [mpsVirtualGaugeAnalysis, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single β]
  · simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      Finset.sum_mul]
    exact Finset.sum_comm
  · intro γ _ hγ; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hγ]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem mpsVirtualGaugeSynthesis_apply (S Sinv : Matrix (Fin D) (Fin D) ℂ)
    (W : Matrix (Fin (χ * D)) (Fin D) ℂ) (α : Fin χ) (r k : Fin D) :
    mpsVirtualGaugeSynthesis S Sinv W (finProdFinEquiv (α, r)) k =
      ∑ a : Fin D, ∑ b : Fin D, S r a * W (finProdFinEquiv (α, a)) b * Sinv b k := by
  simp only [mpsVirtualGaugeSynthesis, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  trans ∑ b : Fin D, (∑ a : Fin D, S r a * W (finProdFinEquiv (α, a)) b) * Sinv b k
  · refine Finset.sum_congr rfl fun b _ => congrArg (· * Sinv b k) ?_
    rw [Finset.sum_eq_single α]
    · simp [Matrix.kroneckerMap_apply]
    · intro γ _ hγ; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hγ)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp_rw [Finset.sum_mul]
    exact Finset.sum_comm

/-- An invertible MPS virtual gauge `A i ↦ S * A i * Sinv` preserves
`IsBiorthogonalDecomposition`. -/
theorem IsBiorthogonalDecomposition.mpsVirtualGauge
    {A : MPSTensor d D} {T : MPOTensor d χ}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin m => A) V W)
    {S Sinv : Matrix (Fin D) (Fin D) ℂ} (hSS : S * Sinv = 1) (hSinvS : Sinv * S = 1) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor T (fun i => S * A i * Sinv))
      (fun _ : Fin m => fun i => S * A i * Sinv)
      (fun μ => mpsVirtualGaugeAnalysis S Sinv (V μ))
      (fun μ => mpsVirtualGaugeSynthesis S Sinv (W μ)) where
  retract μ := by
    simp only [mpsVirtualGaugeAnalysis, mpsVirtualGaugeSynthesis, Matrix.mul_assoc]
    have hmid :
        Matrix.reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ Sinv) *
          (Matrix.reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ S) * (W μ * Sinv)) = W μ * Sinv := by
      rw [← Matrix.mul_assoc, reindex_finProdFinEquiv_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hSinvS, Matrix.one_kronecker_one, reindex_finProdFinEquiv_one,
        Matrix.one_mul]
    rw [hmid, ← Matrix.mul_assoc (V μ), h.retract μ, Matrix.one_mul, hSS]
  orthogonal μ ν hμν := by
    simp only [mpsVirtualGaugeAnalysis, mpsVirtualGaugeSynthesis, Matrix.mul_assoc]
    have hmid :
        Matrix.reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ Sinv) *
          (Matrix.reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ S) * (W ν * Sinv)) = W ν * Sinv := by
      rw [← Matrix.mul_assoc, reindex_finProdFinEquiv_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hSinvS, Matrix.one_kronecker_one, reindex_finProdFinEquiv_one,
        Matrix.one_mul]
    rw [hmid, ← Matrix.mul_assoc (V μ), h.orthogonal μ ν hμν, Matrix.zero_mul, Matrix.mul_zero]
  letter i := by
    have hact : MPOTensor.actTensor T (fun j => S * A j * Sinv) i =
        Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ S) *
          MPOTensor.actTensor T A i *
          Matrix.reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ Sinv) := by
      simp only [MPOTensor.actTensor, Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hact, h.letter i]
    simp only [mpsVirtualGaugeSynthesis, mpsVirtualGaugeAnalysis, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h1 : Sinv * (S * (A i * (Sinv * (S * V μ)))) = A i * V μ := by
      rw [← Matrix.mul_assoc Sinv S, hSinvS, Matrix.one_mul, ← Matrix.mul_assoc Sinv S, hSinvS,
        Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using congrArg
      (fun X => Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ S) * (W μ * (X *
          Matrix.reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin χ) (Fin χ) ℂ) ⊗ₖ Sinv)))) h1.symm

/-- A unitary-up-to-scalar MPS virtual gauge `S = s • U` (`s ≠ 0`, `U` unitary)
preserves the gauge-covariant slice-adjoint criterion with the exact same
`(G, H, M, N)`. -/
theorem mpsVirtualGauge_unitary_preserves_slice_adjoint
    {χ₁ : ℕ} {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {V' : Fin m' → Matrix (Fin D) (Fin (χ₁ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    {W' : Fin m' → Matrix (Fin (χ₁ * D)) (Fin D) ℂ}
    {G : Matrix (Fin χ) (Fin χ₁) ℂ} {H : Matrix (Fin χ₁) (Fin χ) ℂ}
    {M N : Matrix (Fin m) (Fin m') ℂ}
    {s : ℂ} (hs : s ≠ 0) {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hW : ∀ μ α r k, star (W μ (finProdFinEquiv (α, r)) k) =
      ∑ ν, M μ ν * ∑ α', G α α' * W' ν (finProdFinEquiv (α', k)) r)
    (hV : ∀ μ β l s', star (V μ l (finProdFinEquiv (β, s'))) =
      ∑ ν, N μ ν * ∑ β', V' ν s' (finProdFinEquiv (β', l)) * H β' β) :
    let S := s • U
    let Sinv := s⁻¹ • Uᴴ
    S * Sinv = 1 ∧ Sinv * S = 1 ∧
    (∀ μ α r k, star (mpsVirtualGaugeSynthesis S Sinv (W μ) (finProdFinEquiv (α, r)) k) =
      ∑ ν, M μ ν * ∑ α', G α α' *
        mpsVirtualGaugeSynthesis S Sinv (W' ν) (finProdFinEquiv (α', k)) r) ∧
    (∀ μ β l s', star (mpsVirtualGaugeAnalysis S Sinv (V μ) l (finProdFinEquiv (β, s'))) =
      ∑ ν, N μ ν * ∑ β',
        mpsVirtualGaugeAnalysis S Sinv (V' ν) s' (finProdFinEquiv (β', l)) * H β' β) := by
  dsimp only
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have hconj_ss : star s * star s⁻¹ = 1 := by
    rw [← star_mul, mul_comm, hss, star_one]
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  have hUHU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hss, one_smul, hUU]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, hUHU]
  · intro μ α r k
    simp only [mpsVirtualGaugeSynthesis_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, star_sum, star_mul', hW, star_star]
    calc ∑ a : Fin D, ∑ b : Fin D,
            star s * star (U r a) *
              (∑ ν : Fin m', M μ ν * ∑ α' : Fin χ₁, G α α' * W' ν (finProdFinEquiv (α', b)) a) *
              (star s⁻¹ * U k b)
        = ∑ a : Fin D, ∑ b : Fin D, ∑ ν : Fin m', ∑ α' : Fin χ₁,
            (star s * star s⁻¹) *
              (M μ ν * (G α α' * (U k b * W' ν (finProdFinEquiv (α', b)) a * star (U r a)))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α' _ => by ring
      _ = ∑ ν : Fin m', M μ ν * ∑ α' : Fin χ₁, G α α' *
            ∑ b : Fin D, ∑ a : Fin D,
              s * U k b * W' ν (finProdFinEquiv (α', b)) a * (s⁻¹ * star (U r a)) := by
          simp_rw [hconj_ss, one_mul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          linear_combination
            -(M μ ν * (G α α' * (U k b * W' ν (finProdFinEquiv (α', b)) a * star (U r a)))) *
              hss
  · intro μ β l s'
    simp only [mpsVirtualGaugeAnalysis_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, star_sum, star_mul', hV, star_star]
    calc ∑ a : Fin D, ∑ b : Fin D,
            star s * star (U l a) *
              (∑ ν : Fin m', N μ ν * ∑ β' : Fin χ₁, V' ν b (finProdFinEquiv (β', a)) * H β' β) *
              (star s⁻¹ * U s' b)
        = ∑ a : Fin D, ∑ b : Fin D, ∑ ν : Fin m', ∑ β' : Fin χ₁,
            (star s * star s⁻¹) *
              (N μ ν * ((U s' b * V' ν b (finProdFinEquiv (β', a)) * star (U l a)) * H β' β)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β' _ => by ring
      _ = ∑ ν : Fin m', N μ ν * ∑ β' : Fin χ₁,
            (∑ b : Fin D, ∑ a : Fin D,
              s * U s' b * V' ν b (finProdFinEquiv (β', a)) * (s⁻¹ * star (U l a))) *
              H β' β := by
          simp_rw [hconj_ss, one_mul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          linear_combination
            -(N μ ν * ((U s' b * V' ν b (finProdFinEquiv (β', a)) * star (U l a)) * H β' β)) *
              hss

end VirtualRenormalization

end MPSTensor.MPOSymmetry
