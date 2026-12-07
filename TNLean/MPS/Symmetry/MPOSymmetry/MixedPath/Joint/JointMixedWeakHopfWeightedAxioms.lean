/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeighted

/-!
# Weighted unitary Frobenius reciprocity and unconditional BNS C*-weak-Hopf axioms

Packages weighted unitary Frobenius reciprocity (`WeightedFrobeniusReciprocity`) on a multi-block
`JointMixedFusionBase` with positive block weights `w : Fin s → ℝ`, proves the weighted
Perron--Frobenius multiplicity-sum identities, constructs `WeightedJointMixedFusionData`,
establishes one-site sector row and column isometry, and discharges all 15 Böhm--Nill--Szlachányi
C\*-weak-Hopf axioms via `JointWordCore.isBNSWeakHopfData`.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder
open MPTensor
open MPOTensor (physicalAdjointTensor CompleteZipperFusionFamily)
open MPOTensor.CompleteZipperFusionFamily (boundaryStarOfWordGauge_wordLetter)

noncomputable section

namespace MPSTensor.MPOSymmetry

section Aux
private theorem sqrt_div_mul_self' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((Real.sqrt (a / b) : ℝ) : ℂ) * ((Real.sqrt (a / b) : ℝ) : ℂ) = ((a / b : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg ha.le hb.le)]

private theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℂ} (hM : Mᴴ * M = 1) (u v : n → ℂ) :
    ∑ i : m, star ((M *ᵥ u) i) * (M *ᵥ v) i = ∑ j : n, star (u j) * v j := by
  change star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]

private theorem sum_inner_star {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (f : m → ℂ) (g : m → ι → ℂ) (f' : n → ℂ) (g' : n → ι → ℂ) :
    ∑ i, (∑ μ, f μ * g μ i) * starRingEnd ℂ (∑ ν, f' ν * g' ν i) =
      ∑ μ, ∑ ν, (f μ * star (f' ν)) * ∑ i, g μ i * star (g' ν i) := by
  rw [Finset.sum_congr rfl fun i _ ↦ show _ = ∑ μ, ∑ ν,
      (f μ * star (f' ν)) * (g μ i * star (g' ν i)) by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul, Complex.star_def]; ring,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private def physSector {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} :
    JointMixedPhysical d₀ d₁ D₀ D₁ → Fin 4
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3

private theorem weightedMPO_entry' {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a p q α β) :
    weightedJointMixedMPO B w a (Fintype.equivFin _ p, Fintype.equivFin _ q)
      (finSumFinEquiv α) (finSumFinEquiv β) = ((Real.sqrt (jointPhysWeight w q /
        jointPhysWeight w p) : ℝ) : ℂ) * jointMixedMPOLetter (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a)
        (B.WA₀ a) (B.WA₁ a) p q α β := by
  simp [weightedJointMixedMPO, jointMixedMPO_equivFin]

private theorem weightedMPO_zero_of_sector_ne' {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r)
    {p q : JointMixedPhysical d₀ d₁ D₀ D₁} (hne : physSector p ≠ physSector q) :
    weightedJointMixedMPO B w a (Fintype.equivFin _ p, Fintype.equivFin _ q) = 0 := by
  ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y; rw [weightedMPO_entry', Matrix.zero_apply]
  rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
    first | exact (hne rfl).elim | simp [jointMixedMPOLetter]
end Aux

/-- Weighted unitary Frobenius reciprocity data on `JointMixedFusionBase` with positive weights
`w : Fin s → ℝ`. Source: Böhm--Nill--Szlachányi Def. 2.1; GLM23, §5. -/
structure WeightedFrobeniusReciprocity {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) where
  (hw : ∀ x, 0 < w x)
  (hO₀_row : ∀ a i j, ∑ k, B.O₀ a (i, k) * (B.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
  (hO₀_col : ∀ a i j, ∑ k, (B.O₀ a (k, i))ᴴ * B.O₀ a (k, j) = if i = j then 1 else 0)
  (hO₁_row : ∀ a i j, ∑ k, B.O₁ a (i, k) * (B.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
  (hO₁_col : ∀ a i j, ∑ k, (B.O₁ a (k, i))ᴴ * B.O₁ a (k, j) = if i = j then 1 else 0)
  (hCompF₀ : ∀ a b, ∑ c, ∑ μ, B.WF₀ a b c μ * B.VF₀ a b c μ = 1)
  (hCompF₁ : ∀ a b, ∑ c, ∑ μ, B.WF₁ a b c μ * B.VF₁ a b c μ = 1)
  (hIsoF₀ : ∀ a b c μ, B.VF₀ a b c μ = (B.WF₀ a b c μ)ᴴ)
  (hIsoF₁ : ∀ a b c μ, B.VF₁ a b c μ = (B.WF₁ a b c μ)ᴴ)
  (hCompA₀ : ∀ a x, ∑ y, ∑ μ, B.WA₀ a x y μ * B.VA₀ a x y μ = 1)
  (hCompA₁ : ∀ a x, ∑ y, ∑ μ, B.WA₁ a x y μ * B.VA₁ a x y μ = 1)
  (hIsoA₀ : ∀ a x y μ, B.VA₀ a x y μ = (B.WA₀ a x y μ)ᴴ)
  (hIsoA₁ : ∀ a x y μ, B.VA₁ a x y μ = (B.WA₁ a x y μ)ᴴ)
  (U₀ : ∀ a, Matrix (Fin (B.χ₀ a)) (Fin (B.χ₀ (B.dual a))) ℂ)
  (U₁ : ∀ a, Matrix (Fin (B.χ₁ a)) (Fin (B.χ₁ (B.dual a))) ℂ)
  (hU₀_mul : ∀ a, U₀ a * (U₀ a)ᴴ = 1) (hU₀_hmul : ∀ a, (U₀ a)ᴴ * U₀ a = 1)
  (hU₁_mul : ∀ a, U₁ a * (U₁ a)ᴴ = 1) (hU₁_hmul : ∀ a, (U₁ a)ᴴ * U₁ a = 1)
  (hT₀ : ∀ a i j, physicalAdjointTensor (B.O₀ a) (i, j) = U₀ a * B.O₀ (B.dual a) (i, j) * (U₀ a)ᴴ)
  (hT₁ : ∀ a i j, physicalAdjointTensor (B.O₁ a) (i, j) = U₁ a * B.O₁ (B.dual a) (i, j) * (U₁ a)ᴴ)
  (M₀ M₁ : ∀ a y x, Matrix (Fin (B.M a y x)) (Fin (B.M (B.dual a) x y)) ℂ)
  (hM₀_mul : ∀ a y x, M₀ a y x * (M₀ a y x)ᴴ = 1)
  (hM₀_hmul : ∀ a y x, (M₀ a y x)ᴴ * M₀ a y x = 1)
  (c : Fin r → ℂ) (hc_unit : ∀ a, star (c a) * c a = 1)
  (hM₁_eq : ∀ a y x, M₁ a y x = c a • M₀ a y x)
  (hFrob₀ : ∀ a y x μ α r' k, star (B.WA₀ a y x μ (finProdFinEquiv (α, r')) k) =
    ((Real.sqrt (w x / w y) : ℝ) : ℂ) * ∑ ν, M₀ a y x μ ν *
      ∑ α', U₀ a α α' * B.WA₀ (B.dual a) x y ν (finProdFinEquiv (α', k)) r')
  (hFrob₁ : ∀ a y x μ α r' k, star (B.WA₁ a y x μ (finProdFinEquiv (α, r')) k) =
    ((Real.sqrt (w x / w y) : ℝ) : ℂ) * ∑ ν, M₁ a y x μ ν *
      ∑ α', U₁ a α α' * B.WA₁ (B.dual a) x y ν (finProdFinEquiv (α', k)) r')

private structure FrobSide (s χA χA' χB : ℕ) (DA DB : Fin s → ℕ) (M M' : Fin s → Fin s → ℕ)
    (w : Fin s → ℝ) where
  (hw : ∀ x, 0 < w x) (U : Matrix (Fin χA) (Fin χA') ℂ)
  (WA : ∀ x y, Fin (M x y) → Matrix (Fin (χA * DA x)) (Fin (DA y)) ℂ)
  (WA' : ∀ y x, Fin (M' y x) → Matrix (Fin (χA' * DA y)) (Fin (DA x)) ℂ)
  (VB : ∀ x y, Fin (M x y) → Matrix (Fin (DB y)) (Fin (χB * DB x)) ℂ)
  (Mc : ∀ x y, Matrix (Fin (M x y)) (Fin (M' y x)) ℂ)
  (hU_mul : U * Uᴴ = 1) (hM_hmul : ∀ x y, (Mc x y)ᴴ * Mc x y = 1)
  (hRetA : ∀ x y μ, (WA x y μ)ᴴ * WA x y μ = 1)
  (hCompA' : ∀ y, ∑ x, ∑ ρ, WA' y x ρ * (WA' y x ρ)ᴴ = 1)
  (hRetB : ∀ x y μ, VB x y μ * (VB x y μ)ᴴ = 1)
  (hOrthB : ∀ x y₁ y₂ (μ : Fin (M x y₁)) (ν : Fin (M x y₂)),
    (⟨y₁, μ⟩ : Σ y, Fin (M x y)) ≠ ⟨y₂, ν⟩ → VB x y₁ μ * (VB x y₂ ν)ᴴ = 0)
  (hFrob : ∀ x y μ α k r', star (WA x y μ (finProdFinEquiv (α, k)) r') =
    ((Real.sqrt (w y / w x) : ℝ) : ℂ) * ∑ ρ, Mc x y μ ρ *
      ∑ α', U α α' * WA' y x ρ (finProdFinEquiv (α', r')) k)

namespace FrobSide
variable {s χA χA' χB : ℕ} {DA DB : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ} {w : Fin s → ℝ}
local notation "e" => finProdFinEquiv

private theorem inner_sum (S : FrobSide s χA χA' χB DA DB M M' w) (y : Fin s)
    (r₁ r₂ : Fin (DA y)) (α₁ α₂ : Fin χA) :
    (∑ x, ∑ k : Fin (DA x), ((w x / w y : ℝ) : ℂ) * ∑ μ,
      S.WA x y μ (e (α₁, k)) r₁ * star (S.WA x y μ (e (α₂, k)) r₂)) =
    if r₁ = r₂ then if α₁ = α₂ then 1 else 0 else 0 := by
  have hxf (x) (k : Fin (DA x)) :
      ((w x / w y : ℝ) : ℂ) * ∑ μ, S.WA x y μ (e (α₁, k)) r₁ * star (S.WA x y μ (e (α₂, k)) r₂) =
      ∑ ρ, (∑ α₂', S.U α₂ α₂' * S.WA' y x ρ (e (α₂', r₂)) k) *
        starRingEnd ℂ (∑ α₁', S.U α₁ α₁' * S.WA' y x ρ (e (α₁', r₁)) k) := by
    let u₁ ρ := ∑ α', S.U α₁ α' * S.WA' y x ρ (e (α', r₁)) k
    let u₂ ρ := ∑ α', S.U α₂ α' * S.WA' y x ρ (e (α', r₂)) k
    have hwc : ((w x / w y : ℝ) : ℂ) * (((Real.sqrt (w y / w x) : ℝ) : ℂ) *
        ((Real.sqrt (w y / w x) : ℝ) : ℂ)) = 1 := by
      rw [sqrt_div_mul_self' (S.hw y) (S.hw x), ← Complex.ofReal_mul,
        show w x / w y * (w y / w x) = 1 by field_simp [(S.hw x).ne', (S.hw y).ne'],
        Complex.ofReal_one]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun μ _ ↦ show _ =
        star ((S.Mc x y *ᵥ u₁) μ) * (S.Mc x y *ᵥ u₂) μ by
      have ha := congrArg star (S.hFrob x y μ α₁ k r₁)
      rw [star_star, star_mul', Complex.star_def, Complex.conj_ofReal] at ha
      rw [ha, S.hFrob x y μ α₂ k r₂, ← Complex.star_def]
      change _ = star (∑ ρ, S.Mc x y μ ρ * u₁ ρ) * (∑ ρ, S.Mc x y μ ρ * u₂ ρ)
      linear_combination (star (∑ ρ, S.Mc x y μ ρ * u₁ ρ) * (∑ ρ, S.Mc x y μ ρ * u₂ ρ)) * hwc,
      star_mulVec_dotProduct (S.hM_hmul x y) u₁ u₂]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hxf]
  trans ∑ α₂', ∑ α₁', (S.U α₂ α₂' * star (S.U α₁ α₁')) * (∑ x, ∑ ρ, S.WA' y x ρ * (S.WA' y x ρ)ᴴ)
      (e (α₂', r₂)) (e (α₁', r₁))
  · rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; simp_rw [sum_inner_star]
    simp_rw [show ∀ x, (∑ ρ, ∑ α₂', ∑ α₁', (S.U α₂ α₂' * star (S.U α₁ α₁')) *
          ∑ k, S.WA' y x ρ (e (α₂', r₂)) k * star (S.WA' y x ρ (e (α₁', r₁)) k)) =
        ∑ α₂', ∑ α₁', (S.U α₂ α₂' * star (S.U α₁ α₁')) * (∑ ρ, S.WA' y x ρ * (S.WA' y x ρ)ᴴ)
          (e (α₂', r₂)) (e (α₁', r₁)) from fun x ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.mul_sum, Matrix.sum_apply]; simp only [Matrix.mul_apply,
            Matrix.conjTranspose_apply]]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.sum_apply, Finset.mul_sum]
  · rw [S.hCompA' y]; simp only [Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
      ite_and]; by_cases hr : r₁ = r₂
    · subst hr; simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ]
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using
        congrFun (congrFun S.hU_mul α₂) α₁
    · simp [Ne.symm hr, hr]

private theorem sum_M_mul_weight (S : FrobSide s χA χA' χB DA DB M M' w)
    (hDA : ∀ x, 0 < DA x) (y : Fin s) : ∑ x : Fin s, (M x y : ℝ) * w x = (χA : ℝ) * w y := by
  let r₀ : Fin (DA y) := ⟨0, hDA y⟩
  have hsum : ∑ x, ((w x / w y : ℝ) : ℂ) * (M x y : ℂ) = (χA : ℂ) := by
    trans ∑ α : Fin χA, ∑ x, ∑ k : Fin (DA x), ((w x / w y : ℝ) : ℂ) * ∑ μ,
        S.WA x y μ (e (α, k)) r₀ * star (S.WA x y μ (e (α, k)) r₀)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp_rw [← Finset.mul_sum]
      congr 1; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact ((Finset.sum_congr rfl fun μ _ ↦ by
        have h1 := congrFun (congrFun (S.hRetA x y μ) r₀) r₀
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at h1
        simpa only [mul_comm] using h1).trans (by simp)).symm
    · simp_rw [S.inner_sum y r₀ r₀]; simp
  have hre := congrArg (fun z : ℂ ↦ z.re * w y) hsum
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Finset.sum_mul] at hre
  simpa only [show ∀ x, w x / w y * (M x y : ℝ) * w y = (M x y : ℝ) * w x from fun x ↦ by
    field_simp [(S.hw y).ne']] using hre

private theorem cross_row_sum (S : FrobSide s χA χA' χB DA DB M M' w) (y y' : Fin s)
    (r₁ : Fin (DA y)) (s₁ : Fin (DB y)) (r₂ : Fin (DA y')) (s₂ : Fin (DB y')) (α₁ α₂ : Fin χA) :
    (∑ x, ∑ k : Fin (DA x), ∑ l : Fin (DB x), ∑ β : Fin χB,
      (((Real.sqrt (w x / w y) : ℝ) : ℂ) * ∑ μ, S.WA x y μ (e (α₁, k)) r₁ *
          S.VB x y μ s₁ (e (β, l))) *
        (starRingEnd ℂ) (((Real.sqrt (w x / w y') : ℝ) : ℂ) * ∑ ν,
          S.WA x y' ν (e (α₂, k)) r₂ * S.VB x y' ν s₂ (e (β, l)))) =
    if (⟨y, r₁, s₁⟩ : (z : Fin s) × Fin (DA z) × Fin (DB z)) = ⟨y', r₂, s₂⟩ then
      if α₁ = α₂ then 1 else 0 else 0 := by
  trans ∑ x, ∑ k : Fin (DA x), ((Real.sqrt (w x / w y) : ℝ) : ℂ) *
      ((Real.sqrt (w x / w y') : ℝ) : ℂ) * ∑ μ, ∑ ν, (S.WA x y μ (e (α₁, k)) r₁ *
        star (S.WA x y' ν (e (α₂, k)) r₂)) * (S.VB x y μ * (S.VB x y' ν)ᴴ) s₁ s₂
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [map_mul, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _]
    simp_rw [← Finset.mul_sum]; congr 1; rw [← Fintype.sum_prod_type', sum_inner_star]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  · by_cases hy : y = y'
    · subst hy
      have hV (x μ ν) : (S.VB x y μ * (S.VB x y ν)ᴴ) s₁ s₂ = if μ = ν ∧ s₁ = s₂ then 1 else 0 := by
        by_cases h : μ = ν
        · subst h; rw [S.hRetB x y μ, Matrix.one_apply]; simp
        · rw [S.hOrthB x y y μ ν (by simpa using h)]; simp [h]
      simp_rw [sqrt_div_mul_self' (S.hw _) (S.hw y), hV]; by_cases hs : s₁ = s₂
      · subst hs; simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
        exact S.inner_sum y r₁ r₂ α₁ α₂
      · simp [hs]
    · simp only [Sigma.mk.injEq, hy, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ <|
        Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ by
          rw [S.hOrthB x y y' μ ν (fun h ↦ hy (congrArg Sigma.fst h))]; simp
end FrobSide

namespace WeightedFrobeniusReciprocity
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {B : JointMixedFusionBase r s d₀ d₁ D₀ D₁}
variable {w : Fin s → ℝ} (F : WeightedFrobeniusReciprocity B w)

private theorem hc_ne_zero (a : Fin r) : F.c a ≠ 0 :=
  fun h ↦ by have := F.hc_unit a; simp [h] at this

private theorem star_c_eq_inv (a : Fin r) : star (F.c a) = (F.c a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (F.hc_unit a)

private theorem iso_conj {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℂ} {W : Matrix (Fin n) (Fin m) ℂ}
    (h : V = Wᴴ) : Vᴴ = W := by rw [h, Matrix.conjTranspose_conjTranspose]

private def side0 (a : Fin r) :
    FrobSide s (B.χ₀ a) (B.χ₀ (B.dual a)) (B.χ₁ a) D₀ D₁ (B.M a) (B.M (B.dual a)) w where
  hw := F.hw; WA := B.WA₀ a; WA' := B.WA₀ (B.dual a); VB := B.VA₁ a; U := F.U₀ a; Mc := F.M₀ a
  hU_mul := F.hU₀_mul a; hM_hmul := F.hM₀_hmul a; hFrob := F.hFrob₀ a
  hRetA := fun x y μ ↦ F.hIsoA₀ a x y μ ▸ (B.hA₀ a x).retract ⟨y, μ⟩
  hCompA' := fun y ↦ by simpa [F.hIsoA₀] using F.hCompA₀ (B.dual a) y
  hRetB := fun x y μ ↦ (iso_conj (F.hIsoA₁ a x y μ)).symm ▸ (B.hA₁ a x).retract ⟨y, μ⟩
  hOrthB := fun x _ _ _ _ h ↦ (iso_conj (F.hIsoA₁ a x _ _)).symm ▸ (B.hA₁ a x).orthogonal _ _ h

private def side1 (a : Fin r) :
    FrobSide s (B.χ₁ a) (B.χ₁ (B.dual a)) (B.χ₀ a) D₁ D₀ (B.M a) (B.M (B.dual a)) w where
  hw := F.hw; WA := B.WA₁ a; WA' := B.WA₁ (B.dual a); VB := B.VA₀ a; U := F.U₁ a; Mc := F.M₁ a
  hU_mul := F.hU₁_mul a; hFrob := F.hFrob₁ a
  hM_hmul := fun y x ↦ by rw [F.hM₁_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, F.hc_unit a, one_smul, F.hM₀_hmul]
  hRetA := fun x y μ ↦ F.hIsoA₁ a x y μ ▸ (B.hA₁ a x).retract ⟨y, μ⟩
  hCompA' := fun y ↦ by simpa [F.hIsoA₁] using F.hCompA₁ (B.dual a) y
  hRetB := fun x y μ ↦ (iso_conj (F.hIsoA₀ a x y μ)).symm ▸ (B.hA₀ a x).retract ⟨y, μ⟩
  hOrthB := fun x _ _ _ _ h ↦ (iso_conj (F.hIsoA₀ a x _ _)).symm ▸ (B.hA₀ a x).orthogonal _ _ h

/-- Weighted Perron--Frobenius column multiplicity-sum: `∑ x, M a x y * w x = χ₀ a * w y`. -/
theorem sum_M_mul_weight_left (F : WeightedFrobeniusReciprocity B w) (a : Fin r) (y : Fin s) :
    ∑ x : Fin s, (B.M a x y : ℝ) * w x = (B.χ₀ a : ℝ) * w y := (F.side0 a).sum_M_mul_weight B.hD₀ y

/-- Weighted Perron--Frobenius row multiplicity-sum: `∑ y, M a x y * w y = χ₁ a * w x`. -/
theorem sum_M_mul_weight_right (F : WeightedFrobeniusReciprocity B w) (a : Fin r) (x : Fin s) :
    ∑ y : Fin s, (B.M a x y : ℝ) * w y = (B.χ₁ a : ℝ) * w x := by
  have hM (y) : B.M a x y = B.M (B.dual a) y x := Nat.cast_injective (R := ℂ) <| by
    have h := Matrix.trace_mul_comm (F.M₀ a x y) (F.M₀ a x y)ᴴ
    rw [F.hM₀_mul, F.hM₀_hmul] at h; simpa [Matrix.trace] using h
  have hχ : B.χ₁ a = B.χ₁ (B.dual a) := Nat.cast_injective (R := ℂ) <| by
    have h := Matrix.trace_mul_comm (F.U₁ a) (F.U₁ a)ᴴ
    rw [F.hU₁_mul, F.hU₁_hmul] at h; simpa [Matrix.trace] using h
  simp_rw [hM, hχ]; exact (F.side1 (B.dual a)).sum_M_mul_weight B.hD₁ x
end WeightedFrobeniusReciprocity

namespace WeightedJointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {B : JointMixedFusionBase r s d₀ d₁ D₀ D₁}
variable {w : Fin s → ℝ}

/-- Construct `WeightedJointMixedFusionData` directly from `WeightedFrobeniusReciprocity`. -/
def ofWeightedFrobeniusReciprocity (F : WeightedFrobeniusReciprocity B w) :
    WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁ :=
  let sc (y x : Fin s) : ℂ := ((Real.sqrt (w x / w y) : ℝ) : ℂ)
  have hV {χ χ' m m' dy dx : ℕ} {κ : ℝ} {V : Fin m → Matrix (Fin dx) (Fin (χ * dy)) ℂ}
      {W : Fin m → Matrix (Fin (χ * dy)) (Fin dx) ℂ}
      {V' : Fin m' → Matrix (Fin dy) (Fin (χ' * dx)) ℂ}
      {W' : Fin m' → Matrix (Fin (χ' * dx)) (Fin dy) ℂ} {U : Matrix (Fin χ) (Fin χ') ℂ}
      {M : Matrix (Fin m) (Fin m') ℂ} (hI : ∀ μ, V μ = (W μ)ᴴ) (hI' : ∀ ν, V' ν = (W' ν)ᴴ)
      (hF : ∀ μ α r' k, star (W μ (finProdFinEquiv (α, r')) k) =
        ((Real.sqrt κ : ℝ) : ℂ) * ∑ ν, M μ ν * ∑ α', U α α' * W' ν (finProdFinEquiv (α', k)) r')
      (μ β l s') : star (V μ l (finProdFinEquiv (β, s'))) =
        ∑ ν, (((Real.sqrt κ : ℝ) : ℂ) • M.map (starRingEnd ℂ)) μ ν *
          ∑ β', V' ν s' (finProdFinEquiv (β', l)) * Uᴴ β' β := by
    have hs := congrArg star (hF μ β s' l)
    rw [star_star, star_mul', Complex.star_def, Complex.conj_ofReal] at hs
    rw [hI, Matrix.conjTranspose_apply, star_star, hs, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sum, hI',
        Matrix.conjTranspose_apply, mul_assoc]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
  have hMN {m m' : ℕ} {wx wy : ℝ} (hx : 0 < wx) (hy : 0 < wy) (M : Matrix (Fin m) (Fin m') ℂ)
      (hM : Mᴴ * M = 1) (α β : ℂ) : (((Real.sqrt (wx / wy) : ℝ) : ℂ) • (α • M))ᵀ *
          (((Real.sqrt (wx / wy) : ℝ) : ℂ) • (β • M).map (starRingEnd ℂ)) =
        (((wx / wy : ℝ) : ℂ) * (α * star β)) • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_smul, show (β • M).map (starRingEnd ℂ) =
      star β • M.map (starRingEnd ℂ) by ext; simp, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, show Mᵀ * M.map (starRingEnd ℂ) = 1 by
        rw [show M.map (starRingEnd ℂ) = Mᴴᵀ from rfl, ← Matrix.transpose_mul, hM,
          Matrix.transpose_one], smul_smul, smul_smul, smul_smul,
      show ((Real.sqrt (wx / wy) : ℝ) : ℂ) * α * ((Real.sqrt (wx / wy) : ℝ) : ℂ) * star β =
        (((Real.sqrt (wx / wy) : ℝ) : ℂ) * ((Real.sqrt (wx / wy) : ℝ) : ℂ)) * (α * star β) by ring,
      sqrt_div_mul_self' hx hy]
  { toJointMixedFusionBase := B, w := w, hw := F.hw
    dualGauge := fun a ↦
      { G₀ := F.U₀ a, H₀ := (F.U₀ a)ᴴ, G₁ := F.U₁ a, H₁ := (F.U₁ a)ᴴ
        M₀ := fun y x ↦ sc y x • F.M₀ a y x
        N₀ := fun y x ↦ sc y x • (F.M₀ a y x).map (starRingEnd ℂ)
        M₁ := fun y x ↦ sc y x • F.M₁ a y x
        N₁ := fun y x ↦ sc y x • (F.M₁ a y x).map (starRingEnd ℂ)
        c := F.c a, hc := F.hc_ne_zero a, hGH₀ := F.hU₀_mul a, hHG₀ := F.hU₀_hmul a
        hGH₁ := F.hU₁_mul a, hHG₁ := F.hU₁_hmul a, hT₀ := F.hT₀ a, hT₁ := F.hT₁ a
        hW₀ := fun y x μ α r' k ↦ by
          rw [F.hFrob₀ a y x μ α r' k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [sc, mul_assoc]
        hW₁ := fun y x μ α r' k ↦ by
          rw [F.hFrob₁ a y x μ α r' k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [sc, mul_assoc]
        hV₀ := fun y x ↦ hV (F.hIsoA₀ a y x) (F.hIsoA₀ (B.dual a) x y) (F.hFrob₀ a y x)
        hV₁ := fun y x ↦ hV (F.hIsoA₁ a y x) (F.hIsoA₁ (B.dual a) x y) (F.hFrob₁ a y x)
        hMN₀₁ := fun y x ↦ by
          simpa [sc, F.hM₁_eq, F.star_c_eq_inv] using
            hMN (F.hw x) (F.hw y) (F.M₀ a y x) (F.hM₀_hmul a y x) 1 (F.c a)
        hMN₁₀ := fun y x ↦ by
          simpa [sc, F.hM₁_eq] using
            hMN (F.hw x) (F.hw y) (F.M₀ a y x) (F.hM₀_hmul a y x) (F.c a) 1 } }

private def swapPhysFun {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} :
    JointMixedPhysical d₀ d₁ D₀ D₁ → JointMixedPhysical d₀ d₁ D₀ D₁
  | .inl p => .inl p | .inr (.inl ⟨x, k, l⟩) => .inr (.inr (.inl ⟨x, l, k⟩))
  | .inr (.inr (.inl ⟨x, l, k⟩)) => .inr (.inl ⟨x, k, l⟩)
  | .inr (.inr (.inr p)) => .inr (.inr (.inr p))

private def swapPhys {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} :
    JointMixedPhysical d₀ d₁ D₀ D₁ ≃ JointMixedPhysical d₀ d₁ D₀ D₁ :=
  ⟨swapPhysFun, swapPhysFun, fun p ↦ by rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rfl,
    fun p ↦ by rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rfl⟩

private theorem gauge_conjTranspose (F : WeightedFrobeniusReciprocity B w) (a : Fin r) :
    mixedEndpointBondGauge (F.U₀ a)ᴴ (F.U₁ a)ᴴ (F.c a)⁻¹ =
      (mixedEndpointBondGauge (F.U₀ a) (F.U₁ a) (F.c a))ᴴ := by
  simp [mixedEndpointBondGauge, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_smul, F.star_c_eq_inv a]

/-- One-site sector row and column isometry from `WeightedFrobeniusReciprocity`: weights cancel
identically in both row and column sums across all four physical sectors. -/
theorem oneSiteIsometry_of_weightedFrobeniusReciprocity (F : WeightedFrobeniusReciprocity B w) :
    (∀ a i j, ∑ k, weightedJointMixedMPO B w a (i, k) * (weightedJointMixedMPO B w a (j, k))ᴴ =
      if i = j then mixedSectorProj B.χ₀ B.χ₁
        (jointPhysLeftSide ((Fintype.equivFin _).symm i)) a else 0) ∧
    (∀ a i j, ∑ k, (weightedJointMixedMPO B w a (k, i))ᴴ * weightedJointMixedMPO B w a (k, j) =
      if i = j then mixedSectorProj B.χ₀ B.χ₁
        (jointPhysRightSide ((Fintype.equivFin _).symm i)) a else 0) := by
  let T := weightedJointMixedMPO B w; let e := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)
  let P := mixedSectorProj B.χ₀ B.χ₁
  have hite {m : ℕ} {Q : Prop} [Decidable Q] {A : Matrix (Fin m) (Fin m) ℂ}
      (h : A = if Q then 1 else 0) (i j : Fin m) :
      A i j = if Q then if i = j then 1 else 0 else 0 := by
    have h' := congrFun (congrFun h i) j
    rw [apply_ite (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)] at h'
    simpa only [Matrix.one_apply, Matrix.zero_apply] using h'
  have hRow : ∀ a i j, ∑ k, T a (i, k) * (T a (j, k))ᴴ =
      if i = j then P (jointPhysLeftSide (e.symm i)) a else 0 := fun a i j ↦ by
    obtain ⟨p, rfl⟩ := e.surjective i; obtain ⟨q, rfl⟩ := e.surjective j; rw [← e.sum_comp]
    by_cases hsec : physSector p = physSector q
    · ext α β; obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
      obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
      rw [apply_ite (fun M : Matrix _ _ ℂ ↦ M (finSumFinEquiv α) (finSumFinEquiv β)),
        Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [T, P, e, Matrix.mul_apply, Matrix.conjTranspose_apply, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type, weightedMPO_entry', mixedSectorProj, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
      rcases p with p₀ | ⟨y, r₁, s₁⟩ | ⟨y, r₁, s₁⟩ | p₁ <;>
        rcases q with q₀ | ⟨y', r₂, s₂⟩ | ⟨y', r₂, s₂⟩ | q₁ <;>
        first | (simp [physSector] at hsec; done) |
          (rcases α with α | α <;> rcases β with β | β <;> simp only [jointPhysLeftSide,
            jointMixedMPOLetter, jointPhysWeight, div_one, Real.sqrt_one, Complex.ofReal_one,
            one_mul, zero_mul, mul_zero, star_zero, Finset.sum_const_zero, add_zero, zero_add,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Bool.false_eq_true,
            ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, Fintype.sum_sigma, Fintype.sum_prod_type,
            ite_self])
      · simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def] using hite (F.hO₀_row a p₀ q₀) α β
      · exact (F.side0 a).cross_row_sum y y' r₁ s₁ r₂ s₂ α β
      · exact (F.side1 a).cross_row_sum y y' r₁ s₁ r₂ s₂ α β
      · simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def] using hite (F.hO₁_row a p₁ q₁) α β
    · rw [ite_eq_right (by simpa using fun h ↦ hsec (congrArg physSector h))]
      exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [T, e]; by_cases hk : physSector p = physSector k
        · rw [weightedMPO_zero_of_sector_ne' _ _ _ (fun h ↦ hsec (hk.trans h.symm))]; simp
        · rw [weightedMPO_zero_of_sector_ne' _ _ _ hk]; simp
  refine ⟨hRow, fun a i j ↦ ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective i; obtain ⟨q, rfl⟩ := e.surjective j
  by_cases hsec : physSector p = physSector q
  · by_cases h03 : physSector p = 0 ∨ physSector p = 3
    · rw [← e.sum_comp]; ext α β; obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
      obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
      rw [apply_ite (fun M : Matrix _ _ ℂ ↦ M (finSumFinEquiv α) (finSumFinEquiv β)),
        Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [e, Matrix.mul_apply, Matrix.conjTranspose_apply, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type, weightedMPO_entry', mixedSectorProj, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
      rcases p with p₀ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | p₁ <;>
        rcases q with q₀ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | q₁ <;>
        first | (simp [physSector] at hsec h03; done) |
          (rcases α with α | α <;> rcases β with β | β <;> simp only [jointPhysRightSide,
            jointMixedMPOLetter, jointPhysWeight, div_one, Real.sqrt_one, Complex.ofReal_one,
            one_mul, zero_mul, mul_zero, star_zero, Finset.sum_const_zero, add_zero, zero_add,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Bool.false_eq_true,
            ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, ite_self])
      · simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def] using hite (F.hO₀_col a p₀ q₀) α β
      · simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.star_def] using hite (F.hO₁_col a p₁ q₁) α β
    · let U := mixedEndpointBondGauge (F.U₀ a) (F.U₁ a) (F.c a)
      have hUt : Uᵀ * U.map (starRingEnd ℂ) = 1 := by
        rw [show U.map (starRingEnd ℂ) = Uᴴᵀ from rfl, ← Matrix.transpose_mul,
          ← gauge_conjTranspose F a]
        simpa only [inv_inv, Matrix.transpose_one] using congrArg Matrix.transpose
          (mixedEndpointBondGauge_mul _ _ _ _ (inv_ne_zero (F.hc_ne_zero a)) (F.hU₀_hmul a)
            (F.hU₁_hmul a))
      have hswap {u v : JointMixedPhysical d₀ d₁ D₀ D₁}
          (hv : physSector v ≠ 0 ∧ physSector v ≠ 3) :
          (T a (e u, e v))ᴴ = T a (e (swapPhys u), e (swapPhys v)) := by
        by_cases huv : physSector u = physSector v
        · ext α β; obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
          obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β; dsimp only [T, e]
          rw [Matrix.conjTranspose_apply, weightedMPO_entry', weightedMPO_entry', star_mul',
            Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
          rcases u with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
            rcases v with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
            first | (simp [physSector] at hv huv; done) |
              (rcases α with α | α <;> rcases β with β | β <;> simp only [swapPhys, swapPhysFun,
                Equiv.coe_fn_mk, jointMixedMPOLetter, jointPhysWeight, star_zero, mul_zero])
          all_goals congr 1; simp only [star_sum, star_mul', F.hIsoA₀, F.hIsoA₁,
            Matrix.conjTranspose_apply, star_star, mul_comm]
        · dsimp only [T, e]
          rw [weightedMPO_zero_of_sector_ne' _ _ _ huv, Matrix.conjTranspose_zero,
            weightedMPO_zero_of_sector_ne' _ _ _ (by
              rcases u with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
                rcases v with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
                simp [swapPhys, swapPhysFun, physSector] at huv ⊢)]
      have hAdj (u v) : (T a (e u, e v)).map (starRingEnd ℂ) =
          U * T (B.dual a) (e v, e u) * Uᴴ := by
        have h := physicalAdjointTensor_weightedJointMixedMPO_of_gauge B F.hw a
          ((ofWeightedFrobeniusReciprocity F).dualGauge a) (e v) (e u)
        change (T a (e u, e v)).map (starRingEnd ℂ) = U * T (B.dual a) (e v, e u) *
          mixedEndpointBondGauge (F.U₀ a)ᴴ (F.U₁ a)ᴴ (F.c a)⁻¹ at h
        rwa [gauge_conjTranspose F a] at h
      have hM (k : JointMixedPhysical d₀ d₁ D₀ D₁) : (T a (e k, e p))ᴴ * T a (e k, e q) =
          U.map (starRingEnd ℂ) * (T (B.dual a) (e (swapPhys q), e (swapPhys k)) *
            (T (B.dual a) (e (swapPhys p), e (swapPhys k)))ᴴ)ᵀ * Uᵀ := by
        set Ap := T (B.dual a) (e (swapPhys p), e (swapPhys k))
        set Aq := T (B.dual a) (e (swapPhys q), e (swapPhys k))
        have hp' := not_or.mp h03; have hU' : Uᴴ.map (starRingEnd ℂ) = Uᵀ := by ext; simp
        have h1 : (T a (e k, e p))ᴴ = U.map (starRingEnd ℂ) * Ap.map (starRingEnd ℂ) * Uᵀ := by
          have hc := congrArg (Matrix.map · (starRingEnd ℂ)) (hAdj (swapPhys k) (swapPhys p))
          rw [show ((T a (e (swapPhys k), e (swapPhys p))).map (starRingEnd ℂ)).map (starRingEnd ℂ)
            = T a (e (swapPhys k), e (swapPhys p)) by ext; simp, ← hswap hp'] at hc
          simpa [Ap, Matrix.map_mul, hU'] using hc
        have h2 : T a (e k, e q) = U.map (starRingEnd ℂ) * Aqᵀ * Uᵀ := by
          have hc := congrArg Matrix.transpose (hAdj (swapPhys k) (swapPhys q))
          change (T a (e (swapPhys k), e (swapPhys q)))ᴴ = _ at hc
          rw [← hswap (hsec ▸ hp'), Matrix.conjTranspose_conjTranspose] at hc
          simpa [Aq, Matrix.transpose_mul, show Uᴴᵀ = U.map (starRingEnd ℂ) from rfl,
            Matrix.mul_assoc] using hc
        rw [h1, h2]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ, hUt, Matrix.one_mul, ← Matrix.mul_assoc (Ap.map _),
          show Ap.map (starRingEnd ℂ) = Apᴴᵀ from rfl, ← Matrix.transpose_mul]
      rw [← e.sum_comp, Finset.sum_congr rfl fun k _ ↦ hM k, ← Matrix.sum_mul, ← Matrix.mul_sum,
        ← Matrix.transpose_sum, swapPhys.sum_comp (fun k ↦ T (B.dual a) (e (swapPhys q), e k) *
          (T (B.dual a) (e (swapPhys p), e k))ᴴ), e.sum_comp (fun k ↦ T (B.dual a)
          (e (swapPhys q), k) * (T (B.dual a) (e (swapPhys p), k))ᴴ),
        hRow (B.dual a) (e (swapPhys q)) (e (swapPhys p))]
      by_cases hpq : p = q
      · subst hpq; simp only [e, Equiv.symm_apply_apply, ↓reduceIte]
        have hlr : jointPhysLeftSide (swapPhys p) = jointPhysRightSide p := by
          rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
            first | (simp [physSector] at h03; done) | rfl
        have hUP (b : Bool) : U * P b (B.dual a) * Uᴴ = P b a := by
          rw [← gauge_conjTranspose F a]; cases b <;> simp [U, P, mixedEndpointBondGauge,
            mixedSectorProj, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, F.hU₀_mul,
            F.hU₁_mul, smul_smul, inv_mul_cancel₀ (F.hc_ne_zero a)]
        have hPm (b : Bool) (c : Fin r) : (P b c).map (starRingEnd ℂ) = P b c := by
          cases b <;> ext x y <;> obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x <;>
            obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y <;> cases x <;> cases y <;>
            simp [P, mixedSectorProj, Matrix.one_apply]
        rw [hlr, show (P (jointPhysRightSide p) (B.dual a))ᵀ =
          P (jointPhysRightSide p) (B.dual a) by
          cases jointPhysRightSide p <;> simp [P, mixedSectorProj, Matrix.fromBlocks_transpose]]
        simpa [Matrix.map_mul, hPm, show Uᴴ.map (starRingEnd ℂ) = Uᵀ by ext; simp] using
          congrArg (Matrix.map · (starRingEnd ℂ)) (hUP (jointPhysRightSide p))
      · simp [Ne.symm hpq, hpq]
  · rw [← e.sum_comp, ite_eq_right (by simpa using fun h ↦ hsec (congrArg physSector h))]
    exact Finset.sum_eq_zero fun k _ ↦ by
      dsimp only [e]; by_cases hk : physSector k = physSector p
      · rw [weightedMPO_zero_of_sector_ne' _ _ _ (hk.trans_ne hsec)]; simp
      · rw [weightedMPO_zero_of_sector_ne' _ _ _ hk]; simp

/-- Full weighted multi-block Böhm--Nill--Szlachányi C\*-weak-Hopf axioms from
`WeightedFrobeniusReciprocity` (all 15 axioms). Source: BNS Defs. 2.1, 3.1; GLM23, §5, App. B. -/
theorem weakHopfAxioms_of_weightedFrobeniusReciprocity (F : WeightedFrobeniusReciprocity B w) :
    let W := ofWeightedFrobeniusReciprocity F
    IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
      W.weakHopfRepresentation.integral := by
  dsimp only; set W := ofWeightedFrobeniusReciprocity F with hW
  let U a := mixedEndpointBondGauge (F.U₀ a) (F.U₁ a) (F.c a); let P := mixedSectorProj W.χ₀ W.χ₁
  have hP (b a x y) : P b a (finSumFinEquiv x) (finSumFinEquiv y) =
      if x.isRight = b ∧ x = y then 1 else 0 := by
    cases b <;> cases x <;> cases y <;> simp [P, mixedSectorProj, Matrix.one_apply]
  have hIso := oneSiteIsometry_of_weightedFrobeniusReciprocity F
  let core : JointWordCore W.blockedFusionFamily
      (W.blockedFusionFamily.tracePairing W.counitWitness)
      W.counitWitness_word_left W.counitWitness_word_right W.boundaryStar :=
    { hL := W.spanLength_pos, unit := W.unit, sideBond := jointUnitSideBond W.hχ₀_unit W.hχ₁_unit
      hSideInj := fun b₁ b₂ h ↦ by
        have h' := finSumFinEquiv.injective h; cases b₁ <;> cases b₂ <;> simp at h' ⊢
      P := P, hUnitLetter := W.weightedMPO_unit_blockOp W.spanLength_pos
      hσ_word := boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hP_add := funext fun a ↦ by
        ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
        rw [Pi.add_apply, Matrix.add_apply, hP, hP, Pi.one_apply, Matrix.one_apply]
        simp only [finSumFinEquiv.apply_eq_iff_eq]
        cases x <;> cases y <;> simp
      hP_mul := fun b₁ b₂ ↦ funext fun _ ↦ by
        cases b₁ <;> cases b₂ <;>
          simp [P, mixedSectorProj, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      hP_star := fun b _ ↦ by
        cases b <;> simp [P, mixedSectorProj, Matrix.conjTranspose_submatrix,
          Matrix.fromBlocks_conjTranspose]
      hP_unit := fun b ↦ by
        have h1 {m : ℕ} (hm : m = 1) (i : Fin m) : i = ⟨0, hm ▸ Nat.zero_lt_one⟩ :=
          Fin.ext (by omega)
        ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
        obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
        rw [hP, Matrix.single_apply]
        cases b <;> cases x <;> cases y <;>
          simp [jointUnitSideBond, h1 W.hχ₀_unit, h1 W.hχ₁_unit, W.hχ₀_unit]
      hε_eq := fun _ ↦ by
        rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single W.unit
          (fun _ _ hc ↦ by simp [counitWitness, hc]) (by simp)]; simp [counitWitness] }
  exact core.isBNSWeakHopfData (dual := W.dual) U
    (fun c u v ↦ blockOp_unitaryGauge U (fun a ↦ by
        rw [← gauge_conjTranspose F a]; simpa only [inv_inv] using mixedEndpointBondGauge_mul
          (F.U₀ a)ᴴ (F.U₁ a)ᴴ (F.U₀ a) (F.U₁ a) (inv_ne_zero (F.hc_ne_zero a))
          (F.hU₀_hmul a) (F.hU₁_hmul a))
      (fun a i k ↦ by
        change physicalAdjointTensor (weightedJointMixedMPO B w a) (i, k) =
          U a * weightedJointMixedMPO B w (B.dual a) (i, k) * (U a)ᴴ
        rw [← gauge_conjTranspose F a]
        exact physicalAdjointTensor_weightedJointMixedMPO_of_gauge B F.hw a (W.dualGauge a) i k)
      W.spanLength_pos c u v)
    (fun b a b' ↦ biorthogonal_coproduct_sectorProj F.hCompF₀ F.hCompF₁ b a b')
    (fun X a b ↦ by
      rw [CompleteZipperFusionFamily.coproduct_apply, CompleteZipperFusionFamily.coproduct_apply,
        show W.blockedFusionFamily.fusionAnalysis a b = (W.blockedFusionFamily.fusionSynthesis a b)ᴴ
          from isometricFusion_of_biorthogonal F.hIsoF₀ F.hIsoF₁ a b,
        show W.blockedFusionFamily.directSum a b (fun c ↦ (X c)ᴴ) =
          (W.blockedFusionFamily.directSum a b X)ᴴ by
          simp only [CompleteZipperFusionFamily.directSum, Matrix.blockDiagonal'_conjTranspose]
          congr 1; funext _; ext ⟨_, _⟩ ⟨_, _⟩
          simp [Matrix.one_apply, eq_comm]; split_ifs <;> simp,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc])
    (isJointWordRowIsometry_blockOp_of_oneSite W.spanLength_pos P W.weightedMPO
      W.weightedMPO_mul_mixedSectorProj hIso.1)
    (isJointWordColIsometry_blockOp_of_oneSite W.spanLength_pos P W.weightedMPO
      W.mixedSectorProj_mul_weightedMPO hIso.2)

end WeightedJointMixedFusionData

end MPSTensor.MPOSymmetry
