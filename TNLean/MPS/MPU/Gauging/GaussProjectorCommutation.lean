/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Gauging.GaussProjectorPlacement
public import Mathlib.Analysis.Complex.Circle
public import QICLean.Algebra.Cohomology.ScalarThreeCocycle
import QICLean.Algebra.Cohomology.KleinCocycleCircle
import QICLean.Analysis.Cohomology.CircleCohomology

/-!
# Commutation of placed Gauss projectors and anomaly trivialization

Formalizes FBC25, Proposition `prop:comm_proj` (`arXiv:2502.20257`, lines 3602--3655), Seifnashri,
Section 3.2 (`arXiv:2308.05151v3`, lines 1745--1960), and the `U(1)` versus `ℂˣ` phase-gauge
equivalence for unitary fusion operators `R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ`.

On three matter sites, `MPOTensor.leftAssociatedFusion` (`T_{(g₁g₂)g₃}`) and
`MPOTensor.rightAssociatedFusion` (`T_{g₁(g₂g₃)}`) satisfy
`T_{g₁(g₂g₃)} = F(g₁, g₂, g₃) • T_{(g₁g₂)g₃}` (`MPOTensor.HasThreeDefectAssociator`). For `0 < d`,
unitarity gives `‖F‖ = 1`, `∀ x, R 1 x = 1` gives `F 1 g h = F g 1 h = 1`, and a four-site pentagon
yields the three-cocycle law when `∀ a b, F a b 1 = 1`. On periodic chains `N ≥ 3`, separated
projectors commute by disjoint support, adjacent overlap yields Seifnashri's ratio
(`arXiv:2502.20257`, line 3649) and equivalence with `F = 1`, and unitary phase regauging commutes
iff the anomaly class vanishes in `H³(G, ℂˣ)` (equivalently `H³(G, U(1))`). The wrapped `N = 2`
periodic chain is analyzed in `TNLean/MPS/MPU/Gauging/GaussProjectorCommutationTwo.lean`
(all forward implications extend to `N ≥ 2`, and the converses hold at `d = 1` and for `ℤ₂`, `ℤ₃`)
and `TNLean/MPS/MPU/Gauging/GaussProjectorCommutationTwoCounterexamples.lean` (for general groups
every converse fails at `N = 2`, so `N ≥ 3` is sharp).

The statements concern an abstract family `R` with an associator `F`. For the fusion operators of a
matrix product unitary representation, `F` is the anomaly cocycle; see
`TNLean/MPS/MPU/Gauging/AnomalyCommutation.lean`.

**Local fix (`N ≥ 3`):** the source states the proposition for every chain length. On a ring of two
sites the projectors can commute although the anomaly is nontrivial, so
the commutation criteria assume `3 ≤ N`; see
`docs/paper-gaps/fbc25_gauss_law_commuting_projector_source_audit.tex`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ScalarCohomology

namespace MPOTensor

/-! ### Three-site fusion paths and the three-defect associator -/

section ThreeSiteFusion

variable {d : ℕ} {G : Type*} [Group G]

/-- Two-site matter operator placed on sites `(0, 1)` of a three-site matter space (`A ⊗ I₂`). -/
def leftTwoSiteMatter (A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow 0 (by omega : 0 + 2 ≤ 3)) A

/-- Two-site matter operator placed on sites `(1, 2)` of a three-site matter space (`I₀ ⊗ A`). -/
def rightTwoSiteMatter (A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow 1 (by omega : 1 + 2 ≤ 3)) A

private theorem placeAlong_unitary_mul_inv {w : Fin 2 ↪ Fin 3}
    (U : Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) w U.val *
      ManyBody.placeAlong (X := fun _ ↦ Fin d) w (U⁻¹).val = 1 := by
  rw [← ManyBody.placeAlong_mul (X := fun _ ↦ Fin d), ← Submonoid.coe_mul, mul_inv_cancel,
    Submonoid.coe_one, ManyBody.placeAlong_one (X := fun _ ↦ Fin d)]

private theorem leftTwoSiteMatter_mul_inv (U : Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    leftTwoSiteMatter U.val * leftTwoSiteMatter (U⁻¹).val = 1 := placeAlong_unitary_mul_inv U
private theorem rightTwoSiteMatter_mul_inv (U : Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    rightTwoSiteMatter U.val * rightTwoSiteMatter (U⁻¹).val = 1 := placeAlong_unitary_mul_inv U

private theorem smul_eq_smul_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) {c₁ c₂ : ℂ}
    (h : c₁ • U = c₂ • U) : c₁ = c₂ := by
  have h1 := congrArg (· * star U) h
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mem_unitaryGroup_iff.mp hU] at h1
  simpa using congrFun₂ h1 (Classical.arbitrary n) (Classical.arbitrary n)

/-- Left-associated unitary three-site fusion path `T_{(g₁g₂)g₃}`
(FBC25, Equations `eq:assoc` and `eq:Fghk`, `arXiv:2502.20257`, lines 3607--3646 and 6045). -/
def leftAssociatedFusion (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) (g₁ g₂ g₃ : G) :
    Matrix.unitaryGroup (Fin 3 → Fin d) ℂ :=
  ⟨rightTwoSiteMatter (R (g₁ * g₂) g₃).val * leftTwoSiteMatter (R g₁ g₂).val, Submonoid.mul_mem _
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R (g₁ * g₂) g₃).property)
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R g₁ g₂).property)⟩

/-- Right-associated unitary three-site fusion path `T_{g₁(g₂g₃)}`
(FBC25, Equations `eq:assoc` and `eq:Fghk`, `arXiv:2502.20257`, lines 3607--3646 and 6045). -/
def rightAssociatedFusion (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) (g₁ g₂ g₃ : G) :
    Matrix.unitaryGroup (Fin 3 → Fin d) ℂ :=
  ⟨rightTwoSiteMatter (R g₁ (g₂ * g₃)).val * leftTwoSiteMatter (R g₁ 1).val *
      rightTwoSiteMatter (R g₂ g₃).val, Submonoid.mul_mem _ (Submonoid.mul_mem _
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R g₁ (g₂ * g₃)).property)
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R g₁ 1).property))
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R g₂ g₃).property)⟩

@[simp] theorem leftAssociatedFusion_coe (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (g₁ g₂ g₃ : G) : (leftAssociatedFusion R g₁ g₂ g₃).val =
      rightTwoSiteMatter (R (g₁ * g₂) g₃).val * leftTwoSiteMatter (R g₁ g₂).val := rfl
@[simp] theorem rightAssociatedFusion_coe (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (g₁ g₂ g₃ : G) : (rightAssociatedFusion R g₁ g₂ g₃).val =
      rightTwoSiteMatter (R g₁ (g₂ * g₃)).val *
      leftTwoSiteMatter (R g₁ 1).val * rightTwoSiteMatter (R g₂ g₃).val := rfl

/-- Scalar three-defect associator relation `T_{g₁(g₂g₃)} = F(g₁, g₂, g₃) • T_{(g₁g₂)g₃}`
(FBC25, Equation `eq:assoc`, `arXiv:2502.20257`, lines 3607--3646). -/
def HasThreeDefectAssociator (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (F : G → G → G → ℂ) : Prop :=
  ∀ g₁ g₂ g₃ : G,
    (rightAssociatedFusion R g₁ g₂ g₃).val = F g₁ g₂ g₃ • (leftAssociatedFusion R g₁ g₂ g₃).val

namespace HasThreeDefectAssociator

variable {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}

/-- Unitarity of the two three-site fusion paths forces `‖F g₁ g₂ g₃‖ = 1` when `0 < d`. -/
theorem norm_eq_one (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (g₁ g₂ g₃ : G) :
    ‖F g₁ g₂ g₃‖ = 1 := by
  have h1 := congrArg (fun M ↦ star M * M) (hF g₁ g₂ g₃)
  rw [Matrix.mem_unitaryGroup_iff'.mp (rightAssociatedFusion R g₁ g₂ g₃).property, star_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mem_unitaryGroup_iff'.mp (leftAssociatedFusion R g₁ g₂ g₃).property] at h1
  have h2 : (1 : ℂ) = ((‖F g₁ g₂ g₃‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow] using
      congrFun₂ h1 (fun _ ↦ ⟨0, hd⟩) (fun _ ↦ ⟨0, hd⟩)
  have hsq : ‖F g₁ g₂ g₃‖ ^ 2 = 1 := by exact_mod_cast h2.symm
  nlinarith [norm_nonneg (F g₁ g₂ g₃)]

/-- The associator scalar is nonzero whenever `0 < d`. -/
theorem ne_zero (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (g₁ g₂ g₃ : G) :
    F g₁ g₂ g₃ ≠ 0 := fun h0 ↦ by
  have hn := hF.norm_eq_one hd g₁ g₂ g₃; rw [h0, norm_zero] at hn; norm_num at hn

/-- The three-defect associator packaged as a `U(1)`-valued three-cochain. -/
def toCircle (hd : 0 < d) (hF : HasThreeDefectAssociator R F) : G × G × G → Circle :=
  fun p ↦ ⟨F p.1 p.2.1 p.2.2, mem_sphere_zero_iff_norm.mpr (hF.norm_eq_one hd _ _ _)⟩
@[simp] theorem coe_toCircle (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (a b c : G) :
    ((hF.toCircle hd (a, b, c) : Circle) : ℂ) = F a b c := rfl

/-- The three-defect associator packaged as a `ℂˣ`-valued three-cochain via `U(1) ↪ ℂˣ`. -/
def toUnits (hd : 0 < d) (hF : HasThreeDefectAssociator R F) : G × G × G → ℂˣ :=
  Circle.toUnits ∘ hF.toCircle hd
@[simp] theorem coe_toUnits (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (a b c : G) :
    ((hF.toUnits hd (a, b, c) : ℂˣ) : ℂ) = F a b c := rfl

/-- Under `∀ x, R 1 x = 1` (FBC25, `eq:simplecases`, `arXiv:2502.20257`, line 3336),
`F(1, g, h) = 1`. -/
theorem apply_one_left (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hR : ∀ x : G, R 1 x = 1) (g h : G) : F 1 g h = 1 := by
  have : Nonempty (Fin 3 → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  refine (smul_eq_smul_of_mem_unitaryGroup (leftAssociatedFusion R 1 g h).property ?_).symm
  rw [one_smul, ← hF 1 g h]
  simp [rightAssociatedFusion_coe, leftAssociatedFusion_coe, hR, leftTwoSiteMatter,
    rightTwoSiteMatter, ManyBody.placeAlong_one (X := fun _ ↦ Fin d)]

/-- Under `∀ x, R 1 x = 1` (FBC25, `eq:simplecases`, `arXiv:2502.20257`, line 3336),
`F(g, 1, h) = 1`. -/
theorem apply_one_mid (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hR : ∀ x : G, R 1 x = 1) (g h : G) : F g 1 h = 1 := by
  have : Nonempty (Fin 3 → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  refine (smul_eq_smul_of_mem_unitaryGroup (leftAssociatedFusion R g 1 h).property ?_).symm
  rw [one_smul, ← hF g 1 h]
  simp [rightAssociatedFusion_coe, leftAssociatedFusion_coe, hR, rightTwoSiteMatter,
    ManyBody.placeAlong_one (X := fun _ ↦ Fin d)]

/-- Four-site pentagon identity: comparing the two four-defect fusion routes yields
`F(a, b, 1) * F(a * b, c, e) * F(a, b, c * e) = F(b, c, e) * F(a, b * c, e) * F(a, b, c)`. -/
theorem pentagon (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (a b c e : G) :
    F a b 1 * F (a * b) c e * F a b (c * e) = F b c e * F a (b * c) e * F a b c := by
  have : Nonempty (Fin 4 → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  let Rw (k : ℕ) (hk : k + 2 ≤ 4) (u v : G) :=
    ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow k hk) (R u v).val
  let R01 := Rw 0 (by omega); let R12 := Rw 1 (by omega); let R23 := Rw 2 (by omega)
  have hcomm (u v w z : G) : R23 w z * R01 u v = R01 u v * R23 w z :=
    (ManyBody.commute_placeAlong_of_disjoint (X := fun _ ↦ Fin d) _ (by
      rw [ManyBody.map_chainWindow, ManyBody.map_chainWindow]
      exact (ManyBody.disjoint_interval_interval 0 2 4).symm) (R w z).val (R u v).val).eq
  have hlift (k : ℕ) (hk : k + 3 ≤ 4) (u v w : G) :
      Rw (k + 1) (by omega) u (v * w) * Rw k (by omega) u 1 * Rw (k + 1) (by omega) v w =
        F u v w • (Rw (k + 1) (by omega) (u * v) w * Rw k (by omega) u v) := by
    have h := congrArg (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow k hk))
      (hF u v w)
    simp only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, leftTwoSiteMatter,
      rightTwoSiteMatter, ManyBody.placeAlong_smul (X := fun _ ↦ Fin d),
      ManyBody.placeAlong_mul (X := fun _ ↦ Fin d),
      ManyBody.placeAlong_placeAlong (X := fun _ ↦ Fin d),
      ManyBody.chainWindow_trans_chainWindow, Nat.add_zero] at h
    exact h
  have h012 (u v w : G) : R12 u (v * w) * R01 u 1 * R12 v w =
      F u v w • (R12 (u * v) w * R01 u v) := hlift 0 (by omega) u v w
  have h123 (u v w : G) : R23 u (v * w) * R12 u 1 * R23 v w =
      F u v w • (R23 (u * v) w * R12 u v) := hlift 1 (by omega) u v w
  let O := R23 (a * b * c) e * R12 (a * b) c * R01 a b
  let Q := R23 a (b * (c * e)) * R12 a 1 * R01 a 1 * R23 (b * c) e * R12 b c
  have hO : O ∈ Matrix.unitaryGroup (Fin 4 → Fin d) ℂ := Submonoid.mul_mem _ (Submonoid.mul_mem _
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R (a * b * c) e).property)
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R (a * b) c).property))
    (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ ↦ Fin d) _ (R a b).property)
  have hroute1 : (F a b 1 * F (a * b) c e * F a b (c * e)) • O = F b c e • Q := calc
    _ = F a b (c * e) • (F a b 1 • ((F (a * b) c e •
          (R23 (a * b * c) e * R12 (a * b) c)) * R01 a b)) := by
        simp only [O, Matrix.smul_mul, smul_smul]; ring_nf
    _ = F a b (c * e) • (R23 (a * b) (c * e) *
          (F a b 1 • (R12 (a * b) 1 * R01 a b)) * R23 c e) := by
        rw [← h123 (a * b) c e, Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (F a b (c * e) • (R23 (a * b) (c * e) * R12 a b)) * R01 a 1 * R12 b 1 * R23 c e := by
        rw [← h012 a b 1, mul_one]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = R23 a (b * (c * e)) * R12 a 1 * R01 a 1 * (R23 b (c * e) * R12 b 1 * R23 c e) := by
        rw [← h123 a b (c * e)]; simp only [Matrix.mul_assoc, hcomm]
    _ = F b c e • Q := by rw [h123 b c e]; simp only [Q, Matrix.mul_smul, Matrix.mul_assoc]
  have hroute2 : (F a (b * c) e * F a b c) • O = Q := calc
    _ = F a (b * c) e • (R23 (a * (b * c)) e * (F a b c • (R12 (a * b) c * R01 a b))) := by
        simp only [O, mul_assoc, Matrix.mul_smul, smul_smul]
    _ = (F a (b * c) e • (R23 (a * (b * c)) e * R12 a (b * c))) * R01 a 1 * R12 b c := by
        rw [← h012 a b c]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = Q := by rw [← h123 a (b * c) e, mul_assoc b c e]; simp only [Q, Matrix.mul_assoc, hcomm]
  exact smul_eq_smul_of_mem_unitaryGroup hO (by rw [hroute1, ← hroute2, smul_smul, mul_assoc])

/-- Under `∀ a b, F a b 1 = 1`, the `U(1)`-valued associator is a three-cocycle. -/
theorem isMulCocycle₃_toCircle {G : Type} [Group G]
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (hF₁ : ∀ a b : G, F a b 1 = 1) :
    groupCohomology.IsMulCocycle₃ (hF.toCircle hd) := fun a b c e ↦ Circle.ext <| by
  change F (a * b) c e * F a b (c * e) = F b c e * F a (b * c) e * F a b c
  simpa [hF₁ a b] using hF.pentagon hd a b c e

/-- Under `∀ a b, F a b 1 = 1`, the `ℂˣ`-valued associator is a three-cocycle. -/
theorem isMulCocycle₃_toUnits {G : Type} [Group G]
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (hF₁ : ∀ a b : G, F a b 1 = 1) :
    groupCohomology.IsMulCocycle₃ (hF.toUnits hd) := fun a b c e ↦ Units.ext <| by
  change F (a * b) c e * F a b (c * e) = F b c e * F a (b * c) e * F a b c
  simpa [hF₁ a b] using hF.pentagon hd a b c e

end HasThreeDefectAssociator

end ThreeSiteFusion

/-! ### Adjacent sector blocks and Seifnashri's associator ratio criterion -/

section AdjacentSectorBlocks

variable {d : ℕ} {G : Type*} [Group G]

/-- The `(h₁, h₂, h₃; g₁, g₂, g₃)` matter sector block of `|G|² P_j P_{j-1}`. -/
def adjacentSectorBlockRightLeft (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (h₁ h₂ h₃ g₁ g₂ g₃ : G) : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R (h₂ * h₃ * g₃⁻¹) g₃ h₂ h₃).val *
    leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₁ g₂ h₁ (h₂ * h₃ * g₃⁻¹)).val

/-- The `(h₁, h₂, h₃; g₁, g₂, g₃)` matter sector block of `|G|² P_{j-1} P_j`. -/
def adjacentSectorBlockLeftRight (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (h₁ h₂ h₃ g₁ g₂ g₃ : G) : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ :=
  leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₁ (g₁⁻¹ * h₁ * h₂) h₁ h₂).val *
    rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₂ g₃ (g₁⁻¹ * h₁ * h₂) h₃).val

variable {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}

/-- Left-multiplying the `P_j P_{j-1}` sector block by `T_{(h₁h₂)h₃}` evaluates it via unitary
bubble cancellation and one associator move (`arXiv:2308.05151v3`, lines 1745--1955;
`arXiv:2502.20257`, lines 3647--3650). -/
theorem leftAssociatedFusion_mul_adjacentSectorBlockRightLeft
    (hF : HasThreeDefectAssociator R F) {h₁ h₂ h₃ g₁ g₂ g₃ : G}
    (hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃) :
    F h₁ h₂ h₃ •
      ((leftAssociatedFusion R h₁ h₂ h₃).val * adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃) =
      F h₁ (h₂ * h₃ * g₃⁻¹) g₃ • (leftAssociatedFusion R g₁ g₂ g₃).val := by
  set x : G := h₂ * h₃ * g₃⁻¹
  have hxg : x * g₃ = h₂ * h₃ := by simp only [x]; group
  have h1x : h₁ * x = g₁ * g₂ := by simp only [x]; rw [← mul_assoc, ← mul_assoc, hprod]; group
  calc _ = rightTwoSiteMatter (R h₁ (h₂ * h₃)).val * leftTwoSiteMatter (R h₁ 1).val *
        (rightTwoSiteMatter (R h₂ h₃).val * rightTwoSiteMatter ((R h₂ h₃)⁻¹).val) *
        rightTwoSiteMatter (R x g₃).val * leftTwoSiteMatter ((R h₁ x)⁻¹).val *
        leftTwoSiteMatter (R g₁ g₂).val := by
        rw [← Matrix.smul_mul, ← hF h₁ h₂ h₃]
        simp only [rightAssociatedFusion_coe, adjacentSectorBlockRightLeft,
          Matrix.unitaryFactorizationComparison, Submonoid.coe_mul, leftTwoSiteMatter,
          rightTwoSiteMatter, ManyBody.placeAlong_mul (X := fun _ ↦ Fin d), x, Matrix.mul_assoc]
    _ = (rightAssociatedFusion R h₁ x g₃).val * leftTwoSiteMatter ((R h₁ x)⁻¹).val *
        leftTwoSiteMatter (R g₁ g₂).val := by
        rw [rightTwoSiteMatter_mul_inv, Matrix.mul_one, ← hxg]
        simp only [rightAssociatedFusion_coe, Matrix.mul_assoc]
    _ = F h₁ x g₃ • (rightTwoSiteMatter (R (h₁ * x) g₃).val *
        (leftTwoSiteMatter (R h₁ x).val * leftTwoSiteMatter ((R h₁ x)⁻¹).val) *
        leftTwoSiteMatter (R g₁ g₂).val) := by
        rw [hF h₁ x g₃]; simp only [leftAssociatedFusion_coe, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by rw [leftTwoSiteMatter_mul_inv, Matrix.mul_one, h1x, leftAssociatedFusion_coe]

/-- Left-multiplying the `P_{j-1} P_j` sector block by `T_{(h₁h₂)h₃}` evaluates it via unitary
bubble cancellation and two associator moves (`arXiv:2308.05151v3`, lines 1745--1955;
`arXiv:2502.20257`, lines 3647--3650). -/
theorem leftAssociatedFusion_mul_adjacentSectorBlockLeftRight
    (hF : HasThreeDefectAssociator R F) {h₁ h₂ h₃ g₁ g₂ g₃ : G}
    (hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃) :
    F g₁ (g₁⁻¹ * h₁ * h₂) h₃ •
      ((leftAssociatedFusion R h₁ h₂ h₃).val * adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃) =
      F g₁ g₂ g₃ • (leftAssociatedFusion R g₁ g₂ g₃).val := by
  set y : G := g₁⁻¹ * h₁ * h₂
  have hg1y : g₁ * y = h₁ * h₂ := by simp only [y]; group
  have hy3 : y * h₃ = g₂ * g₃ := by
    simp only [y]; rw [mul_assoc, mul_assoc, ← mul_assoc h₁, hprod]; group
  calc _ = F g₁ y h₃ • (rightTwoSiteMatter (R (h₁ * h₂) h₃).val *
        (leftTwoSiteMatter (R h₁ h₂).val * leftTwoSiteMatter ((R h₁ h₂)⁻¹).val) *
        leftTwoSiteMatter (R g₁ y).val * rightTwoSiteMatter ((R y h₃)⁻¹).val *
        rightTwoSiteMatter (R g₂ g₃).val) := by
        simp only [leftAssociatedFusion_coe, adjacentSectorBlockLeftRight,
          Matrix.unitaryFactorizationComparison, Submonoid.coe_mul, leftTwoSiteMatter,
          rightTwoSiteMatter, ManyBody.placeAlong_mul (X := fun _ ↦ Fin d), y, Matrix.mul_assoc]
    _ = (F g₁ y h₃ • (leftAssociatedFusion R g₁ y h₃).val) *
        rightTwoSiteMatter ((R y h₃)⁻¹).val * rightTwoSiteMatter (R g₂ g₃).val := by
        rw [leftTwoSiteMatter_mul_inv, Matrix.mul_one, ← hg1y]
        simp only [leftAssociatedFusion_coe, Matrix.smul_mul, Matrix.mul_assoc]
    _ = rightTwoSiteMatter (R g₁ (y * h₃)).val * leftTwoSiteMatter (R g₁ 1).val *
        (rightTwoSiteMatter (R y h₃).val * rightTwoSiteMatter ((R y h₃)⁻¹).val) *
        rightTwoSiteMatter (R g₂ g₃).val := by
        rw [← hF g₁ y h₃]; simp only [rightAssociatedFusion_coe, Matrix.mul_assoc]
    _ = _ := by
        rw [rightTwoSiteMatter_mul_inv, Matrix.mul_one, hy3]
        simpa only [rightAssociatedFusion_coe] using hF g₁ g₂ g₃

/-- Seifnashri's exact sector criterion (FBC25, `arXiv:2502.20257`, line 3649; Seifnashri,
`arXiv:2308.05151v3`, lines 1745--1955): for `h₁ * h₂ * h₃ = g₁ * g₂ * g₃` and `0 < d`, the
adjacent sector blocks agree iff the associator ratio identity holds. -/
theorem adjacentSectorBlock_eq_iff_associator_ratio (hd : 0 < d)
    (hF : HasThreeDefectAssociator R F) {h₁ h₂ h₃ g₁ g₂ g₃ : G}
    (hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃) :
    adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃ =
        adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃ ↔
      F h₁ (h₂ * h₃ * g₃⁻¹) g₃ / F g₁ g₂ g₃ = F h₁ h₂ h₃ / F g₁ (g₁⁻¹ * h₁ * h₂) h₃ := by
  have : Nonempty (Fin 3 → Fin d) := ⟨fun _ ↦ ⟨0, hd⟩⟩
  set U := (leftAssociatedFusion R h₁ h₂ h₃).val
  have hU_inv : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (leftAssociatedFusion R h₁ h₂ h₃).property
  have hmul : adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃ =
        adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃ ↔
      U * adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃ =
        U * adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃ :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      simpa only [← Matrix.mul_assoc, hU_inv, Matrix.one_mul] using congrArg (star U * ·) h⟩
  rw [hmul, ← smul_right_inj (mul_ne_zero (hF.ne_zero hd g₁ (g₁⁻¹ * h₁ * h₂) h₃)
      (hF.ne_zero hd h₁ h₂ h₃))]
  dsimp only [U]
  rw [mul_smul, leftAssociatedFusion_mul_adjacentSectorBlockRightLeft hF hprod, smul_smul,
    mul_comm (F g₁ (g₁⁻¹ * h₁ * h₂) h₃) (F h₁ h₂ h₃), mul_smul (F h₁ h₂ h₃),
    leftAssociatedFusion_mul_adjacentSectorBlockLeftRight hF hprod, smul_smul,
    div_eq_div_iff (hF.ne_zero hd _ _ _) (hF.ne_zero hd _ _ _)]
  exact ⟨fun h ↦ by
      have hsc := smul_eq_smul_of_mem_unitaryGroup (leftAssociatedFusion R g₁ g₂ g₃).property h
      linear_combination hsc, fun h ↦ by congr 1; linear_combination h⟩

end AdjacentSectorBlocks

/-! ### Three-site Gauss projectors and sector expansion -/

section AdjacentProjectors

variable {d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Coordinate equivalence splitting a three-site chain window into matter and gauge triples. -/
def gaussThreeSiteCoordinateEquiv (d : ℕ) (G : Type*) [Fintype G] :
    ((Fin 3 → Fin d) × (G × G × G)) ≃ (Fin 3 → Fin (Fintype.card (Fin d × G))) where
  toFun x k := Fintype.equivFin (Fin d × G)
    (x.1 k, match k with | ⟨0, _⟩ => x.2.1 | ⟨1, _⟩ => x.2.2.1 | ⟨2, _⟩ => x.2.2.2)
  invFun τ :=
    let s (k : Fin 3) := (Fintype.equivFin (Fin d × G)).symm (τ k)
    (fun k ↦ (s k).1, ((s 0).2, (s 1).2, (s 2).2))
  left_inv := fun ⟨_, _, _, _⟩ ↦ Prod.ext (funext fun k ↦ by fin_cases k <;> simp) (by simp)
  right_inv τ := funext fun k ↦ by fin_cases k <;> simp

/-- Left adjacent Gauss projector on a three-site window, acting on sites `(0, 1)`. -/
def threeSiteLeftGaussProjector (d : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    Matrix (Fin 3 → Fin (Fintype.card (Fin d × G))) (Fin 3 → Fin (Fintype.card (Fin d × G))) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin (Fintype.card (Fin d × G)))
    (ManyBody.chainWindow 0 (by omega : 0 + 2 ≤ 3)) (gaussWindowProjector d G R)

/-- Right adjacent Gauss projector on a three-site window, acting on sites `(1, 2)`. -/
def threeSiteRightGaussProjector (d : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    Matrix (Fin 3 → Fin (Fintype.card (Fin d × G))) (Fin 3 → Fin (Fintype.card (Fin d × G))) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin (Fintype.card (Fin d × G)))
    (ManyBody.chainWindow 1 (by omega : 1 + 2 ≤ 3)) (gaussWindowProjector d G R)

private abbrev scaledThreeSite (d : ℕ) (G : Type*) [Fintype G] [DecidableEq G]
    (M : Matrix (Fin 3 → Fin (Fintype.card (Fin d × G)))
      (Fin 3 → Fin (Fintype.card (Fin d × G))) ℂ) :=
  (Fintype.card G : ℂ) • Matrix.reindexAlgEquiv ℂ ℂ (gaussThreeSiteCoordinateEquiv d G).symm M

private theorem sum_ite_mul_ite {ι α : Type*} [Fintype ι] [Semiring α]
    (P Q : Prop) [Decidable P] [Decidable Q] (f g : ι → α) :
    (∑ x : ι, (if P then f x else 0) * (if Q then g x else 0)) =
      if P ∧ Q then ∑ x : ι, f x * g x else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Scaling the local Gauss window projector by `|G|` extracts the unitary factorization comparison
on matching gauge products and zero otherwise (FBC25, `eq:gauge_projs`, `arXiv:2502.20257`,
lines 3494--3499). -/
theorem card_mul_gaussWindowProjector_apply
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) (u' u : Fin 2 → Fin d) (a' b' a b : G) :
    (Fintype.card G : ℂ) * gaussWindowProjector d G R
        (gaussLocalCoordinateEquiv d G (u', (a', b')))
        (gaussLocalCoordinateEquiv d G (u, (a, b))) =
      if a' * b' = a * b then (Matrix.unitaryFactorizationComparison R a b a' b').val u' u
      else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by simp [Fintype.card_ne_zero (α := G)]
  rw [gaussWindowProjector, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    GaussLaw.gaussProjector_eq_average, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul, Matrix.sum_apply]
  by_cases hprod : a' * b' = a * b
  · rw [ite_eq_left hprod, Fintype.sum_eq_single (a'⁻¹ * a)]
    · have hright : a'⁻¹ * a * b = b' := by rw [mul_assoc, ← hprod]; group
      have h1 := GaussLaw.gaussOperator_apply_target R (a'⁻¹ * a) a b u' u
      rw [show GaussLaw.gaussLegAction (a'⁻¹ * a) (a, b) = (a', b') from by
        rw [GaussLaw.gaussLegAction_apply]; exact Prod.ext (by group) hright] at h1
      rw [h1, show a * (a'⁻¹ * a)⁻¹ = a' by group, hright]
    · exact fun g hg ↦ GaussLaw.gaussOperator_apply_of_ne R g _ _ fun heq ↦
        hg (by have h1 : a' = a * g⁻¹ := congrArg Prod.fst heq; rw [h1]; group)
  · rw [ite_eq_right hprod]
    exact Finset.sum_eq_zero fun g _ ↦ GaussLaw.gaussOperator_apply_of_ne R g _ _ fun heq ↦ by
      have h1 : a' = a * g⁻¹ := congrArg Prod.fst heq
      have h2 : b' = g * b := congrArg Prod.snd heq; exact hprod (by rw [h1, h2]; group)

private theorem reindex_threeSite_apply (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (w : Fin 2 ↪ Fin 3) (out : Fin 3)
    (hout : ∀ {α : Type} (σ τ : Fin 3 → α), (∀ v, (∀ u, w u ≠ v) → σ v = τ v) ↔ σ out = τ out)
    (gOut : G × G × G → G) (gIn : G × G × G → G × G)
    (hsite : ∀ (n' n : Fin 3 → Fin d) (c b : G × G × G),
      gaussThreeSiteCoordinateEquiv d G (n', c) out =
        gaussThreeSiteCoordinateEquiv d G (n, b) out ↔ n' out = n out ∧ gOut c = gOut b)
    (hcomp : ∀ (n : Fin 3 → Fin d) (x : G × G × G),
      (fun u ↦ gaussThreeSiteCoordinateEquiv d G (n, x) (w u)) =
        gaussLocalCoordinateEquiv d G (fun u ↦ n (w u), gIn x))
    (m' m : Fin 3 → Fin d) (c b : G × G × G) :
    scaledThreeSite d G (ManyBody.placeAlong (X := fun _ ↦ Fin (Fintype.card (Fin d × G))) w
        (gaussWindowProjector d G R)) (m', c) (m, b) =
      if (gIn c).1 * (gIn c).2 = (gIn b).1 * (gIn b).2 ∧ gOut c = gOut b then
        ManyBody.placeAlong (X := fun _ ↦ Fin d) w
          (Matrix.unitaryFactorizationComparison R (gIn b).1 (gIn b).2 (gIn c).1 (gIn c).2).val m' m
      else 0 := by
  simp only [scaledThreeSite, Matrix.smul_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, ManyBody.placeAlong_apply]
  simp_rw [hout, hsite]
  by_cases hm : m' out = m out <;> by_cases ho : gOut c = gOut b <;>
    by_cases hp : (gIn c).1 * (gIn c).2 = (gIn b).1 * (gIn b).2
  all_goals simp only [hm, ho, hp, and_self, and_true, and_false, ite_true, ite_false,
    hcomp, smul_eq_mul, mul_zero]
  all_goals
    simpa [hp] using
      card_mul_gaussWindowProjector_apply R _ _ (gIn c).1 (gIn c).2 (gIn b).1 (gIn b).2

private theorem reindex_threeSiteLeft_apply (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (m' m : Fin 3 → Fin d) (c b : G × G × G) :
    scaledThreeSite d G (threeSiteLeftGaussProjector d G R) (m', c) (m, b) =
      if c.1 * c.2.1 = b.1 * b.2.1 ∧ c.2.2 = b.2.2 then
        leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R b.1 b.2.1 c.1 c.2.1).val m' m
      else 0 :=
  reindex_threeSite_apply R (ManyBody.chainWindow 0 (by omega : 0 + 2 ≤ 3)) 2
    (fun _ _ ↦ ⟨fun h ↦ h 2 fun u hu ↦ by fin_cases u <;> simp [ManyBody.chainWindow] at hu,
      fun h2 v hv ↦ by fin_cases v; exacts [absurd rfl (hv 0), absurd rfl (hv 1), h2]⟩)
    (fun x ↦ x.2.2) (fun x ↦ (x.1, x.2.1)) (fun _ _ _ _ ↦ by simp [gaussThreeSiteCoordinateEquiv])
    (fun _ _ ↦ funext fun u ↦ by fin_cases u <;> rfl) m' m c b

private theorem reindex_threeSiteRight_apply (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (m' m : Fin 3 → Fin d) (c b : G × G × G) :
    scaledThreeSite d G (threeSiteRightGaussProjector d G R) (m', c) (m, b) =
      if c.1 = b.1 ∧ c.2.1 * c.2.2 = b.2.1 * b.2.2 then
        rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R b.2.1 b.2.2 c.2.1 c.2.2).val m'
          m
      else 0 := by
  simpa [and_comm, threeSiteRightGaussProjector, rightTwoSiteMatter] using
    reindex_threeSite_apply R (ManyBody.chainWindow 1 (by omega : 1 + 2 ≤ 3)) 0
      (fun _ _ ↦ ⟨fun h ↦ h 0 fun u hu ↦ by fin_cases u <;> simp [Fin.ext_iff] at hu,
        fun h0 v hv ↦ by fin_cases v; exacts [h0, absurd rfl (hv 0), absurd rfl (hv 1)]⟩)
      (fun x ↦ x.1) (fun x ↦ (x.2.1, x.2.2))
      (fun _ _ _ _ ↦ by simp [gaussThreeSiteCoordinateEquiv])
      (fun _ _ ↦ funext fun u ↦ by fin_cases u <;> rfl) m' m c b

private theorem reindex_threeSiteRight_mul_left_apply
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (m' m : Fin 3 → Fin d) (h₁ h₂ h₃ g₁ g₂ g₃ : G) :
    (scaledThreeSite d G (threeSiteRightGaussProjector d G R) *
        scaledThreeSite d G (threeSiteLeftGaussProjector d G R))
        (m', (h₁, h₂, h₃)) (m, (g₁, g₂, g₃)) =
      if h₁ * h₂ * h₃ = g₁ * g₂ * g₃ then
        adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃ m' m else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [reindex_threeSiteRight_apply, reindex_threeSiteLeft_apply, sum_ite_mul_ite,
    ← Matrix.mul_apply]
  by_cases hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃
  · rw [ite_eq_left hprod, Fintype.sum_eq_single (h₁, h₂ * h₃ * g₃⁻¹, g₃)]
    · rw [ite_eq_left ⟨⟨rfl, by group⟩, ⟨by rw [← mul_assoc, ← mul_assoc, hprod]; group, rfl⟩⟩]; rfl
    · rintro ⟨k₁, k₂, k₃⟩ hk
      exact ite_eq_right fun ⟨⟨hk1, h23⟩, ⟨_, hk3⟩⟩ ↦ hk <| Prod.ext hk1.symm <| Prod.ext
        (by rw [← hk3, show k₂ = k₂ * k₃ * k₃⁻¹ by group, ← h23]) hk3
  · rw [ite_eq_right hprod]
    exact Finset.sum_eq_zero fun ⟨k₁, k₂, k₃⟩ _ ↦ ite_eq_right fun ⟨⟨hk1, h23⟩, ⟨h12, hk3⟩⟩ ↦
      hprod (by rw [mul_assoc, hk1, h23, ← mul_assoc, h12, hk3])

private theorem reindex_threeSiteLeft_mul_right_apply
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (m' m : Fin 3 → Fin d) (h₁ h₂ h₃ g₁ g₂ g₃ : G) :
    (scaledThreeSite d G (threeSiteLeftGaussProjector d G R) *
        scaledThreeSite d G (threeSiteRightGaussProjector d G R))
        (m', (h₁, h₂, h₃)) (m, (g₁, g₂, g₃)) =
      if h₁ * h₂ * h₃ = g₁ * g₂ * g₃ then
        adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃ m' m else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [reindex_threeSiteLeft_apply, reindex_threeSiteRight_apply, sum_ite_mul_ite,
    ← Matrix.mul_apply]
  by_cases hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃
  · rw [ite_eq_left hprod, Fintype.sum_eq_single (g₁, g₁⁻¹ * h₁ * h₂, h₃)]
    · rw [ite_eq_left ⟨⟨by group, rfl⟩,
        ⟨rfl, by rw [mul_assoc, mul_assoc, ← mul_assoc h₁, hprod]; group⟩⟩]; rfl
    · rintro ⟨k₁, k₂, k₃⟩ hk
      exact ite_eq_right fun ⟨⟨h12, hk3⟩, ⟨hk1, _⟩⟩ ↦ hk <| Prod.ext hk1 <| Prod.ext
        (by rw [← hk1, show k₂ = k₁⁻¹ * (k₁ * k₂) by group, ← h12, mul_assoc]) hk3.symm
  · rw [ite_eq_right hprod]
    exact Finset.sum_eq_zero fun ⟨k₁, k₂, k₃⟩ _ ↦ ite_eq_right fun ⟨⟨h12, hk3⟩, ⟨hk1, h23⟩⟩ ↦
      hprod (by rw [h12, hk3, mul_assoc, hk1, h23, ← mul_assoc])

/-- The two adjacent Gauss projectors on a three-site window commute iff the two gauge-sector
matter blocks coincide for every pair of gauge triples with equal total product. -/
theorem commute_threeSiteGaussProjector_iff_sectorBlocks
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    Commute (threeSiteRightGaussProjector d G R) (threeSiteLeftGaussProjector d G R) ↔
      ∀ h₁ h₂ h₃ g₁ g₂ g₃ : G, h₁ * h₂ * h₃ = g₁ * g₂ * g₃ →
        adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃ =
          adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by simp [Fintype.card_ne_zero (α := G)]
  rw [Commute, SemiconjBy, ← (Matrix.reindexAlgEquiv ℂ ℂ
        (gaussThreeSiteCoordinateEquiv d G).symm).injective.eq_iff, map_mul, map_mul,
    ← smul_right_inj (mul_ne_zero hcard hcard), ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  refine ⟨fun h h₁ h₂ h₃ g₁ g₂ g₃ hprod ↦ ?_, fun h ↦ ?_⟩
  · ext m' m
    have hm := congrFun₂ h (m', (h₁, h₂, h₃)) (m, (g₁, g₂, g₃))
    rwa [reindex_threeSiteRight_mul_left_apply, reindex_threeSiteLeft_mul_right_apply,
      ite_eq_left hprod, ite_eq_left hprod] at hm
  · ext ⟨m', h₁, h₂, h₃⟩ ⟨m, g₁, g₂, g₃⟩
    rw [reindex_threeSiteRight_mul_left_apply, reindex_threeSiteLeft_mul_right_apply]
    by_cases hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃
    · rw [ite_eq_left hprod, ite_eq_left hprod]; exact congrFun₂ (h h₁ h₂ h₃ g₁ g₂ g₃ hprod) m' m
    · rw [ite_eq_right hprod, ite_eq_right hprod]

end AdjacentProjectors

/-! ### Periodic-chain commutation on chains of length `N ≥ 3` -/

section PeriodicChainCommutation

open Fin.CommRing

variable {d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Placed Gauss projectors supported on disjoint periodic two-site windows commute. -/
theorem commute_placedGaussProjector_of_disjoint (N : ℕ) (hN : 2 ≤ N) (j j' : Fin N)
    (hdisj : Disjoint (Finset.univ.map (ManyBody.ringWindow hN j))
      (Finset.univ.map (ManyBody.ringWindow hN j')))
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    Commute (placedGaussProjector d G N hN j R) (placedGaussProjector d G N hN j' R) :=
  ManyBody.commute_placeAlong_of_disjoint (X := fun _ ↦ Fin (Fintype.card (Fin d × G)))
    (ManyBody.ringWindow hN j) hdisj (gaussWindowProjector d G R) (gaussWindowProjector d G R)

/-- On any periodic chain `N ≥ 3` with `0 < d`, all placed Gauss projectors pairwise commute iff
the two adjacent three-site Gauss projectors commute. -/
theorem commute_placedGaussProjector_iff_threeSite (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d)
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    (∀ j j' : Fin N, Commute (placedGaussProjector d G N (by omega) j R)
        (placedGaussProjector d G N (by omega) j' R)) ↔
      Commute (threeSiteRightGaussProjector d G R) (threeSiteLeftGaussProjector d G R) := by
  have : NeZero N := ⟨by omega⟩
  have : Nonempty (Fin (Fintype.card (Fin d × G))) :=
    Fin.pos_iff_nonempty.mp (Fintype.card_pos_iff.mpr ⟨(⟨0, hd⟩, 1)⟩)
  let X := fun _ : Fin N ↦ Fin (Fintype.card (Fin d × G))
  let pl (j : Fin N) := ManyBody.placeAlong (X := X) (ManyBody.ringWindow hN j)
  have hplace (j : Fin N) (b : ℕ) (hb : b + 2 ≤ 3) :
      placedGaussProjector d G N (by omega) (j + (b : Fin N)) R =
        pl j (ManyBody.placeAlong (X := fun _ ↦ Fin (Fintype.card (Fin d × G)))
          (ManyBody.chainWindow b hb) (gaussWindowProjector d G R)) := by
    dsimp only [pl]
    rw [ManyBody.placeAlong_placeAlong (X := X), ManyBody.chainWindow_trans_ringWindow b hb hN j]
    rfl
  have hL (j : Fin N) : placedGaussProjector d G N (by omega) j R =
      pl j (threeSiteLeftGaussProjector d G R) := by
    simpa [threeSiteLeftGaussProjector] using hplace j 0 (by omega)
  have hR (j : Fin N) : placedGaussProjector d G N (by omega) (j + 1) R =
      pl j (threeSiteRightGaussProjector d G R) := by
    simpa [threeSiteRightGaussProjector] using hplace j 1 (by omega)
  have hcomm_on (j : Fin N) {A B} (h : A * B = B * A) : Commute (pl j A) (pl j B) := by
    dsimp only [pl]; rw [Commute, SemiconjBy, ← ManyBody.placeAlong_mul (X := X),
      ← ManyBody.placeAlong_mul (X := X), h]
  refine ⟨fun hall ↦ ?_, fun hcomm j j' ↦ ?_⟩
  · have hadj := hall (⟨0, by omega⟩ + 1) ⟨0, by omega⟩
    rw [hR, hL] at hadj; dsimp only [pl] at hadj
    rw [Commute, SemiconjBy, ← ManyBody.placeAlong_mul (X := X),
      ← ManyBody.placeAlong_mul (X := X)] at hadj
    exact ManyBody.placeAlong_injective _ hadj
  · by_cases hjj : j = j'
    · exact hjj ▸ Commute.refl _
    · by_cases hnext : j' = j + 1
      · rw [hnext, hL j, hR j]; exact hcomm_on j hcomm.symm.eq
      · by_cases hprev : j = j' + 1
        · rw [hprev, hR j', hL j']; exact hcomm_on j' hcomm.eq
        · refine commute_placedGaussProjector_of_disjoint N (by omega) j j' ?_ R
          rw [ManyBody.map_ringWindow_two, ManyBody.map_ringWindow_two, Finset.disjoint_left]
          intro v hv hv'; simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
          rcases hv with rfl | rfl <;> rcases hv' with h | h
          exacts [hjj h, hprev h, hnext h.symm, hjj (add_right_cancel h)]

variable {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}

/-- On any periodic chain `N ≥ 3` with `0 < d`, all placed Gauss projectors commute iff
Seifnashri's associator ratio condition (`arXiv:2502.20257`, line 3649; `arXiv:2308.05151v3`,
lines 1745--1955) holds for all `h₁ * h₂ * h₃ = g₁ * g₂ * g₃`. -/
theorem commute_placedGaussProjector_iff_associator_ratio (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d)
    (hF : HasThreeDefectAssociator R F) :
    (∀ j j' : Fin N, Commute (placedGaussProjector d G N (by omega) j R)
        (placedGaussProjector d G N (by omega) j' R)) ↔
      ∀ h₁ h₂ h₃ g₁ g₂ g₃ : G, h₁ * h₂ * h₃ = g₁ * g₂ * g₃ →
        F h₁ (h₂ * h₃ * g₃⁻¹) g₃ / F g₁ g₂ g₃ = F h₁ h₂ h₃ / F g₁ (g₁⁻¹ * h₁ * h₂) h₃ := by
  rw [commute_placedGaussProjector_iff_threeSite N hN hd R,
    commute_threeSiteGaussProjector_iff_sectorBlocks]
  exact ⟨fun h _ _ _ _ _ _ hp ↦ (adjacentSectorBlock_eq_iff_associator_ratio hd hF hp).mp
    (h _ _ _ _ _ _ hp), fun h _ _ _ _ _ _ hp ↦
    (adjacentSectorBlock_eq_iff_associator_ratio hd hF hp).mpr (h _ _ _ _ _ _ hp)⟩

/-- Pointwise commuting-projector equivalence of FBC25, Proposition `prop:comm_proj`
(`arXiv:2502.20257`, lines 3602--3655) and Seifnashri, Section 3.2 (`arXiv:2308.05151v3`,
lines 1745--1960): on a periodic chain `N ≥ 3` with `0 < d`, under `F(1, g, h) = F(g, 1, h) = 1`,
all placed Gauss projectors commute iff `F = 1` pointwise. -/
theorem commute_placedGaussProjector_iff_associator_eq_one (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d)
    (hF : HasThreeDefectAssociator R F)
    (hF_left : ∀ g h : G, F 1 g h = 1) (hF_mid : ∀ g h : G, F g 1 h = 1) :
    (∀ j j' : Fin N, Commute (placedGaussProjector d G N (by omega) j R)
        (placedGaussProjector d G N (by omega) j' R)) ↔
      ∀ g₁ g₂ g₃ : G, F g₁ g₂ g₃ = 1 := by
  rw [commute_placedGaussProjector_iff_associator_ratio N hN hd hF]
  refine ⟨fun hratio g₁ g₂ g₃ ↦ ?_, fun hone _ _ _ _ _ _ _ ↦ by simp [hone]⟩
  have hspec := hratio 1 g₁ (g₂ * g₃) g₁ g₂ g₃ (by group)
  rw [show g₁ * (g₂ * g₃) * g₃⁻¹ = g₁ * g₂ by group, show g₁⁻¹ * 1 * g₁ = 1 by group,
    hF_left, hF_left, hF_mid, div_one, one_div] at hspec
  exact inv_eq_one.mp hspec

/-- Under `∀ x, R 1 x = 1` (FBC25, `eq:simplecases`, `arXiv:2502.20257`, line 3336), both
identity-axis normalizations are automatic, so all placed Gauss projectors on `N ≥ 3` commute iff
`F = 1` pointwise. -/
theorem commute_placedGaussProjector_iff_associator_eq_one_of_one_left
    (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hR₁ : ∀ x : G, R 1 x = 1) :
    (∀ j j' : Fin N, Commute (placedGaussProjector d G N (by omega) j R)
        (placedGaussProjector d G N (by omega) j' R)) ↔
      ∀ g₁ g₂ g₃ : G, F g₁ g₂ g₃ = 1 :=
  commute_placedGaussProjector_iff_associator_eq_one N hN hd hF
    (hF.apply_one_left hd hR₁) (hF.apply_one_mid hd hR₁)

end PeriodicChainCommutation

/-! ### Unitary phase regauging and `U(1)` versus `ℂˣ` cohomology equivalence -/

section PhaseGaugeEquivalence

variable {d : ℕ} {G : Type*}

/-- Unitary phase regauging `R'(a, b) = β(a, b) • R(a, b)` of two-site unitary fusion operators
by unit-modulus phases `β : G × G → U(1)`. -/
def phaseRegaugeFusion (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (β : G × G → Circle) (a b : G) : Matrix.unitaryGroup (Fin 2 → Fin d) ℂ :=
  ⟨(β (a, b) : ℂ) • (R a b).val, by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mem_unitaryGroup_iff.mp (R a b).property, Complex.star_def, Complex.mul_conj',
      Circle.norm_coe]; simp⟩
@[simp] theorem phaseRegaugeFusion_coe (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (β : G × G → Circle) (a b : G) :
    (phaseRegaugeFusion R β a b).val = (β (a, b) : ℂ) • (R a b).val := rfl

/-- Unitary phase regauging multiplies the three-defect associator by `δβ` together with the
movement-operator phase `β(g₁, 1)`. -/
theorem HasThreeDefectAssociator.phaseRegauge [Group G]
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ}
    {F : G → G → G → ℂ} (hF : HasThreeDefectAssociator R F) (β : G × G → Circle) :
    HasThreeDefectAssociator (phaseRegaugeFusion R β)
      (fun g₁ g₂ g₃ ↦ (((β (g₂, g₃) / β (g₁ * g₂, g₃) * β (g₁, g₂ * g₃) / β (g₁, g₂)) *
        β (g₁, 1) : Circle) : ℂ) * F g₁ g₂ g₃) := fun g₁ g₂ g₃ ↦ by
  simp only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, phaseRegaugeFusion_coe,
    leftTwoSiteMatter, rightTwoSiteMatter, ManyBody.placeAlong_smul (X := fun _ ↦ Fin d),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 := hF g₁ g₂ g₃
  simp only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, leftTwoSiteMatter,
    rightTwoSiteMatter] at h1
  rw [show _ * _ * _ = _ from h1, smul_smul]; congr 1
  simp only [Circle.coe_mul, Circle.coe_div]; field_simp [Circle.coe_ne_zero]

/-- When `∀ g, β (g, 1) = 1`, phase regauging shifts the associator by the exact coboundary
`δβ`. -/
theorem HasThreeDefectAssociator.phaseRegauge_of_normalized_right [Group G]
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ}
    {F : G → G → G → ℂ} (hF : HasThreeDefectAssociator R F)
    {β : G × G → Circle} (hβ : ∀ g : G, β (g, 1) = 1) :
    HasThreeDefectAssociator (phaseRegaugeFusion R β)
      (fun g₁ g₂ g₃ ↦ ((β (g₂, g₃) / β (g₁ * g₂, g₃) * β (g₁, g₂ * g₃) / β (g₁, g₂) : Circle) :
        ℂ) * F g₁ g₂ g₃) := by simpa only [hβ, mul_one] using hF.phaseRegauge β

end PhaseGaugeEquivalence

section CohomologyBridge

variable {d : ℕ} {G : Type} [Group G]

/-- A normalized unit-modulus three-cochain is a `ℂˣ`-coboundary iff it is the coboundary of a
normalized `U(1)`-valued two-cochain, bridging `ℂˣ`-valued scalar cohomology and the
phase-valued gauge of FBC25, Proposition `prop:unitarity_and_gauges` (`arXiv:2502.20257`,
lines 3268--3346). -/
theorem isMulCoboundary₃_circleToUnits_iff_normalized_circle {ω : G × G × G → Circle}
    (hω₁ : ∀ b c : G, ω (1, b, c) = 1) (hω₂ : ∀ a c : G, ω (a, 1, c) = 1) :
    groupCohomology.IsMulCoboundary₃ (Circle.toUnits ∘ ω) ↔
      ∃ β : G × G → Circle,
        (∀ g : G, β (1, g) = 1) ∧ (∀ g : G, β (g, 1) = 1) ∧
          ∀ a b c : G, β (b, c) / β (a * b, c) * β (a, b * c) / β (a, b) = ω (a, b, c) := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨β, _, _, hβ⟩ ↦ ⟨Circle.toUnits ∘ β, fun a b c ↦ ?_⟩⟩
  · have hα_left (g : G) : α (1, g) = α (1, 1) := by
      have h : α (1, g) / α (1 * 1, g) * α (1, 1 * g) / α (1, 1) = Circle.toUnits (ω (1, 1, g)) :=
        hα 1 1 g
      simp only [hω₁ 1 g, map_one, one_mul, div_self'] at h; exact div_eq_one.mp h
    have hα_right (g : G) : α (g, 1) = α (1, 1) := by
      have h : α (1, 1) / α (g * 1, 1) * α (g, 1 * 1) / α (g, 1) = Circle.toUnits (ω (g, 1, 1)) :=
        hα g 1 1
      simp only [hω₂ g 1, map_one, mul_one, div_mul_cancel] at h; exact (div_eq_one.mp h).symm
    let β : G × G → Circle := fun p ↦ Complex.unitsPhase (α p) * (Complex.unitsPhase (α (1, 1)))⁻¹
    refine ⟨β, fun g ↦ by simp [β, hα_left g], fun g ↦ by simp [β, hα_right g], fun a b c' ↦ ?_⟩
    have h : Complex.unitsPhase (α (b, c') / α (a * b, c') * α (a, b * c') / α (a, b)) =
        Complex.unitsPhase (Circle.toUnits (ω (a, b, c'))) :=
      congrArg Complex.unitsPhase (hα a b c')
    rw [Complex.unitsPhase_toUnits, map_div, map_mul, map_div] at h
    rw [← h]; apply Circle.ext; simp only [β, Circle.coe_mul, Circle.coe_div]
    field_simp [Circle.coe_ne_zero]
  · change Circle.toUnits (β (b, c)) / Circle.toUnits (β (a * b, c)) *
      Circle.toUnits (β (a, b * c)) / Circle.toUnits (β (a, b)) = Circle.toUnits (ω (a, b, c))
    rw [← map_div, ← map_mul, ← map_div, hβ a b c]

variable [Fintype G] [DecidableEq G]
variable {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}

/-- On any periodic chain `N ≥ 3` with `0 < d`, a unitary fusion family with normalized
three-defect associator admits a normalized unitary phase regauging whose placed Gauss projectors
pairwise commute iff the associator is a `ℂˣ`-coboundary. -/
theorem exists_normalized_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃
    (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hF₁ : ∀ b c : G, F 1 b c = 1) (hF₂ : ∀ a c : G, F a 1 c = 1) :
    (∃ β : G × G → Circle, (∀ g : G, β (1, g) = 1) ∧ (∀ g : G, β (g, 1) = 1) ∧
        ∀ j j' : Fin N, Commute (placedGaussProjector d G N (by omega) j (phaseRegaugeFusion R β))
          (placedGaussProjector d G N (by omega) j' (phaseRegaugeFusion R β))) ↔
      groupCohomology.IsMulCoboundary₃ (hF.toUnits hd) := by
  rw [HasThreeDefectAssociator.toUnits, isMulCoboundary₃_circleToUnits_iff_normalized_circle
    (fun b c ↦ Circle.ext (hF₁ b c)) (fun a c ↦ Circle.ext (hF₂ a c))]
  have hδinv (β : G × G → Circle) (a b c : G) :
      (β (b, c))⁻¹ / (β (a * b, c))⁻¹ * (β (a, b * c))⁻¹ / (β (a, b))⁻¹ =
        (β (b, c) / β (a * b, c) * β (a, b * c) / β (a, b))⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
  refine ⟨fun ⟨β, hβ₁, hβ₂, hcomm⟩ ↦ ?_, fun ⟨β, hβ₁, hβ₂, hβ⟩ ↦ ?_⟩
  · have htriv := (commute_placedGaussProjector_iff_associator_eq_one N hN hd
      (hF.phaseRegauge_of_normalized_right hβ₂)
      (fun g h ↦ by simp [hβ₁, hF₁]) (fun g h ↦ by simp [hβ₁, hβ₂, hF₂])).mp hcomm
    refine ⟨fun p ↦ (β p)⁻¹, fun g ↦ by simp [hβ₁ g], fun g ↦ by simp [hβ₂ g], fun a b c ↦ ?_⟩
    rw [hδinv]; exact (eq_inv_of_mul_eq_one_right (Circle.ext (by
      simpa [Circle.coe_mul] using htriv a b c))).symm
  · refine ⟨fun p ↦ (β p)⁻¹, fun g ↦ by simp [hβ₁ g], fun g ↦ by simp [hβ₂ g], ?_⟩
    have htriv (a b c : G) : (((β (b, c))⁻¹ / (β (a * b, c))⁻¹ * (β (a, b * c))⁻¹ /
        (β (a, b))⁻¹ : Circle) : ℂ) * F a b c = 1 := by
      simpa [Circle.coe_mul] using congrArg Subtype.val (show ((β (b, c))⁻¹ / (β (a * b, c))⁻¹ *
        (β (a, b * c))⁻¹ / (β (a, b))⁻¹) * hF.toCircle hd (a, b, c) = 1 from by
        rw [← hβ a b c, hδinv, inv_mul_cancel])
    exact (commute_placedGaussProjector_iff_associator_eq_one N hN hd
      (hF.phaseRegauge_of_normalized_right (β := fun p ↦ (β p)⁻¹) (fun g ↦ by simp [hβ₂ g]))
      (fun g h ↦ htriv 1 g h) (fun g h ↦ htriv g 1 h)).mpr htriv

/-- Dropping the normalization restriction on `β` yields the same characterization when `F` is
normalized on all three identity axes. -/
theorem exists_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃
    (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hF₁ : ∀ b c : G, F 1 b c = 1) (hF₂ : ∀ a c : G, F a 1 c = 1)
    (hF₃ : ∀ a b : G, F a b 1 = 1) :
    (∃ β : G × G → Circle, ∀ j j' : Fin N,
        Commute (placedGaussProjector d G N (by omega) j (phaseRegaugeFusion R β))
          (placedGaussProjector d G N (by omega) j' (phaseRegaugeFusion R β))) ↔
      groupCohomology.IsMulCoboundary₃ (hF.toUnits hd) := by
  refine ⟨fun ⟨β, hcomm⟩ ↦ ?_, fun hcob ↦ by
    obtain ⟨β, _, _, hc⟩ :=
      (exists_normalized_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃
        N hN hd hF hF₁ hF₂).mpr hcob
    exact ⟨β, hc⟩⟩
  have hratio := (commute_placedGaussProjector_iff_associator_ratio N hN hd
    (hF.phaseRegauge β)).mp hcomm
  have hne (p : G × G) : (β p : ℂ) ≠ 0 := Circle.coe_ne_zero (β p)
  have hconj (p : G × G) : starRingEnd ℂ (β p : ℂ) = (β p : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hhom (a b : G) : (β (a * b, 1) : ℂ) * (β (1, a) : ℂ) * (β (1, b) : ℂ) =
      (β (1, a * b) : ℂ) * (β (a, 1) : ℂ) * (β (b, 1) : ℂ) := by
    have hA := hratio 1 a b a b 1 (by group)
    rw [show a * b * (1 : G)⁻¹ = a * b by group, show a⁻¹ * 1 * a = 1 by group] at hA
    simp only [hF₁, hF₂, hF₃, one_mul, mul_one, Circle.coe_mul, Circle.coe_div] at hA
    field_simp [hne] at hA; linear_combination hA
  let γ : G × G → Circle := fun p ↦ (β p)⁻¹ * β (p.1, 1) * β (1, p.2)
  refine ⟨Circle.toUnits ∘ γ, fun g₁ g₂ g₃ ↦ Units.ext ?_⟩
  have hB := hratio 1 g₁ (g₂ * g₃) g₁ g₂ g₃ (by group)
  rw [show g₁ * (g₂ * g₃) * g₃⁻¹ = g₁ * g₂ by group, show g₁⁻¹ * 1 * g₁ = 1 by group,
    mul_assoc g₁ g₂ g₃] at hB
  simp only [hF₁, hF₂, one_mul, mul_one, Circle.coe_mul, Circle.coe_div] at hB
  change ((γ (g₂, g₃) : ℂ) / (γ (g₁ * g₂, g₃) : ℂ) * (γ (g₁, g₂ * g₃) : ℂ) /
    (γ (g₁, g₂) : ℂ)) = F g₁ g₂ g₃
  simp only [γ, Circle.coe_mul, Circle.coe_inv_eq_conj, hconj]
  field_simp [hne, hF.ne_zero hd g₁ g₂ g₃] at hB ⊢
  apply mul_left_cancel₀ (hne (1, g₁))
  linear_combination (β (g₂, 1) : ℂ) * hB -
    (β (g₂, g₃) : ℂ) * (β (g₁, g₂ * g₃) : ℂ) * F g₁ g₂ g₃ * hhom g₁ g₂

/-- Full nonanomalous-iff-commuting theorem in `H³(G, ℂˣ)` (FBC25, Proposition `prop:comm_proj`,
`arXiv:2502.20257`, lines 3602--3655). -/
theorem exists_phaseRegauge_commute_placedGaussProjector_iff_H3π_eq_zero
    (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd)) :
    (∃ β : G × G → Circle, ∀ j j' : Fin N,
        Commute (placedGaussProjector d G N (by omega) j (phaseRegaugeFusion R β))
          (placedGaussProjector d G N (by omega) j' (phaseRegaugeFusion R β))) ↔
      groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₃
          (hF.isMulCocycle₃_toUnits hd fun a b ↦ congrArg Subtype.val (hF_norm.2.2 a b))) = 0 := by
  rw [ScalarCohomology.H3π_eq_zero_iff_isMulCoboundary₃]
  exact exists_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃ N hN hd hF
    (fun b c ↦ congrArg Subtype.val (hF_norm.1 b c))
    (fun a c ↦ congrArg Subtype.val (hF_norm.2.1 a c))
    (fun a b ↦ congrArg Subtype.val (hF_norm.2.2 a b))
/-- Full nonanomalous-iff-commuting theorem in `H³(G, U(1))` (FBC25, Proposition `prop:comm_proj`,
`arXiv:2502.20257`, lines 3602--3655). -/
theorem exists_phaseRegauge_commute_placedGaussProjector_iff_H3π_circle_eq_zero
    (N : ℕ) (hN : 3 ≤ N) (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd)) :
    (∃ β : G × G → Circle, ∀ j j' : Fin N,
        Commute (placedGaussProjector d G N (by omega) j (phaseRegaugeFusion R β))
          (placedGaussProjector d G N (by omega) j' (phaseRegaugeFusion R β))) ↔
      groupCohomology.H3π (Rep.ofMulDistribMulAction G Circle)
        (groupCohomology.cocyclesOfIsMulCocycle₃
          (hF.isMulCocycle₃_toCircle hd fun a b ↦ congrArg Subtype.val (hF_norm.2.2 a b))) = 0 := by
  have h1 : groupCohomology.IsMulCocycle₃ (1 : G × G × G → Circle) := fun _ _ _ _ ↦ by simp
  have h1u : groupCohomology.IsMulCocycle₃ (Circle.toUnits ∘ (1 : G × G × G → Circle)) :=
    fun _ _ _ _ ↦ by simp
  have h0c : groupCohomology.H3π (Rep.ofMulDistribMulAction G Circle)
      (groupCohomology.cocyclesOfIsMulCocycle₃ h1) = 0 := map_zero _
  have h0u : groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₃ h1u) = 0 := by
    rw [show groupCohomology.cocyclesOfIsMulCocycle₃ h1u = 0 from by
      ext; exact map_one Circle.toUnits, map_zero]
  rw [exists_phaseRegauge_commute_placedGaussProjector_iff_H3π_eq_zero N hN hd hF hF_norm,
    ← h0c, ← h0u]
  exact (ScalarCohomology.H3π_circle_eq_iff_toUnits
    (hF.isMulCocycle₃_toCircle hd fun a b ↦ congrArg Subtype.val (hF_norm.2.2 a b)) h1).symm

end CohomologyBridge

end MPOTensor
