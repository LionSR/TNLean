/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Gauging.GaussProjectorCommutation
public import TNLean.MPS.MPU.Gauging.FusionOperators

/-!
# Gauss projectors of a matrix product unitary representation

For a representation of a finite group by matrix product unitaries, the Gauss-law projectors built
from its fusion operators commute exactly when its anomaly vanishes (arXiv:2502.20257,
Proposition `prop:comm_proj`, lines 3602--3655).

The projectors depend on a choice of fusion tensors. Proposition `prop:unitarity_and_gauges` of the
source (lines 3248--3346) makes the fusion operators unitary, normalizes them at the unit, and
removes a trivial anomaly altogether; such a choice is a `GroupFamily.FusionGauge`, and
`GroupFamily.IsRepresentation.exists_fusionGauge` constructs one. In every such gauge the
three-defect associator of the fusion operators is the anomaly cocycle
(`GroupFamily.FusionGauge.hasThreeDefectAssociator`), which is the input of Seifnashri's
commutation argument.

**Local fix (`N ≥ 3`):** the source states the proposition for every chain length. On a ring of two
sites the projectors can commute although the anomaly is nontrivial, so
the commutation theorem assumes `3 ≤ N`; see
`docs/paper-gaps/fbc25_gauss_law_commuting_projector_source_audit.tex`.
-/

@[expose] public section

open scoped Matrix ScalarCohomology
open Matrix MPTensor

namespace MPOTensor

variable {d : ℕ}

/-- An operator on two sites, written on configurations of two sites. -/
def twoSite (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  M.submatrix (finTwoArrowEquiv _) (finTwoArrowEquiv _)

@[simp] theorem twoSite_one : twoSite (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 :=
  Matrix.submatrix_one_equiv _

theorem twoSite_mem_unitaryGroup {M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    twoSite M ∈ Matrix.unitaryGroup (Fin 2 → Fin d) ℂ :=
  Matrix.reindex_mem_unitaryGroup (finTwoArrowEquiv (Fin d)).symm M hM

private theorem leftTwoSiteMatter_twoSite_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (σ τ : Fin 3 → Fin d) : leftTwoSiteMatter (twoSite M) σ τ =
      if σ 2 = τ 2 then M (σ 0, σ 1) (τ 0, τ 1) else 0 := by
  have hiff : (∀ v, (∀ u, ManyBody.chainWindow 0 (by omega : 0 + 2 ≤ 3) u ≠ v) → σ v = τ v) ↔
      σ 2 = τ 2 := by
    refine ⟨fun h ↦ h 2 fun u hu ↦ ?_, fun h v hv ↦ ?_⟩
    · have := congrArg Fin.val hu
      fin_cases u <;> simp at this
    · fin_cases v
      · exact absurd rfl (hv 0)
      · exact absurd rfl (hv 1)
      · exact h
  rw [leftTwoSiteMatter, ManyBody.placeAlong_apply]
  by_cases h : σ 2 = τ 2
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right fun h' ↦ h (hiff.1 h'), ite_eq_right h]

private theorem rightTwoSiteMatter_twoSite_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (σ τ : Fin 3 → Fin d) : rightTwoSiteMatter (twoSite M) σ τ =
      if σ 0 = τ 0 then M (σ 1, σ 2) (τ 1, τ 2) else 0 := by
  have hiff : (∀ v, (∀ u, ManyBody.chainWindow 1 (by omega : 1 + 2 ≤ 3) u ≠ v) → σ v = τ v) ↔
      σ 0 = τ 0 := by
    refine ⟨fun h ↦ h 0 fun u hu ↦ ?_, fun h v hv ↦ ?_⟩
    · have := congrArg Fin.val hu
      fin_cases u <;> simp at this
    · fin_cases v
      · exact h
      · exact absurd rfl (hv 0)
      · exact absurd rfl (hv 1)
  rw [rightTwoSiteMatter, ManyBody.placeAlong_apply]
  by_cases h : σ 0 = τ 0
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right fun h' ↦ h (hiff.1 h'), ite_eq_right h]

private theorem sum_fin_three (f : (Fin 3 → Fin d) → ℂ) :
    ∑ ρ, f ρ = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  let e : (Fin d × Fin d × Fin d) ≃ (Fin 3 → Fin d) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun ρ ↦ (ρ 0, ρ 1, ρ 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ρ ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem right_mul_left_apply (M N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (σ τ : Fin 3 → Fin d) :
    (rightTwoSiteMatter (twoSite M) * leftTwoSiteMatter (twoSite N)) σ τ =
      ∑ s, M (σ 1, σ 2) (s, τ 2) * N (σ 0, s) (τ 0, τ 1) := by
  rw [Matrix.mul_apply, sum_fin_three, Finset.sum_eq_single (σ 0)]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (τ 2)]
    · simp [leftTwoSiteMatter_twoSite_apply, rightTwoSiteMatter_twoSite_apply]
    · intro c _ hc
      simp [leftTwoSiteMatter_twoSite_apply, hc]
    · simp
  · intro a _ ha
    simp [rightTwoSiteMatter_twoSite_apply, ha.symm]
  · simp

private theorem mul_right_apply (X : Matrix (Fin 3 → Fin d) (Fin 3 → Fin d) ℂ)
    (N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (σ τ : Fin 3 → Fin d) :
    (X * rightTwoSiteMatter (twoSite N)) σ τ =
      ∑ j, ∑ u, X σ ![τ 0, j, u] * N (j, u) (τ 1, τ 2) := by
  rw [Matrix.mul_apply, sum_fin_three, Finset.sum_eq_single (τ 0)]
  · simp [rightTwoSiteMatter_twoSite_apply]
  · intro a _ ha
    simp [rightTwoSiteMatter_twoSite_apply, ha]
  · simp

namespace GroupFamily

variable {G : Type} [Group G]

/-- A choice of fusion tensors, and of ends of the truncated strings, for which the fusion
operators `λ^R_{g,h}` are unitary, `λ^R_{e,g} = 1`, `λ^R_{g,e} = w_R^g`, and `ω = 1` if the
representation is nonanomalous.
Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`, lines 3248--3346. -/
structure FusionGauge (F : GroupFamily G (Fin d)) extends FusionData F where
  /-- The ends of the truncated strings. -/
  ends : ∀ g, StringEnd (F.tensor g) (Fin d)
  fusion_mem_unitaryGroup : ∀ g h,
    toFusionData.fusion ends g h ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ
  fusion_one_right : ∀ g, toFusionData.fusion ends g 1 = (ends g).move
  fusion_one_left : ∀ g, toFusionData.fusion ends 1 g = 1
  omega_eq_one : groupCohomology.IsMulCoboundary₃ toFusionData.omega → toFusionData.omega = 1

namespace FusionGauge

variable {F : GroupFamily G (Fin d)} (γ : FusionGauge F)

/-- The fusion operator `λ^R_{g,h}` as a unitary on two sites. -/
noncomputable def operator (g h : G) : Matrix.unitaryGroup (Fin 2 → Fin d) ℂ :=
  ⟨twoSite (γ.fusion γ.ends g h), twoSite_mem_unitaryGroup (γ.fusion_mem_unitaryGroup g h)⟩

theorem operator_one_left (g : G) : γ.operator 1 g = 1 :=
  Subtype.ext <| by simp [operator, γ.fusion_one_left]

end FusionGauge

/-- **The three-defect associator is the anomaly.** Source: arXiv:2502.20257, `eq:assoc`, lines
3607--3646, and Appendix `app:associativity`, lines 6040--6962. -/
theorem FusionData.hasThreeDefectAssociator {F : GroupFamily G (Fin d)}
    (hF : F.IsNormalRepresentation) (fd : FusionData F) (E : ∀ g, StringEnd (F.tensor g) (Fin d))
    (hE : ∀ g, fd.fusion E g 1 = (E g).move)
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (hR : ∀ g h, (R g h).val = twoSite (fd.fusion E g h)) :
    HasThreeDefectAssociator R fun g h k ↦ fd.omega (g, h, k) := by
  intro g h k
  rw [rightAssociatedFusion_coe, leftAssociatedFusion_coe]
  simp only [hR, hE]
  ext σ τ
  rw [mul_right_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [right_mul_left_apply]
  have := fd.fusion_assoc E hF g h k (τ 0) (τ 1) (τ 2) (σ 2) (σ 0) (σ 1)
  simp only [Fintype.sum_prod_type] at this
  calc _ = _ := ?_
    _ = _ := this
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

namespace FusionGauge

variable {F : GroupFamily G (Fin d)} (γ : FusionGauge F)

theorem hasThreeDefectAssociator (hF : F.IsNormalRepresentation) :
    HasThreeDefectAssociator γ.operator fun g h k ↦ γ.omega (g, h, k) :=
  γ.toFusionData.hasThreeDefectAssociator hF γ.ends γ.fusion_one_right γ.operator fun _ _ ↦ rfl

/-- **Commuting Gauss projectors.** On a ring of at least three sites, the Gauss projectors of a
representation by matrix product unitaries commute if and only if the representation is
nonanomalous. Source: arXiv:2502.20257, Proposition `prop:comm_proj`, lines 3602--3655. -/
theorem commute_placedGaussProjector_iff [Fintype G] [DecidableEq G] (hd : 0 < d)
    (hF : F.IsNormalRepresentation) (N : ℕ) (hN : 3 ≤ N) :
    (∀ j j' : Fin N, Commute (placedGaussProjector d G N (by omega) j γ.operator)
        (placedGaussProjector d G N (by omega) j' γ.operator)) ↔
      groupCohomology.IsMulCoboundary₃ γ.omega := by
  rw [commute_placedGaussProjector_iff_associator_eq_one_of_one_left N hN hd
    (γ.hasThreeDefectAssociator hF) γ.operator_one_left]
  refine ⟨fun h ↦ ⟨1, fun a b c ↦ ?_⟩, fun h a b c ↦ by simp [γ.omega_eq_one h]⟩
  have hω : γ.omega (a, b, c) = 1 := Units.ext (h a b c)
  simp [hω]

end FusionGauge

/-- **Existence of the gauge.** Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`,
lines 3248--3346. -/
theorem IsRepresentation.exists_fusionGauge_of_ends {F : GroupFamily G (Fin d)}
    (hF : F.IsRepresentation) (hd : 0 < d) (E : ∀ g, StringEnd (F.tensor g) (Fin d))
    (hD : F.bondDim 1 = 1) (hone : ∀ i j, F.tensor 1 (i, j) = if i = j then 1 else 0)
    (hE : E 1 = StringEnd.identity (F.tensor 1) hD hone) :
    ∃ γ : FusionGauge F, γ.ends = E := by
  have hN := hF.isNormalRepresentation
  obtain ⟨fd₀⟩ := hN.nonempty_fusionData
  obtain ⟨β₀, hu, hr, hl⟩ := hF.exists_fusion_gauge fd₀ E hD hone hE
  set fd := fd₀.rescale β₀
  by_cases hω : groupCohomology.IsMulCoboundary₃ fd.omega
  swap
  · exact ⟨⟨fd, E, hu, hr, hl, fun h ↦ absurd h hω⟩, rfl⟩
  let R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ := fun g h ↦
    ⟨twoSite (fd.fusion E g h), twoSite_mem_unitaryGroup (hu g h)⟩
  have hR : HasThreeDefectAssociator R fun g h k ↦ fd.omega (g, h, k) :=
    fd.hasThreeDefectAssociator hN E hr R fun _ _ ↦ rfl
  have hR1 : ∀ g, R 1 g = 1 := fun g ↦ Subtype.ext <| by simp [R, hl]
  have hc : fd.omega = Circle.toUnits ∘ hR.toCircle hd := by
    funext ⟨a, b, c⟩
    exact Units.ext rfl
  rw [hc] at hω
  obtain ⟨β, hβl, hβr, hβ⟩ := (isMulCoboundary₃_circleToUnits_iff_normalized_circle
    (fun b c ↦ Circle.ext (hR.apply_one_left hd hR1 b c))
    (fun a c ↦ Circle.ext (hR.apply_one_mid hd hR1 a c))).1 hω
  let β' : ScalarCocycle G := fun p ↦ Circle.toUnits (β p)⁻¹
  have hone' : (fd.rescale β').omega = 1 := by
    rw [FusionData.omega_rescale hN]
    funext ⟨a, b, c⟩
    rw [Pi.mul_apply, ScalarCohomology.d₂₃_toMul_apply, hc, Function.comp_apply, ← hβ a b c]
    simp only [β', Pi.one_apply, ← map_mul, ← map_div]
    rw [← map_one Circle.toUnits]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    have (x y z w : Circle) : x⁻¹ * y⁻¹ * (z * w) * (y * w⁻¹ * x * z⁻¹) = 1 := by
      calc _ = (x⁻¹ * x) * (y⁻¹ * y) * (z * z⁻¹) * (w * w⁻¹) := by ac_rfl
        _ = 1 := by simp
    exact this _ _ _ _
  refine ⟨⟨fd.rescale β', E, fun g h ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, fun _ ↦ hone'⟩, rfl⟩ <;>
    rw [FusionData.fusion_rescale]
  · refine Matrix.mem_unitaryGroup_iff.2 ?_
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mem_unitaryGroup_iff.1 (hu g h),
      smul_smul]
    have : ((β' (g, h) : ℂˣ) : ℂ) * star ((β' (g, h) : ℂˣ) : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj']
      simp [β']
    rw [this, one_smul]
  · simp [β', hβr, hr]
  · simp [β', hβl, hl]

/-- **Existence of the gauge**, for the ends given by the source factors `X₁`.
Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`, lines 3248--3346. -/
theorem IsRepresentation.exists_fusionGauge [Finite G] {F : GroupFamily G (Fin d)}
    (hF : F.IsRepresentation) (hU : ∀ g, IsMPUCanonicalFormII (F.tensor g)) :
    ∃ γ : FusionGauge F, ∀ g, g ≠ 1 → γ.ends g = (StringEnd.ofSourceFactors
      (sourceFactors (F.tensor g) (hU g).ρ (hU g).ρ_posDef)
      ((hU g).sourceWL_sourceWR_isUnitaryBetween (hF.isSimple g)).2).reindex
        (finCongr (hF.sourceRanks_eq_physDim F g).1.symm) := by
  obtain ⟨hD, hone, E, hE, hE'⟩ := hF.exists_stringEnds hU
  obtain ⟨γ, rfl⟩ := hF.exists_fusionGauge_of_ends
    (Fin.pos_iff_nonempty.mpr (hU 1).nonempty_phys) E hD hone hE
  exact ⟨γ, hE'⟩

end GroupFamily

end MPOTensor
