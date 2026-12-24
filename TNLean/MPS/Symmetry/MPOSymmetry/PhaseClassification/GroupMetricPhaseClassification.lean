/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.GroupFusionAlgebra
public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MPOPointwiseGroundPathClass
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MetricPhaseClassification

/-!
# Phases with an anomalous finite-group symmetry

For the fusion ring of a finite group and action multiplicities one, an action associator is a
function of two group elements, and a change of basis of the multiplicity spaces multiplies it by a
two-coboundary. The classification of phases for a fusion ring therefore says that two injective
tensors with operator symmetries of the same three-cocycle are in the same phase if and only if
the quotient of their action associators is a two-coboundary. The physical dimensions, the state
bond dimensions and the operators of the two tensors are unrelated.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1226–1259 and
1551–1777, for the group algebras of Section 4. For on-site symmetries this is the classification
of Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F.2.
-/

@[expose] public section

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPTensor ScalarCohomology
open scoped BigOperators Matrix MatrixOrder ComplexOrder ScalarCohomology Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

variable {r : ℕ} {G : Type} [Group G] {eG : G ≃ Fin r}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}

section Coboundary

variable (E₀ E₁ : ExactGroupMPOEndpoint eG Nf m)
  (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) (hm : ∀ a, m a = 1)

/-- **Multiplicity-one `ActionLMatrixGaugeEquiv` is equivalent to the relative `L`-symbol being a
multiplicative 2-coboundary.** Source: GLM23, `arXiv:2203.12563v3`, lines 593–605, 640–761. -/
theorem actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂
    (hNormA₀ : Kraus.IsNormal E₀.A) (hNormA₁ : Kraus.IsNormal E₁.A) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => E₀.D) (D₁ := fun _ : Fin 1 => E₁.D)
        (M := fun a _ _ => m a) E₀.WF (fun a _ _ => E₀.VA a) (fun a _ _ => E₀.WA a)
        E₁.WF (fun a _ _ => E₁.VA a) (fun a _ _ => E₁.WA a) ↔
      groupCohomology.IsMulCoboundary₂ (E₀.lSymbol hN hm / E₁.lSymbol hN hm) := by
  have hsub : ∀ a, Subsingleton (Fin (m a)) := fun a => Fin.subsingleton_iff_le_one.mpr (hm a).le
  let idx : ∀ a, Fin (m a) := fun a => ⟨0, by rw [hm]; omega⟩
  constructor
  · rintro ⟨Gmat, hG⟩
    have hent : ∀ a (M N : Matrix (Fin (m a)) (Fin (m a)) ℂ), M * N = 1 →
        M (idx a) (idx a) * N (idx a) (idx a) = 1 := fun a M N hMN => by
      have := congrFun (congrFun hMN (idx a)) (idx a)
      rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ (idx a), Matrix.one_apply_eq] at this
    let u : G → ℂˣ := fun g =>
      ⟨(Gmat (eG g) 0 0 : Matrix _ _ ℂ) (idx (eG g)) (idx (eG g)),
       (((Gmat (eG g) 0 0)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) (idx (eG g)) (idx (eG g)),
       hent _ _ _ (by exact_mod_cast Units.mul_inv (Gmat (eG g) 0 0)),
       hent _ _ _ (by exact_mod_cast Units.inv_mul (Gmat (eG g) 0 0))⟩
    refine ⟨u, fun g h => Units.ext ?_⟩
    have heq := hG (eG g) (eG h) (eG (g * h)) 0 0 0 (idx (eG g)) (idx (eG h)) (idx (eG (g * h)))
      ⟨0, by rw [hN]; simp⟩
    rw [Fintype.sum_subsingleton _ (idx (eG g)), Fintype.sum_subsingleton _ (idx (eG h)),
      Fintype.sum_subsingleton _ (idx (eG (g * h))),
      E₀.actionLMatrix_eq_lSymbol hNormA₀ hN hm, E₁.actionLMatrix_eq_lSymbol hNormA₁ hN hm] at heq
    have h1ne : ((E₁.lSymbol hN hm (g, h) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hune : (u (g * h) : ℂ) ≠ 0 := Units.ne_zero _
    have hinv : (u (g * h)).inv = (u (g * h) : ℂ)⁻¹ := Units.val_inv_eq_inv_val (u (g * h))
    simp only [Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val]
    change (u h : ℂ) / (u (g * h) : ℂ) * (u g : ℂ) = _
    rw [heq]; change _ = (u g : ℂ) * (u h : ℂ) * (u (g * h)).inv * _ / _; rw [hinv]; field_simp
  · rintro ⟨u, hu⟩
    let Gmat : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ := fun a _ _ =>
      ⟨(u (eG.symm a) : ℂ) • 1, ((u (eG.symm a))⁻¹ : ℂ) • 1,
       by simp [smul_smul], by simp [smul_smul]⟩
    refine ⟨Gmat, fun a b c x y z i j k μ => ?_⟩
    obtain ⟨g, rfl⟩ := eG.surjective a; obtain ⟨h, rfl⟩ := eG.surjective b
    have hc : c = eG (g * h) := by
      by_contra hne
      exact (Fin.cast (show Nf (eG g) (eG h) c = 0 by rw [hN]; simp [hne]) μ).elim0
    subst hc
    rw [Fin.eq_zero x, Fin.eq_zero y, Fin.eq_zero z, Fintype.sum_subsingleton _ i,
      Fintype.sum_subsingleton _ j, Fintype.sum_subsingleton _ k,
      E₀.actionLMatrix_eq_lSymbol hNormA₀ hN hm, E₁.actionLMatrix_eq_lSymbol hNormA₁ hN hm]
    have hgh := congrArg Units.val (hu g h)
    simp only [Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val] at hgh
    change (u h : ℂ) / (u (g * h) : ℂ) * (u g : ℂ) = _ at hgh
    have hinv : (((Gmat (eG (g * h)) 0 0)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k k = (u (g * h) : ℂ)⁻¹ := by
      change (((u (eG.symm (eG (g * h))))⁻¹ : ℂ) • (1 : Matrix _ _ ℂ)) k k = _; simp
    have h1ne : ((E₁.lSymbol hN hm (g, h) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hune : (u (g * h) : ℂ) ≠ 0 := Units.ne_zero _
    rw [hinv]; simp only [Gmat, Equiv.symm_apply_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    rw [show ((E₀.lSymbol hN hm (g, h) : ℂˣ) : ℂ) =
        ((u h : ℂ) / (u (g * h) : ℂ) * (u g : ℂ)) * ((E₁.lSymbol hN hm (g, h) : ℂˣ) : ℂ) by
      rw [hgh, div_mul_cancel₀ _ h1ne]]
    field_simp

/-- **Cohomological identification of multiplicity-one `ActionLMatrixGaugeEquiv`:** under aligned
fusion associators, `ActionLMatrixGaugeEquiv` holds iff the relative class in `H²(G, ℂˣ)` vanishes.
Source: GLM23, `arXiv:2203.12563v3`, lines 593–605 and 640–761. -/
theorem actionLMatrixGaugeEquiv_iff_relativeLSymbol_H2π_eq_zero
    (hNormO₀ : ∀ a, Kraus.IsNormal (E₀.O a)) (hNormO₁ : ∀ a, Kraus.IsNormal (E₁.O a))
    (hNormA₀ : Kraus.IsNormal E₀.A) (hNormA₁ : Kraus.IsNormal E₁.A)
    (hω : (E₀.fusionData hN).omega = (E₁.fusionData hN).omega) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => E₀.D) (D₁ := fun _ : Fin 1 => E₁.D)
        (M := fun a _ _ => m a) E₀.WF (fun a _ _ => E₀.VA a) (fun a _ _ => E₀.WA a)
        E₁.WF (fun a _ _ => E₁.VA a) (fun a _ _ => E₁.WA a) ↔
      groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ) (groupCohomology.cocyclesOfIsMulCocycle₂
        (ExactGroupMPOEndpoint.relativeCocycle E₀ E₁ hN hm hNormO₀ hNormO₁ hNormA₀ hNormA₁ hω)) =
        0 :=
  (actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂ E₀ E₁ hN hm hNormA₀ hNormA₁).trans
    (H2π_eq_zero_iff_isMulCoboundary₂ _).symm

end Coboundary

/-- The fusion constants of a finite group, transported to a labelling of its elements. -/
theorem isFusionRing_of_group (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) :
    IsFusionRing Nf (eG 1) fun a ↦ eG (eG.symm a)⁻¹ := by
  classical
  have : Fintype G := Fintype.ofEquiv _ eG.symm
  have h := isFusionRing_groupFusion G
  have hN' a b c : Nf a b c = groupFusion G (eG.symm a) (eG.symm b) (eG.symm c) := by
    rw [← eG.apply_symm_apply a, ← eG.apply_symm_apply b, hN]
    simp [Equiv.symm_apply_eq]
  refine ⟨fun a b c f ↦ ?_, fun b c ↦ ?_, fun a ↦ by simp, fun a b ↦ ?_, fun a b c ↦ ?_⟩
  · simpa only [hN', ← eG.symm.sum_comp] using
      h.assoc (eG.symm a) (eG.symm b) (eG.symm c) (eG.symm f)
  · simp [hN']
  · simpa [hN', Equiv.symm_apply_eq] using h.apply_unit (eG.symm a) (eG.symm b)
  · simpa [hN'] using h.dual_anti (eG.symm a) (eG.symm b) (eG.symm c)

/-- **Phases with an anomalous finite-group symmetry.** Two injective tensors with normal operator
symmetries of one finite group and one associator are in the same symmetric phase if and only if
the quotient of their action associators is a two-coboundary.
Source: arXiv:2203.12563, Section 5, lines 1226–1259 and 1551–1777. -/
theorem ExactGroupMPOEndpoint.isSamePhase_iff_isMulCoboundary₂
    (E₀ E₁ : ExactGroupMPOEndpoint eG Nf m)
    (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) (hm : ∀ a, m a = 1)
    (hA₀ : Kraus.IsInjective E₀.A) (hA₁ : Kraus.IsInjective E₁.A)
    (hO₀ : ∀ a, Kraus.IsNormal (E₀.O a)) (hO₁ : ∀ a, Kraus.IsNormal (E₁.O a))
    (hdual₀ : IsPeriodicAdjointFamily E₀.O fun a ↦ eG (eG.symm a)⁻¹)
    (hdual₁ : IsPeriodicAdjointFamily E₁.O fun a ↦ eG (eG.symm a)⁻¹)
    {F : FusionFSymbols Nf} (hF₀ : SatisfiesFusionSynthesisFMove E₀.WF F)
    (hF₁ : SatisfiesFusionSynthesisFMove E₁.WF F) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F (fun _ : Fin 1 ↦ E₀.A)
        (fun _ : Fin 1 ↦ E₁.A) E₀.O E₁.O E₀.WF E₁.WF ↔
      groupCohomology.IsMulCoboundary₂ (E₀.lSymbol hN hm / E₁.lSymbol hN hm) := by
  have hspan {d D : ℕ} {A : MPSTensor d D} (hA : Kraus.IsInjective A) :
      WordTupleSpanTop (fun _ : Fin 1 ↦ A) 1 :=
    wordTupleSpanTop_const_of_isNBlkInjective (by rwa [Kraus.IsNBlkInjective, Kraus.wordSpan_one])
  have hunit (x y : Fin 1) : m (eG 1) = if x = y then 1 else 0 := by
    rw [hm, ite_eq_left (Subsingleton.elim x y)]
  rw [isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_of_isFusionRing
    (M₀ := fun a _ _ ↦ m a) (M₁ := fun a _ _ ↦ m a) (VA₀ := fun a _ _ ↦ E₀.VA a)
    (WA₀ := fun a _ _ ↦ E₀.WA a) (VA₁ := fun a _ _ ↦ E₁.VA a) (WA₁ := fun a _ _ ↦ E₁.WA a)
    (isFusionRing_of_group hN) one_pos (hspan hA₀) (hspan hA₁) (fun _ ↦ NeZero.pos _)
    (fun _ ↦ NeZero.pos _) E₀.hχ E₁.hχ E₀.hF (fun a _ ↦ singleBlockBiorthogonal (E₀.hA a)) E₁.hF
    (fun a _ ↦ singleBlockBiorthogonal (E₁.hA a)) hF₀ hF₁ hO₀ hO₁ hdual₀ hdual₁ hunit hunit,
    ← actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂ E₀ E₁ hN hm hA₀.isNormal
      hA₁.isNormal]
  refine ⟨?_, fun h ↦ ⟨1, rfl, h⟩⟩
  rintro ⟨σ, hM, h⟩
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  exact h

end MPSTensor.MPOSymmetry
