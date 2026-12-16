/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionHaarCointegral
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseInvariance

/-!
# General fusion-category local Ocneanu rigidity on the Haar coupled-pentagon locus

Proves the Hopf-free infinitesimal and local Ocneanu rigidity theorem for arbitrary finite fusion
multiplicity tables `Nf : Fin r → Fin r → Fin r → ℕ`, arbitrary fusion `F`-symbols
`F : FusionFSymbols Nf`, and arbitrary single-block action multiplicities `m : Fin r → ℕ`:

1. **Exponential gauge orbit and coupled-pentagon linearization:** defines the global exponential
   gauge map `singleBlockExpGL`, the smooth orbit map `singleBlockOrbitMap L`, its Fréchet
   derivative `singleBlockOrbitDeriv L`, the coupled-pentagon residual map
   `singleBlockCoupledPentagonResidual F`, and its Fréchet derivative
   `singleBlockCoupledPentagonDeriv F L`.
2. **4-line contracting homotopy (`ker dP_L = range dΦ_L`):**
   `ker_singleBlockCoupledPentagonDeriv_eq_range_orbitDeriv` proves that at every
   `L ∈ HaarCoupledPentagonLocus F`, every infinitesimal coupled-pentagon cocycle `δL ∈ ker dP_L`
   satisfies `Ψ ⊗ 1 + (Δ_L ⊗ id) Ψ = 1 ⊗ Ψ + (id ⊗ Δ_L) Ψ` (with `Ψ = δL * K`); applying
   `id ⊗ id ⊗ τ` and `HasHaarCointegral L` yields `g = (id ⊗ τ) Ψ` with `δL = dΦ_L(g)`.
3. **Local orbit openness and clopenness via the inverse function theorem:** applying Mathlib's
   `HasStrictFDerivAt.toOpenPartialHomeomorph` to complementary finite-dimensional splittings proves
   `exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon`,
   `locallyRigidSingleBlockLSymbols_haarCoupledPentagonLocus`, and
   `closure_orbit_inter_coupledPentagon_eq_of_mem_haar` (every `GL`-orbit in
   `HaarCoupledPentagonLocus F` is clopen inside the entire `SingleBlockCoupledPentagonLocus F`).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

private theorem sum2_comm_rig {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) : (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-! ### Finite-dimensional IFT orbit-openness principle -/

section AbstractIFT

private theorem exists_open_nhds_subset_range_of_ker_eq_range
    {A E B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [FiniteDimensional ℂ B]
    {Φ : A → E} {P : E → B} {dΦ : A →L[ℂ] E} {dP : E →L[ℂ] B}
    (hPΦ : ∀ a : A, P (Φ a) = 0)
    (hΦ : HasStrictFDerivAt Φ dΦ 0) (hP : HasStrictFDerivAt P dP (Φ 0))
    (hker : LinearMap.ker dP.toLinearMap = LinearMap.range dΦ.toLinearMap) :
    ∃ U : Set E, IsOpen U ∧ Φ 0 ∈ U ∧ ∀ y ∈ U, P y = 0 → ∃ a : A, Φ a = y := by
  obtain ⟨A₀, hA₀⟩ := Submodule.exists_isCompl (LinearMap.ker dΦ.toLinearMap)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker dP.toLinearMap)
  obtain ⟨B₁, hB₁⟩ := Submodule.exists_isCompl (LinearMap.range dP.toLinearMap)
  let π : B →L[ℂ] LinearMap.range dP.toLinearMap :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ _ hB₁)
  have hΘ_inj : Function.Injective (fun p : A₀ × W ↦ dΦ p.1.val + p.2.val) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨w₂, hw₂⟩⟩ h
    have hsub : dΦ (a₁ - a₂) + (w₁ - w₂) = 0 := by
      calc dΦ (a₁ - a₂) + (w₁ - w₂) = (dΦ a₁ + w₁) - (dΦ a₂ + w₂) := by rw [map_sub]; abel
        _ = 0 := sub_eq_zero.mpr h
    have hw_ker : w₁ - w₂ ∈ LinearMap.ker dP.toLinearMap := by
      rw [hker]; refine ⟨-(a₁ - a₂), ?_⟩
      change dΦ (-(a₁ - a₂)) = w₁ - w₂
      rw [map_neg]; exact neg_eq_of_add_eq_zero_right hsub
    have hw_eq : w₁ - w₂ = 0 :=
      Submodule.disjoint_def.mp hW.disjoint _ hw_ker (W.sub_mem hw₁ hw₂)
    have ha_ker : a₁ - a₂ ∈ LinearMap.ker dΦ.toLinearMap := by
      change dΦ (a₁ - a₂) = 0; rw [hw_eq, add_zero] at hsub; exact hsub
    have ha_eq : a₁ - a₂ = 0 :=
      Submodule.disjoint_def.mp hA₀.disjoint _ ha_ker (A₀.sub_mem ha₁ ha₂)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha_eq)) (Subtype.ext (sub_eq_zero.mp hw_eq))
  have hΘ_surj : Function.Surjective (fun p : A₀ × W ↦ dΦ p.1.val + p.2.val) := by
    intro v
    have hv : v ∈ LinearMap.ker dP.toLinearMap ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [hker] at hk; obtain ⟨x, hx⟩ := hk
    have hxmem : x ∈ LinearMap.ker dΦ.toLinearMap ⊔ A₀ := by rw [hA₀.sup_eq_top]; trivial
    obtain ⟨x₀, hx₀, a, ha, rfl⟩ := Submodule.mem_sup.mp hxmem
    refine ⟨(⟨a, ha⟩, ⟨w, hw⟩), ?_⟩
    change dΦ a + w = k + w
    have hd : dΦ a = k := by
      calc dΦ a = dΦ x₀ + dΦ a := by rw [show dΦ x₀ = 0 from hx₀, zero_add]
        _ = dΦ (x₀ + a) := (map_add dΦ x₀ a).symm
        _ = k := hx
    rw [hd]
  let eΘ : (A₀ × W) ≃L[ℂ] E := (LinearEquiv.ofBijective
    { toFun := fun p ↦ dΦ p.1.val + p.2.val
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply,
          smul_add] } ⟨hΘ_inj, hΘ_surj⟩).toContinuousLinearEquiv
  have hP_inj : Function.Injective
      (fun w : W ↦ (⟨dP w.val, w.val, rfl⟩ : LinearMap.range dP.toLinearMap)) := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    have h0 : dP (w₁ - w₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
    exact Subtype.ext (sub_eq_zero.mp
      (Submodule.disjoint_def.mp hW.disjoint _ h0 (W.sub_mem hw₁ hw₂)))
  have hP_surj : Function.Surjective
      (fun w : W ↦ (⟨dP w.val, w.val, rfl⟩ : LinearMap.range dP.toLinearMap)) := by
    rintro ⟨y, x, rfl⟩
    have hx : x ∈ LinearMap.ker dP.toLinearMap ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change dP w = dP (k + w); rw [map_add, show dP k = 0 from hk, zero_add]
  let eP_lin : W ≃ₗ[ℂ] LinearMap.range dP.toLinearMap := LinearEquiv.ofBijective
    { toFun := fun w ↦ ⟨dP w.val, w.val, rfl⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add dP w₁.val w₂.val)
      map_smul' := fun c w ↦ Subtype.ext (map_smul dP c w.val) } ⟨hP_inj, hP_surj⟩
  let eR : (A₀ × W) ≃L[ℂ] (A₀ × LinearMap.range dP.toLinearMap) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℂ A₀) eP_lin).toContinuousLinearEquiv
  let Θ : A₀ × W → E := fun p ↦ Φ p.1.val + p.2.val
  let R : A₀ × W → A₀ × LinearMap.range dP.toLinearMap := fun p ↦ (p.1, π (P (Θ p)))
  have hΘ_deriv : HasStrictFDerivAt Θ (eΘ : (A₀ × W) →L[ℂ] E) (0, 0) := by
    have h1 := hΦ.comp (0, 0) (A₀.subtypeL.comp (ContinuousLinearMap.fst ℂ A₀ W)).hasStrictFDerivAt
    have hsum := h1.add (W.subtypeL.comp (ContinuousLinearMap.snd ℂ A₀ W)).hasStrictFDerivAt
    have heq : dΦ.comp (A₀.subtypeL.comp (ContinuousLinearMap.fst ℂ A₀ W)) +
        W.subtypeL.comp (ContinuousLinearMap.snd ℂ A₀ W) = (eΘ : (A₀ × W) →L[ℂ] E) :=
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl
    rwa [heq] at hsum
  have hR_deriv : HasStrictFDerivAt R
      (eR : (A₀ × W) →L[ℂ] (A₀ × LinearMap.range dP.toLinearMap)) (0, 0) := by
    have hP0 : HasStrictFDerivAt P dP (Θ (0, 0)) := by rwa [show Θ (0, 0) = Φ 0 by simp [Θ]]
    have hpair := (ContinuousLinearMap.fst ℂ A₀ W).hasStrictFDerivAt.prodMk
      ((π.hasStrictFDerivAt.comp (Θ (0, 0)) hP0).comp (0, 0) hΘ_deriv)
    have heq : (ContinuousLinearMap.fst ℂ A₀ W).prod
        ((π.comp dP).comp (eΘ : (A₀ × W) →L[ℂ] E)) =
        (eR : (A₀ × W) →L[ℂ] (A₀ × LinearMap.range dP.toLinearMap)) := by
      refine ContinuousLinearMap.ext fun ⟨a, w⟩ ↦ Prod.ext rfl (Subtype.ext ?_)
      change (π (dP (dΦ a.val + w.val)) : B) = dP w.val
      have hda : dP (dΦ a.val) = 0 := show dΦ a.val ∈ LinearMap.ker dP.toLinearMap by
        rw [hker]; exact ⟨a.val, rfl⟩
      rw [map_add, hda, zero_add]
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hB₁ ⟨dP w.val, w.val, rfl⟩)
    rwa [heq] at hpair
  let fΘ := hΘ_deriv.toOpenPartialHomeomorph Θ
  let fR := hR_deriv.toOpenPartialHomeomorph R
  have hnhds : fΘ.source ∩ fR.source ∈ 𝓝 ((0 : A₀), (0 : W)) :=
    (fΘ.open_source.inter fR.open_source).mem_nhds
      ⟨hΘ_deriv.mem_toOpenPartialHomeomorph_source, hR_deriv.mem_toOpenPartialHomeomorph_source⟩
  rw [nhds_prod_eq] at hnhds
  obtain ⟨tA, htA, tW, htW, hsub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨VA, hVAtA, hVA_open, h0VA⟩ := mem_nhds_iff.mp htA
  obtain ⟨VW, hVWtW, hVW_open, h0VW⟩ := mem_nhds_iff.mp htW
  have hbox : VA ×ˢ VW ⊆ fΘ.source ∩ fR.source := (Set.prod_mono hVAtA hVWtW).trans hsub
  refine ⟨fΘ '' (VA ×ˢ VW),
    fΘ.isOpen_image_of_subset_source (hVA_open.prod hVW_open) (hbox.trans Set.inter_subset_left),
    ⟨(0, 0), ⟨h0VA, h0VW⟩, by simp [fΘ, Θ]⟩, ?_⟩
  rintro y ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ hPy
  have hReq : fR (a, w) = fR (a, (0 : W)) :=
    (Prod.ext rfl (by change π (P (fΘ (a, w))) = 0; rw [hPy, map_zero]) : R (a, w) = (a, 0)).trans
      (Prod.ext rfl (by change π (P (Φ a.val + 0)) = 0; rw [add_zero, hPΦ a.val, map_zero]) :
        R (a, (0 : W)) = (a, 0)).symm
  have h0in : (a, (0 : W)) ∈ VA ×ˢ VW := ⟨ha, h0VW⟩
  have hw0 : w = 0 := congrArg Prod.snd (fR.injOn (hbox ⟨ha, hw⟩).2 (hbox h0in).2 hReq)
  exact ⟨a.val, by change Φ a.val = Θ (a, w); simp [Θ, hw0]⟩

end AbstractIFT

/-! ### Coupled-pentagon linearization and 4-line contracting homotopy -/

section RigidityCalculus

open scoped Matrix.Norms.Frobenius

private local instance instFintypeLeftTree {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (a b c : Fin r) : Fintype (SingleBlockLeftTree Nf m a b c) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

private local instance instFintypeRightTree {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (a b c : Fin r) : Fintype (SingleBlockRightTree Nf m a b c) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

/-- Codomain space of the single-block coupled-pentagon residual map `P`. -/
abbrev SingleBlockPentagonSpace {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) :=
  ∀ a b c : Fin r,
    Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (SingleBlockRightTree Nf m a b c) ℂ

/-- Global exponential gauge transformation `X ↦ (exp X_a)_a ∈ ∏_a GL(m_a, ℂ)`. -/
def singleBlockExpGL {r : ℕ} {m : Fin r → ℕ} (X : SingleBlockBlockAlg m) :
    ∀ a : Fin r, GL (Fin (m a)) ℂ := fun a ↦
  { val := NormedSpace.exp (X a)
    inv := NormedSpace.exp (-X a)
    val_inv :=
      (NormedSpace.exp_add_of_commute (x := X a) (y := -X a) (Commute.neg_right rfl)).symm.trans
        (by rw [add_neg_cancel, NormedSpace.exp_zero])
    inv_val :=
      (NormedSpace.exp_add_of_commute (x := -X a) (y := X a) (Commute.neg_left rfl)).symm.trans
        (by rw [neg_add_cancel, NormedSpace.exp_zero]) }

/-- Exponential gauge orbit map `Φ_L(X) = regaugeSingleBlockLSymbols (singleBlockExpGL X) L`. -/
def singleBlockOrbitMap {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (X : SingleBlockBlockAlg m) : SingleBlockLSymbols Nf m :=
  regaugeSingleBlockLSymbols (singleBlockExpGL X) L

/-- Coupled-pentagon residual `P(L')_{a,b,c} = LeftCompose(L') * FBlock(F) - RightCompose(L')`. -/
def singleBlockCoupledPentagonResidual {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) : SingleBlockPentagonSpace Nf m :=
  fun a b c ↦
    singleBlockLeftCompose L a b c *ₘ singleBlockFBlock F a b c - singleBlockRightCompose L a b c

private abbrev NCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] := E →L[ℂ] F

private def toCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) : NCLM E F :=
  f.toContinuousLinearMap

private def evalBlockCLM {r : ℕ} {m : Fin r → ℕ} (d : Fin r) (u v : Fin (m d)) :
    NCLM (SingleBlockBlockAlg m) ℂ :=
  toCLM { toFun := fun g ↦ g d u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem evalBlockCLM_apply {r : ℕ} {m : Fin r → ℕ} (d : Fin r) (u v : Fin (m d))
    (g : SingleBlockBlockAlg m) : evalBlockCLM d u v g = g d u v := rfl

private def evalLSymCLM {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (a b : Fin r) (p : SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
    (q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) :
    NCLM (SingleBlockLSymbols Nf m) ℂ :=
  toCLM { toFun := fun δL ↦ δL a b p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem evalLSymCLM_apply {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (a b : Fin r) (p : SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
    (q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
    (δL : SingleBlockLSymbols Nf m) : evalLSymCLM a b p q δL = δL a b p q := rfl

private theorem hasStrictFDerivAt_congr_deriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {f' g' : E →L[ℂ] F} {x : E}
    (h : HasStrictFDerivAt f f' x) (hfg : f = g) (hd : ∀ v, f' v = g' v) :
    HasStrictFDerivAt g g' x := by
  subst hfg; rwa [show f' = g' from ContinuousLinearMap.ext hd] at h

/-- Infinitesimal gauge orbit derivative
`dΦ_L(g)_{a,b} = (g ⊗ 1 + 1 ⊗ g) L_{a,b} - L_{a,b} diag(g)`. -/
def singleBlockOrbitDeriv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) : SingleBlockBlockAlg m →L[ℂ] SingleBlockLSymbols Nf m :=
  toCLM
    { toFun := fun g a b ↦
        (singleBlockSeqKron g 1 a b + singleBlockSeqKron 1 g a b) *ₘ L a b -
          L a b *ₘ singleBlockFusDiag Nf g a b
      map_add' := fun g₁ g₂ ↦ by
        funext a b
        have hk1 : singleBlockSeqKron (g₁ + g₂) 1 a b =
            singleBlockSeqKron g₁ 1 a b + singleBlockSeqKron g₂ 1 a b := by
          ext p q; simp [singleBlockSeqKron, add_mul]
        have hk2 : singleBlockSeqKron 1 (g₁ + g₂) a b =
            singleBlockSeqKron 1 g₁ a b + singleBlockSeqKron 1 g₂ a b := by
          ext p q; simp [singleBlockSeqKron, mul_add]
        have hd : singleBlockFusDiag Nf (g₁ + g₂) a b =
            singleBlockFusDiag Nf g₁ a b + singleBlockFusDiag Nf g₂ a b := by
          ext ⟨c₁, _, μ₁⟩ ⟨c₂, _, μ₂⟩; by_cases hc : c₁ = c₂
          · subst hc; by_cases hμ : μ₁ = μ₂ <;> simp [singleBlockFusDiag, hμ]
          · simp [singleBlockFusDiag, hc]
        rw [hk1, hk2, hd]; simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun s g ↦ by
        funext a b
        have hk1 : singleBlockSeqKron (s • g) 1 a b = s • singleBlockSeqKron g 1 a b := by
          ext p q; simp [singleBlockSeqKron, mul_assoc]
        have hk2 : singleBlockSeqKron 1 (s • g) a b = s • singleBlockSeqKron 1 g a b := by
          ext p q; simp [singleBlockSeqKron, mul_left_comm]
        have hd : singleBlockFusDiag Nf (s • g) a b = s • singleBlockFusDiag Nf g a b := by
          ext ⟨c₁, _, μ₁⟩ ⟨c₂, _, μ₂⟩; by_cases hc : c₁ = c₂
          · subst hc; by_cases hμ : μ₁ = μ₂ <;> simp [singleBlockFusDiag, hμ]
          · simp [singleBlockFusDiag, hc]
        rw [hk1, hk2, hd]
        simp only [Pi.smul_apply, RingHom.id_apply, ← smul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_sub] }

/-- Linearization `dP_L` of the coupled-pentagon residual map at `L`. -/
def singleBlockCoupledPentagonDeriv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) :
    SingleBlockLSymbols Nf m →L[ℂ] SingleBlockPentagonSpace Nf m :=
  let Ff : SingleBlockLSymbols Nf m → SingleBlockPentagonSpace Nf m := fun δL a b c p q ↦
    (∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c q.1),
      (δL a b ⟨0, p.1, p.2.1⟩ ⟨v, n, η⟩ * L v c ⟨0, n, p.2.2⟩ ⟨q.1, q.2.1, χ'⟩ +
        L a b ⟨0, p.1, p.2.1⟩ ⟨v, n, η⟩ * δL v c ⟨0, n, p.2.2⟩ ⟨q.1, q.2.1, χ'⟩) *
        F a b c q.1 ⟨v, η, χ'⟩ q.2.2) -
    ∑ l : Fin (m q.2.2.1),
      (δL b c ⟨0, p.2.1, p.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩ *
        L a q.2.2.1 ⟨0, p.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ +
      L b c ⟨0, p.2.1, p.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩ *
        δL a q.2.2.1 ⟨0, p.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩)
  toCLM
    { toFun := Ff
      map_add' := fun δ₁ δ₂ ↦ by
        funext a b c; ext p q
        change Ff (δ₁ + δ₂) a b c p q = Ff δ₁ a b c p q + Ff δ₂ a b c p q
        simp only [Ff, Pi.add_apply, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun s δ ↦ by
        funext a b c; ext p q
        change Ff (s • δ) a b c p q = s * Ff δ a b c p q
        simp only [Ff, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
        refine congrArg₂ (· - ·) ?_ ?_
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring }

theorem singleBlockOrbitMap_zero {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) :
    singleBlockOrbitMap L 0 = L := by
  funext a b; rw [singleBlockOrbitMap, regaugeSingleBlockLSymbols_eq_kron_mul_diag]
  have h1 : (fun c ↦ (singleBlockExpGL (0 : SingleBlockBlockAlg m) c).val) =
      (1 : SingleBlockBlockAlg m) := funext fun c ↦ by simp [singleBlockExpGL]
  have h2 : (fun c ↦ ((singleBlockExpGL (0 : SingleBlockBlockAlg m) c)⁻¹).val) =
      (1 : SingleBlockBlockAlg m) := funext fun c ↦ by simp [singleBlockExpGL]
  rw [h1, h2, singleBlockSeqKron_one, singleBlockFusDiag_one, Matrix.one_mul, Matrix.mul_one]

theorem singleBlockCoupledPentagonResidual_eq_zero_iff {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) :
    singleBlockCoupledPentagonResidual F L = 0 ↔ SingleBlockCoupledPentagon F L := by
  rw [singleBlockCoupledPentagon_iff_leftCompose_mul_fBlock]
  exact ⟨fun h a b c ↦ sub_eq_zero.mp (congrFun (congrFun (congrFun h a) b) c),
    fun h ↦ funext fun a ↦ funext fun b ↦ funext fun c ↦ sub_eq_zero.mpr (h a b c)⟩

private theorem hasStrictFDerivAt_univ_sum_complex {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : ι → E → ℂ} {f' : ι → E →L[ℂ] ℂ} {x : E}
    (hf : ∀ i : ι, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, f' i) x := by
  classical
  have hgen : ∀ s : Finset ι,
      HasStrictFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hasStrictFDerivAt_const (0 : ℂ) x
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih
  exact hgen Finset.univ

private theorem hasStrictFDerivAt_matrix {E ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Finite ι₁] [Finite ι₂]
    {f : E → Matrix ι₁ ι₂ ℂ} {f' : E →L[ℂ] Matrix ι₁ ι₂ ℂ} {x : E}
    (h : ∀ i j, HasStrictFDerivAt (fun y ↦ f y i j)
      (toCLM { toFun := fun v ↦ f' v i j
               map_add' := fun _ _ ↦ by simp
               map_smul' := fun _ _ ↦ by simp }) x) :
    HasStrictFDerivAt f f' x := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  let e : Matrix ι₁ ι₂ ℂ ≃L[ℂ] (ι₁ → ι₂ → ℂ) :=
    ({ toFun := fun M ↦ M, invFun := fun M ↦ M, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix ι₁ ι₂ ℂ ≃ₗ[ℂ] (ι₁ → ι₂ → ℂ)).toContinuousLinearEquiv
  have hpi : HasStrictFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp f') x :=
    hasStrictFDerivAt_pi'.mpr fun i ↦ hasStrictFDerivAt_pi'.mpr fun j ↦
      hasStrictFDerivAt_congr_deriv (h i j) rfl fun _ ↦ rfl
  exact hasStrictFDerivAt_congr_deriv (e.symm.hasStrictFDerivAt.comp x hpi) rfl fun _ ↦ rfl

/-- Strict Fréchet differentiability of `singleBlockOrbitMap L` at `0`. -/
theorem hasStrictFDerivAt_singleBlockOrbitMap {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) :
    HasStrictFDerivAt (singleBlockOrbitMap L) (singleBlockOrbitDeriv L) 0 := by
  refine hasStrictFDerivAt_pi'.mpr fun a ↦ hasStrictFDerivAt_pi'.mpr fun b ↦
    hasStrictFDerivAt_matrix fun ⟨z, i, j⟩ ⟨c, k, μ⟩ ↦ ?_
  obtain rfl : z = 0 := Fin.eq_zero z
  have hExp : ∀ (d : Fin r) (u v : Fin (m d)),
      HasStrictFDerivAt (fun X : SingleBlockBlockAlg m ↦ (NormedSpace.exp (X d)) u v)
        (evalBlockCLM d u v) 0 := fun d u v ↦ by
    let ev : Matrix (Fin (m d)) (Fin (m d)) ℂ →L[ℂ] ℂ :=
      toCLM { toFun := fun M ↦ M u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let pr : SingleBlockBlockAlg m →L[ℂ] Matrix (Fin (m d)) (Fin (m d)) ℂ :=
      ContinuousLinearMap.proj d
    exact hasStrictFDerivAt_congr_deriv
      ((ev.hasStrictFDerivAt.comp 0
        (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix (Fin (m d)) (Fin (m d)) ℂ))).comp 0
        pr.hasStrictFDerivAt) rfl fun _ ↦ rfl
  have hExpNeg : ∀ (d : Fin r) (u v : Fin (m d)),
      HasStrictFDerivAt (fun X : SingleBlockBlockAlg m ↦ (NormedSpace.exp (-X d)) u v)
        (-evalBlockCLM d u v) 0 := fun d u v ↦ by
    let negId : NCLM (SingleBlockBlockAlg m) (SingleBlockBlockAlg m) :=
      -ContinuousLinearMap.id ℂ _
    have h0 : negId 0 = 0 := map_zero negId
    exact hasStrictFDerivAt_congr_deriv ((h0 ▸ hExp d u v).comp 0 negId.hasStrictFDerivAt)
      rfl fun g ↦ by simp [negId, evalBlockCLM_apply]
  have hsum := hasStrictFDerivAt_univ_sum_complex fun i' : Fin (m a) ↦
    hasStrictFDerivAt_univ_sum_complex fun j' : Fin (m b) ↦
      hasStrictFDerivAt_univ_sum_complex fun k' : Fin (m c) ↦
        (((hExp a i i').mul (hExp b j j')).mul (hExpNeg c k' k)).mul_const
          (L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩)
  refine hasStrictFDerivAt_congr_deriv hsum rfl fun g ↦ ?_
  have hexp0 : ∀ d (u v : Fin (m d)),
      (NormedSpace.exp ((0 : SingleBlockBlockAlg m) d)) u v = (1 : Matrix _ _ ℂ) u v :=
    fun d u v ↦ congrFun (congrFun (NormedSpace.exp_zero
      (𝔸 := Matrix (Fin (m d)) (Fin (m d)) ℂ)) u) v
  have hexpN0 : ∀ d (u v : Fin (m d)),
      (NormedSpace.exp (-(0 : SingleBlockBlockAlg m) d)) u v = (1 : Matrix _ _ ℂ) u v :=
    fun d u v ↦ by rw [Pi.zero_apply, neg_zero]; exact hexp0 d u v
  simp only [sum_apply, add_apply, smul_apply, neg_apply, Pi.mul_apply, smul_eq_mul, hexp0, hexpN0,
    evalBlockCLM_apply]
  change _ = ((singleBlockSeqKron g 1 a b + singleBlockSeqKron 1 g a b) *ₘ L a b -
      L a b *ₘ singleBlockFusDiag Nf g a b) ⟨0, i, j⟩ ⟨c, k, μ⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, singleBlockSeqKron,
    singleBlockFusDiag, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
  have hdiag : (∑ c₁, ∑ k', ∑ μ₁, L a b ⟨0, i, j⟩ ⟨c₁, k', μ₁⟩ *
      if hc : c₁ = c then if μ₁ = hc ▸ μ then g c₁ k' (hc ▸ k) else 0 else 0) =
      ∑ k', L a b ⟨0, i, j⟩ ⟨c, k', μ⟩ * g c k' k := by
    rw [Finset.sum_eq_single c (fun _ _ h ↦ by simp [h]) (by simp)]
    simp only [↓reduceDIte]
    exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [Finset.sum_eq_single μ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  rw [hdiag]
  have hsplit : ∀ (i' : Fin (m a)) (j' : Fin (m b)),
      (∑ k' : Fin (m c),
        L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ *
          ((1 : Matrix _ _ ℂ) i i' * (1 : Matrix _ _ ℂ) j j' * -g c k' k +
            (1 : Matrix _ _ ℂ) k' k *
              ((1 : Matrix _ _ ℂ) i i' * g b j j' + (1 : Matrix _ _ ℂ) j j' * g a i i'))) =
      (g a i i' * (1 : Matrix _ _ ℂ) j j' + (1 : Matrix _ _ ℂ) i i' * g b j j') *
          L a b ⟨0, i', j'⟩ ⟨c, k, μ⟩ -
        (1 : Matrix _ _ ℂ) i i' * (1 : Matrix _ _ ℂ) j j' *
          ∑ k' : Fin (m c), L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ * g c k' k := fun i' j' ↦ by
    have hre : ∀ k' : Fin (m c),
        L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ *
          ((1 : Matrix _ _ ℂ) i i' * (1 : Matrix _ _ ℂ) j j' * -g c k' k +
            (1 : Matrix _ _ ℂ) k' k *
              ((1 : Matrix _ _ ℂ) i i' * g b j j' + (1 : Matrix _ _ ℂ) j j' * g a i i')) =
        (g a i i' * (1 : Matrix _ _ ℂ) j j' + (1 : Matrix _ _ ℂ) i i' * g b j j') *
            (1 : Matrix _ _ ℂ) k' k * L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ -
          (1 : Matrix _ _ ℂ) i i' * (1 : Matrix _ _ ℂ) j j' *
            (L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ * g c k' k) := fun _ ↦ by ring
    simp_rw [hre, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Matrix.one_apply, h]) (by simp)]
    simp [Matrix.one_apply]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i
    (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.one_apply, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  simp

private theorem leftCompose_mul_fBlock_entry {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (a b c : Fin r)
    (M : Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (SingleBlockLeftTree Nf m a b c) ℂ)
    (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c)) (e : Fin r) (l' : Fin (m e))
    (f : Fin r) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)) :
    (M *ₘ singleBlockFBlock F a b c) (i, j, k) ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
        M (i, j, k) ⟨e, l', ⟨v, η, χ'⟩⟩ * F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
  simp only [Matrix.mul_apply, singleBlockFBlock, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [↓reduceDIte]
  rw [Finset.sum_eq_single l' (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private theorem leftCompose_mul_fBlock_of_sum {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (a b c : Fin r)
    (P Q : SingleBlockLSymbols Nf m)
    (M : Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (SingleBlockLeftTree Nf m a b c) ℂ)
    (hM : ∀ p q, M p q = ∑ n : Fin (m q.2.2.1),
      P a b ⟨0, p.1, p.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
        Q q.2.2.1 c ⟨0, n, p.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩)
    (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c)) (e : Fin r) (l' : Fin (m e))
    (f : Fin r) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)) :
    (M *ₘ singleBlockFBlock F a b c) (i, j, k) ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
        P a b ⟨0, i, j⟩ ⟨v, n, η⟩ * Q v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
  rw [leftCompose_mul_fBlock_entry]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun χ' _ ↦ ?_).trans (sum2_comm_rig _)
  rw [hM, Finset.sum_mul]

/-- Strict Fréchet differentiability of `singleBlockCoupledPentagonResidual F` at `L`. -/
theorem hasStrictFDerivAt_singleBlockCoupledPentagonResidual {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) :
    HasStrictFDerivAt (singleBlockCoupledPentagonResidual F)
      (singleBlockCoupledPentagonDeriv F L) L := by
  have hEntry : ∀ a b p q, HasStrictFDerivAt (fun L' : SingleBlockLSymbols Nf m ↦ L' a b p q)
      (evalLSymCLM a b p q) L := fun a b p q ↦ (evalLSymCLM a b p q).hasStrictFDerivAt
  refine hasStrictFDerivAt_pi'.mpr fun a ↦ hasStrictFDerivAt_pi'.mpr fun b ↦
    hasStrictFDerivAt_pi'.mpr fun c ↦ hasStrictFDerivAt_matrix fun ⟨i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ ↦ ?_
  have hD1 := hasStrictFDerivAt_univ_sum_complex fun v ↦
    hasStrictFDerivAt_univ_sum_complex fun n ↦
      hasStrictFDerivAt_univ_sum_complex fun η ↦
        hasStrictFDerivAt_univ_sum_complex fun χ' ↦
          ((hEntry a b ⟨0, i, j⟩ ⟨v, n, η⟩).mul (hEntry v c ⟨0, n, k⟩ ⟨e, l', χ'⟩)).mul_const
            (F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩)
  have hD2 := hasStrictFDerivAt_univ_sum_complex fun l ↦
    (hEntry b c ⟨0, j, k⟩ ⟨f, l, μ⟩).mul (hEntry a f ⟨0, i, l⟩ ⟨e, l', ν⟩)
  refine hasStrictFDerivAt_congr_deriv (hD1.sub hD2) ?_ fun δL ↦ ?_
  · funext L'
    have hL := leftCompose_mul_fBlock_of_sum F a b c L' L' (singleBlockLeftCompose L' a b c)
      (fun _ _ ↦ rfl) i j k e l' f μ ν
    simp only [Pi.sub_apply, Pi.mul_apply, singleBlockCoupledPentagonResidual, Matrix.sub_apply,
      hL, singleBlockRightCompose]
  · simp only [sub_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, evalLSymCLM_apply]
    change _ =
      (∑ v, ∑ n, ∑ η, ∑ χ',
        (δL a b ⟨0, i, j⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ +
          L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * δL v c ⟨0, n, k⟩ ⟨e, l', χ'⟩) *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) -
      ∑ l, (δL b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * L a f ⟨0, i, l⟩ ⟨e, l', ν⟩ +
        L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * δL a f ⟨0, i, l⟩ ⟨e, l', ν⟩)
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def tripleLeftKron {r : ℕ} {m : Fin r → ℕ} (Ψ : SingleBlockPairAlg m) :
    SingleBlockTripleAlg m :=
  fun a b _c p q ↦ if p.2.2 = q.2.2 then Ψ a b ⟨0, p.1, p.2.1⟩ ⟨0, q.1, q.2.1⟩ else 0

private def tripleRightKron {r : ℕ} {m : Fin r → ℕ} (Ψ : SingleBlockPairAlg m) :
    SingleBlockTripleAlg m :=
  fun _a b c p q ↦ if p.1 = q.1 then Ψ b c ⟨0, p.2.1, p.2.2⟩ ⟨0, q.2.1, q.2.2⟩ else 0

private theorem sum_contract_kl {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (x y : Fin r) (v₀ : Fin r) (η₀ : Fin (Nf x y v₀))
    (A : (v : Fin r) → Fin (Nf x y v) → Fin (m v) → ℂ) (B : Fin (m v₀) → ℂ) :
    (∑ i₁ : Fin (m x), ∑ j₁ : Fin (m y),
      (∑ v : Fin r, ∑ η : Fin (Nf x y v), ∑ n' : Fin (m v),
        A v η n' * K x y ⟨v, n', η⟩ ⟨0, i₁, j₁⟩) *
      (∑ n₂ : Fin (m v₀), L x y ⟨0, i₁, j₁⟩ ⟨v₀, n₂, η₀⟩ * B n₂)) =
    ∑ n' : Fin (m v₀), A v₀ η₀ n' * B n' := by
  let AR : Matrix (Fin 1) (FusionActionMultiplicity Nf (fun d (_ _ : Fin 1) ↦ m d) x y 0 0) ℂ :=
    fun _ q ↦ A q.1 q.2.2 q.2.1
  let BC : Matrix (FusionActionMultiplicity Nf (fun d (_ _ : Fin 1) ↦ m d) x y 0 0) (Fin 1) ℂ :=
    fun q _ ↦ if hv : q.1 = v₀ then if q.2.2 = hv ▸ η₀ then B (hv ▸ q.2.1) else 0 else 0
  have hmat : ((AR *ₘ K x y) *ₘ (L x y *ₘ BC)) 0 0 = (AR *ₘ BC) 0 0 := by
    have h : (AR *ₘ K x y) *ₘ (L x y *ₘ BC) = AR *ₘ BC := by
      calc (AR *ₘ K x y) *ₘ (L x y *ₘ BC) = AR *ₘ ((K x y *ₘ L x y) *ₘ BC) := by
            simp only [Matrix.mul_assoc]
        _ = AR *ₘ BC := by rw [hKL x y, Matrix.one_mul]
    exact congrFun (congrFun h 0) 0
  have hLHS : ((AR *ₘ K x y) *ₘ (L x y *ₘ BC)) 0 0 =
      ∑ i₁ : Fin (m x), ∑ j₁ : Fin (m y),
        (∑ v : Fin r, ∑ η : Fin (Nf x y v), ∑ n' : Fin (m v),
          A v η n' * K x y ⟨v, n', η⟩ ⟨0, i₁, j₁⟩) *
        (∑ n₂ : Fin (m v₀), L x y ⟨0, i₁, j₁⟩ ⟨v₀, n₂, η₀⟩ * B n₂) := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ congrArg₂ (· * ·) ?_ ?_
    · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    · rw [Finset.sum_eq_single v₀ (fun _ _ hv ↦ by simp [BC, hv]) (by simp)]
      simp only [BC, ↓reduceDIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_eq_single η₀ (fun _ _ hη ↦ by simp [hη]) (by simp)]; simp
  have hRHS : (AR *ₘ BC) 0 0 = ∑ n' : Fin (m v₀), A v₀ η₀ n' * B n' := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v₀ (fun _ _ hv ↦ by simp [BC, hv]) (by simp)]
    simp only [BC, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_eq_single η₀ (fun _ _ hη ↦ by simp [hη]) (by simp)]; simp [AR]
  exact hLHS.symm.trans (hmat.trans hRHS)

/-- Factoring `dP_L(δL)` through `singleBlockRightCompose L` via `Ψ = δL * K` (cancelling `F`). -/
private theorem coupledPentagonDeriv_eq_cocycle_mul_rightCompose {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (hPent : SingleBlockCoupledPentagon F L)
    (δL : SingleBlockLSymbols Nf m) (a b c : Fin r) :
    let Ψ : SingleBlockPairAlg m := fun x y ↦ δL x y *ₘ K x y
    singleBlockCoupledPentagonDeriv F L δL a b c =
      (tripleLeftKron Ψ a b c + singleBlockCoprodLeft L K Ψ a b c -
        tripleRightKron Ψ a b c - singleBlockCoprodRight L K Ψ a b c) *ₘ
          singleBlockRightCompose L a b c := by
  intro Ψ
  have hΨL : ∀ x y, Ψ x y *ₘ L x y = δL x y := fun x y ↦ by
    simp only [Ψ, Matrix.mul_assoc, hKL x y, Matrix.mul_one]
  have hPentMat := (singleBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hPent a b c
  have hL1 : ∀ p q, (tripleLeftKron Ψ a b c *ₘ singleBlockLeftCompose L a b c) p q =
      ∑ n : Fin (m q.2.2.1),
        δL a b ⟨0, p.1, p.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
          L q.2.2.1 c ⟨0, n, p.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ := by
    rintro ⟨i₀, j₀, k₀⟩ ⟨e₀, l₀, ⟨v₀, η₀, χ₀⟩⟩
    simp only [Matrix.mul_apply, tripleLeftKron, singleBlockLeftCompose, Fintype.sum_prod_type]
    have hk0 : ∀ i₁ j₁, (∑ k₁ : Fin (m c),
        (if k₀ = k₁ then Ψ a b ⟨0, i₀, j₀⟩ ⟨0, i₁, j₁⟩ else 0) *
          ∑ n, L a b ⟨0, i₁, j₁⟩ ⟨v₀, n, η₀⟩ * L v₀ c ⟨0, n, k₁⟩ ⟨e₀, l₀, χ₀⟩) =
        ∑ n, Ψ a b ⟨0, i₀, j₀⟩ ⟨0, i₁, j₁⟩ *
          (L a b ⟨0, i₁, j₁⟩ ⟨v₀, n, η₀⟩ * L v₀ c ⟨0, n, k₀⟩ ⟨e₀, l₀, χ₀⟩) := fun i₁ j₁ ↦ by
      rw [Finset.sum_eq_single k₀ (fun _ _ hk₁ ↦ by simp [Ne.symm hk₁]) (by simp)]
      simp [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ hk0 i₁ j₁, sum2_comm_rig]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hΨL a b]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type,
      Finset.sum_mul, mul_assoc]
  have hL2 : ∀ p q, (singleBlockCoprodLeft L K Ψ a b c *ₘ singleBlockLeftCompose L a b c) p q =
      ∑ n : Fin (m q.2.2.1),
        L a b ⟨0, p.1, p.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
          δL q.2.2.1 c ⟨0, n, p.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ := by
    rintro ⟨i₀, j₀, k₀⟩ ⟨e₀, l₀, ⟨v₀, η₀, χ₀⟩⟩
    simp only [Matrix.mul_apply, singleBlockCoprodLeft, singleBlockLeftCompose,
      Fintype.sum_prod_type]
    rw [sum2_comm_rig]
    have hstep : ∀ k₁ : Fin (m c),
        (∑ i₁, ∑ j₁, (∑ v, ∑ η, ∑ n, ∑ n',
            L a b ⟨0, i₀, j₀⟩ ⟨v, n, η⟩ * Ψ v c ⟨0, n, k₀⟩ ⟨0, n', k₁⟩ *
              K a b ⟨v, n', η⟩ ⟨0, i₁, j₁⟩) *
          ∑ n₂, L a b ⟨0, i₁, j₁⟩ ⟨v₀, n₂, η₀⟩ * L v₀ c ⟨0, n₂, k₁⟩ ⟨e₀, l₀, χ₀⟩) =
        ∑ n' : Fin (m v₀),
          (∑ n : Fin (m v₀), L a b ⟨0, i₀, j₀⟩ ⟨v₀, n, η₀⟩ * Ψ v₀ c ⟨0, n, k₀⟩ ⟨0, n', k₁⟩) *
            L v₀ c ⟨0, n', k₁⟩ ⟨e₀, l₀, χ₀⟩ := fun k₁ ↦ by
      have hre : ∀ (i₁ : Fin (m a)) (j₁ : Fin (m b)),
          (∑ v, ∑ η, ∑ n, ∑ n', L a b ⟨0, i₀, j₀⟩ ⟨v, n, η⟩ * Ψ v c ⟨0, n, k₀⟩ ⟨0, n', k₁⟩ *
              K a b ⟨v, n', η⟩ ⟨0, i₁, j₁⟩) =
          ∑ v, ∑ η, ∑ n', (∑ n, L a b ⟨0, i₀, j₀⟩ ⟨v, n, η⟩ * Ψ v c ⟨0, n, k₀⟩ ⟨0, n', k₁⟩) *
              K a b ⟨v, n', η⟩ ⟨0, i₁, j₁⟩ := fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)
      simp_rw [hre]
      exact sum_contract_kl hKL a b v₀ η₀
        (fun v η n' ↦ ∑ n, L a b ⟨0, i₀, j₀⟩ ⟨v, n, η⟩ * Ψ v c ⟨0, n, k₀⟩ ⟨0, n', k₁⟩)
        (fun n₂ ↦ L v₀ c ⟨0, n₂, k₁⟩ ⟨e₀, l₀, χ₀⟩)
    rw [Finset.sum_congr rfl fun k₁ _ ↦ hstep k₁]
    simp_rw [Finset.sum_mul]
    refine (sum2_comm_rig _).trans (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [← hΨL v₀ c]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type,
      Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring)
  ext ⟨i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩
  have hT1 : (tripleLeftKron Ψ a b c *ₘ singleBlockRightCompose L a b c) (i, j, k)
        ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ v, ∑ n, ∑ η, ∑ χ', δL a b ⟨0, i, j⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    rw [← hPentMat, ← Matrix.mul_assoc]
    exact leftCompose_mul_fBlock_of_sum F a b c δL L _ hL1 i j k e l' f μ ν
  have hT2 : (singleBlockCoprodLeft L K Ψ a b c *ₘ singleBlockRightCompose L a b c) (i, j, k)
        ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ v, ∑ n, ∑ η, ∑ χ', L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * δL v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    rw [← hPentMat, ← Matrix.mul_assoc]
    exact leftCompose_mul_fBlock_of_sum F a b c L δL _ hL2 i j k e l' f μ ν
  have hT3 : (tripleRightKron Ψ a b c *ₘ singleBlockRightCompose L a b c) (i, j, k)
        ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ l : Fin (m f), δL b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * L a f ⟨0, i, l⟩ ⟨e, l', ν⟩ := by
    simp only [Matrix.mul_apply, tripleRightKron, singleBlockRightCompose, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun _ _ hi₁ ↦ by simp [Ne.symm hi₁]) (by simp)]
    simp only [↓reduceIte, Finset.mul_sum]
    refine (sum2_comm_rig _).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [← hΨL b c]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type,
      Finset.sum_mul, mul_assoc]
  have hT4 : (singleBlockCoprodRight L K Ψ a b c *ₘ singleBlockRightCompose L a b c) (i, j, k)
        ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ l : Fin (m f), L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * δL a f ⟨0, i, l⟩ ⟨e, l', ν⟩ := by
    simp only [Matrix.mul_apply, singleBlockCoprodRight, singleBlockRightCompose,
      Fintype.sum_prod_type]
    have hstep : ∀ i₁ : Fin (m a),
        (∑ j₁, ∑ k₁, (∑ f₁, ∑ μ₁, ∑ l, ∑ l₁,
            L b c ⟨0, j, k⟩ ⟨f₁, l, μ₁⟩ * Ψ a f₁ ⟨0, i, l⟩ ⟨0, i₁, l₁⟩ *
              K b c ⟨f₁, l₁, μ₁⟩ ⟨0, j₁, k₁⟩) *
          ∑ l₂, L b c ⟨0, j₁, k₁⟩ ⟨f, l₂, μ⟩ * L a f ⟨0, i₁, l₂⟩ ⟨e, l', ν⟩) =
        ∑ l₁ : Fin (m f),
          (∑ l : Fin (m f), L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * Ψ a f ⟨0, i, l⟩ ⟨0, i₁, l₁⟩) *
            L a f ⟨0, i₁, l₁⟩ ⟨e, l', ν⟩ := fun i₁ ↦ by
      have hre : ∀ (j₁ : Fin (m b)) (k₁ : Fin (m c)),
          (∑ f₁, ∑ μ₁, ∑ l, ∑ l₁, L b c ⟨0, j, k⟩ ⟨f₁, l, μ₁⟩ * Ψ a f₁ ⟨0, i, l⟩ ⟨0, i₁, l₁⟩ *
              K b c ⟨f₁, l₁, μ₁⟩ ⟨0, j₁, k₁⟩) =
          ∑ f₁, ∑ μ₁, ∑ l₁, (∑ l, L b c ⟨0, j, k⟩ ⟨f₁, l, μ₁⟩ * Ψ a f₁ ⟨0, i, l⟩ ⟨0, i₁, l₁⟩) *
              K b c ⟨f₁, l₁, μ₁⟩ ⟨0, j₁, k₁⟩ := fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm)
      simp_rw [hre]
      exact sum_contract_kl hKL b c f μ
        (fun f₁ μ₁ l₁ ↦ ∑ l, L b c ⟨0, j, k⟩ ⟨f₁, l, μ₁⟩ * Ψ a f₁ ⟨0, i, l⟩ ⟨0, i₁, l₁⟩)
        (fun l₂ ↦ L a f ⟨0, i₁, l₂⟩ ⟨e, l', ν⟩)
    rw [Finset.sum_congr rfl fun i₁ _ ↦ hstep i₁]
    simp_rw [Finset.sum_mul]
    refine (sum2_comm_rig _).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [← hΨL a f]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply, hT1, hT2, hT3, hT4]
  change (∑ v, ∑ n, ∑ η, ∑ χ',
      (δL a b ⟨0, i, j⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ +
        L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * δL v c ⟨0, n, k⟩ ⟨e, l', χ'⟩) *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) -
    ∑ l, (δL b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * L a f ⟨0, i, l⟩ ⟨e, l', ν⟩ +
      L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * δL a f ⟨0, i, l⟩ ⟨e, l', ν⟩) = _
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-- **4-line contracting homotopy:** at every `L ∈ HaarCoupledPentagonLocus F`, the tangent space
`ker (dP_L)` to the coupled-pentagon variety equals the gauge-orbit tangent space `range (dΦ_L)`. -/
theorem ker_singleBlockCoupledPentagonDeriv_eq_range_orbitDeriv {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ HaarCoupledPentagonLocus F) :
    LinearMap.ker (singleBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (singleBlockOrbitDeriv L).toLinearMap := by
  ext δL
  constructor
  · intro hker
    by_cases hD0 : singleBlockDimSq m = 0
    · refine ⟨0, ?_⟩
      funext a b; ext ⟨_, i, _⟩ _
      have hle : m a * m a ≤ singleBlockDimSq m :=
        Finset.single_le_sum (f := fun x ↦ m x * m x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      have hma : m a = 0 := by nlinarith
      have hi : i.val < m a := i.isLt
      omega
    · have hDne : (singleBlockDimSq m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
      obtain ⟨K, hLK, hKL, hHaar⟩ := hL.2
      let Ψ : SingleBlockPairAlg m := fun a b ↦ δL a b *ₘ K a b
      have hcoc : tripleLeftKron Ψ + singleBlockCoprodLeft L K Ψ =
          tripleRightKron Ψ + singleBlockCoprodRight L K Ψ := by
        funext a b c
        have h0 : singleBlockCoupledPentagonDeriv F L δL a b c = 0 :=
          congrFun (congrFun (congrFun hker a) b) c
        rw [coupledPentagonDeriv_eq_cocycle_mul_rightCompose hKL hL.1.2 δL a b c] at h0
        have hmul := congrArg (fun M ↦ M *ₘ singleBlockRightComposeInv K a b c) h0
        rw [Matrix.zero_mul, Matrix.mul_assoc, singleBlockRightCompose_mul_inv hLK,
          Matrix.mul_one] at hmul
        exact sub_eq_zero.mp (by
          change tripleLeftKron Ψ a b c + singleBlockCoprodLeft L K Ψ a b c -
            (tripleRightKron Ψ a b c + singleBlockCoprodRight L K Ψ a b c) = 0
          rw [sub_add_eq_sub_sub]; exact hmul)
      let g : SingleBlockBlockAlg m := singleBlockPartialTraceRight Ψ
      have hpt := congrArg singleBlockTriplePartialTraceRight hcoc
      have hT1 : singleBlockTriplePartialTraceRight (tripleLeftKron Ψ) = Ψ := by
        funext a b; ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
        obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
        simp only [singleBlockTriplePartialTraceRight, tripleLeftKron, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpull : ∀ c : Fin r, (m c : ℂ) * ((m c : ℂ) * Ψ a b ⟨0, i, j⟩ ⟨0, i', j'⟩) =
            ((m c : ℂ) * (m c : ℂ)) * Ψ a b ⟨0, i, j⟩ ⟨0, i', j'⟩ := fun _ ↦ by ring
        rw [Finset.sum_congr rfl fun c _ ↦ hpull c, ← Finset.sum_mul]
        have hsum : (∑ c : Fin r, (m c : ℂ) * (m c : ℂ)) = (singleBlockDimSq m : ℂ) := by
          simp [singleBlockDimSq, Nat.cast_sum, Nat.cast_mul]
        rw [hsum, ← mul_assoc, inv_mul_cancel₀ hDne, one_mul]
      have hT2 : singleBlockTriplePartialTraceRight (singleBlockCoprodLeft L K Ψ) =
          singleBlockCoprod L K g :=
        singleBlockTriplePartialTraceRight_coprodLeft L K Ψ
      have hT3 : singleBlockTriplePartialTraceRight (tripleRightKron Ψ) =
          singleBlockSeqKron 1 g := by
        funext a b; ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
        obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
        simp only [singleBlockTriplePartialTraceRight, tripleRightKron, singleBlockSeqKron,
          Pi.one_apply, Matrix.one_apply, g, singleBlockPartialTraceRight]
        by_cases hi : i = i' <;> simp [hi]
      have hT4 : singleBlockTriplePartialTraceRight (singleBlockCoprodRight L K Ψ) =
          singleBlockSeqKron g 1 := by
        funext a b; ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
        obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
        let X : SingleBlockBlockAlg m := fun f l l' ↦ Ψ a f ⟨0, i, l⟩ ⟨0, i', l'⟩
        have hstep : singleBlockTriplePartialTraceRight (singleBlockCoprodRight L K Ψ)
              a b ⟨0, i, j⟩ ⟨0, i', j'⟩ =
            singleBlockPartialTraceRight (singleBlockCoprod L K X) b j j' := by
          simp only [singleBlockTriplePartialTraceRight, singleBlockPartialTraceRight]
          congr 1; refine Finset.sum_congr rfl fun c _ ↦ congrArg _
            (Finset.sum_congr rfl fun k _ ↦ by rw [singleBlockCoprod_apply]; rfl)
        rw [hstep, hHaar X]
        simp only [Pi.smul_apply, Pi.one_apply, Matrix.smul_apply, smul_eq_mul,
          singleBlockSeqKron, singleBlockBlockTraceState, g, singleBlockPartialTraceRight,
          Matrix.trace, Matrix.diag, X]
      have hlin : ∀ A B : SingleBlockTripleAlg m,
          singleBlockTriplePartialTraceRight (A + B) =
            singleBlockTriplePartialTraceRight A + singleBlockTriplePartialTraceRight B := by
        intro A B; funext a b; ext p q
        simp only [singleBlockTriplePartialTraceRight, Pi.add_apply, Matrix.add_apply,
          Finset.sum_add_distrib, mul_add]
      rw [hlin, hlin, hT1, hT2, hT3, hT4] at hpt
      refine ⟨g, ?_⟩
      change singleBlockOrbitDeriv L g = δL
      funext a b
      have hΨeq : Ψ a b = singleBlockSeqKron g 1 a b + singleBlockSeqKron 1 g a b -
          singleBlockCoprod L K g a b := by
        have h0 := congrFun (congrFun hpt a) b
        change Ψ a b + singleBlockCoprod L K g a b =
          singleBlockSeqKron 1 g a b + singleBlockSeqKron g 1 a b at h0
        exact eq_sub_of_add_eq (by rw [add_comm (singleBlockSeqKron g 1 a b)]; exact h0)
      calc singleBlockOrbitDeriv L g a b
          = (singleBlockSeqKron g 1 a b + singleBlockSeqKron 1 g a b) *ₘ L a b -
              L a b *ₘ singleBlockFusDiag Nf g a b := rfl
        _ = (singleBlockSeqKron g 1 a b + singleBlockSeqKron 1 g a b -
              singleBlockCoprod L K g a b) *ₘ L a b := by
            rw [Matrix.sub_mul]; congr 1
            simp only [singleBlockCoprod, Matrix.mul_assoc, hKL a b, Matrix.mul_one]
        _ = Ψ a b *ₘ L a b := by rw [← hΨeq]
        _ = δL a b := by simp only [Ψ, Matrix.mul_assoc, hKL a b, Matrix.mul_one]
  · rintro ⟨g, rfl⟩
    change singleBlockCoupledPentagonDeriv F L (singleBlockOrbitDeriv L g) = 0
    have hcomp : ∀ X : SingleBlockBlockAlg m,
        singleBlockCoupledPentagonResidual F (singleBlockOrbitMap L X) = 0 := fun X ↦
      (singleBlockCoupledPentagonResidual_eq_zero_iff F _).mpr
        (coupledPentagon_regauge_invariant F (singleBlockExpGL X) L hL.1).2
    have hP0 : HasStrictFDerivAt (singleBlockCoupledPentagonResidual F)
        (singleBlockCoupledPentagonDeriv F L) (singleBlockOrbitMap L 0) := by
      rw [singleBlockOrbitMap_zero]
      exact hasStrictFDerivAt_singleBlockCoupledPentagonResidual F L
    have hd := hP0.comp 0 (hasStrictFDerivAt_singleBlockOrbitMap L)
    have hd0 : HasStrictFDerivAt
        (fun X ↦ singleBlockCoupledPentagonResidual F (singleBlockOrbitMap L X))
        (0 : SingleBlockBlockAlg m →L[ℂ] SingleBlockPentagonSpace Nf m) 0 := by
      simpa only [hcomp] using
        hasStrictFDerivAt_const (0 : SingleBlockPentagonSpace Nf m) (0 : SingleBlockBlockAlg m)
    exact congrArg (fun f ↦ f g) (hd.hasFDerivAt.unique hd0.hasFDerivAt)

private theorem exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon_aux {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ HaarCoupledPentagonLocus F) :
    ∃ U : Set (SingleBlockLSymbols Nf m), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, SingleBlockCoupledPentagon F L' → SingleBlockLSymbolGaugeEquiv L' L := by
  have hPΦ : ∀ X : SingleBlockBlockAlg m,
      singleBlockCoupledPentagonResidual F (singleBlockOrbitMap L X) = 0 := fun X ↦
    (singleBlockCoupledPentagonResidual_eq_zero_iff F _).mpr
      (coupledPentagon_regauge_invariant F (singleBlockExpGL X) L hL.1).2
  have hΦ := hasStrictFDerivAt_singleBlockOrbitMap L
  have hP : HasStrictFDerivAt (singleBlockCoupledPentagonResidual F)
      (singleBlockCoupledPentagonDeriv F L) (singleBlockOrbitMap L 0) := by
    rw [singleBlockOrbitMap_zero]
    exact hasStrictFDerivAt_singleBlockCoupledPentagonResidual F L
  obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_subset_range_of_ker_eq_range
    hPΦ hΦ hP (ker_singleBlockCoupledPentagonDeriv_eq_range_orbitDeriv hL)
  rw [singleBlockOrbitMap_zero] at hLU
  refine ⟨U, hUopen, hLU, fun L' hL'U hPent' ↦ ?_⟩
  obtain ⟨X, hX⟩ := hUsub L' hL'U ((singleBlockCoupledPentagonResidual_eq_zero_iff F L').mpr hPent')
  exact ⟨singleBlockExpGL X, hX.symm⟩

end RigidityCalculus

/-! ### Local Ocneanu rigidity and orbit clopenness in the coupled-pentagon locus -/

section LocalRigidityTheorems

/-- **General single-block local Ocneanu rigidity at Haar-cointegral solutions:** every
`L ∈ HaarCoupledPentagonLocus F` admits an open neighborhood `U` in `SingleBlockLSymbols Nf m`
such that every solution `L' ∈ U` of `SingleBlockCoupledPentagon F` is gauge-equivalent to `L`. -/
theorem exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ HaarCoupledPentagonLocus F) :
    ∃ U : Set (SingleBlockLSymbols Nf m), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, SingleBlockCoupledPentagon F L' → SingleBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon_aux hL

/-- **Local Ocneanu rigidity on `HaarCoupledPentagonLocus F`:** `HaarCoupledPentagonLocus F`
satisfies `LocallyRigidSingleBlockLSymbols` for arbitrary fusion tables `Nf`, arbitrary `F`-symbols
`F`, and arbitrary single-block multiplicities `m`. -/
theorem locallyRigidSingleBlockLSymbols_haarCoupledPentagonLocus {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (m : Fin r → ℕ) (F : FusionFSymbols Nf) :
    LocallyRigidSingleBlockLSymbols (HaarCoupledPentagonLocus (m := m) F) :=
  ⟨fun G _ hL ↦ haarCoupledPentagon_regauge_invariant F G hL,
   fun L hL ↦ by
     obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon hL
     exact ⟨U, hUopen, hLU, fun L' ⟨hL'S, hL'U⟩ ↦ hUsub L' hL'U hL'S.1.2⟩⟩

/-- **Orbit clopenness in the entire coupled-pentagon locus:** for any
`L₀ ∈ HaarCoupledPentagonLocus F`, the `GL`-orbit `{L | SingleBlockLSymbolGaugeEquiv L L₀}` is
both open and closed inside the entire `SingleBlockCoupledPentagonLocus F`. -/
theorem closure_orbit_inter_coupledPentagon_eq_of_mem_haar {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L₀ : SingleBlockLSymbols Nf m}
    (hL₀ : L₀ ∈ HaarCoupledPentagonLocus F) :
    closure { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L L₀ } ∩
      SingleBlockCoupledPentagonLocus F =
      { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L L₀ } := by
  let O : Set (SingleBlockLSymbols Nf m) := { L | SingleBlockLSymbolGaugeEquiv L L₀ }
  have hO_sub : O ⊆ HaarCoupledPentagonLocus F := by
    rintro L ⟨G, rfl⟩
    exact haarCoupledPentagon_regauge_invariant F G hL₀
  refine Set.Subset.antisymm ?_ fun L hLO ↦ ⟨subset_closure hLO, (hO_sub hLO).1⟩
  rintro L ⟨hCl, hPentL⟩
  have hL_haar : L ∈ HaarCoupledPentagonLocus F :=
    closure_haarCoupledPentagonLocus_inter_coupledPentagon m F
      ⟨closure_mono hO_sub hCl, hPentL⟩
  obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon hL_haar
  obtain ⟨L', hL'U, hL'O⟩ := mem_closure_iff.mp hCl U hUopen hLU
  exact (hUsub L' hL'U (hO_sub hL'O).1.2).symm.trans hL'O

end LocalRigidityTheorems

end MPSTensor.MPOSymmetry
