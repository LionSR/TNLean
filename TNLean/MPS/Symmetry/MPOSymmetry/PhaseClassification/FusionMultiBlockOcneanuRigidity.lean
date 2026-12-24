/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockPentagonDeriv
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Multi-block fusion-category local Ocneanu rigidity on the Haar coupled-pentagon locus

Proves infinitesimal and local Ocneanu rigidity and orbit clopenness for multi-block solutions of
`MultiBlockCoupledPentagon F`: exponential gauge orbit, Fréchet derivatives, 4-line contracting
homotopy (`ker dP = range dΦ`), local orbit openness via the inverse function theorem, and orbit
clopenness in `MultiBlockCoupledPentagonLocus F`.
Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–605) & §5; ENO05, Thm. 2.28.

**Scope restriction (multi-block Haar-cointegral locus):** The local rigidity and orbit
clopenness theorems of this module that name the Haar locus require membership in
`MultiBlockHaarCoupledPentagonLocus` (covering all unitary and unitarizable multi-block
solutions); `FusionMultiBlockUnconditionalRigidity` removes this restriction for every fusion ring.
Documented in `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
-/

@[expose] public section

noncomputable section
open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker
namespace MPSTensor.MPOSymmetry

section AbstractIFT
private theorem deriv_comp_eq_zero_of_comp_eq_zero_mb {A E B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {Φ : A → E} {P : E → B} {dΦ : A →L[ℂ] E}
    {dP : E →L[ℂ] B} (hPΦ : ∀ a : A, P (Φ a) = 0) (hΦ : HasStrictFDerivAt Φ dΦ 0)
    (hP : HasStrictFDerivAt P dP (Φ 0)) (a : A) : dP (dΦ a) = 0 := by
  have h : HasFDerivAt (fun a ↦ P (Φ a)) (0 : A →L[ℂ] B) 0 := by
    simpa only [hPΦ] using hasFDerivAt_const (0 : B) (0 : A)
  exact congrArg (fun f ↦ f a) ((hP.comp 0 hΦ).hasFDerivAt.unique h)
private theorem exists_open_nhds_subset_range_of_ker_eq_range
    {A E B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B]
    {Φ : A → E} {P : E → B} {dΦ : A →L[ℂ] E} {dP : E →L[ℂ] B}
    (hPΦ : ∀ a : A, P (Φ a) = 0) (hΦ : HasStrictFDerivAt Φ dΦ 0) (hP : HasStrictFDerivAt P dP (Φ 0))
    (hker : LinearMap.ker dP.toLinearMap = LinearMap.range dΦ.toLinearMap) :
    ∃ U : Set E, IsOpen U ∧ Φ 0 ∈ U ∧ ∀ y ∈ U, P y = 0 → ∃ a : A, Φ a = y := by
  obtain ⟨ρ, hρ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.ker dP.toLinearMap)
  obtain ⟨π, hπ⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.range dP.toLinearMap)
  have hπP (x : E) : π (dP x) = ⟨dP x, x, rfl⟩ := hπ ⟨dP x, x, rfl⟩
  have hkerP : (π.comp dP).ker = dP.ker := by
    ext x
    exact (congrArg (· = 0) (hπP x)).to_iff.trans Subtype.ext_iff
  have : CompleteSpace dP.range := FiniteDimensional.completeSpace ℂ _
  have : CompleteSpace dP.ker := FiniteDimensional.completeSpace ℂ _
  let G : ImplicitFunctionData ℂ E dP.range dP.ker :=
    { leftFun := fun x ↦ π (P x)
      leftDeriv := π.comp dP
      rightFun := ρ
      rightDeriv := ρ
      pt := Φ 0
      hasStrictFDerivAt_leftFun := π.hasStrictFDerivAt.comp _ hP
      hasStrictFDerivAt_rightFun := ρ.hasStrictFDerivAt
      range_leftDeriv := LinearMap.range_eq_top.mpr fun ⟨_, x, hx⟩ ↦
        ⟨x, (hπP x).trans (Subtype.ext hx)⟩
      range_rightDeriv := LinearMap.range_eq_of_proj hρ
      isCompl_ker := by rw [hkerP]; exact LinearMap.isCompl_of_proj hρ }
  have hV : G.toOpenPartialHomeomorph.source ∈ 𝓝 (Φ 0) :=
    G.toOpenPartialHomeomorph.open_source.mem_nhds G.pt_mem_toOpenPartialHomeomorph_source
  have hsurj : (ρ.comp dΦ).range = ⊤ := LinearMap.range_eq_top.mpr fun k ↦ by
    obtain ⟨a, ha⟩ := (hker ▸ k.property : (k : E) ∈ LinearMap.range dΦ.toLinearMap)
    exact ⟨a, (congrArg ρ ha).trans (hρ k)⟩
  have hmap : map (fun a ↦ ρ (Φ a)) (𝓝 0) = 𝓝 (ρ (Φ 0)) :=
    (ρ.hasStrictFDerivAt.comp (0 : A) hΦ).map_nhds_eq_of_surj hsurj
  have himg : (fun a ↦ ρ (Φ a)) '' (Φ ⁻¹' G.toOpenPartialHomeomorph.source) ∈ 𝓝 (ρ (Φ 0)) :=
    hmap ▸ image_mem_map (hΦ.continuousAt.preimage_mem_nhds hV)
  obtain ⟨U, hU, hUo, h0⟩ := mem_nhds_iff.mp
    (inter_mem hV (ρ.continuous.continuousAt.preimage_mem_nhds himg))
  refine ⟨U, hUo, h0, fun y hy hPy ↦ ?_⟩
  obtain ⟨hyV, a, haV, ha⟩ := hU hy
  refine ⟨a, G.toOpenPartialHomeomorph.injOn haV hyV ?_⟩
  simp only [G.toOpenPartialHomeomorph_apply]
  refine Prod.ext ?_ ha
  change π (P (Φ a)) = π (P y)
  rw [hPΦ, hPy]
end AbstractIFT

section RigidityCalculus
open scoped Matrix.Norms.Frobenius
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
/-- Global exponential gauge transformation `X ↦ (exp X_{a,x,y})` in `∏ GL(M_{a,x}^y, ℂ)`. -/
def multiBlockExpGL (X : MultiBlockBlockAlg M) :
    ∀ (a : Fin r) (x y : Fin s), GL (Fin (M a x y)) ℂ := fun a x y ↦
  { val := NormedSpace.exp (X a x y), inv := NormedSpace.exp (-X a x y)
    val_inv := (NormedSpace.exp_add_of_commute (x := X a x y) (y := -X a x y)
      (Commute.neg_right rfl)).symm.trans (by rw [add_neg_cancel, NormedSpace.exp_zero])
    inv_val := (NormedSpace.exp_add_of_commute (x := -X a x y) (y := X a x y)
      (Commute.neg_left rfl)).symm.trans (by rw [neg_add_cancel, NormedSpace.exp_zero]) }
/-- Exponential gauge orbit map `Φ_L(X) = regaugeMultiBlockLSymbols (multiBlockExpGL X) L`. -/
def multiBlockOrbitMap (L : MultiBlockLSymbols Nf M) (X : MultiBlockBlockAlg M) :
    MultiBlockLSymbols Nf M := regaugeMultiBlockLSymbols (multiBlockExpGL X) L
theorem multiBlockOrbitMap_zero (L : MultiBlockLSymbols Nf M) : multiBlockOrbitMap L 0 = L := by
  funext a b x y; rw [multiBlockOrbitMap, regaugeMultiBlockLSymbols_eq_gauge_mul_diag,
    show (fun c u v ↦ (multiBlockExpGL (0 : MultiBlockBlockAlg M) c u v).val) = 1 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [multiBlockExpGL],
    show (fun c u v ↦ ((multiBlockExpGL (0 : MultiBlockBlockAlg M) c u v)⁻¹).val) = 1 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [multiBlockExpGL],
    multiBlockSeqGauge_one, multiBlockFusDiag_one, Matrix.one_mul, Matrix.mul_one]
/-- Infinitesimal multi-block gauge orbit derivative
`dΦ_L(g)_{a,b,x,y} = (seqGauge g 1 + seqGauge 1 g) L - L fusDiag(g)`. -/
def multiBlockOrbitDeriv (L : MultiBlockLSymbols Nf M) :
    MultiBlockBlockAlg M →L[ℂ] MultiBlockLSymbols Nf M :=
  (multiBlockOrbitDerivLM L).toContinuousLinearMap
/-- Linearization `dP_L` of the multi-block coupled-pentagon residual map at `L`. -/
def multiBlockCoupledPentagonDeriv (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbols Nf M →L[ℂ] MultiBlockPentagonSpace Nf M :=
  (multiBlockPentDerivLM F L).toContinuousLinearMap
private theorem hasStrictFDerivAt_of_equiv_fun_mb {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [Finite ι]
    (e : F ≃ₗ[ℂ] (ι → ℂ)) {f : E → F} {f' : E →L[ℂ] F} {x : E}
    (h : ∀ i : ι, HasStrictFDerivAt (fun y ↦ e (f y) i)
      ((ContinuousLinearMap.proj i ∘L e.toContinuousLinearEquiv.toContinuousLinearMap) ∘L f') x) :
    HasStrictFDerivAt f f' x := by
  have := Fintype.ofFinite ι
  exact e.toContinuousLinearEquiv.comp_hasStrictFDerivAt_iff.mp (hasStrictFDerivAt_pi'.mpr h)
/-- The diagonal `P` of a symmetric bilinear map `D / 2` between finite-dimensional spaces is
strictly differentiable at `x`, with derivative `D x`. -/
private theorem hasStrictFDerivAt_of_polar_mb {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {P : E → F} (D : E → E →ₗ[ℂ] F)
    (hsymm : ∀ x v, D x v = D v x) (hP : ∀ x, D x x = P x + P x) (x : E) :
    HasStrictFDerivAt P (D x).toContinuousLinearMap x := by
  let D₂ : E →L[ℂ] E →L[ℂ] F := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (D x).toContinuousLinearMap
      map_add' := fun x y ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', add_apply, hsymm _ v, map_add]
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', smul_apply, hsymm _ v, map_smul,
          RingHom.id_apply] }
  have h := ((D₂.hasStrictFDerivAt (x := x)).clm_apply (hasStrictFDerivAt_id x)).const_smul
    (2⁻¹ : ℂ)
  have hhalf (v : F) : (2⁻¹ : ℂ) • (v + v) = v := by
    rw [← two_smul ℂ v, inv_smul_smul₀ two_ne_zero]
  convert h using 1
  · exact funext fun y ↦ (hhalf (P y)).symm.trans (congrArg _ (hP y).symm)
  · refine ContinuousLinearMap.ext fun v ↦ (hhalf (D x v)).symm.trans (congrArg _ ?_)
    exact congrArg₂ (· + ·) rfl (hsymm x v)
/-- Entries of `exp ∘ p` for a linear map `p` into matrices, at the origin. -/
private theorem hasStrictFDerivAt_exp_entry_mb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} (p : E →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    HasStrictFDerivAt (fun y ↦ NormedSpace.exp (p y) i j)
      (Matrix.entryLinearMap ℂ ℂ i j ∘ₗ p).toContinuousLinearMap 0 := by
  have hexp : HasStrictFDerivAt NormedSpace.exp
      (1 : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ)
      (p.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasStrictFDerivAt.comp 0
    (hexp.comp 0 p.toContinuousLinearMap.hasStrictFDerivAt))
/-- The entry `(i, j; k)` of `(exp p₁ ⊗ exp p₂) c exp (-p₃)` is strictly differentiable at the
origin, with derivative the entry of `(p₁ ⊗ 1 + 1 ⊗ p₂) c - c p₃`. -/
private theorem hasStrictFDerivAt_exp_sum3_mb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {n₁ n₂ n₃ : ℕ}
    (p₁ : E →ₗ[ℂ] Matrix (Fin n₁) (Fin n₁) ℂ) (p₂ : E →ₗ[ℂ] Matrix (Fin n₂) (Fin n₂) ℂ)
    (p₃ : E →ₗ[ℂ] Matrix (Fin n₃) (Fin n₃) ℂ) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃)
    (c : Fin n₁ → Fin n₂ → Fin n₃ → ℂ) {φ : E → ℂ} {φ' : E →L[ℂ] ℂ}
    (hφ : ∀ y, φ y = ∑ i', ∑ j', ∑ k', NormedSpace.exp (p₁ y) i i' *
      NormedSpace.exp (p₂ y) j j' * NormedSpace.exp (-p₃ y) k' k * c i' j' k')
    (hφ' : ∀ v, φ' v = (∑ i', p₁ v i i' * c i' j k) + (∑ j', p₂ v j j' * c i j' k) -
      ∑ k', c i j k' * p₃ v k' k) : HasStrictFDerivAt φ φ' 0 := by
  have h := HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i' _ ↦
    HasStrictFDerivAt.fun_sum (u := Finset.univ) fun j' _ ↦
    HasStrictFDerivAt.fun_sum (u := Finset.univ) fun k' _ ↦
      (((hasStrictFDerivAt_exp_entry_mb p₁ i i').mul (hasStrictFDerivAt_exp_entry_mb p₂ j j')).mul
        (hasStrictFDerivAt_exp_entry_mb (-p₃) k' k)).mul_const (c i' j' k')
  have hφe : φ = _ := funext hφ
  subst hφe
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ (?_ : _ = _).trans (hφ' v).symm)
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, map_zero, NormedSpace.exp_zero,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, Matrix.entryLinearMap_apply,
    Pi.mul_apply, LinearMap.neg_apply, Matrix.neg_apply, Matrix.one_apply, mul_add,
    Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_neg,
    Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte]
  simp only [mul_comm (c _ _ _)]
  ring
/-- Strict Fréchet differentiability of `multiBlockOrbitMap L` at `0`. -/
theorem hasStrictFDerivAt_multiBlockOrbitMap (L : MultiBlockLSymbols Nf M) :
    HasStrictFDerivAt (multiBlockOrbitMap L) (multiBlockOrbitDeriv L) 0 := by
  let pr (d : Fin r) (u v : Fin s) :
      MultiBlockBlockAlg M →ₗ[ℂ] Matrix (Fin (M d u v)) (Fin (M d u v)) ℂ :=
    { toFun := fun X ↦ X d u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eL : MultiBlockLSymbols Nf M ≃ₗ[ℂ]
      ((idx : (a : Fin r) × (b : Fin r) × (x : Fin s) × (y : Fin s) ×
        SequentialActionMultiplicity M a b x y × FusionActionMultiplicity Nf M a b x y) → ℂ) :=
    { toFun := fun A ⟨a, b, x, y, p, q⟩ ↦ A a b x y p q
      invFun := fun g a b x y p q ↦ g ⟨a, b, x, y, p, q⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine hasStrictFDerivAt_of_equiv_fun_mb eL fun ⟨a, b, x, y, ⟨z, i, j⟩, ⟨c, k, μ⟩⟩ ↦
    hasStrictFDerivAt_exp_sum3_mb (pr a z y) (pr b x z) (pr c x y) i j k
      (fun i' j' k' ↦ L a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩) (fun _ ↦ rfl) fun g ↦ ?_
  change ((multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y) *ₘ L a b x y -
      L a b x y *ₘ multiBlockFusDiag Nf g a b x y) ⟨z, i, j⟩ ⟨c, k, μ⟩ =
    (∑ i', g a z y i i' * L a b x y ⟨z, i', j⟩ ⟨c, k, μ⟩) +
      (∑ j', g b x z j j' * L a b x y ⟨z, i, j'⟩ ⟨c, k, μ⟩) -
        ∑ k', L a b x y ⟨z, i, j⟩ ⟨c, k', μ⟩ * g c x y k' k
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, multiBlockSeqGauge,
    multiBlockFusDiag, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single z fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [Ne.symm h, ↓reduceDIte, zero_add, zero_mul],
    Fintype.sum_eq_single c fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [h, ↓reduceDIte, mul_zero]]
  simp only [↓reduceDIte, Pi.one_apply, Matrix.one_apply, add_mul, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte]
/-- Strict Fréchet differentiability of `multiBlockCoupledPentagonResidual F` at `L`. -/
theorem hasStrictFDerivAt_multiBlockCoupledPentagonResidual (F : FusionFSymbols Nf)
    (L : MultiBlockLSymbols Nf M) :
    HasStrictFDerivAt (multiBlockCoupledPentagonResidual F)
      (multiBlockCoupledPentagonDeriv F L) L := by
  refine hasStrictFDerivAt_of_polar_mb (E := MultiBlockLSymbols Nf M)
    (F := MultiBlockPentagonSpace Nf M) (multiBlockPentDerivLM F) (fun L δL ↦ ?_) (fun L ↦ ?_) L
  · change multiBlockPentDerivFun F L δL = multiBlockPentDerivFun F δL L
    funext ⟨a, b, c, x, y⟩ p q
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm])
      (Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm])
  · change multiBlockPentDerivFun F L L = _
    funext ⟨a, b, c, x, y⟩ p q
    have hL := multiBlockLeftCompose_mul_fBlock_of_sum F a b c x y L L
      (multiBlockLeftCompose L a b c x y) (fun _ _ ↦ rfl) p q
    change _ = ((multiBlockLeftCompose L a b c x y *ₘ multiBlockFBlock F a b c x y) p q -
      multiBlockRightCompose L a b c x y p q) + ((multiBlockLeftCompose L a b c x y *ₘ
        multiBlockFBlock F a b c x y) p q - multiBlockRightCompose L a b c x y p q)
    rw [hL, sub_add_sub_comm]
    simp only [multiBlockPentDerivFun, multiBlockRightCompose, add_mul, Finset.sum_add_distrib]
private theorem hasStrictFDerivAt_multiBlockCoupledPentagonResidual_orbit (F : FusionFSymbols Nf)
    (L : MultiBlockLSymbols Nf M) :
    HasStrictFDerivAt (multiBlockCoupledPentagonResidual F)
      (multiBlockCoupledPentagonDeriv F L) (multiBlockOrbitMap L 0) :=
  (multiBlockOrbitMap_zero L).symm ▸ hasStrictFDerivAt_multiBlockCoupledPentagonResidual F L
/-- Entrywise action of `multiBlockOrbitDeriv L` on `g : MultiBlockBlockAlg M`. -/
theorem multiBlockOrbitDeriv_apply (L : MultiBlockLSymbols Nf M) (g : MultiBlockBlockAlg M)
    (a b : Fin r) (x y : Fin s) :
    multiBlockOrbitDeriv L g a b x y =
      (multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y) *ₘ L a b x y -
        L a b x y *ₘ multiBlockFusDiag Nf g a b x y := rfl
/-- Linearized multi-block coupled-pentagon `2`-cocycle equation in `MultiBlockExtTripleAlg M`
for any tangent vector `δL ∈ ker (dP_L)` at an invertible solution `L` with inverse `K`. -/
theorem multiBlockExtCocycle_of_coupledPentagonDeriv_eq_zero {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) {δL : MultiBlockLSymbols Nf M}
    (hker : multiBlockCoupledPentagonDeriv F L δL = 0) :
    let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
      if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
    multiBlockTripleLeftEmbed Ψ + multiBlockExtCoprodLeft L K Ψ =
      multiBlockTripleRightEmbed Ψ + multiBlockExtCoprodRight L K Ψ :=
  multiBlockExtCocycle_of_pentDeriv_eq_zero hLK hKL hPent hker
/-- Gauge orbit tangents always lie in the linearized coupled-pentagon kernel. -/
theorem range_multiBlockOrbitDeriv_le_ker_coupledPentagonDeriv {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    LinearMap.range (multiBlockOrbitDeriv L).toLinearMap ≤
      LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap := by
  rintro _ ⟨g, rfl⟩
  change multiBlockCoupledPentagonDeriv F L (multiBlockOrbitDeriv L g) = 0
  exact deriv_comp_eq_zero_of_comp_eq_zero_mb (fun X ↦
    (multiBlockCoupledPentagonResidual_eq_zero_iff F _).mpr
      (multiBlockCoupledPentagon_regauge_invariant F (multiBlockExpGL X) L hL).2)
    (hasStrictFDerivAt_multiBlockOrbitMap L)
    (hasStrictFDerivAt_multiBlockCoupledPentagonResidual_orbit F L) g
/-- **Unified matrix-weighted contracting homotopy:** for any normalized matrix cointegral weight
`W : MultiBlockBlockAlg M` satisfying `λ_t^W(1) = 1` and
`P_R^W(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^W(X))`, `ker (dP_L) = range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_matCointegral
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (W : MultiBlockBlockAlg M)
    (hW1 : ∀ t : Fin s, multiBlockMatBlockTrace W t 1 = 1)
    (hWcop : ∀ X : MultiBlockExtAlg M,
      multiBlockMatPartialTraceRight W (multiBlockExtCoprod L K X) =
        multiBlockDiagScalar (fun z ↦ multiBlockMatBlockTrace W z X)) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap := by
  refine le_antisymm ?_ (range_multiBlockOrbitDeriv_le_ker_coupledPentagonDeriv
    ⟨fun a b x y ↦ ⟨K a b x y, hLK a b x y, hKL a b x y⟩, hPent⟩)
  intro δL hker
  let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
    if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
  have hcoc := multiBlockExtCocycle_of_coupledPentagonDeriv_eq_zero hLK hKL hPent hker
  let gExt : MultiBlockExtAlg M := multiBlockMatPartialTraceRight W Ψ
  let g : MultiBlockBlockAlg M := fun a x y i i' ↦ gExt a x ⟨y, i⟩ ⟨y, i'⟩
  have hgExt : gExt = multiBlockExtEmbed g := funext fun a ↦ funext fun x ↦ by
    ext ⟨y, i⟩ ⟨y', i'⟩; rcases eq_or_ne y y' with rfl | hy
    · simp only [multiBlockExtEmbed, g, ↓reduceDIte]
    · simp only [multiBlockExtEmbed, gExt, multiBlockMatPartialTraceRight, Ψ, hy, ↓reduceDIte,
        Finset.sum_const_zero, mul_zero]
  have hpt := congrArg (multiBlockMatTriplePartialTraceRight W) hcoc
  have hlin : ∀ A B : MultiBlockExtTripleAlg M, multiBlockMatTriplePartialTraceRight W (A + B) =
      multiBlockMatTriplePartialTraceRight W A + multiBlockMatTriplePartialTraceRight W B :=
    fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ by
      simp only [multiBlockMatTriplePartialTraceRight, Pi.add_apply, Matrix.add_apply,
        Finset.sum_add_distrib, mul_add]
  have hT1 : multiBlockMatTriplePartialTraceRight W (multiBlockTripleLeftEmbed Ψ) = Ψ := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    have hnorm : (∑ c, ∑ w, ∑ k : Fin (M c w x), W c w x k k) = 1 := by
      have h1 := hW1 x; simp only [multiBlockMatBlockTrace, Pi.one_apply, Matrix.one_apply] at h1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun k₁ _ ↦ ?_).symm.trans h1
      rw [Fintype.sum_eq_single k₁ fun k₂ hk ↦ by simp [Ne.symm hk]]; simp
    simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleLeftEmbed, ↓reduceDIte,
      cast_eq]
    trans (∑ c, ∑ w, ∑ k₁ : Fin (M c w x),
      W c w x k₁ k₁ * Ψ a b x ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun k₁ _ ↦ by
          rw [Fintype.sum_eq_single k₁ fun k₂ hk ↦ by simp [Ne.symm hk]]; simp
    · simp_rw [← Finset.sum_mul, hnorm, one_mul]
  have hT2 : multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodLeft L K Ψ) =
      multiBlockExtCoprod L K (multiBlockExtEmbed g) := by
    rw [multiBlockMatTriplePartialTraceRight_coprodLeft, ← hgExt]
  have hT3 : multiBlockMatTriplePartialTraceRight W (multiBlockTripleRightEmbed Ψ) =
      multiBlockExtSeqGauge 1 g := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    by_cases hy : y = y'
    · subst hy; by_cases hz : z = z'
      · subst hz; by_cases hi : i = i'
        · subst hi; simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
            multiBlockExtSeqGauge, multiBlockSeqGauge, g, gExt, multiBlockMatPartialTraceRight]
        · simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
            multiBlockExtSeqGauge, multiBlockSeqGauge, hi]
      · simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
          multiBlockExtSeqGauge, multiBlockSeqGauge, hz]
    · simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
        multiBlockExtSeqGauge, hy]
  have hT4 : multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodRight L K Ψ) =
      multiBlockExtSeqGauge g 1 := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    let X : MultiBlockExtAlg M := fun f w p q ↦ if hp : p.1 = z then
      if hq : q.1 = z' then Ψ a f w ⟨y, ⟨z, i, hp ▸ p.2⟩⟩ ⟨y', ⟨z', i', hq ▸ q.2⟩⟩ else 0 else 0
    rw [show multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodRight L K Ψ)
          a b x ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩ =
        multiBlockMatPartialTraceRight W (multiBlockExtCoprod L K X) b x ⟨z, j⟩ ⟨z', j'⟩ from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _ (by
          rw [multiBlockExtCoprod_apply]; simp only [multiBlockExtCoprodRight, X, ↓reduceDIte]),
      hWcop X]
    rcases eq_or_ne z z' with rfl | hz
    · rcases eq_or_ne j j' with rfl | hj
      · rcases eq_or_ne y y' with rfl | hy
        · simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, multiBlockExtSeqGauge,
            multiBlockSeqGauge, X, g, gExt, multiBlockMatPartialTraceRight, ↓reduceDIte,
            ↓reduceIte, Pi.one_apply, Matrix.one_apply_eq, mul_one]
        · simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, multiBlockExtSeqGauge, X, Ψ, hy,
            ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      · rcases eq_or_ne y y' with rfl | hy
        · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, multiBlockSeqGauge, hj]
        · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, hj, hy]
    · rcases eq_or_ne y y' with rfl | hy
      · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, multiBlockSeqGauge, hz]
      · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, hz, hy]
  rw [hlin, hlin, hT1, hT2, hT3, hT4] at hpt
  refine ⟨g, funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ ?_⟩
  have hΨeq : δL a b x y *ₘ K a b x y = multiBlockSeqGauge g 1 a b x y +
      multiBlockSeqGauge 1 g a b x y -
      L a b x y *ₘ multiBlockFusDiag Nf g a b x y *ₘ K a b x y := by
    ext p q
    have h1 := congrFun (congrFun (congrFun (congrFun (congrFun hpt a) b) x) ⟨y, p⟩) ⟨y, q⟩
    simp only [Pi.add_apply, Matrix.add_apply] at h1
    simp only [multiBlockExtCoprod_embed, Ψ, multiBlockExtSeqGauge, ↓reduceDIte] at h1
    simp only [Matrix.sub_apply, Matrix.add_apply]; linear_combination h1
  calc multiBlockOrbitDeriv L g a b x y
      = (multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y -
          L a b x y *ₘ multiBlockFusDiag Nf g a b x y *ₘ K a b x y) *ₘ L a b x y := by
        rw [multiBlockOrbitDeriv_apply, Matrix.sub_mul, Matrix.mul_assoc, hKL, Matrix.mul_one]
    _ = (δL a b x y *ₘ K a b x y) *ₘ L a b x y := by rw [← hΨeq]
    _ = δL a b x y := by rw [Matrix.mul_assoc, hKL, Matrix.mul_one]
/-- **Weighted Haar contracting homotopy:** at `L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F`,
`ker (dP_L) = range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_weightedHaar
    {w : Fin r → Fin s → Fin s → ℝ} {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap := by
  obtain ⟨htr1, K, hLK, hKL, hHaar⟩ := hL.2
  exact ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_matCointegral
    hLK hKL hL.1.2 (scalarBlockWeight w)
    (fun t ↦ by rw [multiBlockMatBlockTrace_scalarBlockWeight]; exact htr1 t)
    (fun X ↦ by
      simp_rw [multiBlockMatPartialTraceRight_scalarBlockWeight,
        multiBlockMatBlockTrace_scalarBlockWeight]
      exact hHaar X)
/-- **Abstract strict-IFT local orbit openness:** whenever `ker (dP_L) = range (dΦ_L)` at
`L ∈ MultiBlockCoupledPentagonLocus F`, `L` admits an open neighbourhood whose coupled-pentagon
solutions all lie in the `GL`-orbit of `L`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_ker_eq_range {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockCoupledPentagonLocus F)
    (hker : LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L := by
  have hPΦ : ∀ X : MultiBlockBlockAlg M,
      multiBlockCoupledPentagonResidual F (multiBlockOrbitMap L X) = 0 := fun X ↦
    (multiBlockCoupledPentagonResidual_eq_zero_iff F _).mpr
      (multiBlockCoupledPentagon_regauge_invariant F (multiBlockExpGL X) L hL).2
  obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_subset_range_of_ker_eq_range
    hPΦ (hasStrictFDerivAt_multiBlockOrbitMap L)
    (hasStrictFDerivAt_multiBlockCoupledPentagonResidual_orbit F L) hker
  exact ⟨U, hUopen, multiBlockOrbitMap_zero L ▸ hLU, fun L' hL'U hPent' ↦
    let ⟨X, hX⟩ := hUsub L' hL'U ((multiBlockCoupledPentagonResidual_eq_zero_iff F L').mpr hPent')
    ⟨multiBlockExpGL X, hX.symm⟩⟩
end RigidityCalculus

section LocalRigidityTheorems
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Weighted multi-block local Ocneanu rigidity at
`L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon
    {w : Fin r → Fin s → Fin s → ℝ} {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_ker_eq_range hL.1
    (ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_weightedHaar hL)
/-- Orbit clopenness in `MultiBlockCoupledPentagonLocus F` for weighted Haar solutions. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_weightedHaar
    {w : Fin r → Fin s → Fin s → ℝ} {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } := by
  let O : Set (MultiBlockLSymbols Nf M) := { L | MultiBlockLSymbolGaugeEquiv L L₀ }
  have hO_sub : O ⊆ MultiBlockWeightedHaarCoupledPentagonLocus w F := by
    rintro L ⟨G, rfl⟩; exact multiBlockWeightedHaarCoupledPentagon_regauge_invariant w F G hL₀
  refine Set.Subset.antisymm ?_ fun L hLO ↦ ⟨subset_closure hLO, (hO_sub hLO).1⟩
  rintro L ⟨hCl, hPentL⟩
  obtain ⟨U, hUopen, hLU, hUsub⟩ :=
    exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon
      (closure_weightedHaarCoupledPentagonLocus_inter_coupledPentagon M w F
        ⟨closure_mono hO_sub hCl, hPentL⟩)
  obtain ⟨L', hL'U, hL'O⟩ := mem_closure_iff.mp hCl U hUopen hLU
  exact (hUsub L' hL'U (hO_sub hL'O).1.2).symm.trans hL'O
/-- Multi-block local Ocneanu rigidity at `L ∈ MultiBlockHaarCoupledPentagonLocus F`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_mem_haarCoupledPentagon
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockHaarCoupledPentagonLocus F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon hL
/-- Orbit clopenness in `MultiBlockCoupledPentagonLocus F` for Haar-cointegral solutions. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_haar
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockHaarCoupledPentagonLocus F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } :=
  closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_weightedHaar hL₀
end LocalRigidityTheorems
end MPSTensor.MPOSymmetry
