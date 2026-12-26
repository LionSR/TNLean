/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Regular.RegularMultigraphParentCommutation
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
public import TNLean.PEPS.ParentHamiltonian.GInjective.GIsometricParentHamiltonian
public import TNLean.PEPS.Tensor.Torus.TorusLabelledOpenCoefficient
import QICLean.Representation.Character.TensorProduct
import TNLean.MPS.Tensor.Overlap
import QICLean.ManyBody.Sites.Placement.RegionPlacement

/-!
# Commuting parent Hamiltonians of G-isometric PEPS on square tori and rings

The commutation theorem for finite directed multigraphs, applied to square tori of all positive
periods and to matrix product states on rings of every length, with `MPSTensor.IsNNCPH` for all
`N`. Source: SCP10 (arXiv:1001.3807), §6.4, Lemma 6.11 & Thm 6.12.
**Local fix (complement):** The parent term is `1 - P_R`, whereas the source's diagram names `P_R`
as `h_i`; see `docs/paper-gaps/scp10_g_isometric_commuting_parent_hamiltonian.tex`.
-/

@[expose] public section

noncomputable section

open Matrix
open ManyBody (cutEquiv isStarProjection_place placeSlice place_mulVec_eq_self_iff)
open TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork
open scoped BigOperators Matrix Kronecker

namespace TNLean.PEPS
attribute [local instance] Representation.invertibleFintypeCardComplex

private lemma isGInjective_comp_equiv {G V₁ V₂ W : Type*} [Group G] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {f : V₂ →ₗ[ℂ] W}
    (hf : IsGInjective ρ₂ f) (E : V₁ ≃ₗ[ℂ] V₂)
    (hE : ∀ g x, E (ρ₁ g x) = ρ₂ g (E x)) : IsGInjective ρ₁ (f ∘ₗ E.toLinearMap) :=
  ⟨fun g => LinearMap.ext fun x => by simpa [hE] using LinearMap.congr_fun (hf.invariant g) (E x),
   fun x hx h0 => E.injective (map_zero E ▸ hf.injOn_invariants (E x)
     (fun g => by rw [← hE, hx g]) h0)⟩

/-! ### Positive-period square torus instantiation (all `width, height ≥ 1`) -/
section SquareTorus
variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {Phys : TorusVertex width height → Type*} [∀ v, Fintype (Phys v)]
local notation "tT" => torusLabelledBondTail (width := width) (height := height)
local notation "tH" => torusLabelledBondHead (width := width) (height := height)

/-- Place site-dependent four-leg tensors (top, right, down, left) on `TorusLabelledBond`. -/
def torusMultigraphSiteTensor
    (a : (v : TorusVertex width height) → G → G → G → G → Phys v → ℂ)
    (v : TorusVertex width height)
    (η : LocalConfig (torusLabelledBondTail (width := width) (height := height))
      torusLabelledBondHead (fun _ => G) v) (s : Phys v) : ℂ :=
  let c := torusLocalTupleEquiv v η; a v c.1 c.2.1 c.2.2.1 c.2.2.2 s

/-- Native four-leg regular `G`-isometry transports to labelled torus incidences (`w, h ≥ 1`). -/
theorem isGIsometric_torusMultigraphSiteTensor
    (a : (v : TorusVertex width height) → G → G → G → G → Phys v → ℂ)
    (ha : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (a v)))
    (v : TorusVertex width height) :
    IsGIsometric (regularLegRepresentation (G := G) (IncidentEndpoint tT tH v))
      (regularSiteMap (torusMultigraphSiteTensor a v)) := by
  classical
  let e := torusLocalTupleEquiv (width := width) (height := height) (V := G) v
  let E := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have hE_rep (g : G) (x) :
      E (regularLegRepresentation _ g x) = torusLegRep (leftRegularMatrix G) g (E x) := by
    funext c; change (regularLegRepresentation _ g x) (e.symm c) = _
    rw [regularLegRepresentation_apply, torusLegRep_leftRegularMatrix_apply]
    change x (g⁻¹ • e.symm c) = x (e.symm (g⁻¹ • c)); congr 1
    exact e.injective
      ((show e (g⁻¹ • e.symm c) = g⁻¹ • e (e.symm c) from rfl).trans (by simp))
  have hsite :
      regularSiteMap (torusMultigraphSiteTensor a v) = siteMap (a v) ∘ₗ E.toLinearMap :=
    LinearMap.ext fun x => funext fun s => (Equiv.sum_comp e.symm _).symm.trans
      (Finset.sum_congr rfl fun _ _ => by simp [torusMultigraphSiteTensor, e, E])
  rw [hsite]; refine ⟨isGInjective_comp_equiv (ha v).toIsGInjective E hE_rep, ?_⟩
  obtain ⟨c, hc, hinner⟩ := (ha v).exists_inner_eq; refine ⟨c, hc, fun x hx y hy => ?_⟩
  have hE_in : star (E x) ⬝ᵥ E y = star x ⬝ᵥ y :=
    Equiv.sum_comp e.symm fun η => star (x η) * y η
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hE_in] using
    hinner (E x) (fun g => by rw [← hE_rep, hx g]) (E y) (fun g => by rw [← hE_rep, hy g])

/-- Source: SCP10, Theorem 6.12 on all positive-period square tori (`w, h ≥ 1`). -/
theorem torusLabelledRegularIsometric_parentInteractions_commute [∀ v, DecidableEq (Phys v)]
    (a : (v : TorusVertex width height) → G → G → G → G → Phys v → ℂ)
    (ha : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (a v)))
    (R S : Finset (TorusVertex width height)) :
    Commute (ManyBody.place (X := Phys) R
        (multigraphCanonicalParentInteraction tT tH (torusMultigraphSiteTensor a) R))
      (ManyBody.place (X := Phys) S
        (multigraphCanonicalParentInteraction tT tH (torusMultigraphSiteTensor a) S)) :=
  multigraphRegularIsometric_canonicalRegionParentInteractions_commute
    tT tH (torusMultigraphSiteTensor a) (isGIsometric_torusMultigraphSiteTensor a ha) R S
end SquareTorus

/-! ### Periodic MPS rings for all `N ≥ 1` (`N = 1` self-loop, `N = 2` double-bond, all `N`) -/
section PeriodicCycleAndMPS
variable {G : Type*} [Fintype G] [DecidableEq G]
local notation "EndG" => Module.End ℂ (MonoidAlgebra ℂ G)
local notation "gM" => LinearMap.toMatrixAlgEquiv (MonoidAlgebra.basis G ℂ)
local notation "trG" => LinearMap.trace ℂ (MonoidAlgebra ℂ G)
local notation "LR" => Representation.leftRegular ℂ G
local notation "rAdj" => regularAdjoint
private lemma gM_adj (X : EndG) : gM (rAdj X) = (gM X)ᴴ := AlgEquiv.apply_symm_apply gM _
private lemma gM_tr (X : EndG) : trG X = (gM X).trace := LinearMap.trace_eq_matrix_trace _ _ X
variable [Group G]
private lemma gM_L (k : G) : gM (LR k) = leftRegularMatrix G k :=
  toMatrix_leftRegular_eq_leftRegularMatrix k

/-- Tail of edge `e` on the `N`-site directed cycle multigraph (`N ≥ 1`). -/
def cycleBondTail {N : ℕ} (e : Fin N) : Fin N := e

/-- Head `e + 1 (mod N)` of edge `e` on the `N`-site cycle multigraph (`N ≥ 1`). -/
def cycleBondHead {N : ℕ} [NeZero N] (e : Fin N) : Fin N := e + 1

/-- The two incident endpoints at site `v` on the `N`-site cycle multigraph (`N ≥ 1`). -/
def cycleLocalPairEquiv {N : ℕ} [NeZero N] (v : Fin N) :
    LocalConfig (cycleBondTail (N := N)) cycleBondHead (fun _ => G) v ≃ G × G where
  toFun η :=
    (η ⟨(v - 1, true), by simp [endpointVertex, cycleBondHead]⟩, η ⟨(v, false), rfl⟩)
  invFun c p := if p.val.2 then c.1 else c.2
  left_inv η := funext fun ⟨⟨e, b⟩, hp⟩ => by
    cases b
    · obtain rfl : e = v := hp; rfl
    · obtain rfl : e = v - 1 := eq_sub_of_add_eq hp; rfl
  right_inv _ := rfl

/-- Place an MPS tensor `A : Fin d → End ℂ[G]` on the `N`-site cycle multigraph (`N ≥ 1`). -/
def cycleMPSSiteTensor {N d : ℕ} [NeZero N] (A : Fin d → EndG) (v : Fin N)
    (η : LocalConfig (cycleBondTail (N := N)) cycleBondHead (fun _ => G) v) (s : Fin d) : ℂ :=
  let c := cycleLocalPairEquiv (G := G) v η; gM (A s) c.1 c.2

/-- A `G`-isometric MPS tensor `A` induces a regular `G`-isometric site tensor on the cycle. -/
theorem isGIsometric_cycleMPSSiteTensor {N d : ℕ} [NeZero N] {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) (v : Fin N) :
    IsGIsometric (regularLegRepresentation (G := G)
        (IncidentEndpoint (cycleBondTail (N := N)) cycleBondHead v))
      (regularSiteMap (cycleMPSSiteTensor A v)) := by
  classical
  let e := cycleLocalPairEquiv (G := G) (N := N) v
  let I := IncidentEndpoint (cycleBondTail (N := N)) cycleBondHead v
  let Φ : ((I → G) → ℂ) ≃ₗ[ℂ] EndG := (LinearEquiv.funCongrLeft ℂ ℂ e.symm).trans
    { toFun := fun x => (gM).symm (Matrix.of fun β α => x (α, β))
      invFun := fun X p => gM X p.2 p.1
      map_add' := fun _ _ => (gM).injective (by ext _ _; simp)
      map_smul' := fun _ _ => (gM).injective (by ext _ _; simp)
      left_inv := fun _ => funext fun ⟨_, _⟩ => by simp
      right_inv := fun _ => (gM).injective (by ext _ _; simp) }
  have hΦ_mat (x) (β α : G) : gM (Φ x) β α = x (e.symm (α, β)) := by simp [Φ]
  have hΦ_rep (g : G) (x) :
      Φ (regularLegRepresentation _ g x) = Representation.linHom LR LR g (Φ x) := by
    apply (gM).injective; ext β α
    rw [hΦ_mat, regularLegRepresentation_apply, Representation.linHom_apply]
    change x (g⁻¹ • e.symm (α, β)) = (gM (LR g * Φ x * LR g⁻¹)) β α
    rw [map_mul, map_mul, gM_L g, gM_L g⁻¹, show (leftRegularMatrix G g * gM (Φ x) *
        leftRegularMatrix G g⁻¹) β α = gM (Φ x) (g⁻¹ * β) (g⁻¹ * α) from by
      simp only [Matrix.mul_apply, leftRegularMatrix_apply, mul_ite, mul_one, mul_zero, ite_mul,
        one_mul, zero_mul, show ∀ y, β = g * y ↔ y = g⁻¹ * β from fun _ =>
          ⟨fun h => by rw [h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte], hΦ_mat]
    have hsm : e (g⁻¹ • e.symm (α, β)) = g⁻¹ • e (e.symm (α, β)) := rfl
    exact congrArg x (e.injective (hsm.trans (by simp)))
  have hsite : regularSiteMap (cycleMPSSiteTensor A v) = mpsSiteMap A ∘ₗ Φ.toLinearMap :=
    LinearMap.ext fun x => funext fun s => by
      change (∑ η, gM (A s) (e η).1 (e η).2 * x η) = trG (A s * Φ x)
      rw [gM_tr, map_mul, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, hΦ_mat]
      exact (Equiv.sum_comp e.symm _).symm.trans (by rw [Fintype.sum_prod_type]; simp [e])
  rw [hsite]; refine ⟨isGInjective_comp_equiv hA.isGInjective Φ hΦ_rep, ?_⟩
  obtain ⟨c, hc, hcomp⟩ := hA.exists_adjoint_comp; refine ⟨c, hc, fun x _ y hy => ?_⟩
  have havg := LinearMap.congr_fun hcomp (Φ y)
  rw [LinearMap.comp_apply, LinearMap.smul_apply,
    Representation.averageMap_id _ _ (fun g => by rw [← hΦ_rep, hy g])] at havg
  have htr : star (mpsSiteMap A (Φ x)) ⬝ᵥ mpsSiteMap A (Φ y) =
      trG (rAdj (Φ x) * ((c : ℂ) • Φ y)) := by
    rw [← havg]; simp only [dotProduct, Pi.star_apply, mpsAdjointSiteMap, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Finset.mul_sum, mul_smul_comm, map_sum,
      map_smul, smul_eq_mul, mpsSiteMap_apply]
    exact Finset.sum_congr rfl fun s _ => by
      rw [show star (trG (A s * Φ x)) = trG (rAdj (Φ x) * rAdj (A s)) from by
        rw [gM_tr, gM_tr, map_mul, map_mul, gM_adj, gM_adj, ← Matrix.conjTranspose_mul,
          Matrix.trace_conjTranspose], mul_comm]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, htr, mul_smul_comm, map_smul,
    smul_eq_mul]
  congr 1; rw [gM_tr, map_mul, gM_adj, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hΦ_mat, dotProduct,
    Pi.star_apply]
  exact (Fintype.sum_prod_type (f := fun p : G × G =>
    star (x (e.symm p)) * y (e.symm p))).symm.trans
    (Equiv.sum_comp e.symm fun η => star (x η) * y η)

/-- Source: SCP10, Theorem 6.12 on all positive-period MPS cycle multigraphs (`N ≥ 1`). -/
theorem cycleLabelledMPS_parentInteractions_commute {N d : ℕ} [NeZero N] {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) (R S : Finset (Fin N)) :
    Commute (ManyBody.place (X := fun _ => Fin d) R (multigraphCanonicalParentInteraction
          (cycleBondTail (N := N)) cycleBondHead (cycleMPSSiteTensor A) R))
      (ManyBody.place (X := fun _ => Fin d) S (multigraphCanonicalParentInteraction
          (cycleBondTail (N := N)) cycleBondHead (cycleMPSSiteTensor A) S)) :=
  multigraphRegularIsometric_canonicalRegionParentInteractions_commute
    cycleBondTail cycleBondHead (cycleMPSSiteTensor A) (isGIsometric_cycleMPSSiteTensor hA) R S

/-- Trace-contraction identity for two-site double-bond commutation. -/
theorem sum_trace_regularAdjoint_conj {d : ℕ} {A : Fin d → EndG} {c : ℂ}
    (h : mpsAdjointSiteMap A ∘ₗ mpsSiteMap A = c • (Representation.linHom LR LR).averageMap)
    (X Y : EndG) : ∑ a, trG (rAdj (A a) * X * A a * Y) =
      (c / (Fintype.card G : ℂ)) * ∑ g : G, trG (X * LR g⁻¹) * trG (Y * LR g) := by
  classical
  let E (i j : G) : EndG := (gM).symm (Matrix.single i j 1)
  have htrE (U : EndG) (i j : G) : trG (U * E i j) = gM U j i := by
    rw [gM_tr, map_mul, AlgEquiv.apply_symm_apply, Matrix.trace]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hterm (p q : G) : ∑ a, gM (rAdj (A a) * X) p q * gM (A a * Y) q p =
      (c / (Fintype.card G : ℂ)) * ∑ g : G, gM (LR g⁻¹ * X) q q * gM (LR g * Y) p p := by
    have hZ := congrArg (fun W => trG (X * E q p * W)) (LinearMap.congr_fun h (Y * E p q))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Representation.averageMap_apply_eq_sum,
      mpsAdjointSiteMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      mpsSiteMap_apply, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      invOf_eq_inv, Representation.linHom_apply] at hZ
    have hL : (∑ a, trG (A a * (Y * E p q)) * trG (X * E q p * rAdj (A a))) =
        ∑ a, gM (rAdj (A a) * X) p q * gM (A a * Y) q p := Finset.sum_congr rfl fun a _ => by
      rw [mul_comm, ← mul_assoc (A a), htrE, LinearMap.trace_mul_comm (g := rAdj (A a)),
        ← mul_assoc, htrE]
    rw [hL] at hZ; rw [div_eq_mul_inv, Finset.mul_sum]
    exact hZ.trans (Finset.sum_congr rfl fun g _ => by
      rw [← mul_assoc]; congr 1
      change trG (X * E q p * (LR g * (Y * E p q) * LR g⁻¹)) = _
      rw [← mul_assoc (X * E q p), LinearMap.trace_mul_comm (g := LR g⁻¹),
        show LR g⁻¹ * (X * E q p * (LR g * (Y * E p q))) =
          (LR g⁻¹ * X) * E q p * (LR g * Y) * E p q by simp only [mul_assoc],
        htrE, map_mul, map_mul, AlgEquiv.apply_symm_apply]
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and])
  have htr_a (a) : trG (rAdj (A a) * X * A a * Y) =
      ∑ p : G, ∑ q : G, gM (rAdj (A a) * X) p q * gM (A a * Y) q p := by
    rw [gM_tr, mul_assoc (rAdj (A a) * X), map_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [htr_a]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => by
    rw [← Finset.sum_mul_sum]
    congr 1 <;> (rw [LinearMap.trace_mul_comm, gM_tr, Matrix.trace]; rfl)

/-- Source: SCP10, Theorem 6.12 on the two-site periodic double-bond MPS ring (`N = 2`). -/
theorem IsGIsometricMPS.isNNCPH_regularMPSTensor_two {d : ℕ} {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) : MPSTensor.IsNNCPH (regularMPSTensor A) 2 := by
  classical
  let B := regularMPSTensor A; let P2 := MPSTensor.parentRingInteraction B 2 2
  let sw : (Fin 2 → Fin d) → (Fin 2 → Fin d) := fun σ => ![σ 1, σ 0]
  have hsw (σ) : sw (sw σ) = σ := funext fun k => by fin_cases k <;> rfl
  let swLin : MPSTensor.NSiteSpace (Fin d) 2 →ₗ[ℂ] MPSTensor.NSiteSpace (Fin d) 2 :=
    LinearMap.funLeft ℂ ℂ sw
  have hterm0 : Matrix.toLin' (P2.term 0) = MPSTensor.parentInteraction B 2 :=
    LinearMap.ext fun _ => funext fun σ => by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        MPSTensor.parentRingInteraction_term_mulVec_apply_of_le B 2 2 le_rfl]
      simp [show ∀ τ, MPSTensor.replaceWindow 2 (0 : Fin 2) σ τ = τ from fun _ =>
          funext fun k => by fin_cases k <;> rfl,
        show MPSTensor.extractWindow 2 (0 : Fin 2) σ = σ from
          funext fun k => by fin_cases k <;> rfl]
  have hterm1 :
      Matrix.toLin' (P2.term 1) = swLin ∘ₗ MPSTensor.parentInteraction B 2 ∘ₗ swLin :=
    LinearMap.ext fun _ => funext fun σ => by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        MPSTensor.parentRingInteraction_term_mulVec_apply_of_le B 2 2 le_rfl]
      simp only [show ∀ τ, MPSTensor.replaceWindow 2 (1 : Fin 2) σ τ = sw τ from
          fun _ => funext fun k => by fin_cases k <;> rfl,
        show MPSTensor.extractWindow 2 (1 : Fin 2) σ = sw σ from
          funext fun k => by fin_cases k <;> rfl, LinearMap.comp_apply]; rfl
  obtain ⟨c₂, -, _, _, hparent⟩ := hA.parentInteraction_regularMPSTensor
  obtain ⟨c, -, hcomp⟩ := hA.exists_adjoint_comp
  have hcommA (i : Fin d) (g : G) := commute_leftRegular_of_conj (hA.invariant g i)
  have hcommA' (i : Fin d) (g : G) := commute_leftRegular_regularAdjoint (hcommA i) g
  let F := MPSTensor.groundSpaceFrame B 2
  have hF_entry (σ τ : Fin 2 → Fin d) : LinearMap.toMatrix' F σ τ =
      trG (A (σ 0) * A (σ 1) * rAdj (A (τ 0) * A (τ 1))) := by
    simp only [LinearMap.toMatrix'_apply, MPSTensor.groundSpaceFrame_apply, Pi.single_apply,
      List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero, Kraus.evalWord_cons,
      regularMPSTensor, Kraus.evalWord_nil, mul_one, ← map_mul, ← regularBondMatrix_regularAdjoint,
      trace_regularBondMatrix, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, F, B]
  have hFs_entry (σ τ : Fin 2 → Fin d) :
      LinearMap.toMatrix' (swLin ∘ₗ F ∘ₗ swLin) σ τ =
        trG (A (σ 1) * A (σ 0) * rAdj (A (τ 1) * A (τ 0))) := by
    rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show swLin (Pi.single τ (1 : ℂ)) = Pi.single (sw τ) 1 from funext fun ρ => by
        simp [swLin, Pi.single_apply, show sw ρ = τ ↔ ρ = sw τ from
          ⟨fun h => by rw [← hsw ρ, h], fun h => by rw [h, hsw]⟩]]
    exact hF_entry (sw σ) (sw τ)
  have hdouble (u₀ u₁ v₀ v₁ : Fin d) :
      (∑ a, ∑ b, trG (A u₀ * A u₁ * rAdj (A a * A b)) *
        trG (A b * A a * rAdj (A v₁ * A v₀))) =
      ((c : ℂ) * ((c : ℂ) / (Fintype.card G : ℂ))) * ∑ g : G,
        trG (A u₀ * A u₁ * LR g⁻¹) * trG (rAdj (A v₀) * rAdj (A v₁) * LR g) := by
    rw [mul_assoc, ← sum_trace_regularAdjoint_conj hcomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have key := sum_trace_mul_regularAdjoint_mul_trace hcomp
      (fun g => (hcommA a g).mul_right ((hcommA' v₀ g).mul_right (hcommA' v₁ g)))
      (rAdj (A a) * (A u₀ * A u₁))
    simp only [regularAdjoint_mul] at *
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (key.trans (by simp only [mul_assoc]))
    rw [← mul_assoc (A u₀ * A u₁), LinearMap.trace_mul_comm (g := rAdj (A a))]
    simp only [mul_assoc]
  have hF_comm : Commute F (swLin ∘ₗ F ∘ₗ swLin) := by
    apply LinearMap.toMatrix'.injective; rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
    ext σ τ; rw [Matrix.mul_apply, Matrix.mul_apply, MPSTensor.sum_cfg_two, MPSTensor.sum_cfg_two]
    simp_rw [hF_entry, hFs_entry]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hdouble (σ 0) (σ 1) (τ 0) (τ 1)]; conv_rhs => rw [Finset.sum_comm]
    rw [hdouble (σ 1) (σ 0) (τ 1) (τ 0)]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => congrArg₂ (· * ·) ?_ ?_)
    · rw [mul_assoc (A (σ 0)), LinearMap.trace_mul_comm (f := A (σ 0)), mul_assoc (A (σ 1)),
        (hcommA (σ 0) g⁻¹).eq, ← mul_assoc]
    · rw [mul_assoc (rAdj (A (τ 0))), LinearMap.trace_mul_comm (f := rAdj (A (τ 0))),
        mul_assoc (rAdj (A (τ 1))), (hcommA' (τ 0) g).eq, ← mul_assoc]
  have h01 : Matrix.toLin' (P2.term 0) * Matrix.toLin' (P2.term 1) =
      Matrix.toLin' (P2.term 1) * Matrix.toLin' (P2.term 0) := by
    have hsw2 : swLin ∘ₗ swLin = LinearMap.id :=
      LinearMap.ext fun _ => funext fun σ => by simp [swLin, hsw]
    rw [hterm0, hterm1, hparent]
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
      Module.End.one_eq_id, LinearMap.id_comp, hsw2]
    exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      ((hF_comm.smul_left (c₂ : ℂ)⁻¹).smul_right (c₂ : ℂ)⁻¹))).eq
  intro i j; fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

/-- Source: SCP10, Theorem 6.12 for MPS on rings of every size `N : ℕ` (including `N = 1, 2`). -/
theorem IsGIsometricMPS.isNNCPH_regularMPSTensor_forall {d : ℕ} {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) : ∀ N : ℕ, MPSTensor.IsNNCPH (regularMPSTensor A) N
  | 0 => fun i => Fin.elim0 i
  | 1 => fun i j => by rw [Subsingleton.elim i j]
  | 2 => hA.isNNCPH_regularMPSTensor_two
  | _ + 3 => hA.isNNCPH_regularMPSTensor (by omega)
end PeriodicCycleAndMPS

end TNLean.PEPS
