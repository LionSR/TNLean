/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Site
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace
import TNLean.PEPS.Injectivity.Closure.PairConjugacy

/-!
# Four winding states for unequal bond dimensions
-/

@[expose] public section

noncomputable section

open Matrix TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace Weights

variable (p : Weights) {L : ℕ} [NeZero L]

local notation "T" => TorusVertex L L
local notation "B" => TorusLabelledBond L L
local notation "tail" => torusLabelledBondTail (width := L) (height := L)
local notation "head" => torusLabelledBondHead (width := L) (height := L)

/-- One coloured letter per bond. -/
abbrev Colouring (L : ℕ) := (e : TorusLabelledBond L L) → p.D e

def current (z : p.Colouring L) (e : B) : ZMod 2 := p.parity e.2 (z e)

/-- Matched physical records, with both endpoints retaining the colour. -/
def record (z : p.Colouring L) : ManyBody.Config (p.Phys (L := L)) :=
  endpointSiteEquiv tail head p.D (fun i ↦ z i.1)

omit [NeZero L] in
theorem record_injective : Function.Injective (p.record (L := L)) := by
  intro x y he
  have h := (endpointSiteEquiv tail head p.D).injective he
  exact funext fun e ↦ congrFun h (e,true)

def closed (j : B → ZMod 2) : Prop :=
  Conserved (fun u ↦ j (u,false)) (fun u ↦ j (u,true))

def winding (j : B → ZMod 2) : ZMod 2 × ZMod 2 :=
  periods (fun u ↦ j (u,false)) (fun u ↦ j (u,true))

def allowed (w : ZMod 2 × ZMod 2) (z : p.Colouring L) : Prop :=
  closed (p.current z) ∧ winding (p.current z) = w

open Classical in
/-- Unnormalized winding state, with unit amplitude per coloured record. -/
def state (w : ZMod 2 × ZMod 2) (σ : ManyBody.Config (p.Phys (L := L))) : ℂ :=
  if ∃ z, p.allowed w z ∧ p.record z = σ then 1 else 0

theorem state_record (w : ZMod 2 × ZMod 2) (z : p.Colouring L)
    (h : p.allowed w z) : p.state w (p.record z) = 1 :=
  ite_eq_left ⟨z,h,rfl⟩

theorem state_disjoint {v w : ZMod 2 × ZMod 2} (h : v ≠ w)
    (σ : ManyBody.Config (p.Phys (L := L))) : p.state v σ = 0 ∨ p.state w σ = 0 := by
  classical
  by_cases hv : ∃ z, p.allowed v z ∧ p.record z = σ
  · obtain ⟨z,hz,rfl⟩ := hv
    right
    refine ite_eq_right fun ⟨y,hy,he⟩ ↦ ?_
    obtain rfl := p.record_injective he
    exact h (hz.2.symm.trans hy.2)
  · exact Or.inl (ite_eq_right hv)

omit [NeZero L] in
private theorem closed_iff (z : p.Colouring L) :
    closed (p.current z) ↔ ∀ u, p.flux u (p.record z u) = 0 := by
  simp only [closed, Conserved, current, Prod.forall, flux, tuple, Equiv.coe_fn_mk,
    record, endpointSiteEquiv_apply, torusIncidentEndpoint]
  apply forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  constructor <;> intro h <;> linear_combination h

private theorem twist (g h : Cyclic 2) (z : p.Colouring L) :
    (∏ e : B, phase (torusLabelledClosure g h e) (p.current z e)) =
    phase h (winding (p.current z)).2 * phase g (winding (p.current z)).1 := by
  have ht (x : ZMod L) (j : Cyclic 2) (k : ZMod 2) :
      phase (if x = -1 then j else 1) k = if x = -1 then phase j k else 1 := by
    split_ifs <;> simp
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, torusLabelledClosure, ite_true, Bool.false_eq_true,
    ite_false, eq_neg_iff_add_eq_zero.symm, ht]
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type,
    Finset.prod_comm (f := fun x y ↦ if x = -1 then phase h (p.current z ((x,y),false)) else 1)]
  simp [prod_phase, winding, periods, mul_comm]

private theorem closure_at (g h : Cyclic 2) (σ : ManyBody.Config (p.Phys (L := L))) :
    torusLabelledDependentClosure p.D p.U p.tensor g h σ =
      bondWeight p.D (fun e ↦ p.U e (torusLabelledClosure g h e))
        ((endpointSiteEquiv tail head p.D).symm σ) * ∏ u, p.tensor u (σ u) (σ u) := by
  classical
  rw [torusLabelledDependentClosure, network_eq_sum_site, Finset.sum_eq_single σ]
  · intro η _ hη
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hη
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [tensor_apply, hv]), mul_zero]
  · simp

/-- Every twist is a character superposition of the four winding states. -/
theorem closure_eq_sum (g h : Cyclic 2) :
    torusLabelledDependentClosure (width := L) (height := L) p.D p.U p.tensor g h =
      ∑ w : ZMod 2 × ZMod 2, (phase h w.2 * phase g w.1) • p.state w := by
  classical
  funext σ
  rw [closure_at, Finset.sum_apply]
  by_cases he : ∃ z, closed (p.current z) ∧ p.record z = σ
  · obtain ⟨z,hz,rfl⟩ := he
    let w := winding (p.current z)
    have hw := p.state_record w z ⟨hz,rfl⟩
    rw [Finset.sum_eq_single w, Pi.smul_apply, smul_eq_mul, hw, mul_one,
      Finset.prod_eq_one (fun u _ ↦ by
        rw [tensor_apply, ite_eq_left ⟨(p.closed_iff z).mp hz u,rfl⟩]),
      mul_one, record, Equiv.symm_apply_apply]
    · refine Eq.trans ?_ (p.twist g h z)
      exact Finset.prod_congr rfl fun e _ ↦ by
        change p.U e _ (z e) (z e) = _
        rw [U, bondRep_apply, diagonal_apply, ite_eq_left rfl]
        rfl
    · intro r _ hr
      rw [Pi.smul_apply, (p.state_disjoint hr _).resolve_right (by rw [hw]; exact one_ne_zero),
        smul_zero]
    · simp
  · rw [Finset.sum_eq_zero (fun w _ ↦ by
      rw [Pi.smul_apply, state, ite_eq_right (fun ⟨z,hz,hs⟩ ↦ he ⟨z,hz.1,hs⟩), smul_zero])]
    let β := (endpointSiteEquiv tail head p.D).symm σ
    by_cases hm : ∀ e, β (e,true) = β (e,false)
    · let z : p.Colouring L := fun e ↦ β (e,false)
      have hz : p.record z = σ := by
        apply (endpointSiteEquiv tail head p.D).symm.injective
        rw [record, Equiv.symm_apply_apply]
        funext ⟨e,b⟩
        cases b
        · rfl
        · exact (hm e).symm
      obtain ⟨u,hu⟩ := not_forall.mp (mt (p.closed_iff z).mpr fun h ↦ he ⟨z,h,hz⟩)
      rw [hz] at hu
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simp [tensor_apply, hu]), mul_zero]
    · obtain ⟨e,hne⟩ := not_forall.mp hm
      rw [bondWeight, Finset.prod_eq_zero (Finset.mem_univ e) (by
        change p.U e _ (β (e,true)) (β (e,false)) = _
        rw [U, bondRep_apply, diagonal_apply, ite_eq_right hne]), zero_mul]

variable [Fact (1 < L)]

/-- Sum of the native translated labelled plaquette projectors. -/
def parent (L : ℕ) [NeZero L] [Fact (1 < L)] :=
  (ManyBody.Interaction.ofPlace (X := p.Phys (L := L)) torusLabelledPlaquetteRegion
    (torusLabelledDependentPlaquetteProjector p.D p.tensor)).hamiltonian

/-- Exactly four independent uniform winding states, including at side two. -/
theorem kernel_eq :
    (toEuclideanLin (p.parent L)).ker = Submodule.span ℂ
      (Set.range (fun w ↦ WithLp.toLp 2 (p.state (L := L) w))) ∧
    Module.finrank ℂ (toEuclideanLin (p.parent L)).ker = 4 := by
  let R (w : ZMod 2 × ZMod 2) := WithLp.toLp 2 (p.state (L := L) w)
  obtain ⟨hk, hd⟩ := ker_and_finrank_torusLabelledDependentPlaquetteProjector
    (width := L) (height := L) p.D p.U p.tensor p.semiRegular_U
    (fun u ↦ (p.isGIsometric_tensor u).toIsGInjective)
  rw [ker_toEuclideanLin_eq_ker_mulVecLin, LinearEquiv.finrank_map_eq]
  have hrank : Module.finrank ℂ (mulVecLin (p.parent L)).ker = 4 := by
    refine hd.trans ?_
    rw [card_commutingPairConjugacyClass_of_commGroup, Nat.card_congr
      (Multiplicative.toAdd (α := ZMod 2)), Nat.card_eq_fintype_card, ZMod.card]
    rfl
  refine ⟨Submodule.eq_of_le_of_finrank_le ?_ ?_, hrank⟩
  · unfold parent
    rw [hk, torusLabelledDependentCommutingClosureSpan, Submodule.map_span, ← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    let F := (WithLp.linearEquiv 2 ℂ (ManyBody.Config (p.Phys (L := L)) → ℂ)).symm
    change F (torusLabelledDependentClosure _ _ _ _ _) ∈ Submodule.span ℂ (Set.range R)
    rw [closure_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · refine (finrank_range_le_card R).trans ?_
    rw [Fintype.card_prod, ZMod.card, LinearEquiv.finrank_map_eq, hrank]

end Weights
end TNLean.PEPS.ColouredCurrent.Anisotropic
