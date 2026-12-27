/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.BareProjector
public import TNLean.PEPS.Examples.ColouredCurrent.Periods
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace
import TNLean.PEPS.Injectivity.Closure.PairConjugacy

/-!
# Winding sectors of the actual labelled-plaquette kernel

Evaluate each periodic virtual twist in physical coordinates. Its coefficients
are characters of the two periods. The existing labelled-plaquette theorem
identifies the kernel with the span of the twists and gives dimension `q²`.
Consequently the `q²` disjoint uniform winding sums span and are independent.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V]
  (a : V → ZMod q)
  {d n : ℕ} [NeZero n] (e : Legs V ≃ Fin d)

local notation "T" => TorusVertex n n

/-- One label on every horizontal and every vertical bond. -/
abbrev Bonds (n : ℕ) (V : Type*) := (TorusVertex n n → V) × (TorusVertex n n → V)

/-- The four labels stored at a site. -/
def legs (z : Bonds n V) (u : T) : Legs V :=
  (z.2 u, z.1 u, z.2 (u.1, u.2 - 1), z.1 (u.1 - 1, u.2))

/-- The full physical basis record, including repeated charges. -/
def record (z : Bonds n V) (u : T) : Fin d := e (legs z u)

omit [NeZero n] [Fintype V] [DecidableEq V] in
theorem record_injective : Function.Injective (record (n := n) e) := by
  intro z y h
  have he u := e.injective (congrFun h u)
  exact Prod.ext (funext fun u ↦ congrArg (fun w ↦ w.2.1) (he u))
    (funext fun u ↦ congrArg Prod.fst (he u))

/-- Membership of a bond configuration in a winding class. -/
def InSector (p : ZMod q × ZMod q) (z : Bonds n V) : Prop :=
  Conserved (a ∘ z.1) (a ∘ z.2) ∧ periods (a ∘ z.1) (a ∘ z.2) = p

open Classical in
/-- Uniform sum over coloured conserved currents with the indicated periods. -/
def sector (p : ZMod q × ZMod q) (σ : T → Fin d) : ℂ :=
  if ∃ z, InSector a p z ∧ record e z = σ then 1 else 0

omit [NeZero q] [DecidableEq V] in
theorem sector_record (p : ZMod q × ZMod q) (z : Bonds n V) (hz : InSector a p z) :
    sector a e p (record e z) = 1 :=
  ite_eq_left ⟨z, hz, rfl⟩

omit [NeZero q] [DecidableEq V] in
theorem exists_of_sector_ne_zero {p : ZMod q × ZMod q} {σ : T → Fin d}
    (h : sector a e p σ ≠ 0) : ∃ z, InSector a p z ∧ record e z = σ := by
  by_contra hc
  exact h (ite_eq_right hc)

omit [NeZero q] [DecidableEq V] in
theorem sector_disjoint {p r : ZMod q × ZMod q} (hp : p ≠ r) (σ : T → Fin d) :
    sector a e p σ = 0 ∨ sector a e r σ = 0 := by
  by_contra! h
  obtain ⟨z, hz, rfl⟩ := exists_of_sector_ne_zero a e h.1
  obtain ⟨y, hy, he⟩ := exists_of_sector_ne_zero a e h.2
  obtain rfl := record_injective e he
  exact hp (hz.2.symm.trans hy.2)

omit [NeZero q] [Fintype V] [DecidableEq V] [NeZero n] in
private theorem conserved_iff (z : Bonds n V) :
    Conserved (a ∘ z.1) (a ∘ z.2) ↔ ∀ u, divergence a (legs z u) = 0 := by
  simp only [Conserved, Function.comp_apply, Prod.forall, divergence, legs]
  apply forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  constructor <;> intro h <;> linear_combination h

omit [Fintype V] [DecidableEq V] in
private theorem seam_phase (g h : Cyclic q) (z : Bonds n V) :
    (∏ u : T, phase (torusHorizontalClosureElement h u) (a (z.1 u)) *
      phase (torusVerticalClosureElement g u) (a (z.2 u))) =
      phase h (periods (a ∘ z.1) (a ∘ z.2)).2 *
      phase g (periods (a ∘ z.1) (a ∘ z.2)).1 := by
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type]
  have ht (x : ZMod n) (j : Cyclic q) (k : ZMod q) :
      phase (if x = -1 then j else 1) k = if x = -1 then phase j k else 1 := by
    split_ifs <;> simp
  simp only [torusHorizontalClosureElement, torusVerticalClosureElement,
    eq_neg_iff_add_eq_zero.symm, ht]
  rw [Finset.prod_comm (f := fun x y ↦ if x = -1 then phase h (a (z.1 (x,y))) else 1)]
  simp [prod_phase, periods]

open Classical in
private theorem site_product (σ : T → Fin d) (z : Bonds n V) :
    (∏ u, site a e (legs z u).1 (legs z u).2.1 (legs z u).2.2.1 (legs z u).2.2.2 (σ u)) =
      if Conserved (a ∘ z.1) (a ∘ z.2) ∧ record e z = σ then 1 else 0 := by
  simp only [site_apply, conserved_iff, funext_iff (f := record e z), record]
  split_ifs with h
  · exact Finset.prod_eq_one fun u _ ↦ ite_eq_left ⟨h.1 u, h.2 u⟩
  · obtain ⟨u, hu⟩ : ∃ u, ¬(divergence a (legs z u) = 0 ∧ e (legs z u) = σ u) :=
      not_forall.mp (by rw [forall_and]; exact h)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

open Classical in
private theorem closure_sum (g h : Cyclic q) (σ : T → Fin d) :
    torusGClosure (bondRep a) (site a e) g h σ =
      ∑ z : Bonds n V, if Conserved (a ∘ z.1) (a ∘ z.2) ∧ record e z = σ then
        phase h (periods (a ∘ z.1) (a ∘ z.2)).2 *
        phase g (periods (a ∘ z.1) (a ∘ z.2)).1 else 0 := by
  have he : torusHorizontalClosure (bondRep a) h = fun u : T ↦
      diagonal (fun v ↦ phase (torusHorizontalClosureElement h u) (a v)) := by
    funext u
    simp only [torusHorizontalClosure, torusHorizontalClosureElement]
    split_ifs <;> simp
  have hv : torusVerticalClosure (bondRep a) g = fun u : T ↦
      diagonal (fun v ↦ phase (torusVerticalClosureElement g u) (a v)) := by
    funext u
    simp only [torusVerticalClosure, torusVerticalClosureElement]
    split_ifs <;> simp
  rw [torusGClosure, he, hv, torusBondNetwork_diagonal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  exact (congrArg₂ (· * ·) (seam_phase a g h (x,y)) (site_product a e σ (x,y))).trans
    (by simp only [mul_ite, mul_one, mul_zero])

/-- The twists superpose the winding vectors with their two character phases. -/
theorem closure_eq_sum (g h : Cyclic q) :
    torusGClosure (width := n) (height := n) (bondRep a) (site a e) g h =
      ∑ p : ZMod q × ZMod q, (phase h p.2 * phase g p.1) • sector a e p := by
  classical
  funext σ
  rw [closure_sum, Finset.sum_apply]
  by_cases hex : ∃ z, Conserved (a ∘ z.1) (a ∘ z.2) ∧ record e z = σ
  · obtain ⟨z, hz, rfl⟩ := hex
    let p := periods (a ∘ z.1) (a ∘ z.2)
    have hp := sector_record a e p z ⟨hz, rfl⟩
    rw [Finset.sum_eq_single z, Finset.sum_eq_single p, ite_eq_left ⟨hz, rfl⟩,
      Pi.smul_apply, hp, smul_eq_mul, mul_one]
    · intro r _ hr
      rw [Pi.smul_apply, (sector_disjoint a e hr _).resolve_right (by rw [hp]; exact one_ne_zero),
        smul_zero]
    · simp
    · intro y _ hy
      exact ite_eq_right fun h ↦ hy (record_injective e h.2)
    · simp
  · rw [Finset.sum_eq_zero (fun z _ ↦ ite_eq_right (not_exists.mp hex z))]
    exact (Finset.sum_eq_zero fun p _ ↦ by
      rw [Pi.smul_apply, sector, ite_eq_right (fun ⟨z, hz, he⟩ ↦ hex ⟨z, hz.1, he⟩),
        smul_zero]).symm


variable [Fact (1 < n)]

/-- The canonical labelled plaquette Hamiltonian with the bare site projector. -/
def parent (n : ℕ) [NeZero n] [Fact (1 < n)] :=
  (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex n n ↦ Fin d)
    torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector (site a e))).hamiltonian

/-- The kernel consists exactly of independent uniform vectors on the `q²`
winding sectors, on every labelled square torus of side at least two. -/
theorem kernel_eq (ha : Function.Surjective a) :
    (toEuclideanLin (parent a e n)).ker = Submodule.span ℂ
      (Set.range (fun p ↦ WithLp.toLp 2 (sector a e p (n := n)))) ∧
    Module.finrank ℂ (toEuclideanLin (parent a e n)).ker = q ^ 2 := by
  let K := (toEuclideanLin (parent a e n)).ker
  let R (p : ZMod q × ZMod q) := WithLp.toLp 2 (sector a e p (n := n))
  obtain ⟨hk, hd⟩ := ker_torusLabelledPlaquetteHamiltonian_of_isSemiRegular
    (w := n) (h := n) (semiRegular a ha) (isGIsometric_site a e).toIsGInjective
    _ (isTorusLabelledPlaquetteParent_projector _)
  have hrank : Module.finrank ℂ K = q ^ 2 := by
    refine hd.trans ?_
    rw [card_commutingPairConjugacyClass_of_commGroup, Nat.card_congr
      (Multiplicative.toAdd (α := ZMod q)), Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨Submodule.eq_of_le_of_finrank_le ?_ ?_, hrank⟩
  · unfold parent
    rw [hk]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    let F := (WithLp.linearEquiv 2 ℂ ((T → Fin d) → ℂ)).symm
    change F (torusGClosure _ _ _ _) ∈ Submodule.span ℂ (Set.range R)
    rw [closure_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · refine (finrank_range_le_card R).trans ?_
    rw [Fintype.card_prod, ZMod.card, hrank, sq]

end TNLean.PEPS.ColouredCurrent
