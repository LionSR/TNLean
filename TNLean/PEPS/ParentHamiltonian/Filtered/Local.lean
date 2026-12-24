/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Sites.Twirl
public import Mathlib.Data.Finset.NoncommProd

/-!
# Local parent terms for commuting positive filters

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570),
Eqs. (3), (5), (6). The cancellation argument applies to any positive constraints.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

noncomputable section

namespace TNLean.PEPS

variable {V I E : Type*} [Fintype V] [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {S : I → Finset V} {T : E → Finset V}

/-- The positive invertible local factors in Eq. (3). -/
structure CommutingFilters (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (S : I → Finset V) extends Interaction X S where
  /-- Strict positivity includes invertibility. -/
  positive : ∀ i, (term i).PosDef
  /-- Overlapping filters also commute. -/
  commute : ∀ i j, Commute (term i) (term j)

namespace CommutingFilters

variable (Q : CommutingFilters X S)

theorem pairwise_term (s : Finset I) :
    (s : Set I).Pairwise (Function.onFun Commute Q.term) :=
  fun i _ j _ _ ↦ Q.commute i j

/-- Order-independent product over a subfamily. -/
def product (s : Finset I) : Matrix (Config X) (Config X) ℂ :=
  s.noncommProd Q.term (Q.pairwise_term s)

theorem product_unit (s : Finset I) : IsUnit (Q.product s) :=
  s.noncommProd_induction Q.term _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
    fun i _ ↦ (Q.positive i).isUnit

theorem product_hermitian (s : Finset I) : (Q.product s).IsHermitian := by
  induction s using Finset.cons_induction_on with
  | empty => simp [product, Finset.noncommProd_empty, isHermitian_one]
  | cons i s hi ih =>
    have hc : Commute (Q.term i) (Q.product s) :=
      s.noncommProd_commute Q.term _ _ fun j _ ↦ Q.commute i j
    unfold product
    rw [Finset.noncommProd_cons]
    change (Q.term i * Q.product s)ᴴ = _
    rw [conjTranspose_mul, ih.eq, (Q.positive i).isHermitian.eq]
    exact hc.eq.symm

private theorem inverse_commute (i j : I) : Commute (Q.term i)⁻¹ (Q.term j)⁻¹ := by
  let u := (Q.positive i).isUnit.unit
  let v := (Q.positive j).isUnit.unit
  have hc : Commute u.val v.val := Q.commute i j
  simpa only [coe_units_inv, u, v, IsUnit.unit_spec] using hc.units_inv_left.units_inv_right

theorem pairwise_inv (s : Finset I) :
    (s : Set I).Pairwise (Function.onFun Commute (fun i ↦ (Q.term i)⁻¹)) :=
  fun i _ j _ _ ↦ Q.inverse_commute i j

/-- Inverting a subproduct inverts precisely its factors. -/
theorem product_inv (s : Finset I) :
    (Q.product s)⁻¹ = s.noncommProd (fun i ↦ (Q.term i)⁻¹)
      (Q.pairwise_inv s) := by
  induction s using Finset.cons_induction_on with
  | empty => simp [product, Finset.noncommProd_empty]
  | cons i s hi ih =>
    unfold product at *
    rw [Finset.noncommProd_cons', Matrix.mul_inv_rev, Finset.noncommProd_cons, ih]

variable [Fintype I]

/-- Indices whose declared supports meet the constraint. -/
def touching (S : I → Finset V) (t : Finset V) : Finset I :=
  Finset.univ.filter fun i ↦ ¬ Disjoint (S i) t

/-- The enlarged support in Eq. (6). -/
def region (S : I → Finset V) (t : Finset V) : Finset V :=
  t ∪ (touching S t).biUnion S

/-- Inverse of the touching product, equivalently the product of those inverses. -/
def dressing (t : Finset V) := (Q.product (touching S t))⁻¹

theorem dressing_mem (t : Finset V) :
    Q.dressing t ∈ supportedOperators X (region S t) := by
  have hp : Q.product (touching S t) ∈ supportedOperators X (region S t) := by
    refine Finset.noncommProd_induction _ Q.term _ (· ∈ supportedOperators X (region S t))
      (fun _ _ ↦ mul_mem) (one_mem _) fun i hi ↦ ?_
    exact supportedOperators_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem S hi)
      Finset.subset_union_right) (Q.mem i)
  apply mem_supportedOperators_iff_forall_commute.mpr
  intro B hB
  have hc := mem_supportedOperators_iff_forall_commute.mp hp B hB
  let u := (Q.product_unit (touching S t)).unit
  change Commute u.val B at hc
  unfold dressing
  simpa only [coe_units_inv, u, IsUnit.unit_spec] using hc.units_inv_left

/-- Eq. (6) packaged with its derived locality. -/
def parent (P : Interaction X T) : Interaction X (fun e ↦ region S (T e)) where
  term e := Q.dressing (T e) * P.term e * Q.dressing (T e)
  mem e := mul_mem (mul_mem (Q.dressing_mem _)
    (supportedOperators_mono Finset.subset_union_left (P.mem e))) (Q.dressing_mem _)

theorem parent_positive (P : Interaction X T) (hP : ∀ e, (P.term e).PosSemidef) (e : E) :
    ((Q.parent P).term e).PosSemidef := by
  have hd : (Q.dressing (T e)).IsHermitian := (Q.product_hermitian _).inv
  simpa only [parent, hd.eq] using (hP e).conjTranspose_mul_mul_same (Q.dressing (T e))

private theorem cancel_vec {A : Matrix (Config X) (Config X) ℂ} (ha : IsUnit A)
    (x : Config X → ℂ) : A *ᵥ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ (mulVec_injective_iff_isUnit.mpr ha) (h.trans (mulVec_zero A).symm),
   fun h ↦ h ▸ mulVec_zero A⟩

/-- The omitted factors commute with the constraint by disjoint support. -/
theorem parent_term_mulVec_iff (P : Interaction X T) (e : E) (x : Config X → ℂ) :
    (Q.parent P).term e *ᵥ (Q.product Finset.univ *ᵥ x) = 0 ↔ P.term e *ᵥ x = 0 := by
  classical
  let s := touching S (T e)
  have split : Q.product Finset.univ = Q.product s * Q.product sᶜ := by
    rw [← Finset.union_compl s]
    exact Finset.noncommProd_union_of_disjoint disjoint_compl_right _ _
  have hc : Commute (P.term e) (Q.product sᶜ) := by
    refine Finset.noncommProd_commute _ Q.term _ _ fun i hi ↦
      commute_of_mem_supportedOperators_of_disjoint (P.mem e) (Q.mem i) ?_
    exact Disjoint.symm (by simpa [s, touching] using hi)
  change ((Q.product s)⁻¹ * P.term e * (Q.product s)⁻¹) *ᵥ _ = 0 ↔ _
  rw [← mulVec_mulVec, ← mulVec_mulVec, cancel_vec (isUnit_nonsing_inv_iff.mpr
    (Q.product_unit s)), split, mulVec_mulVec x, mulVec_mulVec x,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (Q.product_unit s)),
      hc.eq,
      ← mulVec_mulVec, cancel_vec (Q.product_unit _)]

/-- Eq. (5) has exactly the image under Eq. (3) of the common constraint kernel. -/
theorem parent_kernel [Fintype E] (P : Interaction X T) (hP : ∀ e, (P.term e).PosSemidef)
    (y : Config X → ℂ) :
    (Q.parent P).hamiltonian *ᵥ y = 0 ↔
      ∃ x, (∀ e, P.term e *ᵥ x = 0) ∧ Q.product Finset.univ *ᵥ x = y := by
  rw [Interaction.hamiltonian_mulVec_eq_zero_iff (Q.parent_positive P hP)]
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.mpr (Q.product_unit Finset.univ) y
    exact ⟨x, fun e ↦ (Q.parent_term_mulVec_iff P e x).mp (h e), rfl⟩
  · rintro ⟨x, hx, rfl⟩ e
    exact (Q.parent_term_mulVec_iff P e x).mpr (hx e)

/-- Global inverse congruence has the same kernel. It need not preserve the local support. -/
theorem parent_global_kernel [Fintype E] (P : Interaction X T)
    (hP : ∀ e, (P.term e).PosSemidef) (y : Config X → ℂ) :
    (Q.parent P).hamiltonian *ᵥ y = 0 ↔
      ((Q.product Finset.univ)⁻¹ * P.hamiltonian * (Q.product Finset.univ)⁻¹) *ᵥ y = 0 := by
  have hu := Q.product_unit Finset.univ
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu y
  rw [Interaction.hamiltonian_mulVec_eq_zero_iff (Q.parent_positive P hP),
    ← mulVec_mulVec, ← mulVec_mulVec, cancel_vec (isUnit_nonsing_inv_iff.mpr hu),
    mulVec_mulVec x, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec,
    Interaction.hamiltonian_mulVec_eq_zero_iff hP]
  exact forall_congr' fun e ↦ Q.parent_term_mulVec_iff P e x

end CommutingFilters

end TNLean.PEPS
