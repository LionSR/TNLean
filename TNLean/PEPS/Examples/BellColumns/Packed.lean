/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Records
import QICLean.Algebra.Matrix.MatrixAux

/-!
# One amplitude per colour record

At a downward move the zero-energy amplitude doubles. A nonzero maximum
on any record must therefore have all its particles packed against the
bottom. Apply this to the two by two minors of two solutions to get rank
at most one in each record without choosing an ordering of the moves.
-/

@[expose] public section

open Finset Matrix WordRecord
open scoped ComplexOrder

namespace BellColumns

variable {I : Type} {n : ℕ}

private def raw (x : Fin (n + 1) → Spin) :=
  (List.ofFn fun k ↦ letter (x k)).filterMap id

private theorem mem_raw {x : Fin (n + 1) → Spin} {a} :
    a ∈ raw x ↔ ∃ k, x k ≠ hole ∧ a = (x k, true) := by
  constructor
  · intro ha
    obtain ⟨s, hm, hs⟩ := List.mem_filterMap.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
    change letter (x k) = some a at hs
    unfold letter at hs
    split at hs
    · contradiction
    next h => exact ⟨k, h, (Option.some.inj hs).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact List.mem_filterMap.mpr
      ⟨letter (x k), List.mem_ofFn.mpr ⟨k, rfl⟩, by simp [letter, hk]⟩

private theorem raw_reduced (x : Fin (n + 1) → Spin) : FreeGroup.IsReduced (raw x) := by
  have hp (a) (ha : a ∈ raw x) : a.2 = true := by
    obtain ⟨_, _, rfl⟩ := mem_raw.mp ha
    rfl
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b l r h _
  exact (hp a (by rw [h]; simp)).trans (hp b (by rw [h]; simp)).symm

private theorem allowed_raw (x : Fin (n + 1) → Spin) :
    (∀ k, allowed (x k)) ↔ ∀ a ∈ raw x, allowed a.1 := by
  constructor
  · intro h a ha
    obtain ⟨k, _, rfl⟩ := mem_raw.mp ha
    exact h k
  · intro h k
    by_cases hk : x k = hole
    · exact hk.symm ▸ allowed_hole
    exact h (x k, true) (mem_raw.mpr ⟨k, hk, rfl⟩)

private theorem raw_eq {x y : Board I n} (h : record x = record y) (i : I) :
    raw (fun k ↦ x (i, k)) = raw (fun k ↦ y (i, k)) := by
  have he := congrFun h i
  change FreeGroup.reduce (raw _) = FreeGroup.reduce (raw _) at he
  rwa [(raw_reduced _).reduce_eq, (raw_reduced _).reduce_eq] at he

/-- Legality is constant on the entire record, hence is preserved by every hop. -/
theorem allowed_iff_of_record_eq {x y : Board I n} (h : record x = record y) :
    (∀ a, allowed (x a)) ↔ ∀ a, allowed (y a) := by
  rw [Prod.forall, Prod.forall]
  refine forall_congr' fun i ↦ ?_
  rw [allowed_raw, allowed_raw, raw_eq h i]

/-- No particle can be lowered into a vacant rung. -/
def Packed (x : Fin (n + 1) → Spin) : Prop :=
  ∀ k : Fin n, x k.castSucc = hole → x k.succ = hole

private theorem packed_head (x : Fin (n + 1) → Spin) (hx : Packed x) :
    ((raw x).head?.map Prod.fst).getD hole = x 0 := by
  by_cases h : x 0 = hole
  · have he : x = fun _ ↦ hole := by
      funext k
      induction k using Fin.induction with
      | zero => exact h
      | succ k ih => exact hx k ih
    rw [he]
    have hr : raw (n := n) (fun _ ↦ hole) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      simp [mem_raw]
    simp [hr]
  · simp [raw, List.ofFn_succ, letter, h]

private theorem packed_inj (x y : Fin (n + 1) → Spin)
    (hx : Packed x) (hy : Packed y) (h : raw x = raw y) : x = y := by
  have he : x 0 = y 0 := by rw [← packed_head x hx, ← packed_head y hy, h]
  induction n with
  | zero => exact funext fun k ↦ by rw [show k = 0 by omega, he]
  | succ n ih =>
    have ht : raw (fun k : Fin (n + 1) ↦ x k.succ) = raw (fun k ↦ y k.succ) := by
      unfold raw at h ⊢
      rw [List.ofFn_succ, List.ofFn_succ (f := fun k ↦ letter (y k)), he] at h
      cases e : letter (y 0) <;> simpa only [e, List.filterMap_cons, id_eq, List.cons.injEq,
        true_and] using h
    have hx' : Packed (fun k : Fin (n + 1) ↦ x k.succ) := fun k ↦ hx k.succ
    have hy' : Packed (fun k : Fin (n + 1) ↦ y k.succ) := fun k ↦ hy k.succ
    funext k
    cases k using Fin.cases with
    | zero => exact he
    | succ k =>
      apply congrFun (ih _ _ hx' hy' ht _) k
      rw [← packed_head _ hx', ← packed_head _ hy', ht]

/-- Packed colour words determine every rung, including the positions of the holes. -/
theorem eq_of_packed_of_record_eq {x y : Board I n}
    (hx : ∀ i, Packed fun k ↦ x (i, k)) (hy : ∀ i, Packed fun k ↦ y (i, k))
    (h : record x = record y) : x = y := by
  funext ⟨i, k⟩
  exact congrFun (packed_inj _ _ (hx i) (hy i) (raw_eq h i)) k

variable [Fintype I] [DecidableEq I]

private theorem link_zero {v : Board I n → ℂ} (hv : bulk I n *ᵥ v = 0) (i : I) (k : Fin n) :
    link i k *ᵥ v = 0 := by
  rw [bulk, add_comm (∑ a, guardTerm a)] at hv
  have h := (posSemidef_sum _ fun _ _ ↦ posSemidef_sum _ fun _ _ ↦
    hop_posSemidef _ _ _).mulVec_eq_zero_left (posSemidef_sum _ fun _ _ ↦ guardTerm_pos _) v hv
  have hi := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero
    (fun _ ↦ posSemidef_sum _ fun _ _ ↦ hop_posSemidef _ _ _) h i
  exact PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero (fun _ ↦ hop_posSemidef _ _ _) hi k

/-- A lowerable particle has a destination in its own record. Every zero
mode has twice the amplitude at that destination. -/
theorem exists_lowering (x : Board I n) (i : I) (k : Fin n)
    (h : x (i, k.castSucc) = hole) (h' : x (i, k.succ) ≠ hole) :
    ∃ y, record y = record x ∧ ∀ v : Board I n → ℂ, bulk I n *ᵥ v = 0 → v y = 2 * v x := by
  let y := x ∘ Equiv.swap (i, k.castSucc) (i, k.succ)
  have hn : y ≠ x := by
    intro he
    have hc := congrFun he (i, k.castSucc)
    simp [y, h, h'] at hc
  refine ⟨y, funext (record_eq_of_link_ne_zero (i := i) (k := k) ?_), ?_⟩
  · rw [link, hop_apply, ite_eq_left ⟨h, h'⟩, ite_eq_right hn, ite_eq_left (rfl : y = _)]
    norm_num
  · intro v hv
    have hz := congrFun (link_zero hv i k) x
    have he : (link i k *ᵥ v) x = 4 * v x - 2 * v y := by
      have hh : (link i k).IsHermitian := (hop_posSemidef _ _ _).isHermitian
      conv_lhs => rw [← hh.eq]
      simp [mulVec, dotProduct, conjTranspose_apply, link, hop_apply, h, h',
        sub_mul, ite_mul, sum_sub_distrib, y]
    rw [he, Pi.zero_apply] at hz
    linear_combination (norm := ring) -hz / 2

/-- Two solutions of the regional hopping equations have proportional
rows in each colour record, including records on which one vanishes. -/
theorem minor_eq_zero {v w : Board I n → ℂ} (hv : bulk I n *ᵥ v = 0)
    (hw : bulk I n *ᵥ w = 0) {x y : Board I n} (he : record x = record y) :
    v x * w y = w x * v y := by
  let d (p : Board I n × Board I n) := ‖v p.1 * w p.2 - w p.1 * v p.2‖
  let S := univ.filter fun p : Board I n × Board I n ↦ record p.1 = record p.2
  have hin (a b : Board I n) (h : record a = record b) : (a, b) ∈ S :=
    mem_filter.mpr ⟨mem_univ _, h⟩
  obtain ⟨⟨a, b⟩, hab, hm⟩ := S.exists_max_image d ⟨_, hin x y he⟩
  have hr : record a = record b := (mem_filter.mp hab).2
  by_contra hne
  have hd : 0 < d (a, b) := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (hm _ (hin x y he))
  have flip (p q) : d (p, q) = d (q, p) := by
    simp only [d, mul_comm (v p), mul_comm (w p), norm_sub_rev]
  have pack (p q : Board I n) (hp : record p = record q) (heq : d (p, q) = d (a, b)) (i : I) :
      Packed (fun k ↦ p (i, k)) := by
    intro k hk
    by_contra hk'
    obtain ⟨t, ht, he'⟩ := exists_lowering p i k hk hk'
    have ht' : d (t, q) = 2 * d (p, q) := by
      simp only [d, he' v hv, he' w hw, mul_assoc, ← mul_sub, norm_mul, Complex.norm_ofNat]
    have hh := hm _ (hin t q (ht.trans hp))
    rw [ht', heq] at hh
    linarith
  have heq := eq_of_packed_of_record_eq (pack a b hr rfl) (pack b a hr.symm (flip b a)) hr
  simp [d, heq, mul_comm] at hd

end BellColumns
