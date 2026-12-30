/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.LayerCycles
public import Mathlib.Algebra.Ring.Fin
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# The fine rings of a cyclic refinement

On a ring of length \(N\), each layer connects site \(n\) to site
\(n+p\) modulo \(N\). This formula includes lengths which are not
multiples of the refinement order. The proof eliminates all virtual
indices except those at the active slot.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix MPTensor Finset Fin.NatCast

namespace MPSTensor.LayerCycles

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p N d D : ℕ} [NeZero p] [NeZero N]

local notation "Bond" => Fin (D ^ Fintype.card ι)
local notation "code" => layerEquiv ι D
local notation "Fine" => Fin (d ^ Fintype.card κ)

variable (e : ι ≃ κ × Fin p) (A : κ → MPSTensor d D)

omit [Fintype κ] in
private noncomputable def expand (v : Fin N → κ → Fin D) (n : Fin N) : Bond :=
  code fun i ↦ v (n + ((e i).2.val : Fin N)) (e i).1

omit [Fintype κ] in
private theorem expand_injective : Function.Injective (expand (N := N) (D := D) e) := by
  intro u v h
  funext n j
  have he := (code).injective (congrFun h n)
  simpa using congrFun he (e.symm (j, 0))

private theorem root_entry (a : Fine) (x y : ι → Fin D) :
    root e A a (code x) (code y) =
      ∏ j, ∏ r : Fin p, (if r = 0 then A j ((layerEquiv κ d).symm a j) else 1)
        (x (e.symm (j, r))) (y (e.symm (j, r - 1))) := by
  rw [root_apply, ← e.symm.prod_comp, Fintype.prod_prod_type]
  simp

omit [Fintype ι] [Fintype κ] [NeZero N] in
private theorem one_add_prev (r : Fin p) :
    1 + (r - 1).val = if r = 0 then p else r.val := by
  by_cases hr : r = 0
  · subst r
    have h : (0 : Fin p) - 1 = ((p - 1 : ℕ) : Fin p) := by
      rw [sub_eq_iff_eq_add, show (1 : Fin p) = ((1 : ℕ) : Fin p) from Nat.cast_one.symm,
        ← Nat.cast_add,
        Nat.sub_add_cancel (NeZero.pos p), Fin.natCast_self]
    rw [h, Fin.val_cast_of_lt (Nat.sub_lt (NeZero.pos p) one_pos), ite_eq_left rfl]
    omega
  · rw [ite_eq_right hr, Fin.val_sub_one_of_ne_zero hr]
    have := Fin.val_ne_zero_iff.mpr hr
    omega

private theorem forced (w : Fin N → Fine) (x : Fin N → ι → Fin D)
    (hx : (∏ n, root e A (w n) (code (x n)) (code (x (n + 1)))) ≠ 0)
    (j : κ) (r : Fin p) (n : Fin N) :
    x n (e.symm (j, r)) = x (n + (r.val : Fin N)) (e.symm (j, 0)) := by
  by_cases hr : r = 0
  · simp [hr]
  have h := prod_ne_zero_iff.mp hx n (mem_univ _)
  rw [root_entry] at h
  have he := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp h j (mem_univ _)) r (mem_univ _)
  rw [ite_eq_right hr, Matrix.one_apply] at he
  have hstep : x n (e.symm (j, r)) = x (n + 1) (e.symm (j, r - 1)) := by
    by_contra hn
    exact he (ite_eq_right hn)
  rw [hstep, forced w x hx j (r - 1) (n + 1), add_assoc, ← Nat.cast_one, ← Nat.cast_add,
    one_add_prev, ite_eq_right hr]
termination_by r.val
decreasing_by
  rw [Fin.val_sub_one_of_ne_zero hr]
  have := Fin.val_ne_zero_iff.mpr hr
  omega

/-- On every nonempty ring, the virtual bonds on each row run from \(n\)
to \(n+p\). The ordering of the layers within the stack drops out. -/
theorem mpv_root [DecidableEq κ] (w : Fin N → Fine) :
    mpv (root e A) w = ∑ v : Fin N → κ → Fin D,
      ∏ n, ∏ j, A j ((layerEquiv κ d).symm (w n) j) (v n j) (v (n + (p : Fin N)) j) := by
  rw [mpv_eq, coeff_eq, trace_evalWord_eq_sum_cyclic]
  symm
  refine Fintype.sum_of_injective (expand e) (expand_injective e) _ _ ?_ ?_
  · intro u hu
    by_contra hn
    let x (n) := (code).symm (u n)
    have hx : (∏ n, root e A (w n) (code (x n)) (code (x (n + 1)))) ≠ 0 := by
      simpa only [x, Equiv.apply_symm_apply] using hn
    apply hu
    refine ⟨fun n j ↦ x n (e.symm (j, 0)), ?_⟩
    funext n
    apply (code).symm.injective
    rw [expand, Equiv.symm_apply_apply]
    funext i
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using
      (forced e A w x hx (e i).1 (e i).2 n).symm
  · intro v
    refine prod_congr rfl fun n _ ↦ ?_
    rw [expand, expand, root_entry]
    refine prod_congr rfl fun j _ ↦ ?_
    have hn (r : Fin p) : (1 : Fin N) + ((r - 1).val : Fin N) =
        ((if r = 0 then p else r.val : ℕ) : Fin N) := by
      rw [← Nat.cast_one, ← Nat.cast_add, one_add_prev]
    simp only [Equiv.apply_symm_apply, add_assoc, hn]
    rw [prod_eq_single (0 : Fin p)]
    · simp
    · intro r _ hr
      rw [ite_eq_right hr, ite_eq_right hr, Matrix.one_apply_eq]
    · simp

omit [NeZero N] in
/-- Reordering rows and choosing different virtual slots changes only
the names of the fine physical labels. -/
theorem sameMPV₂Pos_root_of_equiv {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e' : ι' ≃ κ' × Fin p) (A' : κ' → MPSTensor d D)
    (g : κ ≃ κ') (hg : ∀ j, A' (g j) = A j) :
    ∃ f : Fine ≃ Fin (d ^ Fintype.card κ'),
      SameMPV₂Pos (root e A) (Kraus.reindexPhysical f (root e' A')) := by
  classical
  let f := (layerEquiv κ d).symm.trans
    ((Equiv.arrowCongr g (Equiv.refl _)).trans (layerEquiv κ' d))
  refine ⟨f, fun n hn w ↦ ?_⟩
  let : NeZero n := ⟨hn.ne'⟩
  rw [mpv_reindexPhysical, mpv_root, mpv_root]
  let h := Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.arrowCongr g (Equiv.refl (Fin D)))
  refine Fintype.sum_equiv h _ _ fun v ↦ prod_congr rfl fun r _ ↦ ?_
  refine Fintype.prod_equiv g _ _ fun j ↦ ?_
  simp [hg, h, f]

end MPSTensor.LayerCycles
