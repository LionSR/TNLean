/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.LayerProduct
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import TNLean.MPS.Tensor.Words.Basic
import QICLean.Kraus.BlockingTransfer
import Mathlib.Algebra.Ring.Fin

/-!
# Refinement by cycling independent layers

Group the layers into rows of \(p\) identical tensors. At each fine site apply the tensor
to the first layer of each row and rotate every row one step. After \(p\) sites each
layer has been used once and its virtual index has returned. The blocked tensor is
exactly the stacked tensor after permuting its physical labels.

This gives a sufficient condition for the refinement of arXiv:1708.00029, Section 4.1,
without any assumption on normalization, irreducibility or the transfer spectrum.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix

namespace MPSTensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p d D : ℕ}

namespace LayerCycles

variable (e : ι ≃ κ × Fin p) (A : κ → MPSTensor d D) [NeZero p]

omit [Fintype ι] [Fintype κ] in
private def shift (m : Fin p) : Equiv.Perm ι :=
  e.trans ((Equiv.prodCongr (Equiv.refl κ) (Equiv.subRight m)).trans e.symm)

omit [Fintype ι] [Fintype κ] in
private theorem shift_apply (m : Fin p) (i : ι) :
    e (shift e m i) = ((e i).1, (e i).2 - m) :=
  e.apply_symm_apply _

omit [Fintype ι] [Fintype κ] in
private def turn (m : Fin p) : Equiv.Perm (ι → Fin D) :=
  Equiv.arrowCongr (shift e m).symm (Equiv.refl _)

omit [Fintype ι] [Fintype κ] in
private theorem turn_zero : (turn (D := D) e 0 : _ → _) = id := by
  funext x i
  change x (shift e 0 i) = x i
  exact congrArg x (e.injective (by rw [shift_apply, sub_zero]))

omit [Fintype κ] in
private theorem turn_step (Y : ι → Matrix (Fin D) (Fin D) ℂ) (m : Fin p) :
    (piKronecker Y).submatrix id (turn e 1) =
      (piKronecker (Y ∘ shift e m)).submatrix (turn e m) (turn e (m + 1)) := by
  ext x y
  symm
  refine Fintype.prod_equiv (shift e m) _ _ (fun i ↦ ?_)
  have h : shift e (m + 1) i = shift e 1 (shift e m i) := by
    apply e.injective
    rw [shift_apply, shift_apply, shift_apply, sub_add_eq_sub_sub]
  change Y (shift e m i) (x (shift e m i)) (y (shift e (m + 1) i)) =
    Y (shift e m i) (x (shift e m i)) (y (shift e 1 (shift e m i)))
  rw [h]

private noncomputable def step (a : Fin (d ^ Fintype.card κ)) :
    Matrix (ι → Fin D) (ι → Fin D) ℂ :=
  (piKronecker fun i ↦ if (e i).2 = 0 then
    A (e i).1 ((layerEquiv κ d).symm a (e i).1) else 1).submatrix id (turn e 1)

open Fin.NatCast in
private theorem prefix_step [DecidableEq ι] (w : Fin p → Fin (d ^ Fintype.card κ))
    (n : ℕ) (hn : n ≤ p) :
    Kraus.evalWord (step e A) (List.ofFn fun i : Fin n ↦ w (i.castLE hn)) =
      (piKronecker fun i ↦ if (e i).2.val < n then
        A (e i).1 ((layerEquiv κ d).symm (w (e i).2) (e i).1) else 1).submatrix id
          (turn e (n : Fin p)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, Kraus.evalWord_nil, not_lt_zero, ite_false, Nat.cast_zero,
      turn_zero, submatrix_id_id, piKronecker_one]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append, Kraus.evalWord_cons,
      Kraus.evalWord_nil, Matrix.mul_one]
    have hpre : (fun i : Fin n ↦ w (i.castSucc.castLE hn)) =
        fun i ↦ w (i.castLE (Nat.le_of_succ_le hn)) := rfl
    rw [hpre, ih (Nat.le_of_succ_le hn)]
    unfold step
    rw [turn_step _ _ (n : Fin p), submatrix_mul_equiv, piKronecker_mul, Nat.cast_succ]
    congr 2
    funext i
    simp only [Function.comp_apply, shift_apply, sub_eq_zero]
    have hv : (n : Fin p).val = n := Fin.val_cast_of_lt hn
    simp only [Fin.ext_iff, hv]
    by_cases hi : (e i).2.val = n
    · have he : (Fin.last n).castLE hn = (e i).2 := Fin.ext hi.symm
      simp [he, hi]
    · simp [hi, show (e i).2.val < n + 1 ↔ (e i).2.val < n by omega]

/-- Replace a word of \(p\) physical configurations by the configuration of all layers. -/
noncomputable def labels (d : ℕ) :
    (Fin p → Fin (d ^ Fintype.card κ)) ≃ Fin (d ^ Fintype.card ι) where
  toFun w := layerEquiv ι d (fun i ↦ (layerEquiv κ d).symm (w (e i).2) (e i).1)
  invFun x r := layerEquiv κ d (fun k ↦ (layerEquiv ι d).symm x (e.symm (k, r)))
  left_inv w := by ext r; simp
  right_inv x := by simp

/-- The fine tensor applies a letter on the first layer of each row, then rotates the
virtual configurations. It uses one physical index per row. -/
@[no_expose] noncomputable def root :
    MPSTensor (d ^ Fintype.card κ) (D ^ Fintype.card ι) :=
  fun a ↦ reindex (layerEquiv ι D) (layerEquiv ι D) (step e A a)

/-- Matrix elements in the configuration basis. -/
theorem root_apply (a : Fin (d ^ Fintype.card κ)) (x y : ι → Fin D) :
    root e A a (layerEquiv ι D x) (layerEquiv ι D y) =
      ∏ i, (if (e i).2 = 0 then A (e i).1 ((layerEquiv κ d).symm a (e i).1)
        else 1) (x i) (y (e.symm ((e i).1, (e i).2 - 1))) := by
  have he (i : ι) : shift e 1 i = e.symm ((e i).1, (e i).2 - 1) := by
    rw [← shift_apply, Equiv.symm_apply_apply]
  simp only [root, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, step, id_eq,
    piKronecker_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← he]
    rfl

/-- A full cycle returns the virtual indices and uses each physical label exactly once. -/
theorem block_root :
    Kraus.block (root e A) p =
      Kraus.reindexPhysical (labels e d) (layerProduct fun i ↦ A (e i).1) := by
  classical
  funext w
  have h := prefix_step e A w p le_rfl
  simp only [Fin.castLE_refl, Fin.isLt, ite_true, Fin.natCast_self, turn_zero,
    submatrix_id_id] at h
  unfold root
  rw [Kraus.block_apply, evalWord_reindex, h]
  simp only [Kraus.reindexPhysical, layerProduct, labels, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply, layerMatrix]

/-- The transfer map of the fine tensor is a \(p\)-th root. -/
theorem transferMap_root :
    Kraus.mapLM (layerProduct fun i ↦ A (e i).1) = Kraus.mapLM (root e A) ^ p := by
  rw [← Kraus.transferMap_block, block_root, Kraus.transferMap_reindexPhysical_equiv]

end LayerCycles

omit [Fintype κ] in
/-- Stacking \(p\) copies of every layer gives a \(p\)-refinable tensor. The
fine tensor before padding uses \(d^{|\kappa|}\) letters. -/
theorem isPRefinable_layerProduct (hp : 0 < p) (e : ι ≃ κ × Fin p)
    (A : κ → MPSTensor d D) : IsPRefinable (layerProduct fun i ↦ A (e i).1) p := by
  let : NeZero p := ⟨hp.ne'⟩
  let := Fintype.ofInjective (fun k : κ ↦ e.symm (k, 0))
    (fun _ _ h ↦ (Prod.mk.inj (e.symm.injective h)).1)
  refine isPRefinable_of_channel_root_hasKrausRankLE _ hp _
    (LayerCycles.transferMap_root e A) ⟨_, ?_, LayerCycles.root e A, fun X ↦
      Kraus.transferMap_apply _ X⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, pow_mul]
  exact Nat.le_self_pow hp.ne' _

/-- If the multiplicity of each parameter is divisible by \(p\), the stack admits
a \(p\)-refinement. The parameter space itself may be infinite. -/
theorem isPRefinable_layerProduct_of_dvd_fibers {α : Type*} (hp : 0 < p)
    (A : α → MPSTensor d D) (t : ι → α) (h : ∀ u, p ∣ Nat.card {i // t i = u}) :
    IsPRefinable (layerProduct fun i ↦ A (t i)) p := by
  classical
  let f : ι → Set.range t := Set.rangeFactorization t
  have hd (u : Set.range t) : p ∣ Fintype.card {i // f i = u} := by
    let e : {i // f i = u} ≃ {i // t i = u.val} :=
      Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card]
    exact h _
  choose m hm using hd
  let g (u : Set.range t) : {i // f i = u} ≃ Fin (m u) × Fin p :=
    Fintype.equivOfCardEq (by rw [hm, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.mul_comm])
  let e := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight g).trans
    (Equiv.sigmaProdDistrib (fun u ↦ Fin (m u)) (Fin p)).symm)
  exact isPRefinable_layerProduct hp e (fun k ↦ A k.1.val)

end MPSTensor
