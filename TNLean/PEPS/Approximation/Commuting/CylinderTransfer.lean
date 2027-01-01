/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.CylinderLayers
public import TNLean.PEPS.Approximation.Commuting.CylinderTranslation
import QICLean.Algebra.Matrix.MatrixCyclicTracePower

/-!
# A fixed transfer matrix for the trace of a translation

Take two snapshots of the spins on a single block, one before and one between
the two layers. A one-column shift and the strip rotation both use only one
neighbouring snapshot. Thus a translated trace on any number of blocks is a
trace of a power, even when there is only one block.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {k n r : ℕ} [NeZero k] [NeZero n] {Y α ι : Type*}

/-- Read the next column, taking the final one from the next block. -/
def advance (σ τ : ZMod n × Y → α) (p : ZMod n × Y) : α :=
  (if p.1.val + 1 < n then σ else τ) (p.1 + 1, p.2)

/-- Read the first strip from the next block and the remainder from this one. -/
def rotate (r : ℕ) (σ τ : ZMod n × Y → α) (p : ZMod n × Y) : α :=
  if p.1.val < r then τ p else σ p

private theorem shift_block (hn : 2 ≤ n) (σ : Fin k × (ZMod n × Y) → α) (i : Fin k) :
    (fun p ↦ σ (((shift (1 : ZMod (k * n)) Y).viaEmbedding
        (joinSites k n Y).symm.toEmbedding) (i, p))) =
      advance (fun p ↦ σ (i, p)) (fun p ↦ σ (i + 1, p)) := by
  funext ⟨x, y⟩
  have he : ((shift (1 : ZMod (k * n)) Y).viaEmbedding
      (joinSites k n Y).symm.toEmbedding) (i, x, y) =
      (if x.val + 1 < n then i else i + 1, x + 1, y) := by
    have hs := Equiv.Perm.viaEmbedding_apply (shift (1 : ZMod (k * n)) Y)
      (joinSites k n Y).symm.toEmbedding (joinSites k n Y (i, x, y))
    rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hs
    rw [hs, Equiv.symm_apply_eq]
    change (1 + concatenate k n (i, x), y) = _
    rw [add_comm, concatenate_add_one hn]
    rfl
  rw [he]
  unfold advance
  split <;> rfl

variable [Fintype Y] [DecidableEq Y]

private theorem rotate_block (r : ℕ) (σ : Fin k × (ZMod n × Y) → α) (i : Fin k) :
    (fun p ↦ σ (seamCycle k (firstStrip n r Y) (i, p))) =
      rotate r (fun p ↦ σ (i, p)) (fun p ↦ σ (i + 1, p)) := by
  funext p
  simp only [seamCycle_apply, firstStrip, mem_filter, mem_univ, true_and, rotate]
  split <;> rfl

variable [Fintype α] [DecidableEq α] [Fintype ι]

private theorem trace_shift_mul {V : Type*} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (A B : Matrix (V → α) (V → α) ℂ) :
    trace (sitePermOp π * (A * B)) = ∑ σ, ∑ τ, A (σ ∘ π) τ * B τ σ := by
  unfold trace
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  simp only [sitePermOp_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [Matrix.mul_apply]

/-- The trace of a one-column shift restricted to the joint space. -/
noncomputable def character (hr : r ≤ n)
    (P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ) : ℂ :=
  trace (sitePermOp (shift (1 : ZMod n) Y) * joint (ringTests hr P))

/-- Two spin configurations form the transfer index. The entries depend on the
block width and the local tests but not on the number of blocks. -/
noncomputable def shiftTransfer (hr : r ≤ n)
    (P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ) :
    Matrix ((ZMod n × Y → α) × (ZMod n × Y → α))
      ((ZMod n × Y → α) × (ZMod n × Y → α)) ℂ :=
  Matrix.of fun a b ↦
    joint (inside hr P) (advance a.1 b.1) a.2 *
    joint (crossing hr P) (rotate r a.2 b.2) (rotate r a.1 b.1)


omit [NeZero k] in
private theorem copies_id_apply {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix (V → α) (V → α) ℂ) (σ τ : Fin k × V → α) :
    joint (fun i : Fin k ↦ placeAlong (X := fun _ ↦ α) (copySites i) M) σ τ =
      ∏ i : Fin k, M (fun v ↦ σ (i, v)) (fun v ↦ τ (i, v)) :=
  copies_apply (Equiv.refl _) M σ τ

/-- The translated traces for all multiples of one period form a single power sum. -/
theorem character_eq_trace_pow (hr : r ≤ n) {hk : r ≤ k * n} (hn : 2 * r ≤ n) (hn' : 2 ≤ n)
    {P : ι → Matrix (Fin r × Y → α) (Fin r × Y → α) ℂ}
    (h : Compatible (ringTests hk P)) :
    character hk P = trace (shiftTransfer hr P ^ k) := by
  let e := joinSites k n Y
  let M := sitePermOp (shift (1 : ZMod (k * n)) Y) * joint (ringTests hk P)
  have he : character hk P = trace (placeAlong (X := fun _ ↦ α) e.symm.toEmbedding M) := by
    rw [placeAlong_equiv, reindex_apply, trace_submatrix_equiv]
    rfl
  unfold M e at he
  rw [he, placeAlong_mul, placeAlong_sitePermOp, joint_ring_layers hr P hn h,
    trace_shift_mul, trace_pow_eq_sum_cyclic_product, ← Fintype.sum_prod_type']
  let c := (Equiv.curry (Fin k) (ZMod n × Y) α).symm
  let f := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ ZMod n × Y → α)
    (fun _ ↦ ZMod n × Y → α)).trans (c.prodCongr c)
  rw [← f.sum_comp]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [copies_id_apply, copies_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, shift_block hn', rotate_block, shiftTransfer, of_apply]
  rfl


end TNLean.PEPS.CommutingTorus
