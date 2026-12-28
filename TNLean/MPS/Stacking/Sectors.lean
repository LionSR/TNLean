/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Stacking.PhysicalMap

/-!
# Wire rings, their superpositions, and conversion by packing

The wire tensor of bond dimension \(D\) has physical basis the pairs \((a, b)\) of bond labels
and the matrix unit \(|a\rangle\langle b|\) at the letter \((a, b)\); its matrix product vector
on a ring is the product of maximally entangled pairs between neighbouring sites.  A
superposition of wire rings on disjoint alphabets, with sector dimensions \(D_i\), is the
block-diagonal tensor with the wire of dimension \(D_i\) in the block \(i\).

This file proves the sufficient half of the statement that translation-invariant conversion
between such superpositions is bin packing: if the sectors of the target can be distributed
among the sectors of the source so that the dimensions placed in a source sector add up to at
most its dimension, then the source restricts to the target.

## Main definitions

* `MPTensor.matrixUnitTensor` : the tensor with the matrix unit at `(s x, t x)` at the
  letter `x`.
* `MPTensor.wire` : the wire tensor.
* `MPTensor.sectors` : the superposition of wires on disjoint alphabets.

## Main results

* `MPTensor.mpv_matrixUnitTensor`, `MPTensor.mpv_wire`, `MPTensor.mpv_sectors` : the
  coefficient on a ring is one when cyclically neighbouring labels agree and zero otherwise.
* `MPTensor.tiRestricts_sectors_of_assignment` : an assignment of target sectors to source
  sectors within the capacities gives a restriction.
* `MPTensor.tiRestricts_wire_of_le` : a wire restricts to every wire of smaller dimension.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPTensor

variable {α α' β β' : Type*}

/-! ### Tensors of matrix units -/

/-- The tensor whose matrix at the letter `x` is the matrix unit at `(s x, t x)`. -/
def matrixUnitTensor [DecidableEq β] (s t : α → β) : MPTensor α β :=
  fun x ↦ Matrix.single (s x) (t x) 1

@[simp] lemma matrixUnitTensor_apply [DecidableEq β] (s t : α → β) (x : α) :
    matrixUnitTensor s t x = Matrix.single (s x) (t x) 1 := rfl

section

variable [Fintype β] [DecidableEq β]

/-- A nonempty word of matrix units evaluates to the matrix unit from the first row label to
the last column label when consecutive labels agree, and to zero otherwise. -/
theorem evalWord_matrixUnitTensor_ofFn (s t : α → β) :
    ∀ (N : ℕ) (σ : Fin (N + 1) → α),
      Kraus.evalWord (matrixUnitTensor s t) (List.ofFn σ) =
        if ∀ n : Fin N, t (σ n.castSucc) = s (σ n.succ) then
          Matrix.single (s (σ 0)) (t (σ (Fin.last N))) 1 else 0 := by
  intro N
  induction N with
  | zero => intro σ; simp
  | succ N ih =>
    intro σ
    rw [List.ofFn_succ, Kraus.evalWord_cons, ih fun n ↦ σ n.succ]
    by_cases h₀ : t (σ 0) = s (σ 1)
    · by_cases h : ∀ n : Fin N, t (σ n.castSucc.succ) = s (σ n.succ.succ)
      · simp [Fin.forall_fin_succ, h₀, h]
      · simp [Fin.forall_fin_succ, h₀, h]
    · simp [Fin.forall_fin_succ, h₀, Matrix.single_mul_single_of_ne]

/-- The coefficient of a tensor of matrix units on a ring is one when the column label of every
letter is the row label of its cyclic successor, and zero otherwise. -/
theorem mpv_matrixUnitTensor (s t : α → β) {N : ℕ} (σ : Fin (N + 1) → α) :
    mpv (matrixUnitTensor s t) σ = if ∀ n, t (σ n) = s (σ (n + 1)) then 1 else 0 := by
  rw [mpv, coeff, evalWord_matrixUnitTensor_ofFn]
  by_cases h : ∀ n : Fin N, t (σ n.castSucc) = s (σ n.succ)
  · by_cases h' : t (σ (Fin.last N)) = s (σ 0)
    · simp [Fin.forall_fin_succ', h, h']
    · simp [Fin.forall_fin_succ', h, h', Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h')]
  · simp [Fin.forall_fin_succ', h]

/-- A map of alphabets that intertwines the row and column labels of two tensors of matrix
units through an injection of the bond labels is a restriction. -/
theorem tiRestricts_matrixUnitTensor_of_injective [Fintype α] [Fintype β'] [DecidableEq β']
    {s t : α → β} {s' t' : α' → β'} (g : α' → α) {e : β' → β} (he : Function.Injective e)
    (hs : ∀ x, s (g x) = e (s' x)) (ht : ∀ x, t (g x) = e (t' x)) :
    TIRestricts (matrixUnitTensor s t) (matrixUnitTensor s' t') := by
  refine TIRestricts.of_reindexPhysical g fun N hN σ ↦ ?_
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [mpv_reindexPhysical, mpv_matrixUnitTensor, mpv_matrixUnitTensor]
  simp only [hs, ht, he.eq_iff]

end

/-! ### The wire tensor -/

/-- The wire tensor of bond dimension `D`: the matrix unit `|a⟩⟨b|` at the letter `(a, b)`. -/
def wire (D : ℕ) : MPTensor (Fin D × Fin D) (Fin D) :=
  matrixUnitTensor Prod.fst Prod.snd

@[simp] lemma wire_apply (D : ℕ) (a b : Fin D) : wire D (a, b) = Matrix.single a b 1 := rfl

/-- The coefficient of the wire on a ring is one when the second label of every letter is the
first label of its cyclic successor, and zero otherwise. -/
theorem mpv_wire (D : ℕ) {N : ℕ} (σ : Fin (N + 1) → Fin D × Fin D) :
    mpv (wire D) σ = if ∀ n, (σ n).2 = (σ (n + 1)).1 then 1 else 0 :=
  mpv_matrixUnitTensor _ _ σ

/-- A wire restricts to every wire of smaller bond dimension. -/
theorem tiRestricts_wire_of_le {D E : ℕ} (h : E ≤ D) : TIRestricts (wire D) (wire E) :=
  tiRestricts_matrixUnitTensor_of_injective (Prod.map (Fin.castLE h) (Fin.castLE h))
    (Fin.castLE_injective h) (fun _ ↦ rfl) fun _ ↦ rfl

/-! ### Superpositions of wires -/

section Sectors

variable {ι κ : Type*}

/-- The superposition of wire rings with sector dimensions `D i` on disjoint alphabets: the
block-diagonal tensor whose matrix at the letter `(a, b)` of the sector `i` is the matrix unit
`|i, a⟩⟨i, b|`. -/
def sectors [DecidableEq ι] (D : ι → ℕ) :
    MPTensor (Σ i, Fin (D i) × Fin (D i)) (Σ i, Fin (D i)) :=
  matrixUnitTensor (fun x ↦ ⟨x.1, x.2.1⟩) fun x ↦ ⟨x.1, x.2.2⟩

@[simp] lemma sectors_apply [DecidableEq ι] (D : ι → ℕ) (i : ι) (a b : Fin (D i)) :
    sectors D ⟨i, (a, b)⟩ = Matrix.single ⟨i, a⟩ ⟨i, b⟩ 1 := rfl

/-- The coefficient of a superposition of wires on a ring is one when every letter and its
cyclic successor lie in the same sector with matching labels, and zero otherwise. -/
theorem mpv_sectors [Fintype ι] [DecidableEq ι] (D : ι → ℕ) {N : ℕ}
    (σ : Fin (N + 1) → Σ i, Fin (D i) × Fin (D i)) :
    mpv (sectors D) σ =
      if ∀ n, (⟨(σ n).1, (σ n).2.2⟩ : Σ i, Fin (D i)) = ⟨(σ (n + 1)).1, (σ (n + 1)).2.1⟩
      then 1 else 0 :=
  mpv_matrixUnitTensor _ _ σ

/-- A word on which a superposition of wires does not vanish lies in a single sector. -/
theorem fst_eq_of_mpv_sectors_ne_zero [Fintype ι] [DecidableEq ι] (D : ι → ℕ) {N : ℕ}
    {σ : Fin (N + 1) → Σ i, Fin (D i) × Fin (D i)} (h : mpv (sectors D) σ ≠ 0) (n : Fin (N + 1)) :
    (σ n).1 = (σ 0).1 := by
  rw [mpv_sectors] at h
  have h' : ∀ n, (σ n).1 = (σ (n + 1)).1 := fun n ↦
    (Sigma.mk.inj_iff.mp ((ite_ne_right_iff.mp h).1 n)).1
  induction n using Fin.induction with
  | zero => rfl
  | succ n ih => rw [← Fin.coeSucc_eq_succ, ← h', ih]

/-- **Packing gives restriction.**  If the sectors of the target are assigned to sectors of the
source so that the dimensions assigned to a source sector add up to at most its dimension, then
the source superposition of wires restricts to the target superposition. -/
theorem tiRestricts_sectors_of_assignment [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (D : ι → ℕ) (E : κ → ℕ) (f : κ → ι)
    (h : ∀ j, ∑ k with f k = j, E k ≤ D j) : TIRestricts (sectors D) (sectors E) := by
  have hemb : ∀ j, Nonempty ((Σ k : {k // f k = j}, Fin (E k)) ↪ Fin (D j)) := fun j ↦ by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_sigma, Fintype.card_fin]
    have hj := h j
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ] at hj
    simpa using hj
  have emb := fun j ↦ (hemb j).some
  let e : (Σ k, Fin (E k)) → Σ j, Fin (D j) := fun y ↦ ⟨f y.1, emb (f y.1) ⟨⟨y.1, rfl⟩, y.2⟩⟩
  have key : ∀ (k k' : κ) (c : Fin (E k)) (c' : Fin (E k')) (j j' : ι) (hk : f k = j)
      (hk' : f k' = j'),
      (⟨j, emb j ⟨⟨k, hk⟩, c⟩⟩ : Σ j, Fin (D j)) = ⟨j', emb j' ⟨⟨k', hk'⟩, c'⟩⟩ →
        (⟨k, c⟩ : Σ k, Fin (E k)) = ⟨k', c'⟩ := by
    intro k k' c c' j j' hk hk' heq
    obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.mp heq
    have := (emb j).injective (eq_of_heq heq)
    simp only [Sigma.mk.injEq, Subtype.mk.injEq] at this
    obtain ⟨rfl, hc⟩ := this
    simpa using hc
  have he : Function.Injective e := fun y y' hy ↦ key y.1 y'.1 y.2 y'.2 _ _ rfl rfl hy
  exact tiRestricts_matrixUnitTensor_of_injective
    (fun x ↦ ⟨f x.1, (emb (f x.1) ⟨⟨x.1, rfl⟩, x.2.1⟩, emb (f x.1) ⟨⟨x.1, rfl⟩, x.2.2⟩)⟩) he
    (fun _ ↦ rfl) fun _ ↦ rfl

end Sectors

end MPTensor
