/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.SectorStorage.Observation

/-!
# The cost of exact storage

Each input phase must fit in an allowed output phase. More generally the
sum of all the multiplicities using a given output cannot exceed its
dimension, even when the observer's simulation may use randomness.

For the unrestricted packing of hybrid memories compare Kuperberg,
arXiv:quant-ph/0203105v3, Section 3.1, p. 4. We derive the assignment
from sector probabilities and allow an arbitrary relation on labels.
An input of dimension zero still has a column in the stochastic matrix
and so also requires an allowed output label.
-/

@[expose] public section

open Matrix

noncomputable section

namespace SectorStorage

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {D : ι → ℕ} {E : κ → ℕ} {allowed : κ → ι → Prop}

omit [Fintype ι] [DecidableEq κ] in
private theorem count (E : κ → ℕ) (f : κ → ι) (i : ι) :
    Fintype.card {x : Index E // f x.1 = i} = ∑ k with f k = i, E k := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : f k = i <;> simp [hk]

/-- A stochastic simulation cannot improve the finite packing bound. -/
theorem Encoding.assignment (W : Encoding D E allowed) :
    ∃ f : κ → ι, (∀ k, allowed k (f k)) ∧ ∀ i, ∑ k with f k = i, E k ≤ D i := by
  classical
  have hp (k : κ) : ∃ i, W.p i k ≠ 0 := by
    by_contra! h
    simpa [h] using W.total k
  choose f hf using hp
  refine ⟨f, fun k ↦ W.support _ k (hf k), fun i ↦ ?_⟩
  have good (x : Index E) (h : f x.1 = i) : (W.p i x.1 : ℂ) ≠ 0 := by
    rw [← h]
    exact Complex.ofReal_ne_zero.mpr (hf _)
  rw [← count]
  calc
    Fintype.card {x : Index E // f x.1 = i} ≤ Fintype.card {x : Index E // (W.p i x.1 : ℂ) ≠ 0} :=
      Fintype.card_le_of_injective (fun x : {x : Index E // f x.1 = i} ↦
        (⟨x.val, good x.val x.property⟩ : {x : Index E // (W.p i x.1 : ℂ) ≠ 0}))
        (fun _ _ h ↦ Subtype.ext <|
          congrArg (fun z : {x : Index E // (W.p i x.1 : ℂ) ≠ 0} ↦ z.val) h)
    _ = (label E (W.p i)).rank := (Matrix.rank_diagonal _).symm
    _ = ((W.V i)ᴴ * W.V i).rank := by rw [W.gram]
    _ ≤ (W.V i).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin (D i)) := Matrix.rank_le_card_height _
    _ = D i := Fintype.card_fin _

private def place (f : κ → ι) (i : ι) (d : ℕ)
    (e : {x : Index E // f x.1 = i} ↪ Fin d) : Matrix (Fin d) (Index E) ℂ :=
  Matrix.of fun y x ↦ if h : f x.1 = i then if e ⟨x, h⟩ = y then 1 else 0 else 0

omit [Fintype ι] [Fintype κ] in
private theorem place_gram (f : κ → ι) (i : ι) (d : ℕ)
    (e : {x : Index E // f x.1 = i} ↪ Fin d) :
    (place f i d e)ᴴ * place f i d e = label E (fun k ↦ if f k = i then 1 else 0) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, place, Matrix.of_apply, label,
    diagonal_apply]
  by_cases hx : f x.1 = i
  · by_cases hy : f y.1 = i
    · by_cases hxy : x = y
      · subst y
        simp [hx]
      · have hne : e ⟨y, hy⟩ ≠ e ⟨x, hx⟩ :=
          fun h ↦ hxy (congrArg Subtype.val (e.injective h.symm))
        simp [hx, hy, hxy, Ne.symm hne]
    · have hne : x ≠ y := by rintro rfl; contradiction
      simp [hx, hy, hne]
  · simp [hx]

/-- A deterministic choice for each label suffices. -/
theorem encoding_of_assignment (f : κ → ι) (ha : ∀ k, allowed k (f k))
    (hf : ∀ i, ∑ k with f k = i, E k ≤ D i) : Nonempty (Encoding D E allowed) := by
  have inj (i : ι) : Nonempty ({x : Index E // f x.1 = i} ↪ Fin (D i)) :=
    Function.Embedding.nonempty_of_card_le (by rw [count, Fintype.card_fin]; exact hf i)
  let e (i : ι) := (inj i).some
  refine ⟨⟨(fun i ↦ place f i (D i) (e i)), (fun i k ↦ if f k = i then 1 else 0), ?_, ?_, ?_, ?_⟩⟩
  · intro i k
    split <;> simp
  · intro k
    simp
  · intro i k
    by_cases h : f k = i
    · rw [← h]
      exact fun _ ↦ ha k
    · simp [h]
  · intro i x
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, place_gram]

/-- Exact, cost-constrained storage is equivalent to an assignment of whole phases. -/
theorem encoding_iff_assignment :
    Nonempty (Encoding D E allowed) ↔
      ∃ f : κ → ι, (∀ k, allowed k (f k)) ∧ ∀ i, ∑ k with f k = i, E k ≤ D i :=
  ⟨fun ⟨W⟩ ↦ W.assignment, fun ⟨f, ha, hf⟩ ↦ encoding_of_assignment f ha hf⟩

end SectorStorage
