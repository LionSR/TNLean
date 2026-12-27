/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Gate
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.Analysis.Norm.PiKroneckerNorm

/-!
# Collecting physical gate factors by cell

Products can be compared site by site. Exactly one cell contains a
given site, and that cell sees every alternative acting there. The
order at that site is the original order of gates. Illegal selections
vanish in a cell seeing all the alternatives of a conflicting gate.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody ContinuousLinearMap
open scoped Matrix Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.FilteredWires.Gate

variable {L q : ℕ} {V : Type*} [DecidableEq V]

/-- Site operators on one wire. -/
abbrev Factors (L q : ℕ) := Fin L → Matrix (Fin q) (Fin q) ℂ

/-- Multiply tensor factors along the wire. -/
def along (F : Factors L q) : WireOp L q :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q))
    (piKronecker (ι := fun _ ↦ Fin q) (κ := fun _ ↦ Fin q) F)

private theorem prod_along {ι : Type*} (l : List ι) (F : ι → Factors L q) :
    (l.map fun x ↦ along (F x)).prod = along (fun i ↦ (l.map fun x ↦ F x i).prod) := by
  induction l with
  | nil => simp [along]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [along, List.map_cons, List.prod_cons, ← map_mul, piKronecker_mul]

/-- Retain only the site factors visible to a cell. -/
def collect (s : List (Finset V)) (F : V → Factors L q) (H A : Finset V) (I : Finset (Fin L)) :
    Factors L q := fun i ↦ if i ∈ I then
      (s.map fun S ↦ choice (fun x ↦ F x i) (A ∩ S ∩ H)).prod else 1

variable {s : List (Finset V)} {F : V → Factors L q} {H A : Finset V} {I : Finset (Fin L)}

theorem collect_mem : along (collect s F H A I) ∈ sites q I := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
  change e.symm (e _) ∈ supportedOperators (fun _ ↦ Fin q) I
  rw [StarAlgEquiv.symm_apply_apply]
  exact piKronecker_mem_supportedOperators fun i hi ↦ by simp [collect, hi]

theorem norm_collect_le (hf : ∀ S ∈ s, ∀ x ∈ S, ∀ i, ‖F x i‖ ≤ 1) :
    ‖along (collect s F H A I)‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact norm_id_le
  rw [along, l2_opNorm_toEuclideanCLM]
  refine l2_opNorm_piKronecker_le_one fun i ↦ ?_
  rw [collect]
  split
  · apply l2_opNorm_list_prod_le_one
    intro X hx
    obtain ⟨S, hs, rfl⟩ := List.mem_map.mp hx
    rw [choice]
    split
    · exact h1
    split
    · rename_i h
      obtain ⟨x, hx⟩ := card_eq_one.mp h
      rw [hx, sum_singleton]
      have hmem : x ∈ A ∩ S ∩ H := by simp [hx]
      exact hf _ hs _ (mem_inter.mp (mem_inter.mp hmem).1).2 _
    · simp
  · exact h1

private theorem only_cell {ι M : Type*} [Monoid M] (l : List ι) (p : ι → Bool)
    (f : ι → M) (z : M) (h : l.countP p = 1)
    (he : ∀ y ∈ l, f y = if p y then z else 1) : (l.map f).prod = z := by
  have hp : (l.map f).prod = z ^ l.countP p := by
    clear h
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, he _ (List.mem_cons_self ..), List.countP_cons,
        ih (fun y hy ↦ he _ (List.mem_cons_of_mem _ hy))]
      split <;> simp [pow_succ']
  rw [hp, h, pow_one]

variable {B : Type*} {bs : List B} {support : B → Finset (Fin L)} {incident : B → Finset V}

/-- All legal selections group exactly, by comparing the ordered factors at
each site independently. -/
theorem collected_product (hc : ∀ i, bs.countP (fun b ↦ decide (i ∈ support b)) = 1)
    (hm : ∀ b ∈ bs, ∀ i ∈ support b, ∀ x ∈ events s, x ∉ incident b → F x i = 1)
    (ha : ∀ S ∈ s, (A ∩ S).card ≤ 1) :
    (bs.map fun b ↦ along (collect s F (incident b) A (support b))).prod =
      (s.map fun S ↦ choice (fun x ↦ along (F x)) (A ∩ S)).prod := by
  let G (S : Finset V) : Factors L q := fun i ↦ choice (fun x ↦ F x i) (A ∩ S)
  have he : (s.map fun S ↦ choice (fun x ↦ along (F x)) (A ∩ S)) =
      s.map fun S ↦ along (G S) := by
    refine List.map_congr_left fun S hs ↦ ?_
    rcases (A ∩ S).eq_empty_or_nonempty with h | h
    · simp [choice, G, h, along]
    obtain ⟨x, hx⟩ := card_eq_one.mp ((ha S hs).antisymm (card_pos.mpr h))
    simp [choice, G, hx]
  rw [he, prod_along, prod_along]
  congr 1
  funext i
  refine only_cell _ _ _ _ (hc i) ?_
  intro b hb
  simp only [collect, decide_eq_true_eq]
  split
  · rename_i hi
    congr 1
    refine List.map_congr_left fun S hs ↦ ?_
    rcases (A ∩ S).eq_empty_or_nonempty with h | h
    · simp [choice, G, h]
    obtain ⟨x, hx⟩ := card_eq_one.mp ((ha S hs).antisymm (card_pos.mpr h))
    have hxS : x ∈ A ∩ S := by simp [hx]
    have hx' : x ∈ events s :=
      mem_biUnion.mpr ⟨S, List.mem_toFinset.mpr hs, (mem_inter.mp hxS).2⟩
    by_cases hn : x ∈ incident b
    · simp [G, choice, hx, hn]
    · simp [G, choice, hx, hn, hm b hb i hi x hx' hn]
  · rfl

theorem collected_zero {S : Finset V} (hs : S ∈ s) (h : 1 < (A ∩ S).card)
    (hh : S ⊆ H) (hi : I.Nonempty) :
    along (collect s F H A I) = 0 := by
  obtain ⟨i, hi⟩ := hi
  unfold along
  rw [(piKronecker_eq_zero_iff _).mpr ⟨i, ?_⟩, map_zero]
  rw [collect, ite_eq_left hi]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨S, hs, ?_⟩)
  rw [inter_assoc, inter_eq_left.mpr hh]
  simp [choice, (card_pos.mp (by omega : 0 < (A ∩ S).card)).ne_empty, h.ne']

end TNLean.MPS.AreaLaw.FilteredWires.Gate

end
