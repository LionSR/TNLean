/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Exterior
public import TNLean.MPS.AreaLaw.FilteredWires.Separation

/-!
# The two ends of a wire

Absorb the two pins in the bordering exterior cells. This keeps all
unoccupied, unmarked cells equal to the vacuum, including the ones next
to a pin. Extra vacuum cells at a physical endpoint are harmless.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A transfer before specifying its two boundary insertions. -/
structure Block (V E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  incident : Finset V
  active : Finset V → E →L[ℂ] E

namespace Block

variable {Ω : E} {A : Finset V} {x : Block V E}

/-- With no selected incident event this cell is the vacuum. -/
def eval (Ω : E) (x : Block V E) (A : Finset V) : E →L[ℂ] E :=
  if A ∩ x.incident = ∅ then vacuum Ω else x.active (A ∩ x.incident)

/-- Adjoin operators at the two ends of the cell in the marked sum. -/
def cell (Ω : E) (b : Bool) (L R : E →L[ℂ] E) (x : Block V E) : Cell V E where
  incident := x.incident
  marked := b
  op t S := if t then L * x.eval Ω S * R else x.eval Ω S

theorem eval_cell (Ω : E) (b : Bool) (L R : E →L[ℂ] E) (x : Block V E)
    (t : Bool) (A : Finset V) :
    (x.cell Ω b L R).eval Ω t A =
      if t && b then L * x.eval Ω A * R else x.eval Ω A := by
  by_cases h : Disjoint A x.incident <;> cases b <;> cases t <;>
    simp [Cell.eval, Cell.Idle, cell, eval, disjoint_iff_inter_eq_empty] at h ⊢ <;> simp [h]

/-- The ordered list of transfers for the selected events. -/
def transfers (Ω : E) (A : Finset V) (l : List (Block V E)) : List (E →L[ℂ] E) :=
  l.map fun x ↦ x.eval Ω A

theorem word_plain (Ω : E) (t : Bool) (A : Finset V) (l : List (Block V E)) :
    Cell.word Ω t A (l.map (cell Ω false 1 1)) = (transfers Ω A l).prod := by
  simp [Cell.word, transfers, List.map_map, Function.comp_def, eval_cell]

end Block

/-- Left ray, interior and right ray of one wire, in physical order. The
two distinguished cells are the last and first exterior cells. -/
structure Wire (V E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  Ω : E
  unit : ‖Ω‖ = 1
  before : List (Block V E)
  lower : Block V E
  middle : List (Block V E)
  upper : Block V E
  after : List (Block V E)
  marked : Bool

namespace Wire

open Block

variable [CompleteSpace E] (w : Wire V E)

/-- The chosen exterior labels. A wire missing the cut carries identity
projections and introduces no marks. -/
structure Labels (w : Wire V E) where
  left : Pin w.Ω
  right : Pin w.Ω
  off : w.marked = false → left = Pin.trivial w.Ω ∧ right = Pin.trivial w.Ω

/-- No prescribed label. -/
def free : w.Labels := ⟨Pin.trivial _, Pin.trivial _, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The geometric placement of the two marks. -/
def cells (i : w.Labels) : List (Cell V E) :=
  w.before.map (cell w.Ω false 1 1) ++
    [w.lower.cell w.Ω w.marked 1 i.left.select] ++
    w.middle.map (cell w.Ω false 1 1) ++
    [w.upper.cell w.Ω w.marked i.right.select 1] ++
    w.after.map (cell w.Ω false 1 1)

/-- Exterior transfers acting on the incoming bra, listed in adjoint order. -/
def left (A : Finset V) :=
  ((transfers w.Ω A (w.before ++ [w.lower])).map fun X ↦ adjoint X).reverse

/-- Exterior transfers acting on the incoming ket. -/
def right (A : Finset V) := transfers w.Ω A (w.upper :: w.after)

/-- The scalar for a fixed choice of defects and gate summands. -/
def weight (i : w.Labels) (A : Finset V) : ℂ :=
  ⟪i.left.select ((w.left A).prod w.Ω),
    (transfers w.Ω A w.middle).prod (i.right.select ((w.right A).prod w.Ω))⟫_ℂ

variable {w : Wire V E}

theorem reverse_prod_adjoint (l : List (E →L[ℂ] E)) :
    (l.map fun X ↦ adjoint X).reverse.prod = adjoint l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, ih]
    exact (star_mul a l.prod).symm

theorem value_eq_weight (i : w.Labels) (A : Finset V) (t : Bool) :
    Cell.value w.Ω t (w.cells i) A = w.weight (if t then i else w.free) A := by
  have he (l r : List (Cell V E)) : Cell.word w.Ω t A (l ++ r) =
      Cell.word w.Ω t A l * Cell.word w.Ω t A r := by simp [Cell.word]
  have hs (c : Cell V E) : Cell.word w.Ω t A [c] = c.eval w.Ω t A := by simp [Cell.word]
  have hl : (if t && w.marked then i.left.select else 1) =
      (if t then i else w.free).left.select := by
    cases t
    · simp [free]
    · cases h : w.marked <;> simp [h, fun hf ↦ (i.off hf).1]
  have hr : (if t && w.marked then i.right.select else 1) =
      (if t then i else w.free).right.select := by
    cases t
    · simp [free]
    · cases h : w.marked <;> simp [h, fun hf ↦ (i.off hf).2]
  rw [Cell.value, cells, he, he, he, he, hs, hs, word_plain, word_plain, word_plain,
    eval_cell, eval_cell, weight, left, right, reverse_prod_adjoint,
    IsStarProjection.inner_apply_left (Pin.isStarProjection_select _), adjoint_inner_left,
    ← hl, ← hr]
  split <;> simp [transfers, mul_apply_eq_comp]

/-- The hypotheses on an individual word are local steps on its two exterior
rays and ordinary contractions between the two pins. -/
structure Admissible (i : w.Labels) (A : Finset V) : Prop where
  left : ∃ F, Exterior w.Ω F (w.left A) ∧ i.left.far ∈ F
  right : ∃ F, Exterior w.Ω F (w.right A) ∧ i.right.far ∈ F
  middle : ∀ X ∈ transfers w.Ω A w.middle, ‖X‖ ≤ 1

private theorem norm_list_prod_le {l : List (E →L[ℂ] E)}
    (h : ∀ X ∈ l, ‖X‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => exact norm_id_le
  | cons a l ih =>
    rw [List.prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (h _ (List.mem_cons_self ..))).trans (ih fun _ hi ↦ h _ (List.mem_cons_of_mem _ hi)))

/-- The interpolated price of the two labels, before taking the square
root of the full partition sum. -/
def price (i : w.Labels) : ℝ := i.left.prob ^ (1 / 4 : ℝ) * i.right.prob ^ (1 / 4 : ℝ)

omit [DecidableEq V] in
theorem price_nonneg (i : w.Labels) : 0 ≤ price i :=
  mul_nonneg (Real.rpow_nonneg i.left.prob_nonneg _) (Real.rpow_nonneg i.right.prob_nonneg _)

theorem norm_weight_le {i : w.Labels} {A : Finset V} (h : Admissible i A) :
    ‖w.weight i A‖ ≤ price i := by
  obtain ⟨_, hl, hp⟩ := h.left
  obtain ⟨_, hr, hq⟩ := h.right
  refine (norm_inner_le_norm _ _).trans (mul_le_mul (hl.pin_le w.unit _ hp)
    ?_ (norm_nonneg _) (Real.rpow_nonneg i.left.prob_nonneg _))
  exact (le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_list_prod_le h.middle)).trans (hr.pin_le w.unit _ hq))

theorem norm_free_le {i : w.Labels} {A : Finset V} (h : Admissible i A) :
    ‖w.weight w.free A‖ ≤ 1 := by
  obtain ⟨_, hl, _⟩ := h.left
  obtain ⟨_, hr, _⟩ := h.right
  have hnorm (X : E →L[ℂ] E) (hX : ‖X‖ ≤ 1) : ‖X w.Ω‖ ≤ 1 := by
    simpa only [w.unit, mul_one] using (X.le_opNorm w.Ω).trans
      (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  simp only [weight, free, Pin.select_trivial, one_apply_eq_self]
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (hnorm _ (hl.norm_le w.unit))).trans ?_)
  exact (le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_list_prod_le h.middle)).trans (hnorm _ (hr.norm_le w.unit)))

end Wire

end TNLean.MPS.AreaLaw.FilteredWires

end
