/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.ExteriorSector
public import TNLean.MPS.AreaLaw.FilteredWires.Tiling

/-!
# Canonical sectors from the physical wire coordinates

The data needed to form the cut are just the two positions and the
identification of which coordinates lie inside the region. All labels,
their multiplicities, projection identities and exterior vectors follow.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires

open Schmidt

variable {V W m n : Type*} [Fintype W] [Fintype m] [Fintype n] [DecidableEq V]
  {L q : ℕ} {w : W → Wire V (WireSpace L q)} {e : m × n ≃ (W → Fin L → Fin q)}
  {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}
  {p : GateExpansion w a e K} {g : ℝ} {M t : ℕ} {j : W}

/-- Site coordinates from inside the region depend only on `x` and all
others depend only on `y`, in the cut basis `(x,y)`. -/
def Coordinates (u : Tiling p g M t j) : Prop :=
  ((w j).marked = true → Across (fun z ↦ e z j) (interval L 0 u.b) (interval L 0 u.c)) ∧
  ((w j).marked = false → ∀ x x' y, e (x, y) j = e (x', y) j)

/-- Label spaces can vary from one wire to another, with singleton spaces
on the wires missing the cut. -/
structure Column (u : Tiling p g M t j) where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  left : I → Pin (w j).Ω
  right : J → Pin (w j).Ω
  lower : ∀ i, (left i).At u.b
  upper : ∀ i, (right i).swap.At u.c
  left_sum : ∑ i, (left i).near (w j).Ω = (w j).Ω
  right_sum : ∑ i, (right i).near (w j).Ω = (w j).Ω
  spectrum : (w j).marked = true → CutSpectrum left ∧ CutSpectrum right
  outside : (w j).marked = false →
    (∀ x y z, e (x, z) j = e (y, z) j) ∧
    Fintype.card I = 1 ∧ Fintype.card J = 1 ∧
    (∀ i, left i = Pin.trivial _) ∧ (∀ i, right i = Pin.trivial _)
  exterior : (w j).marked = true → ∀ i k, ∃ b : n → ℂ,
    ∀ v, ∃ c : m → ℂ, ∀ x y, (left i).near ((right k).near v) (e (x, y) j) = c x * b y

attribute [instance] Column.finI Column.finJ

/-- Prescribe both Schmidt labels on every crossing wire and no labels
elsewhere. -/
def column (u : Tiling p g M t j) (h : Coordinates u) : Column u := by
  cases hm : (w j).marked with
  | false =>
    exact { I := Unit
            J := Unit
            left := fun _ ↦ Pin.trivial _
            right := fun _ ↦ Pin.trivial _
            lower := fun _ ↦ ⟨one_mem _, one_mem _⟩
            upper := fun _ ↦ ⟨one_mem _, one_mem _⟩
            left_sum := by simp [Pin.trivial]
            right_sum := by simp [Pin.trivial]
            spectrum := by simp [hm]
            outside := fun h' ↦ ⟨h.2 h', by simp⟩
            exterior := by simp [hm] }
  | true =>
    have hl := u.middle.le
    have hu := u.after.le
    let D := interval L 0 u.b
    let F := interval L 0 u.c
    have hd : D ⊆ F := fun _ hi ↦ mem_interval.mpr
      ⟨(mem_interval.mp hi).1, (mem_interval.mp hi).2.trans_le hl⟩
    refine { I := In q D
             J := In q F
             left := label (w j).Ω D
             right := fun i ↦ (label (w j).Ω F i).swap
             lower := label_at (w j).Ω u.b
             upper := fun i ↦ label_at (w j).Ω u.c i
             left_sum := sum_label (w j).Ω D
             right_sum := ?_
             spectrum := fun _ ↦ ⟨label_spectrum (w j).Ω u.b (hl.trans hu), ?_⟩
             outside := by simp [hm]
             exterior := fun ht ↦ Schmidt.exterior (w j).Ω (e := fun z ↦ e z j)
               hd (h.1 ht) }
    · refine Eq.trans (sum_congr rfl fun i _ ↦ (label (w j).Ω F i).agree.symm) (sum_label (w j).Ω F)
    · obtain ⟨k, hk, f, hf⟩ := label_spectrum (w j).Ω u.c hu
      refine ⟨k, hk, f, fun i ↦ ?_⟩
      change ‖(label (w j).Ω F i).near (w j).Ω‖ ^ 2 = _
      rw [(label (w j).Ω F i).agree]
      exact hf i

/-- Assemble the column labels in the original physical coordinates. -/
def canonicalCut {u : ∀ j, Tiling p g M t j} (D : ∀ j, Column (u j)) :
    Cut w e (fun j ↦ (D j).I) (fun j ↦ (D j).J) where
  lower j := (D j).left
  upper j := (D j).right
  left_sum j := (D j).left_sum
  right_sum j := (D j).right_sum
  outside j := (D j).outside
  exterior j := (D j).exterior

end TNLean.MPS.AreaLaw.FilteredWires

end
