/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Motzkin
public import TNLean.MPS.AreaLaw.FilteredWires.Gate

/-!
# Motzkin wires in the physical cut coordinates

The slab coefficient matrix occurs as a submatrix of the actual
coefficient matrix of independent area-weighted wires. Freeze the
spectator columns to horizontal words of amplitude one.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody Real
open scoped Matrix

namespace TNLean.MPS.AreaLaw.FilteredWires.Motzkin

open Gate

variable {W : Type*} [DecidableEq W] {R s q : ℕ}
  (e : Fin q ≃ Letter s)

/-- A physical spin basis may use any enumeration of the letters. -/
def state (L : ℕ) (t : ℝ) : WireSpace L q :=
  WithLp.toLp 2 fun x ↦ amplitude t (List.ofFn (e ∘ x))

private theorem amplitude_flat (t : ℝ) (n : ℕ) :
    amplitude (s := s) t (List.replicate n none) = 1 := by
  have ha : accepts (s := s) (List.replicate n none) [] = true := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, accepts] using ih
  have he : area (s := s) (List.replicate n none) 0 = 0 := by
    clear ha
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, area] using ih
  simp [amplitude, ha, he]

private def letters (x y z : Fin R → Letter s) (i : Fin (3 * R)) : Letter s :=
  (word x y z)[i.val]'(by simp only [word, List.length_append, List.length_ofFn,
    List.length_reverse]; omega)

private theorem read_letters (x y z : Fin R → Letter s) :
    List.ofFn (letters x y z) = word x y z := by
  have he : (word x y z).length = 3 * R := by simp [word]; omega
  exact (List.ofFn_congr he (word x y z).get).symm.trans (List.ofFn_get _)

private theorem letters_inside (x y z y' z' : Fin R → Letter s) (i : Fin (3 * R))
    (hi : i ∈ interval _ R (R + R)) : letters x y z i = letters x y' z' i := by
  rw [mem_interval] at hi
  simp only [letters, word]
  rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
    List.getElem_append_right (as := List.ofFn y') (by rw [List.length_ofFn]; omega),
    List.getElem_append_left (by simp only [List.length_ofFn]; omega),
    List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
  simp

private theorem letters_outside (x y z x' : Fin R → Letter s) (i : Fin (3 * R))
    (hi : i ∉ interval _ R (R + R)) : letters x y z i = letters x' y z i := by
  rw [mem_interval] at hi
  simp only [letters, word]
  by_cases h : i.val < R
  · rw [List.getElem_append_left (by rw [List.length_ofFn]; omega),
      List.getElem_append_left (by rw [List.length_ofFn]; omega)]
  rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
    List.getElem_append_right (as := List.ofFn y) (by rw [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
  simp

variable {F : Finset W} (j : F ≃ Fin (R ^ 2))

private def config (x : Slab R s) (y : Outside R s Unit) (w : W) (i : Fin (3 * R)) : Fin q :=
  e.symm (if h : w ∈ F then
    let k := j ⟨w, h⟩
    letters (x k) (y.1 k) (y.2.1 k) i
    else none)

private def inside (x : Slab R s) : Local q (F ×ˢ interval (3 * R) R (R + R)) :=
  fun p ↦ config e j x (fun _ _ ↦ none, fun _ _ ↦ none, ()) p.val.1 p.val.2

private def outside (y : Outside R s Unit) :
    ComplConfig (fun _ ↦ Fin q) (F ×ˢ interval (3 * R) R (R + R)) :=
  fun p ↦ config e j (fun _ _ ↦ none) y p.val.1 p.val.2

private theorem join (x : Slab R s) (y : Outside R s Unit) :
    wires q (F ×ˢ interval (3 * R) R (R + R)) (inside e j x, outside e j y) =
      config e j x y := by
  funext w i
  change (cutEquiv (fun _ ↦ Fin q) (F ×ˢ interval (3 * R) R (R + R))).symm
    (inside e j x, outside e j y) (w, i) = _
  by_cases hw : w ∈ F
  · by_cases hi : i ∈ interval (3 * R) R (R + R)
    · rw [cutEquiv_symm_apply_mem _ _ (mem_product.mpr ⟨hw, hi⟩)]
      simp only [inside, config, dite_eq_left hw]
      exact congrArg e.symm (letters_inside _ _ _ _ _ _ hi)
    · rw [cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hi (mem_product.mp h).2)]
      simp only [outside, config, dite_eq_left hw]
      exact congrArg e.symm (letters_outside _ _ _ _ _ hi)
  · rw [cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hw (mem_product.mp h).1)]
    simp [outside, config, hw]

variable [Fintype W]

private theorem entry (x : Slab R s) (y : Outside R s Unit) (t : ℝ) :
    regroup (wires q (F ×ˢ interval (3 * R) R (R + R))) (fun _ ↦ state e (3 * R) t)
      (inside e j x, outside e j y) = array R s t (fun _ ↦ 1) (x, y) := by
  simp only [regroup, Function.comp_apply, join, QuantumCircuit.productVector, state,
    WithLp.ofLp_toLp, array, one_mul]
  let f (w : W) := amplitude t (List.ofFn (e ∘ config e j x y w))
  change (∏ w, f w) = _
  rw [← prod_subset (subset_univ F) (f := f) (by
    intro w _ hw
    simp [f, Function.comp_def, config, hw, amplitude_flat])]
  rw [← prod_attach, attach_eq_univ, ← j.prod_comp]
  refine prod_congr rfl fun w _ ↦ ?_
  simp [f, Function.comp_def, config, w.property, read_letters]

/-- The selected submatrix is the entire slab matrix with frozen spectators. -/
theorem rank_physical (hF : F.card = R ^ 2) {t : ℝ} (ht : 0 < t) :
    s ^ (R ^ 3) ≤ schmidtRank (regroup (wires q (F ×ˢ interval (3 * R) R (R + R)))
      fun _ ↦ state e (3 * R) t) := by
  let j : F ≃ Fin (R ^ 2) := Fintype.equivOfCardEq (by simp [hF])
  let A := schmidtCoeffMatrix (regroup (wires q (F ×ˢ interval (3 * R) R (R + R)))
    fun _ ↦ state e (3 * R) t)
  have he : A.submatrix (inside e j) (outside e j) =
      schmidtCoeffMatrix (array R s t (fun _ : Unit ↦ 1)) := by
    ext x y
    exact entry e j x y t
  have hr := rank_submatrix_le_of_finite_width A (inside e j) (outside e j)
  rw [he] at hr
  exact (rank_array R s ht (f := fun _ : Unit ↦ 1) (z := ()) one_ne_zero).trans hr

end TNLean.MPS.AreaLaw.FilteredWires.Motzkin

end
