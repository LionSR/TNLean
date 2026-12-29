/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Continuation

/-!
# A finite-dimensional completion of a cyclic state

Continue the at most \(K\) chosen rows at length \(H=K^2+K\) on their
respective periods. A finite sum accommodates all these spaces at cost
at most \(K^3\). Adjoin the first \(H\) row spaces, at cost at most \(HK\).
Reading letters on the resulting space is homogeneous. Entries at lengths
other than the prescribed one may change.
-/

@[expose] public section

noncomputable section

open Module Submodule
namespace MPSTensor.UniformBoundary

variable {d K N : ℕ}

variable {f : Series d} {k : ℕ}

private def observe (d k N : ℕ) :=
  LinearMap.funLeft ℂ ℂ (fun w : {w : List (Fin d) // k + w.length = N} ↦ w.val)

private def Covers (f : Series d) (k N : ℕ) (U : Submodule ℂ (Series d)) : Prop :=
  (rows f k).map (observe d k N) ≤ U.map (observe d k N)

private theorem covers_chosen (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hr : ∀ i ≤ K ^ 2 + 2 * K, finrank ℂ (rows f i) ≤ K) (N : ℕ) :
    ∃ U : Submodule ℂ (Series d), FiniteDimensional ℂ U ∧ finrank ℂ U ≤ K ^ 3 ∧
      Stable U ∧ Covers f (K ^ 2 + K) N U := by
  let H := K ^ 2 + K
  have h (w : chosen f H) := extends_chosen hc hr w.property (N - H)
  unfold Extends at h
  choose U hU hdim hstable he using h
  have : ∀ w, FiniteDimensional ℂ (U w) := hU
  refine ⟨⨆ w, U w, inferInstance, ?_, stable_sum ?_, ?_⟩
  · rw [show K ^ 3 = K * K ^ 2 by ring]
    exact (finrank_sum_le U hdim).trans
      (Nat.mul_le_mul_right _ ((card_chosen_le _ _).trans (hr _ (by unfold H; omega))))
  · exact fun w a g hg ↦ (le_iSup U w) (hstable w a g hg)
  · unfold Covers
    rw [← span_chosen, map_span]
    refine span_le.mpr ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨g, hg, heq⟩ := he ⟨w, hw⟩
    refine ⟨g, (le_iSup U ⟨w, hw⟩) hg, funext fun v ↦ heq v.val ?_⟩
    have hv := v.property
    unfold H
    omega

private theorem read_mem_rows (a : Fin d) (x : rows f k) :
    readWord [a] x.val ∈ rows f (k + 1) := by
  refine (show rows f k ≤ (rows f (k + 1)).comap (readWord [a]) from span_le.mpr ?_)
    x.property
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_comap, readWord_row]
  exact row_mem_rows _ (by simp [show w.length = k from hw])

private theorem covers_step {U : Submodule ℂ (Series d)} [FiniteDimensional ℂ U]
    (hs : Stable U) (h : Covers f (k + 1) N U) :
    ∃ V : Submodule ℂ (Series d), FiniteDimensional ℂ V ∧
      finrank ℂ V ≤ finrank ℂ U + finrank ℂ (rows f k) ∧ Stable V ∧ Covers f k N V := by
  let O := observe d (k + 1) N
  obtain ⟨L, hL⟩ := lift_linear (O ∘ₗ (rows f (k + 1)).subtype) (O ∘ₗ U.subtype)
    (by rw [LinearMap.range_comp, LinearMap.range_comp, range_subtype, range_subtype]; exact h)
  let A (a : Fin d) := (readWord [a]).restrict (p := rows f k) (q := rows f (k + 1))
    (fun x hx ↦ read_mem_rows a ⟨x, hx⟩)
  let T : rows f k →ₗ[ℂ] Series d := LinearMap.pi fun w ↦ match w with
    | [] => LinearMap.proj [] ∘ₗ (rows f k).subtype
    | a :: v => LinearMap.proj v ∘ₗ U.subtype ∘ₗ L ∘ₗ A a
  refine ⟨U ⊔ LinearMap.range T, inferInstance,
    (finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left (LinearMap.finrank_range_le T) _), ?_, ?_⟩
  · intro a g hg
    obtain ⟨x, hx, _, ⟨y, rfl⟩, rfl⟩ := mem_sup.mp hg
    rw [map_add]
    exact mem_sup_left (U.add_mem (hs _ _ hx)
      (show readWord [a] (T y) ∈ U from (L (A a y)).property))
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨T ⟨g, hg⟩, mem_sup_right (LinearMap.mem_range_self _ _), ?_⟩
    funext ⟨w, hw⟩
    cases w with
    | nil => rfl
    | cons a w =>
      rw [List.length_cons] at hw
      exact congrFun (hL (A a ⟨g, hg⟩)) ⟨w, by omega⟩

private theorem extends_of_covers {U : Submodule ℂ (Series d)} [FiniteDimensional ℂ U]
    (hs : Stable U) (h : Covers f k N U) (hr : ∀ i < k, finrank ℂ (rows f i) ≤ K) :
    Extends f N (finrank ℂ U + k * K) := by
  induction k generalizing U with
  | zero =>
    obtain ⟨g, hg, he⟩ := h (mem_map_of_mem (row_mem_rows f (w := []) rfl))
    exact ⟨U, inferInstance, by simp, hs, g, hg, fun w hw ↦ congrFun he ⟨w, by simp [hw]⟩⟩
  | succ k ih =>
    obtain ⟨V, hV, hv, hsV, hcV⟩ := covers_step hs h
    obtain ⟨W, hW, hw, he⟩ := ih hsV hcV (fun i hi ↦ hr i (by omega))
    have := hr k (by omega)
    exact ⟨W, hW, by rw [Nat.succ_mul]; omega, he⟩

/-- A cyclic function with the first \(K^2+2K\) row dimensions bounded by \(K\)
admits a homogeneous realization with a free boundary at any prescribed length.
The dimension bound is independent of the length and the alphabet size. -/
theorem exists_extension (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hr : ∀ i ≤ K ^ 2 + 2 * K, finrank ℂ (rows f i) ≤ K) (N : ℕ) :
    Extends f N (2 * K ^ 3 + K ^ 2) := by
  obtain ⟨U, hU, hdim, hs, h⟩ := covers_chosen hc hr N
  obtain ⟨V, hV, hv, he⟩ := extends_of_covers hs h (fun i hi ↦ hr i (by omega))
  refine ⟨V, hV, hv.trans ?_, he⟩
  calc
    _ ≤ K ^ 3 + (K ^ 2 + K) * K := Nat.add_le_add_right hdim _
    _ = _ := by ring

end MPSTensor.UniformBoundary
