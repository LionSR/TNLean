/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeField
public import TNLean.MPS.Examples.PVBS.DickeRigidity

/-!
# Exact interaction range for a unique Dicke ground state

On a ring at nontrivial filling the minimum possible range is the
minority count plus one. Necessity holds for arbitrary Hamiltonians
with the indicated supports. Sufficiency uses one local projector per
window and one weak positive field term per site. In the restricted
frustration-free problem it is the *majority* count plus one.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix Finset ZMod
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {N L k : ℕ} [NeZero N]

/-- All translated length-`L` windows, for an arbitrary cyclic
labelling of the sites. -/
def ringWindows (e : V ≃ ZMod N) (L : ℕ) (x : ZMod N) : Finset V :=
  (range L).image fun i : ℕ ↦ e.symm (x + i)

omit [Fintype V] [NeZero N] in
theorem card_ringWindows (e : V ≃ ZMod N) (hL : L ≤ N) (x : ZMod N) :
    (ringWindows e L x).card = L := by
  rw [ringWindows, card_image_of_injOn, card_range]
  intro a ha b hb he
  have h := congrArg ZMod.val (add_left_cancel (e.symm.injective he))
  rw [val_natCast_of_lt ((mem_range.mp ha).trans_le hL),
    val_natCast_of_lt ((mem_range.mp hb).trans_le hL)] at h
  exact h

omit [Fintype V] in
theorem connects_ringWindows (e : V ≃ ZMod N) (hL : 2 ≤ L) : Connects (ringWindows e L) := by
  intro x y
  have h (m : ℕ) : Relation.ReflTransGen
      (fun a b ↦ ∃ z, a ∈ ringWindows e L z ∧ b ∈ ringWindows e L z)
      x (e.symm (e x + m)) := by
    induction m with
    | zero => simpa only [Nat.cast_zero, add_zero, Equiv.symm_apply_apply] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen
          (fun a b ↦ ∃ z, a ∈ ringWindows e L z ∧ b ∈ ringWindows e L z) x x)
    | succ m ih =>
      refine ih.tail ⟨e x + m, mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩,
        mem_image.mpr ⟨1, mem_range.mpr hL, ?_⟩⟩
      simp [add_assoc]
  simpa using h (e y - e x).val

/-- There is no restriction on the signs, number of terms or
translation symmetry in the necessary range bound. -/
theorem min_lt_range_of_unique {ι : Type*} [Fintype ι] {T : ι → Finset V}
    {Φ : Interaction (fun _ : V ↦ Fin 2) T} {E : ℝ} (e : V ≃ ZMod N)
    (hT : ∀ i, FitsCyclicInterval e (T i) L) (hk : 0 < k) (hkN : k < N)
    (hH : (Φ.hamiltonian - (E : ℂ) • 1).PosSemidef)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k}) :
    min k (N - k) < L := by
  by_contra! h
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  have hu := ring_card_add_one_le_finrank_groundSpace e hT hk hkN (by omega) (by omega)
    hH (by rw [hgs]; exact Submodule.mem_span_singleton_self _)
  rw [hgs, finrank_span_singleton (state_ne_zero V (by omega))] at hu
  omega

/-- **Sharp range threshold.** A unique Dicke ground state is
realizable by positive contractions on cyclic intervals of length at
most `L` exactly when the minority population is strictly below `L`.
The construction gives a positive finite-size spectral gap. -/
theorem exists_unique_ring_groundState_iff (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N) :
    (∃ (ι : Type u) (_ : Fintype ι) (T : ι → Finset V)
        (Φ : Interaction (fun _ : V ↦ Fin 2) T) (E δ : ℝ),
      (∀ i, FitsCyclicInterval e (T i) L) ∧ (∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1) ∧
      0 < δ ∧ IsGapped Φ.hamiltonian E δ ∧
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k}) ↔
    min k (N - k) < L := by
  constructor
  · rintro ⟨ι, hι, T, Φ, E, δ, ht, hp, hd, hg, hs⟩
    have hH := Interaction.posSemidef_hamiltonian (Φ := Φ)
      (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (hp i).1)
    exact min_lt_range_of_unique e ht hk hkN (hg.posSemidef_sub_ground hH.isHermitian hd.le) hs
  intro hL
  let R := min k (N - k) + 1
  have hr : 2 ≤ R := by unfold R; omega
  have hr' : R ≤ N := by unfold R; omega
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  obtain ⟨ε, hε, hε', hg⟩ := exists_isGapped_parentWithField (connects_ringWindows e hr)
    (k := k) (by omega) (fun i ↦ (card_ringWindows e hr' i).le)
    ⟨0, card_ringWindows e hr' 0⟩ (by rw [he]; exact Nat.lt_succ_self _)
  refine ⟨ZMod N ⊕ V, inferInstance, _, parentWithField (ringWindows e R) k ε, _, ε, ?_,
    parentWithField_term_bounds _ _ hε.le hε', hε, hg⟩
  rintro (i | i)
  · exact ⟨i, image_mono _ (range_mono hL)⟩
  · refine ⟨e i, singleton_subset_iff.mpr (mem_image.mpr ⟨0, mem_range.mpr (by omega), ?_⟩)⟩
    simp

/-- **Sharp frustration-free range on the same ring.** Imposing a
one-dimensional common local kernel replaces the minority count by
the majority count. Orthogonal projectors attain the threshold. -/
theorem exists_unique_ring_parent_iff (e : V ≃ ZMod N) (hk : 0 < k) (hkN : k < N) :
    (∃ (T : ZMod N → Finset V) (Φ : Interaction (fun _ : V ↦ Fin 2) T),
      (∀ i, FitsCyclicInterval e (T i) L) ∧ (∀ i, IsStarProjection (Φ.term i)) ∧
      state V k ∈ Φ.zeroSpace ∧ Module.finrank ℂ Φ.zeroSpace = 1) ↔
    max k (N - k) < L := by
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  constructor
  · rintro ⟨T, Φ, hT, _, hψ, hu⟩
    obtain ⟨i, hi⟩ := exists_large_support_of_finrank_zeroSpace_eq_one Φ hk (by omega) hψ hu
    rw [he] at hi
    exact hi.trans_le (hT i).card_le
  intro hL
  let R := max k (N - k) + 1
  have hr : 2 ≤ R := by unfold R; omega
  have hr' : R ≤ N := by unfold R; omega
  refine ⟨ringWindows e R, Interaction.schmidtParent _ (amplitude V k),
    fun i ↦ ⟨i, image_mono _ (range_mono hL)⟩,
    Interaction.isStarProjection_schmidtParent_term _ _,
    Interaction.mem_zeroSpace_schmidtParent _ _, ?_⟩
  exact (finrank_zeroSpace_schmidtParent_eq_one_iff (connects_ringWindows e hr) hk
    (by omega) (fun i ↦ (card_ringWindows e hr' i).le)
    ⟨0, card_ringWindows e hr' 0⟩).mpr (by rw [he]; exact Nat.lt_succ_self _)

end MPSTensor.Dicke
