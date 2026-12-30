/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Leading
import TNLean.MPS.Transfer.Primitivity.Growth.Transient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Saving the common kernel on every cycle

Suppose the alphabet is ordered so that on a fixed subspace `K` each
letter maps into the images of the earlier letters. Then every leading
continuation kills `K` in the observed quotient. On cycles those kernels
propagate without loss, so the sum of the ranks on cycles is at most
`D − dim K`. This gives the length `D² − 1 − (D−2) dim K`.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

open WordLanguage

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable {A : ι → End F V} {N h : ℕ}

/-- A subspace on which all letters are redundant in the ordered
filtration of their images. -/
def Redundant (A : ι → End F V) (K : Submodule F V) : Prop :=
  ∀ a, K.map (A a) ≤ ⨆ b : {b // b < a}, range (A b.val)

/-- The total rank of the observations on a union of cycles leaves
room for the redundant subspace. -/
theorem Redundant.cycle_rank {K : Submodule F V} (hK : Redundant A K)
    (hs : Steady {w | IsPersistentPrefix A w} h (h + 1))
    (a : Head A h → ι) (f : Head A h → Head A h)
    (hf : ∀ i, (f i).val = (i.val ++ [a i]).drop 1)
    (ha : ∀ i, IsPersistentPrefix A (i.val ++ [a i]))
    (ht : ∀ i, Follows (headMap A i.val) (A (a i)) (headMap A (f i).val))
    (s : Finset (Head A h)) (hp : s.image f = s) :
    ∑ i ∈ s, finrank F (range (headMap A i.val)) + finrank F K ≤ finrank F V := by
  let P (i : Head A h) := headMap A i.val
  let g (i : s) : s := ⟨f i.val, Finset.image_subset_iff.mp hp.le i.val i.property⟩
  have hg : Function.Surjective g := by
    intro j
    obtain ⟨i, hi, he'⟩ := Finset.mem_image.mp (hp.ge j.property)
    exact ⟨⟨i, hi⟩, Subtype.ext he'⟩
  let r (i : s) := finrank F (range (P i.val))
  have hr (i : s) : r i = r (g i) :=
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := r) (g := r ∘ g)
      (fun j _ ↦ (ht j.val).rank_le)).mp
      ((Equiv.ofBijective g hg.bijective_of_finite).sum_comp r).symm i (Finset.mem_univ _)
  have hk (j : s) : K ≤ ker (P j.val) := by
    obtain ⟨i, rfl⟩ := hg j
    change K ≤ ker (headMap A (f i.val).val)
    rw [(ht i.val).ker_eq (hr i)]
    have hl : K.map (A (a i.val)) ≤ ker (headMap A i.val.val) := by
      refine (hK _).trans (iSup_le fun b ↦ range_le_ker_iff.mpr ?_)
      exact headMap_comp_of_lt (ha i.val) (by simpa [i.val.property.1] using hs)
        b.property
    rw [ker_comp]
    exact Submodule.map_le_iff_le_comap.mp hl
  let e : s ≃ s := Equiv.ofBijective (g^[h]) (hg.bijective_of_finite.iterate h)
  have heval (n : ℕ) (i : s) : (g^[n] i).val = f^[n] i.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg f ih
  have he' (i : s) : f^[h] (e.symm i).val = i.val :=
    (heval h (e.symm i)).symm.trans (congrArg Subtype.val (e.apply_symm_apply i))
  have hlead (i : s) := leading_head hs a f hf ha ht (e.symm i).val
  rw [← Finset.sum_coe_sort]
  change (∑ i, r i) + finrank F K ≤ _
  rw [← e.symm.sum_comp r]
  refine sum_rank_add_le_of_triangular (fun i : s ↦ P (e.symm i).val)
    (fun i ↦ wordEval A i.val.val) (fun i ↦ ?_) (fun i j hj ↦ ?_) K
    (fun i ↦ hk (e.symm i)) Finset.univ
  · simpa only [he' i] using (hlead i).1
  · exact (hlead i).2 j.val (by rw [he']; exact hj)

/-- At a deterministic position a redundant subspace of dimension `m`
saves `(D−2)m` steps in the quadratic count. -/
theorem Redundant.pow_eq_top {K : Submodule F V} (hK : Redundant A K)
    (hd : 2 ≤ finrank F V) (hN : 0 < N)
    (he : Submodule.span F (Set.range A) ^ N = ⊤) {k : ℕ}
    (hk : (finrank F V - 2) * (finrank F V - finrank F K) +
      2 * finrank F V ≤ k + 1) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  classical
  obtain ⟨h, hf, hp, hs⟩ :=
    exists_steady_heads (by omega) (columns_of_one hN (he.ge Submodule.mem_top))
  let : Fintype (Head A h) := Fintype.ofFinite _
  have hh := card_persistentPrefixes_le A h
  change Nat.card (Head A h) ≤ finrank F V at hh
  rw [Nat.card_eq_fintype_card] at hp
  have hle : h ≤ k := by rw [Nat.card_eq_fintype_card] at hh; omega
  choose a f hg ha ht using exists_head_transition (columns_of_one hN (he.ge Submodule.mem_top)) hs
  have hR (s : Finset (Head A h)) (hps : s.image f = s) :
      ∑ i ∈ s, finrank F (range (headMap A i.val)) ≤ finrank F V - finrank F K :=
    Nat.le_sub_of_add_le (hK.cycle_rank hs a f hg ha ht s hps)
  have hm := sum_rank_headMap_le (Finset.univ : Finset (Head A h))
  rw [← Nat.add_sub_of_le hle]
  refine full_of_heads (h := h) hN he fun i ↦ ?_
  exact full_of_cycle_rank (fun j : Head A h ↦ headMap A j.val)
    (fun j ↦ headMap_ne_zero j.property.2) f (fun j ↦ A (a j))
    (fun j ↦ Submodule.subset_span (Set.mem_range_self (a j))) ht hd hN he _ hR
    Finset.univ (fun _ _ ↦ Finset.mem_univ _) (k - h)
    (by rw [Finset.card_univ]; omega) i (Finset.mem_univ _)

end MPSTensor.WordGrowth
