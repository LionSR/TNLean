/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Stacking.Sectors
public import TNLean.Spectrum.BinPacking.Basic

/-!
# Bin packing of sector profiles gives restriction of superpositions of wires

The bin-packing preorder `BinPacking.Packs` compares the multisets of sector dimensions of two
superpositions of wire rings.  A packing of the profile of the target into the profile of the
source yields an assignment of target sectors to source sectors within the capacities, and
hence a translation-invariant restriction of the source to the target.

## Main results

* `BinPacking.Packs.exists_assignment` : a packing of indexed profiles is realized by an
  assignment of the items to the bins.
* `MPTensor.tiRestricts_sectors_of_packs` : if the profile of `E` packs into the profile of `D`,
  then the superposition of wires with dimensions `D` restricts to the one with dimensions `E`.
-/

@[expose] public section

open scoped BigOperators

namespace BinPacking

variable {ι κ : Type*}

/-- A packing of the items indexed by a finite set `t` into the bins indexed by a finite set
`s` is realized by a partial assignment that sends every item of `t` to a bin of `s` within the
capacities. -/
theorem Packs.exists_partial_assignment [DecidableEq ι] (D : ι → ℕ+)
    (E : κ → ℕ+) (s : Finset ι) :
    ∀ t : Finset κ, Packs (s.val.map D) (t.val.map E) →
      ∃ f : κ → Option ι, (∀ k ∈ t, ∃ j ∈ s, f k = some j) ∧
        ∀ j ∈ s, ∑ k ∈ t with f k = some j, (E k : ℕ) ≤ D j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t h
    have ht : t = ∅ := by simpa [packs_zero_left_iff] using h
    exact ⟨fun _ ↦ none, by simp [ht], by simp⟩
  | insert a s ha ih =>
    intro t h
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, packs_cons_iff] at h
    obtain ⟨c₁, c₂, hc, hw, hp⟩ := h
    obtain ⟨g₁, g₂, hg, rfl, rfl⟩ := exists_add_of_map_eq_add hc
    have hnd : (g₁ + g₂).Nodup := hg ▸ t.nodup
    obtain ⟨hnd₁, hnd₂, hdisj⟩ := Multiset.nodup_add.mp hnd
    have hdisj : ∀ k ∈ g₁, k ∉ g₂ := fun k ↦ Multiset.disjoint_left.mp hdisj
    have ht : ∀ k, k ∈ t ↔ k ∈ g₁ ∨ k ∈ g₂ := fun k ↦ by
      rw [← Finset.mem_val, hg, Multiset.mem_add]
    obtain ⟨f₂, hf₂, hsum⟩ := ih ⟨g₂, hnd₂⟩ hp
    refine ⟨fun k ↦ if k ∈ g₁ then some a else f₂ k, fun k hk ↦ ?_, fun j hj ↦ ?_⟩
    · rcases (ht k).mp hk with h₁ | h₂
      · exact ⟨a, Finset.mem_insert_self _ _, ite_eq_left h₁⟩
      · obtain ⟨j, hj, hfj⟩ := hf₂ k h₂
        exact ⟨j, Finset.mem_insert_of_mem hj, (ite_eq_right fun h₁ ↦ hdisj k h₁ h₂).trans hfj⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · have hfilter : (t.filter fun k ↦ (if k ∈ g₁ then some j else f₂ k) = some j) =
            ⟨g₁, hnd₁⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_mk, ht]
          refine ⟨fun ⟨hk, hfk⟩ ↦ ?_, fun h₁ ↦ ⟨Or.inl h₁, ite_eq_left h₁⟩⟩
          by_contra h₁
          obtain ⟨j', hj', hfj'⟩ := hf₂ k (hk.resolve_left h₁)
          rw [ite_eq_right h₁, hfj'] at hfk
          exact ha (Option.some.inj hfk ▸ hj')
        rw [hfilter]
        simpa [weight_apply, Finset.sum] using hw
      · have hja : a ≠ j := fun h ↦ ha (h ▸ hj)
        have hfilter : (t.filter fun k ↦ (if k ∈ g₁ then some a else f₂ k) = some j) =
            (⟨g₂, hnd₂⟩ : Finset κ).filter fun k ↦ f₂ k = some j := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_mk, ht]
          refine ⟨fun ⟨hk, hfk⟩ ↦ ?_, fun ⟨h₂, hfk⟩ ↦ ⟨Or.inr h₂, ?_⟩⟩
          · by_cases h₁ : k ∈ g₁
            · rw [ite_eq_left h₁] at hfk
              exact absurd (Option.some.inj hfk) hja
            · rw [ite_eq_right h₁] at hfk
              exact ⟨hk.resolve_left h₁, hfk⟩
          · rw [ite_eq_right fun h₁ ↦ hdisj k h₁ h₂, hfk]
        rw [hfilter]
        exact hsum j hj

/-- A packing of a profile indexed by `κ` into a profile indexed by `ι` is realized by an
assignment of the items to the bins: the sizes of the items sent to a bin add up to at most its
capacity. -/
theorem Packs.exists_assignment [Fintype ι] [DecidableEq ι] [Fintype κ] {D : ι → ℕ+}
    {E : κ → ℕ+} (h : Packs (Finset.univ.val.map D) (Finset.univ.val.map E)) :
    ∃ f : κ → ι, ∀ j, ∑ k with f k = j, (E k : ℕ) ≤ D j := by
  classical
  obtain ⟨f, hf, hsum⟩ := Packs.exists_partial_assignment D E Finset.univ Finset.univ h
  have hf' : ∀ k, ∃ j, f k = some j := fun k ↦
    let ⟨j, _, hj⟩ := hf k (Finset.mem_univ k)
    ⟨j, hj⟩
  choose f' hf' using hf'
  refine ⟨f', fun j ↦ ?_⟩
  have hfilter : (Finset.univ.filter fun k ↦ f' k = j) =
      Finset.univ.filter fun k ↦ f k = some j := by
    ext k
    simp [hf']
  rw [hfilter]
  exact hsum j (Finset.mem_univ j)

end BinPacking

namespace MPTensor

variable {ι κ : Type*}

/-- **Bin packing gives restriction.**  If the profile of sector dimensions `E` packs into the
profile of sector dimensions `D`, then the superposition of wire rings with dimensions `D`
restricts, translation-invariantly and without blocking, to the superposition with dimensions
`E`. -/
theorem tiRestricts_sectors_of_packs [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {D : ι → ℕ+} {E : κ → ℕ+}
    (h : BinPacking.Packs (Finset.univ.val.map D) (Finset.univ.val.map E)) :
    TIRestricts (sectors fun i ↦ (D i : ℕ)) (sectors fun k ↦ (E k : ℕ)) := by
  obtain ⟨f, hf⟩ := h.exists_assignment
  exact tiRestricts_sectors_of_assignment _ _ f hf

end MPTensor
