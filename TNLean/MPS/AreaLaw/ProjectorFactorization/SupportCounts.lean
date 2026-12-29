/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SupportProfile
public import QICLean.ManyBody.Sites.Lattice.ChainCut

/-!
# Exact interaction counts at a site and at a cut

Project results for the finite-range version of Hastings, arXiv:0705.2024v4,
Section I, lines 88–96. The range is the diameter. Each nonempty support has a unique
leftmost site. Beyond it there are at most `R` free bits, even at a cut with
`2R` sites in its boundary window. All counts include clipping at the endpoints.
-/

@[expose] public section

open Finset

namespace ManyBody

variable {L R : ℕ}

/-- Maximum number of range-`R` supports at one site. -/
def chainSiteCount (R : ℕ) : ℕ := 2 ^ R + R * 2 ^ (R - 1)

/-- Maximum number of range-`R` supports straddling a single bond. -/
def chainCutCount (R : ℕ) : ℕ := ∑ i ∈ range R, (2 ^ R - 2 ^ i : ℕ)

/-- The singleton support always contributes. -/
theorem chainSiteCount_pos (R : ℕ) : 0 < chainSiteCount R := by
  unfold chainSiteCount
  positivity

/-- Closed form `(R-1)2^R + 1` at positive range, in a form valid also at zero. -/
theorem chainCutCount_add (R : ℕ) :
    chainCutCount R + 2 ^ R = R * 2 ^ R + 1 := by
  have hg : (∑ i ∈ range R, (2 : ℕ) ^ i) + 1 = 2 ^ R := by
    simpa using geom_sum_mul_add (1 : ℕ) R
  calc
    _ = chainCutCount R + ∑ i ∈ range R, 2 ^ i + 1 := by rw [add_assoc, hg]
    _ = _ := by
      unfold chainCutCount
      rw [← sum_add_distrib]
      have h : ∀ i ∈ range R, (2 ^ R - 2 ^ i : ℕ) + 2 ^ i = 2 ^ R :=
        fun i hi ↦ Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le)
      rw [sum_congr rfl h, sum_const, card_range, smul_eq_mul]

/-- The sharp budget vanishes at range zero. -/
@[simp] theorem chainCutCount_zero : chainCutCount 0 = 0 := by simp [chainCutCount]

/-- Each nearest-neighbour bond carries just one crossing term. -/
@[simp] theorem chainCutCount_one : chainCutCount 1 = 1 := by simp [chainCutCount]

/-- A support of positive range may consist of the two sites across the cut. -/
theorem chainCutCount_pos (hR : 0 < R) : 0 < chainCutCount R := by
  have := chainCutCount_add R
  have := Nat.mul_le_mul_right (2 ^ R) hR
  omega

/-- Clipped half-open intervals have the expected cardinality. -/
theorem card_interval_eq (L a b : ℕ) : (interval L a b).card = min L b - a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun x _ ↦ x.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro x hx
    rw [mem_interval] at hx
    rw [mem_Ico]
    omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨⟨i, by omega⟩, mem_interval.mpr ⟨hi.1, by dsimp; omega⟩, rfl⟩

namespace ChainSupport

/-- The leftmost site, used to enumerate a support exactly once. -/
def start (X : ChainSupport L R) : ℕ := (X.val.min' X.property.1).val

/-- The available sites to the right of a fixed leftmost site. -/
def tailWindow (L R a : ℕ) := interval L (a + 1) (a + R + 1)

/-- Number of available sites to the right. -/
theorem card_tailWindow (L R a : ℕ) :
    (tailWindow L R a).card = min R (L - (a + 1)) := by
  rw [tailWindow, card_interval_eq]
  omega

/-- Every site lies in the one-sided range window at the minimum. -/
theorem start_le_and_le_add (X : ChainSupport L R) {x : Fin L} (hx : x ∈ X.val) :
    X.start ≤ x.val ∧ x.val ≤ X.start + R :=
  ⟨min'_le X.val x hx, X.property.2 _ (min'_mem X.val X.property.1) _ hx⟩

private theorem start_insert {a : Fin L} {S : Finset (Fin L)}
    (hS : S ⊆ tailWindow L R a.val) :
    ∃ X : ChainSupport L R, X.start = a.val ∧ X.val = insert a S := by
  have hb (y : Fin L) (hy : y ∈ insert a S) : a.val ≤ y.val ∧ y.val ≤ a.val + R := by
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · have := mem_interval.mp (hS hy)
      omega
  let X : ChainSupport L R := ⟨insert a S, insert_nonempty _ _, fun x hx y hy ↦ by
    have := hb x hx
    have := hb y hy
    omega⟩
  exact ⟨X, le_antisymm (X.start_le_and_le_add (mem_insert_self _ _)).1
    (hb _ (min'_mem X.val X.property.1)).1, rfl⟩

/-- A support starting at `a` is `a` together with an arbitrary subset of the
tail window. The predicate may impose any further condition on the support. -/
theorem card_start_filter (a : Fin L) (P : Finset (Fin L) → Prop) [DecidablePred P] :
    ((univ.filter (fun X : ChainSupport L R ↦ P X.val)).filter
      (fun X ↦ X.start = a.val)).card =
      ((tailWindow L R a.val).powerset.filter (fun S ↦ P (insert a S))).card := by
  have ha (X : ChainSupport L R) (h : X.start = a.val) : a ∈ X.val := by
    rw [← show X.val.min' X.property.1 = a from Fin.ext h]
    exact min'_mem _ _
  refine card_bij (fun X _ ↦ X.val.erase a) ?_ ?_ ?_
  · intro X hX
    obtain ⟨hP, h⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨hne, hx⟩ := mem_erase.mp hx
      have := X.start_le_and_le_add hx
      rw [tailWindow, mem_interval]
      omega
    · rw [insert_erase (ha X h)]
      exact (mem_filter.mp hP).2
  · intro X hX Y hY he
    have := congrArg (insert a) he
    rw [insert_erase (ha X (mem_filter.mp hX).2),
      insert_erase (ha Y (mem_filter.mp hY).2)] at this
    exact Subtype.ext this
  · intro S hS
    obtain ⟨hs, hp⟩ := mem_filter.mp hS
    obtain ⟨X, h, hx⟩ := start_insert (a := a) (mem_powerset.mp hs)
    refine ⟨X, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx.symm ▸ hp⟩, h⟩, ?_⟩
    rw [hx, erase_insert]
    exact fun hmem ↦ by have := mem_interval.mp (mem_powerset.mp hs hmem); omega


variable (P : ℕ → Prop) [DecidablePred P]

private theorem card_start_profile (a : Fin L) (Q : Finset (Fin L) → Prop) [DecidablePred Q] :
    ((univ.filter (fun X : ChainSupport L R ↦ Q X.val ∧ P X.val.card)).filter
      (fun X ↦ X.start = a.val)).card =
      ((tailWindow L R a.val).powerset.filter (fun S ↦ Q (insert a S) ∧ P (S.card + 1))).card := by
  rw [card_start_filter a (fun S ↦ Q S ∧ P S.card)]
  congr 1
  refine filter_congr fun S hS ↦ ?_
  have h : a ∉ S := fun ha ↦ by have := mem_interval.mp (mem_powerset.mp hS ha); omega
  rw [card_insert_of_notMem h]

private theorem card_tails_containing {W : Finset (Fin L)} {x : Fin L} (hx : x ∈ W) :
    (W.powerset.filter (fun S ↦ x ∈ S ∧ P (S.card + 1))).card = profileCount P 2 (W.card - 1) := by
  rw [← card_erase_of_mem hx, ← card_powerset_filter_profile]
  refine card_bij (fun S _ ↦ S.erase x) ?_ ?_ ?_
  · intro S hS
    obtain ⟨h, hmem, hP⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase x (mem_powerset.mp h)), ?_⟩
    rwa [show (S.erase x).card + 2 = S.card + 1 by
      have := card_erase_add_one hmem
      omega]
  · intro S hS T hT h
    simpa only [insert_erase (mem_filter.mp hS).2.1, insert_erase (mem_filter.mp hT).2.1]
      using congrArg (insert x) h
  · intro S hS
    obtain ⟨hs, hP⟩ := mem_filter.mp hS
    have h := mem_powerset.mp hs
    have hn : x ∉ S := fun h' ↦ (mem_erase.mp (h h')).1 rfl
    refine ⟨insert x S, mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx
      (h.trans (erase_subset _ _))), mem_insert_self _ _, ?_⟩, erase_insert hn⟩
    rw [card_insert_of_notMem hn]
    exact hP

/-- Exact site count on a finite chain, including sites near either end. -/
theorem card_incident_profile_eq (x : Fin L) :
    (univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val ∧ P X.val.card)).card =
      profileCount P 1 (min R (L - (x.val + 1))) +
        ∑ a ∈ Ico (x.val - R) x.val, profileCount P 2 (min R (L - (a + 1)) - 1) := by
  have hm : Set.MapsTo (start (L := L) (R := R))
      (↑(univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val ∧ P X.val.card)))
      (↑(insert x.val (Ico (x.val - R) x.val))) := by
    intro X hX
    have := X.start_le_and_le_add (mem_filter.mp hX).2.1
    simp only [mem_coe, mem_insert, mem_Ico]
    omega
  rw [card_eq_sum_card_fiberwise hm, sum_insert (by simp),
    card_start_profile P x (fun S ↦ x ∈ S)]
  congr 1
  · simp [card_tailWindow, card_powerset_filter_profile]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mem_Ico] at ha
  let y : Fin L := ⟨a, by omega⟩
  have hxy : x ≠ y := ne_of_gt (show y < x from ha.2)
  have hx : x ∈ tailWindow L R y.val := mem_interval.mpr (by dsimp [y]; omega)
  have h := card_start_profile P (R := R) y (fun S ↦ x ∈ S)
  simp only [mem_insert, hxy, false_or, card_tails_containing P hx, card_tailWindow] at h
  exact h

/-- Sharp universal site count, replacing the two-sided powerset estimate. -/
theorem card_incident_profile_le (x : Fin L) :
    (univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val ∧ P X.val.card)).card ≤
      chainSiteProfile R P := by
  rw [card_incident_profile_eq P, chainSiteProfile]
  refine Nat.add_le_add (profileCount_mono P 1 (min_le_left _ _)) ?_
  calc
    _ ≤ ∑ _a ∈ Ico (x.val - R) x.val, profileCount P 2 (R - 1) :=
      sum_le_sum (fun a _ ↦ profileCount_mono P 2
        (Nat.sub_le_sub_right (min_le_left _ _) 1))
    _ ≤ _ := by
      rw [sum_const, Nat.card_Ico, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Every site at least `R` steps from both ends attains the universal count. -/
theorem card_incident_profile_eq_of_interior (x : Fin L) (hl : R ≤ x.val) (hr : x.val + R < L) :
    (univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val ∧ P X.val.card)).card =
      chainSiteProfile R P := by
  rw [card_incident_profile_eq P, chainSiteProfile, min_eq_left (by omega)]
  congr 1
  calc
    _ = ∑ _a ∈ Ico (x.val - R) x.val, profileCount P 2 (R - 1) := by
      refine sum_congr rfl fun a ha ↦ ?_
      rw [mem_Ico] at ha
      rw [min_eq_left (by omega)]
    _ = _ := by
      rw [sum_const, Nat.card_Ico, smul_eq_mul, show x.val - (x.val - R) = R by omega]

/-- Exact site count on a finite chain, including sites near either end. -/
theorem card_incident_eq (x : Fin L) :
    (univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val)).card =
      2 ^ min R (L - (x.val + 1)) +
        ∑ a ∈ Ico (x.val - R) x.val, 2 ^ (min R (L - (a + 1)) - 1) := by
  simpa using card_incident_profile_eq (R := R) (fun _ ↦ True) x

/-- Sharp universal site count, replacing the two-sided powerset estimate. -/
theorem card_incident_le (x : Fin L) :
    (univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val)).card ≤ chainSiteCount R := by
  simpa [chainSiteProfile, chainSiteCount] using
    card_incident_profile_le (R := R) (fun _ ↦ True) x

/-- Every site at least `R` steps from both ends attains the universal count. -/
theorem card_incident_eq_of_interior (x : Fin L) (hl : R ≤ x.val) (hr : x.val + R < L) :
    (univ.filter (fun X : ChainSupport L R ↦ x ∈ X.val)).card = chainSiteCount R := by
  simpa [chainSiteProfile, chainSiteCount] using
    card_incident_profile_eq_of_interior (fun _ ↦ True) x hl hr

/-- Supports meeting both sides of the cut immediately before `j`. -/
noncomputable def crossing (L R j : ℕ) : Finset (ChainSupport L R) :=
  crossingTerms (fun X : ChainSupport L R ↦ X.val) (interval L 0 j)

/-- Membership in a cut is a pair of inequalities on sites of the support. -/
theorem mem_crossing {j : ℕ} {X : ChainSupport L R} :
    X ∈ crossing L R j ↔ (∃ x ∈ X.val, x.val < j) ∧ ∃ y ∈ X.val, j ≤ y.val := by
  simp only [crossing, mem_crossingTerms, mem_interval_zero_iff, not_lt]

private theorem card_crossing_start {j : ℕ} (a : Fin L) (ha : a.val ∈ Ico (j - R) j)
    (hj : j ≤ L) :
    (((crossing L R j).filter (fun X ↦ P X.val.card)).filter (fun X ↦ X.start = a.val)).card =
      profileCount P 1 (min R (L - (a.val + 1))) - profileCount P 1 (j - 1 - a.val) := by
  rw [mem_Ico] at ha
  let W := tailWindow L R a.val
  let Q := fun S : Finset (Fin L) ↦ (∃ x ∈ S, x.val < j) ∧ ∃ y ∈ S, j ≤ y.val
  have he : crossing L R j = univ.filter (fun X : ChainSupport L R ↦ Q X.val) := by
    ext X
    simp only [mem_crossing, mem_filter, mem_univ, true_and, Q]
  have hc : (W.powerset.filter fun S ↦ ¬Q (insert a S)) =
      (interval L (a.val + 1) j).powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hS, hn⟩ x hx
      have := mem_interval.mp (hS hx)
      exact mem_interval.mpr ⟨this.1, lt_of_not_ge (fun h ↦ hn ⟨⟨a, mem_insert_self _ _, ha.2⟩,
        x, mem_insert_of_mem hx, h⟩)⟩
    · intro hS
      refine ⟨fun x hx ↦ mem_interval.mpr (by have := mem_interval.mp (hS hx); omega), ?_⟩
      rintro ⟨-, x, hx, hxj⟩
      rcases mem_insert.mp hx with rfl | hx
      · omega
      exact (mem_interval.mp (hS hx)).2.not_ge hxj
  let F := fun S : Finset (Fin L) ↦ P (S.card + 1)
  have hb := card_filter_add_card_filter_not (s := W.powerset.filter F)
    (fun S ↦ Q (insert a S))
  rw [filter_comm (p := F) (q := fun S ↦ ¬Q (insert a S)), hc, filter_comm,
    filter_filter (p := fun S ↦ Q (insert a S)) (q := F)] at hb
  unfold F at hb
  rw [card_powerset_filter_profile, card_powerset_filter_profile, card_interval_eq,
    min_eq_right hj, show j - (a.val + 1) = j - 1 - a.val by omega, card_tailWindow] at hb
  rw [he, filter_filter (p := fun X : ChainSupport L R ↦ Q X.val), card_start_profile P a Q]
  exact Nat.eq_sub_of_add_eq hb

/-- Exact number crossing a cut, with endpoint clipping. The index `i` is the
number of sites strictly between the minimum and the first right-hand site. -/
theorem card_crossing_profile_eq (j : ℕ) (hj : j ≤ L) :
    ((crossing L R j).filter fun X ↦ P X.val.card).card =
      ∑ i ∈ range (min R j), (profileCount P 1 (min R (L - j + i)) - profileCount P 1 i : ℕ) := by
  have hm : Set.MapsTo (start (L := L) (R := R))
      ↑((crossing L R j).filter fun X ↦ P X.val.card) ↑(Ico (j - R) j) := by
    intro X hX
    obtain ⟨⟨x, hx, hxj⟩, y, hy, hyj⟩ := mem_crossing.mp (mem_filter.mp hX).1
    have := X.start_le_and_le_add hx
    have := X.start_le_and_le_add hy
    rw [mem_coe, mem_Ico]
    omega
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_bij' (fun a _ ↦ j - 1 - a) (fun i _ ↦ j - 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_Ico] at ha
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro a ha; rw [mem_Ico] at ha; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro a ha
    have h := mem_Ico.mp ha
    have he := card_crossing_start P (R := R) ⟨a, by omega⟩ ha hj
    dsimp only at he
    rw [show L - (a + 1) = L - j + (j - 1 - a) by omega] at he
    exact he

/-- Sharp universal cut count. -/
theorem card_crossing_profile_le (L R j : ℕ) :
    ((crossing L R j).filter fun X ↦ P X.val.card).card ≤ chainCutProfile R P := by
  by_cases hj : j ≤ L
  · rw [card_crossing_profile_eq P j hj, chainCutProfile]
    refine le_trans ?_ (sum_le_sum_of_subset (s := range (min R j))
      (f := fun i ↦ (profileCount P 1 R - profileCount P 1 i : ℕ))
      (range_mono (min_le_left R j)))
    exact sum_le_sum fun i _ ↦ Nat.sub_le_sub_right
      (profileCount_mono P 1 (min_le_left _ _)) _
  · have he : crossing L R j = ∅ := eq_empty_of_forall_notMem fun X h ↦ by
      obtain ⟨y, _, hy⟩ := (mem_crossing.mp h).2
      omega
    simp [he]

/-- The sharp count is attained whenever there are `R` sites on each side. -/
theorem card_crossing_profile_eq_of_interior (j : ℕ) (hl : R ≤ j) (hr : j + R ≤ L) :
    ((crossing L R j).filter fun X ↦ P X.val.card).card = chainCutProfile R P := by
  rw [card_crossing_profile_eq P j (by omega), min_eq_left hl, chainCutProfile]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [min_eq_left (by omega)]

/-- Exact number crossing a cut, with endpoint clipping. The index `i` is the
number of sites strictly between the minimum and the first right-hand site. -/
theorem card_crossing_eq (j : ℕ) (hj : j ≤ L) :
    (crossing L R j).card =
      ∑ i ∈ range (min R j), (2 ^ min R (L - j + i) - 2 ^ i : ℕ) := by
  simpa using card_crossing_profile_eq (R := R) (fun _ ↦ True) j hj

/-- Sharp universal cut count. -/
theorem card_crossing_le (L R j : ℕ) : (crossing L R j).card ≤ chainCutCount R := by
  simpa [chainCutProfile, chainCutCount] using
    card_crossing_profile_le (fun _ ↦ True) L R j

/-- The sharp count is attained whenever there are `R` sites on each side. -/
theorem card_crossing_eq_of_interior (j : ℕ) (hl : R ≤ j) (hr : j + R ≤ L) :
    (crossing L R j).card = chainCutCount R := by
  simpa [chainCutProfile, chainCutCount] using
    card_crossing_profile_eq_of_interior (fun _ ↦ True) j hl hr

end ChainSupport
end ManyBody
