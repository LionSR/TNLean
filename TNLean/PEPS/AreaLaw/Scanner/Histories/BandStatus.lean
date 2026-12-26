/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Histories.ActualHistory
import TNLean.PEPS.AreaLaw.Scanner.Histories.AssignedLead
import TNLean.PEPS.AreaLaw.Scanner.Histories.ChargeAncestry
import TNLean.PEPS.AreaLaw.Collar.FillCoverage

/-!
# Completed and pre-charge statuses of one band

A completed status and the status just before the next charge differ only in the
number of fills consumed. Three properties hold for both: initial assignments
persist, an unassigned site is not behind the nominal front, and an assigned
site of the chosen color leads that front by at most `D + r₀`. Everything the
scanner uses about a single status follows from these three, so it is stated
once for both kinds of status.

The first consequence is nesting across bands. The near side and middle of an
earlier band stay below its initial far cutoff, whereas every later band's
initial near prefix already contains that whole region. The inclusion holds
across arbitrary histories and times, without a good-history assumption or a
bound on the number of charges.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Lemma 9.1, lines 225–284, at `openai/math@adc7f124`.
-/

@[expose] public section

namespace TNLean.PEPS.AreaLaw.Scan

variable {V I : Type*} [Fintype V] [DecidableEq V]

/-- The compact set used for truncation: the chosen color through depth `L`. -/
def CollarScan.truncationSet (S : CollarScan V I) (L : ℕ) : Finset V :=
  S.A.filter fun x ↦ S.depth x ≤ L

/-- The physical partition `σ` is a status of band `g` with offset `r` after `t`
consumed fills, as far as the front estimates are concerned
(`08-scanner.tex`, lines 225–284). -/
structure CollarScan.IsBandStatus (S : CollarScan V I) (g : Fin S.K) (r : Fin S.m) (t : ℕ)
    (σ : PhysicalPartition V) : Prop where
  /-- Initial assignments persist. -/
  initial : ∀ x side,
    initialPartition S.A S.depth (S.lower g r) (S.upper g r) x = some side → σ x = some side
  /-- No unassigned site lies in a row already completed by the fill schedule. -/
  front_le : 0 < S.n → ∀ side x, (depthRow S.depth (S.depth x)).length ≤ S.n → σ x = none →
    S.front g r t side ≤ orientedDepth S.depth side x
  /-- Every assigned site of the chosen color leads its front by at most `D + r₀`. -/
  lead : (∀ i x, x ∈ S.ball i → |S.depth x - S.depth (S.anchor i)| ≤ S.r₀) →
    ∀ side x, x ∈ S.A → σ x = some side →
      orientedDepth S.depth side x ≤ S.front g r t side + S.D + S.r₀

private theorem fill_preserves_assigned (A : Finset V) (depth : V → ℤ)
    (n : ℕ) (lo hi : ℤ) (k : ℕ) (σ : PhysicalPartition V) {x : V} {side : Bool}
    (hx : σ x = some side) : fill A depth n lo hi k σ x = some side := by
  cases he : fillSlot A depth n lo hi (fillSide k) (fillCount k (fillSide k)) with
  | none => simpa only [fill, he] using hx
  | some y => simpa only [fill, he] using assign_of_assigned σ (fillSide k) side {y} hx

namespace CollarScan

omit [DecidableEq V] in
private theorem orientedRow_length_le {depth : V → ℤ} {n : ℕ} {x : V}
    (h : (depthRow depth (depth x)).length ≤ n) (side : Bool) :
    (orientedRow depth side (orientedDepth depth side x)).length ≤ n := by
  cases side <;> simpa [orientedRow, orientedDepth] using h

omit [Fintype V] [DecidableEq V] in
/-- The upper endpoint of each band lies below the original collar depth.
Source: OpenAI area-law manuscript, `08-scanner.tex`, `scanner:fronts`,
lines 83–124, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem upper_le (S : CollarScan V I) {L : ℕ} (g : Fin S.K) (r : Fin S.m)
    (hL : 8 * S.K * S.m ≤ L) : S.upper g r ≤ (L : ℤ) := by
  have hg : g.val + 1 ≤ S.K := g.isLt
  have hgm := Nat.mul_le_mul_right S.m (Nat.mul_le_mul_left 8 hg)
  have hr := r.isLt
  simp only [upper]
  exact_mod_cast (show 8 * g.val * S.m + 5 * S.m + r.val ≤ L by linarith)

namespace IsBandStatus

variable {S : CollarScan V I} {g g' : Fin S.K} {r r' : Fin S.m} {t t' : ℕ}
  {σ σ' : PhysicalPartition V}

/-- A site unassigned in a status was initially unassigned. -/
theorem initial_none (hσ : S.IsBandStatus g r t σ) {x : V} (hx : σ x = none) :
    initialPartition S.A S.depth (S.lower g r) (S.upper g r) x = none := by
  cases he : initialPartition S.A S.depth (S.lower g r) (S.upper g r) x with
  | none => rfl
  | some side => simp [hσ.initial x side he] at hx

/-- A site outside the far side lies in the chosen color, at depth at most the
band's upper cutoff. -/
theorem mem_and_depth_le_upper (hσ : S.IsBandStatus g r t σ) {x : V} (hx : σ x ≠ some true) :
    x ∈ S.A ∧ S.depth x ≤ S.upper g r := by
  have hi := mt (hσ.initial x true) hx
  have hA : x ∈ S.A := by
    by_contra h; exact hi (by simp [initialPartition, h])
  have hlu : S.lower g r ≤ S.upper g r := by simp only [lower, upper]; omega
  refine ⟨hA, ?_⟩
  by_contra h
  have : ¬ S.depth x ≤ S.lower g r := by omega
  exact hi (by simp [initialPartition, hA, this, show S.upper g r < S.depth x by omega])

/-- Every site outside the far side lies in the compact truncation set, without a
time-horizon or row hypothesis (`08-scanner.tex`, lines 32–58 and 225–233). -/
theorem mem_truncationSet (hσ : S.IsBandStatus g r t σ) {L : ℕ} (hL : 8 * S.K * S.m ≤ L)
    {x : V} (hx : σ x ≠ some true) : x ∈ S.truncationSet L :=
  have h := hσ.mem_and_depth_le_upper hx
  Finset.mem_filter.mpr ⟨h.1, h.2.trans (S.upper_le g r hL)⟩

/-- Every unassigned site of a status has positive depth at most `L`, even after
arbitrary charges. -/
theorem depth_bounds (hσ : S.IsBandStatus g r t σ) {L : ℕ} (hL : 8 * S.K * S.m ≤ L)
    {x : V} (hx : σ x = none) : S.depth x ∈ Finset.Icc (1 : ℤ) L := by
  have hlo := (initial_middle_depth S.A S.depth _ _ (hσ.initial_none hx) false).2
  have hhi := (Finset.mem_filter.mp (hσ.mem_truncationSet hL (x := x) (by simp [hx]))).2
  have hr := r.isLt
  simp only [initialFront, orientedDepth, Bool.false_eq_true, ↓reduceIte, lower] at hlo
  exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩

/-- The entire physical near side and middle of an earlier band lie in the near side
of a later band, for unrelated histories, times and kinds of status. -/
theorem near_middle_subset_later_near (hσ : S.IsBandStatus g r t σ)
    (hσ' : S.IsBandStatus g' r' t' σ') (hg : g < g') :
    receiving σ false ∪ middle σ ⊆ receiving σ' false := by
  intro x hx
  have hnot : σ x ≠ some true := by
    rcases Finset.mem_union.mp hx with hx | hx
    · have := (Finset.mem_filter.mp hx).2; simp_all
    · have := (Finset.mem_filter.mp hx).2; simp_all
  obtain ⟨hA, hdepth⟩ := hσ.mem_and_depth_le_upper hnot
  have hsep : S.upper g r ≤ S.lower g' r' := by
    have hg' : (g : ℤ) + 1 ≤ g' := by exact_mod_cast hg
    have hr' : (r : ℤ) < S.m := by exact_mod_cast r.isLt
    have hm : (0 : ℤ) ≤ S.m := by positivity
    have hrr : (0 : ℤ) ≤ r' := by positivity
    simp only [upper, lower, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hσ'.initial x false (by simp [initialPartition, hA, hdepth.trans hsep])⟩

end IsBandStatus

variable [Fintype I] [LinearOrder I] (S : CollarScan V I)

/-- Every completed history gives a status of each band. -/
theorem isBandStatus_state {k : ℕ} (h : History S.K S.m S.M k) (g : Fin S.K) :
    S.IsBandStatus g (h.1 g) k (S.state h g) where
  initial := S.bandState_of_initial_assigned g (h.1 g) k fun t ↦ h.2 t g
  front_le hn side x hrow hx := by
    obtain ⟨hinit, hslots⟩ := S.bandState_unassigned g (h.1 g) k (fun t ↦ h.2 t g) x hx
    exact nominalFront_le_of_unconsumed S.A S.depth hn _ _ k side x hinit
      (orientedRow_length_le hrow side) hslots
  lead := S.bandState_assigned_lead g (h.1 g) k fun t ↦ h.2 t g

/-- The partition after the next deterministic fill and before its charge is a
status of each band, with one more fill consumed. -/
theorem isBandStatus_oldChargeState {k : ℕ} (h : History S.K S.m S.M k) (g : Fin S.K) :
    S.IsBandStatus g (h.1 g) (k + 1) (S.oldChargeState h g) where
  initial x side hx := fill_preserves_assigned S.A S.depth S.n _ _ k _
    ((S.isBandStatus_state h g).initial x side hx)
  front_le hn side x hrow := S.oldChargeState_front_le h g side x hn
    (orientedRow_length_le hrow side)
  lead := S.oldChargeState_assigned_lead h g

end CollarScan
end TNLean.PEPS.AreaLaw.Scan
