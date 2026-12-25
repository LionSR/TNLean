/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLabelledBondGeometry
public import TNLean.PEPS.Injectivity.Closure.TorusGClosure
public import TNLean.PEPS.Injectivity.Entropy.LabelledBondCutDensity
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
public import TNLean.PEPS.Tensor.Region.RegionConfigSplit
import TNLean.PEPS.Tensor.Torus.TorusLabelledOpenCoefficient

/-!
# The reduced density of torus closures on a segment of a row or column

A segment `R` of one column that misses a site of the column contains no closed walk around the
torus, and the sites outside `R` are connected by bonds that avoid both seams. The closure twists
are therefore removable inside `R`, and an intertwiner of two closures on the bonds outside `R` is
constant and extends to the whole torus. The common reduced density follows from the statement for
labelled bonds. The period transverse to the segment may be any number greater than one; for period
two the bonds between the two columns are parallel. The commutation of the two closure elements is
not used.

Source: SCP10, arXiv:1001.3807, Theorem 6.9 (`Papers/1001.3807/paper_v3.tex`,
lines 1931–1990 and 2027–2072).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

local notation "X" => TorusVertex width height
local notation "tT" => torusLabelledBondTail (width := width) (height := height)
local notation "tH" => torusLabelledBondHead (width := width) (height := height)

/-- The labelled bonds of the torus with exactly one end in `R`. -/
abbrev TorusCrossingBond (R : Finset X) := {e // IsCrossingBond tT tH R e}

/-- The coefficients of a superposition of closures in the coordinates of `R` and its complement.
-/
noncomputable def torusClosureSumCut (a : G → G → G → G → Fin d → ℂ) {I : Type*} [Fintype I]
    (pairs : I → G × G) (μ : I → ℂ) (R : Finset X) :
    Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
  fun σ τ => (∑ i, μ i • torusGClosure (leftRegularMatrix G) a (pairs i).1 (pairs i).2)
    (assembleRegionσ R σ τ)

/-- A nonzero superposition of closures has nonzero coefficients for every region. -/
theorem torusClosureSumCut_ne_zero {a : G → G → G → G → Fin d → ℂ} {I : Type*} [Fintype I]
    {pairs : I → G × G} {μ : I → ℂ} {R : Finset X}
    (hne : ∑ i, μ i • torusGClosure (width := width) (height := height) (leftRegularMatrix G) a
      (pairs i).1 (pairs i).2 ≠ 0) :
    torusClosureSumCut a pairs μ R ≠ 0 := by
  refine fun hz => hne (funext fun σ => ?_)
  have h := congrFun (congrFun hz fun v => σ v.val) fun v => σ v.val
  rwa [torusClosureSumCut, show assembleRegionσ R (fun v => σ v.val) (fun v => σ v.val) = σ by
    funext v; unfold assembleRegionσ; split_ifs <;> rfl] at h

/-- The four-leg tensor at a site of the torus with labelled bonds. -/
private def labelledSite (a : G → G → G → G → Fin d → ℂ) (v : X)
    (η : IncidentEndpoint tT tH v → G) (s : Fin d) : ℂ :=
  let c := torusLocalTupleEquiv v η
  a c.1 c.2.1 c.2.2.1 c.2.2.2 s

private theorem torusGClosure_assemble_eq (a : G → G → G → G → Fin d → ℂ) (g h : G)
    (R : Finset X) (σ : RegionPhysicalConfig (d := d) R)
    (τ : RegionPhysicalConfig (d := d) (Finset.univ \ R)) :
    torusGClosure (leftRegularMatrix G) a g h (assembleRegionσ R σ τ) =
      twistedCutMatrix tT tH (labelledSite a) (torusLabelledClosure g h) R σ τ := by
  classical
  have hnet := labelledNetwork_eq_torusBondNetwork (width := width) (height := height)
    (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (assembleRegionσ R σ τ v))
    (fun e => leftRegularMatrix G (torusLabelledClosure g h e))
  have hleft : torusGClosure (leftRegularMatrix G) a g h (assembleRegionσ R σ τ) =
      torusBondNetwork (fun v c => a c.1 c.2.1 c.2.2.1 c.2.2.2 (assembleRegionσ R σ τ v))
        (fun v => leftRegularMatrix G (torusLabelledClosure g h (v, false)))
        (fun v => leftRegularMatrix G (torusLabelledClosure g h (v, true))) := by
    unfold torusGClosure
    congr 1
    · funext v
      by_cases hv : v.1 + 1 = 0 <;> simp [torusLabelledClosure, torusHorizontalClosure, hv]
    · funext v
      by_cases hv : v.2 + 1 = 0 <;> simp [torusLabelledClosure, torusVerticalClosure, hv]
  rw [hleft, ← hnet]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hbond : bondWeight (fun _ => G)
      (fun e => leftRegularMatrix G (torusLabelledClosure g h e)) β =
      if IsTwistedBondConfig (torusLabelledClosure g h) β then 1 else 0 := by
    simp only [bondWeight, leftRegularMatrix_apply, Finset.prod_boole, Finset.mem_univ,
      true_implies]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  rw [hbond, ite_mul, one_mul, zero_mul]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [← Finset.prod_mul_prod_compl R, Finset.compl_eq_univ_sdiff]
  congr 1
  · rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hσ : assembleRegionσ R σ τ v.val = σ v := dite_eq_left v.property
    rw [← hσ]
    rfl
  · rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv : v.val ∉ R := (Finset.mem_sdiff.mp v.property).2
    have hτ : assembleRegionσ R σ τ v.val = τ v := dite_eq_right hv
    rw [← hτ]
    rfl

omit [NeZero width] [NeZero height] [Fintype G] [DecidableEq G] in
/-- The bonds of the torus relate horizontal and vertical neighbours. -/
private theorem isOuterIntertwiner_closure_iff (R : Finset X) (g h g' h' : G) (k : X → G) :
    IsOuterIntertwiner tT tH R (torusLabelledClosure g h) (torusLabelledClosure g' h') k ↔
      (∀ i j, (i, j) ∉ R → (i + 1, j) ∉ R →
        (if i + 1 = 0 then h else 1) * k (i, j) = k (i + 1, j) * if i + 1 = 0 then h' else 1) ∧
      ∀ i j, (i, j + 1) ∉ R → (i, j) ∉ R →
        (if j + 1 = 0 then g else 1) * k (i, j + 1) = k (i, j) * if j + 1 = 0 then g' else 1 :=
  ⟨fun hk => ⟨fun i j => hk ((i, j), false), fun i j => hk ((i, j), true)⟩,
    fun hk e => match e with
      | ((i, j), false) => hk.1 i j
      | ((i, j), true) => hk.2 i j⟩

omit [Group G] [Fintype G] [DecidableEq G] in
private theorem eq_zero_of_nonseam_step {n : ℕ} [NeZero n] (f : ZMod n → G)
    (hf : ∀ i, i + 1 ≠ 0 → f i = f (i + 1)) (i : ZMod n) : f i = f 0 := by
  have key : ∀ m : ℕ, m < n → f (m : ZMod n) = f 0 := by
    intro m
    induction m with
    | zero => exact fun _ => by rw [Nat.cast_zero]
    | succ m ih =>
      intro hm
      have hne : (m : ZMod n) + 1 ≠ 0 := by
        rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt m.succ_pos hm
      rw [Nat.cast_succ, ← hf _ hne]
      exact ih (Nat.lt_of_succ_lt hm)
  simpa using key i.val (ZMod.val_lt i)

private theorem val_lt_step {n : ℕ} [NeZero n] {z r : ZMod n} (hz : z ≠ r) (hz' : z + 1 ≠ r) :
    (z + 1 = 0 → ¬z.val < r.val ∧ (z + 1).val < r.val) ∧
      (z + 1 ≠ 0 → ((z + 1).val < r.val ↔ z.val < r.val)) := by
  have hzr : z.val ≠ r.val := fun h => hz (ZMod.val_injective n h)
  have hlt := ZMod.val_lt z
  have hr := ZMod.val_lt r
  constructor
  · intro h0
    have hlast : z.val + 1 = n := by
      have hd : n ∣ z.val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_succ, ZMod.natCast_zmod_val, h0]
      exact le_antisymm hlt (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have hr0 : r.val ≠ 0 := fun h => hz' (h0.trans ((ZMod.val_eq_zero r).mp h).symm)
    rw [h0, ZMod.val_zero]
    omega
  · intro h0
    have hnlast : z.val + 1 < n := by
      refine lt_of_le_of_ne hlt fun h => h0 ?_
      rw [← ZMod.natCast_zmod_val z, ← Nat.cast_succ, Nat.succ_eq_add_one, h, ZMod.natCast_self]
    have hs : (z + 1).val = z.val + 1 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Nat.cast_succ]
      exact ZMod.val_cast_of_lt hnlast
    have : (z + 1).val ≠ r.val := fun h => hz' (ZMod.val_injective n h)
    omega

/-- The two conditions on the closures used for a region: intertwiners outside it are constant,
and the closures are removable inside it. -/
private def HasClosureTransport (G : Type*) [Group G] (R : Finset X) : Prop :=
  (∀ (g h g' h' : G) (k : X → G),
    IsOuterIntertwiner tT tH R (torusLabelledClosure g h) (torusLabelledClosure g' h') k →
      ∃ y, (∀ v, v ∉ R → k v = y) ∧ g * y = y * g' ∧ h * y = y * h') ∧
  ∀ g h : G, ∃ κ : X → G, ∀ e, tT e ∈ R → tH e ∈ R →
    torusLabelledClosure g h e * κ (tT e) = κ (tH e)

omit [Fintype G] [DecidableEq G] in
private theorem hasClosureTransport_of_column (hw : 1 < width) (R : Finset X) (c : ZMod width)
    (r : ZMod height) (hcol : ∀ v ∈ R, v.1 = c) (hr : (c, r) ∉ R) : HasClosureTransport G R := by
  have : Fact (1 < width) := ⟨hw⟩
  have hoff {i : ZMod width} (hi : i ≠ c) (j : ZMod height) : (i, j) ∉ R := fun h => hi (hcol _ h)
  have hrow (i : ZMod width) : (i, r) ∉ R := by
    by_cases hi : i = c
    · exact hi ▸ hr
    · exact hoff hi r
  constructor
  · intro g h g' h' k hk
    obtain ⟨hh, hv⟩ := (isOuterIntertwiner_closure_iff R g h g' h' k).mp hk
    have hA (i : ZMod width) : k (i, r) = k (0, r) :=
      eq_zero_of_nonseam_step (fun i => k (i, r))
        (fun i hi => by simpa [hi] using hh i r (hrow i) (hrow _)) i
    have hB {i : ZMod width} (hi : i ≠ c) (j : ZMod height) : k (i, j) = k (0, r) := by
      have hcolumn := eq_zero_of_nonseam_step (fun j => k (i, j))
        fun j hj => by simpa [hj] using (hv i j (hoff hi _) (hoff hi j)).symm
      exact (hcolumn j).trans ((hcolumn r).symm.trans (hA i))
    refine ⟨k (0, r), ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ hij
      by_cases hi : i = c
      · subst hi
        by_cases hs : i + 1 = 0
        · have hne : i - 1 ≠ i := by simp
          have h0 : i ≠ 0 := fun h0 => by simp [h0] at hs
          have := hh (i - 1) j (hoff hne j) (by simpa using hij)
          simp only [sub_add_cancel, h0, ite_false, one_mul, mul_one] at this
          rw [← this, hB hne]
        · have := hh i j hij (hoff (by simp) j)
          simp only [hs, ite_false, one_mul, mul_one] at this
          rw [this, hB (by simp)]
      · exact hB hi j
    · have hne : c + 1 ≠ c := by simp
      simpa [hB hne] using hv (c + 1) (-1) (hoff hne _) (hoff hne _)
    · have := hh (-1) r (hrow _) (hrow _)
      simpa [hA (-1)] using this
  · intro g h
    refine ⟨fun v => if v.2.val < r.val then 1 else g, ?_⟩
    rintro ⟨⟨i, j⟩, b⟩ ht hh
    cases b
    · have h1 : i = c := hcol _ ht
      have h2 : i + 1 = c := hcol _ hh
      simp [h1] at h2
    · have ht : (i, j + 1) ∈ R := ht
      have hh : (i, j) ∈ R := hh
      have hi : i = c := hcol _ hh
      subst hi
      have hstep := val_lt_step (z := j) (r := r) (by rintro rfl; exact hr hh)
        (by rintro rfl; exact hr ht)
      change (if j + 1 = 0 then g else 1) * (if (j + 1).val < r.val then 1 else g) =
        if j.val < r.val then 1 else g
      by_cases h0 : j + 1 = 0
      · rw [ite_eq_left h0, ite_eq_left (hstep.1 h0).2, ite_eq_right (hstep.1 h0).1, mul_one]
      · simp only [h0, ite_false, one_mul, hstep.2 h0]

omit [Fintype G] [DecidableEq G] in
private theorem hasClosureTransport_of_row (hh : 1 < height) (R : Finset X) (c : ZMod width)
    (r : ZMod height) (hrow : ∀ v ∈ R, v.2 = r) (hc : (c, r) ∉ R) : HasClosureTransport G R := by
  have : Fact (1 < height) := ⟨hh⟩
  have hoff {j : ZMod height} (hj : j ≠ r) (i : ZMod width) : (i, j) ∉ R := fun h => hj (hrow _ h)
  have hcol (j : ZMod height) : (c, j) ∉ R := by
    by_cases hj : j = r
    · exact hj ▸ hc
    · exact hoff hj c
  constructor
  · intro g h g' h' k hk
    obtain ⟨hh, hv⟩ := (isOuterIntertwiner_closure_iff R g h g' h' k).mp hk
    have hA (j : ZMod height) : k (c, j) = k (c, 0) :=
      eq_zero_of_nonseam_step (fun j => k (c, j))
        (fun j hj => by simpa [hj] using (hv c j (hcol _) (hcol j)).symm) j
    have hB {j : ZMod height} (hj : j ≠ r) (i : ZMod width) : k (i, j) = k (c, 0) := by
      have hr := eq_zero_of_nonseam_step (fun i => k (i, j))
        fun i hi => by simpa [hi] using hh i j (hoff hj i) (hoff hj _)
      exact (hr i).trans ((hr c).symm.trans (hA j))
    refine ⟨k (c, 0), ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ hij
      by_cases hj : j = r
      · subst hj
        by_cases hs : j + 1 = 0
        · have hne : j - 1 ≠ j := by simp
          have h0 : j ≠ 0 := fun h0 => by simp [h0] at hs
          have := hv i (j - 1) (by simpa using hij) (hoff hne i)
          simp only [sub_add_cancel, h0, ite_false, one_mul, mul_one] at this
          rw [this, hB hne]
        · have := hv i j (hoff (by simp) i) hij
          simp only [hs, ite_false, one_mul, mul_one] at this
          rw [← this, hB (by simp)]
      · exact hB hj i
    · have := hv c (-1) (hcol _) (hcol _)
      simpa [hA (-1)] using this
    · have hne : r + 1 ≠ r := by simp
      simpa [hB hne] using hh (-1) (r + 1) (hoff hne _) (hoff hne _)
  · intro g h
    refine ⟨fun v => if v.1.val < c.val then h else 1, ?_⟩
    rintro ⟨⟨i, j⟩, b⟩ ht hh
    cases b
    · have ht : (i, j) ∈ R := ht
      have hh : (i + 1, j) ∈ R := hh
      have hj : j = r := hrow _ ht
      subst hj
      have hstep := val_lt_step (z := i) (r := c) (by rintro rfl; exact hc ht)
        (by rintro rfl; exact hc hh)
      change (if i + 1 = 0 then h else 1) * (if i.val < c.val then h else 1) =
        if (i + 1).val < c.val then h else 1
      by_cases h0 : i + 1 = 0
      · rw [ite_eq_left h0, ite_eq_left (hstep.1 h0).2, ite_eq_right (hstep.1 h0).1, mul_one]
      · simp only [h0, ite_false, one_mul, hstep.2 h0]
    · have h1 : j + 1 = r := hrow _ ht
      have h2 : j = r := hrow _ hh
      simp [h2] at h1

section Density

variable [Fact (1 < width)] [Fact (1 < height)]

private theorem exists_density_of_hasClosureTransport {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (R : Finset X)
    (hR : ((torusGraph width height).induce (R : Set X)).Connected)
    (hG : HasClosureTransport G R) (hb : Nonempty (TorusCrossingBond R)) :
    let b := Fintype.card (TorusCrossingBond R)
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
      ρ * ρ = ((Fintype.card G : ℂ) ^ (b - 1))⁻¹ • ρ ∧
      (∃ hρ : ρ.IsHermitian,
        vonNeumannEntropy ρ hρ = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
        ∀ α : ℝ, 0 ≤ α → renyiEntropy ρ hρ α = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ)) ∧
      ∀ {I : Type*} [Fintype I] (pairs : I → G × G) (μ : I → ℂ),
        let M := torusClosureSumCut a pairs μ R
        M ≠ 0 → 0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ := by
  intro b
  obtain ⟨c, hc, hgram⟩ := ha.exists_torusRegularSiteGram
  obtain ⟨o⟩ := hR.nonempty
  have hcard : 1 ≤ Fintype.card (TorusCrossingBond R) := Fintype.card_pos
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ρ, hpsd, htr, hrank, hsq, hent, hρ⟩ := exists_twistedCutMatrix_common_density
    (tail := tT) (head := tH) (a := labelledSite a) (c := fun _ => c / Fintype.card G)
    (fun _ => div_pos hc hq)
    (fun v x η s => ha.torusRegularSite_translation x _ _ _ _ s)
    (fun v η η' => by
      have h := hgram (torusLocalTupleEquiv v η') (torusLocalTupleEquiv v η)
      rw [Finset.sum_congr rfl fun s _ => mul_comm (labelledSite a v η s) _]
      refine h.trans ?_
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      congr 1
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x =>
        ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      rw [Equiv.inv_apply, eq_inv_smul_iff, eq_comm]
      exact (torusLocalTupleEquiv v).injective.eq_iff (a := x • η) (b := η'))
    R o.property
    (fun k hk v hv => by
      obtain ⟨p⟩ := hR.preconnected ⟨v, hv⟩ o
      have key : ∀ {x y : (R : Set X)}, ((torusGraph width height).induce (R : Set X)).Walk x y →
          k x.val = k y.val := by
        intro x y p
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih =>
          refine Eq.trans ?_ ih
          obtain ⟨⟨x1, x2⟩, hx⟩ := x
          obtain ⟨⟨y1, y2⟩, hy⟩ := y
          have hadj : torusHorizontalNeighbor (x1, x2) (y1, y2) ∨
            torusVerticalNeighbor (x1, x2) (y1, y2) := hxy
          obtain ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩ := hadj <;> simp only at h1 h2 <;> subst h1 h2
          · exact hk ((x1, x2), false) hx hy
          · exact (hk ((y1, x2), false) hy hx).symm
          · exact (hk ((x1, x2), true) hy hx).symm
          · exact hk ((x1, y2), true) hx hy
      exact key p)
    (Set.range fun p : G × G => torusLabelledClosure p.1 p.2)
    (by
      rintro _ ⟨p, rfl⟩
      exact hG.2 p.1 p.2)
    (by
      rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ k hk
      obtain ⟨y, hy, hg, hh⟩ := hG.1 _ _ _ _ k hk
      refine ⟨fun _ => y, fun v hv => (hy v hv).symm, ?_⟩
      rintro ⟨v, b⟩
      cases b
      · by_cases h0 : v.1 + 1 = 0 <;> simp [torusLabelledClosure, h0, hh]
      · by_cases h0 : v.2 + 1 = 0 <;> simp [torusLabelledClosure, h0, hg])
    (Fintype.equivFinOfCardEq (Nat.sub_add_cancel hcard).symm)
  refine ⟨ρ, hpsd, htr, hrank, hsq, hent, fun {I} _ pairs μ => ?_⟩
  have hM : torusClosureSumCut a pairs μ R = ∑ i, μ i • twistedCutMatrix tT tH (labelledSite a)
      (torusLabelledClosure (pairs i).1 (pairs i).2) R := by
    ext σ τ
    simp only [torusClosureSumCut, Finset.sum_apply, Pi.smul_apply, torusGClosure_assemble_eq,
      Matrix.sum_apply, Matrix.smul_apply]
  rw [hM]
  exact hρ (fun i => torusLabelledClosure (pairs i).1 (pairs i).2)
    (fun i => ⟨pairs i, rfl⟩) μ

/-- **Entropy of a column segment.** Let `R` be a contiguous set of sites in one column which
misses a site of that column. All nonzero superpositions of closures, commuting or not, have the
same normalized reduced density on `R`; its rank is `|G| ^ (b - 1)` for `b` crossing bonds, its
spectrum is flat, and all its entropies are `(b - 1) * log |G|`. Parallel bonds are counted
separately. Source: SCP10, Theorem 6.9, lines 1931–1990 and 2027–2072. -/
theorem IsGIsometric.exists_common_density_of_column {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (R : Finset X)
    (hR : ((torusGraph width height).induce (R : Set X)).Connected)
    (c : ZMod width) (r : ZMod height) (hcol : ∀ v ∈ R, v.1 = c) (hr : (c, r) ∉ R) :
    let b := Fintype.card (TorusCrossingBond R)
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
      ρ * ρ = ((Fintype.card G : ℂ) ^ (b - 1))⁻¹ • ρ ∧
      (∃ hρ : ρ.IsHermitian,
        vonNeumannEntropy ρ hρ = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
        ∀ α : ℝ, 0 ≤ α → renyiEntropy ρ hρ α = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ)) ∧
      ∀ {I : Type*} [Fintype I] (pairs : I → G × G) (μ : I → ℂ),
        let M := torusClosureSumCut a pairs μ R
        M ≠ 0 → 0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ := by
  refine exists_density_of_hasClosureTransport ha R hR
    (hasClosureTransport_of_column Fact.out R c r hcol hr) ?_
  obtain ⟨o⟩ := hR.nonempty
  refine ⟨⟨(o.val, false), fun h => ?_⟩⟩
  have h1 : o.val.1 = c := hcol _ o.property
  have h2 : o.val.1 + 1 = c := hcol _ (h.mp o.property)
  simp [h1] at h2

/-- **Entropy of a row segment.** The same statement for a contiguous set of sites in one row
which misses a site of that row. Source: SCP10, Theorem 6.9, lines 1931–1990 and 2027–2072. -/
theorem IsGIsometric.exists_common_density_of_row {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (R : Finset X)
    (hR : ((torusGraph width height).induce (R : Set X)).Connected)
    (c : ZMod width) (r : ZMod height) (hrow : ∀ v ∈ R, v.2 = r) (hc : (c, r) ∉ R) :
    let b := Fintype.card (TorusCrossingBond R)
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
      ρ * ρ = ((Fintype.card G : ℂ) ^ (b - 1))⁻¹ • ρ ∧
      (∃ hρ : ρ.IsHermitian,
        vonNeumannEntropy ρ hρ = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
        ∀ α : ℝ, 0 ≤ α → renyiEntropy ρ hρ α = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ)) ∧
      ∀ {I : Type*} [Fintype I] (pairs : I → G × G) (μ : I → ℂ),
        let M := torusClosureSumCut a pairs μ R
        M ≠ 0 → 0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ := by
  refine exists_density_of_hasClosureTransport ha R hR
    (hasClosureTransport_of_row Fact.out R c r hrow hc) ?_
  obtain ⟨o⟩ := hR.nonempty
  refine ⟨⟨(o.val, true), fun h => ?_⟩⟩
  have h1 : o.val.2 = r := hrow _ o.property
  have h2 : o.val.2 + 1 = r := hrow _ (h.mpr o.property)
  simp [h1] at h2

end Density

end TNLean.PEPS
