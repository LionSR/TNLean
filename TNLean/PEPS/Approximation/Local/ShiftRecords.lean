/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.CoherentMarginals
public import TNLean.PEPS.Approximation.Local.WindowShifts
public import QICLean.Analysis.Norm.SchattenNorm

/-!
# Physical records for shifted tiles

Complete a vector on all unmarked sites by inserting basis zeros on the shift's columns and
basis ones on its remaining marked rows. This completion preserves the norm. For shifts
`t ≠ s`, the two sites with coordinates `(t,s)` and `(t+m,s)` carry opposite symbols in the
two completions. A width-`w` test misses at least one witness as soon as `w ≤ m`.

Local PEPS approximations on an open square, Section III.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w q : ℕ} [NeZero m]

/-- The marker configuration. The column rule has precedence at a crossing. -/
def markerBasis (hq : 2 ≤ q) (t : ZMod m) :
    ComplConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t) :=
  fun v ↦ if (v.val.1.val : ZMod m) = t then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- Insert the physical record at the marker sites, leaving the free-site amplitudes intact. -/
noncomputable def markedState (hq : 2 ≤ q) (t : ZMod m)
    (u : EuclideanSpace ℂ (RegionConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t))) :
    EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) :=
  WithLp.toLp 2 fun σ ↦
    let p := cutEquiv _ (unmarked L t) σ
    if p.2 = markerBasis hq t then u p.1 else 0

omit [NeZero m] in
/-- Adding the fixed original-site record is isometric. -/
@[simp] theorem norm_markedState (hq : 2 ≤ q) (t : ZMod m)
    (u : EuclideanSpace ℂ (RegionConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t))) :
    ‖markedState hq t u‖ = ‖u‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← (cutEquiv _ (unmarked L t)).symm.sum_comp]
  change (∑ p, ‖if ((cutEquiv _ (unmarked L t)) ((cutEquiv _ (unmarked L t)).symm p)).2 =
    markerBasis hq t then u ((cutEquiv _ (unmarked L t)) ((cutEquiv _ (unmarked L t)).symm p)).1
    else 0‖ ^ 2) = _
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (markerBasis hq t)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

omit [NeZero m] in
private theorem marker_forces (hq : 2 ≤ q) (t : ZMod m) (v : SquareLatticeVertex L L)
    (hv : v ∉ unmarked L t) (u) (σ) (h : σ v ≠ markerBasis hq t ⟨v, hv⟩) :
    markedState hq t u σ = 0 := by
  have hh : (cutEquiv _ (unmarked L t) σ).2 ≠ markerBasis hq t :=
    fun he ↦ h (congrFun he ⟨v, hv⟩)
  exact ite_eq_right_iff.mpr fun hc ↦ (hh hc).elim

/-- One of the two physical crossings witnessing distinct shifts lies outside any tested
subset of a width-`w` square. Its x-coordinate has residue `t` and its row has residue `s`. -/
theorem exists_crossing_outside (hL : 2 * m ≤ L) (hw : w ≤ m) (t s : ZMod m) (x y : ℕ)
    {R : Finset (SquareLatticeVertex L L)} (hR : R ⊆ window L w x y) :
    ∃ v ∉ R, (v.1.val : ZMod m) = t ∧ (v.2.val : ZMod m) = s := by
  have ht := t.val_lt
  have hs := s.val_lt
  let a : SquareLatticeVertex L L := (⟨t.val, by omega⟩, ⟨s.val, by omega⟩)
  let b : SquareLatticeVertex L L := (⟨t.val + m, by omega⟩, ⟨s.val, by omega⟩)
  by_cases ha : a ∈ R
  · refine ⟨b, ?_, by simp [b], by simp [b]⟩
    intro hb
    have hx := (Finset.mem_filter.mp (hR ha)).2.1
    have hx' := (Finset.mem_filter.mp (hR hb)).2.2.1
    change x ≤ t.val at hx
    change t.val + m < x + w at hx'
    omega
  · exact ⟨a, ha, by simp [a], by simp [a]⟩

omit [NeZero m] in
/-- A physical crossing of a marked column and a differently marked row, anywhere
outside the tested sites, kills the cross term on that test. -/
theorem markedState_hasExteriorRecord_of_crossing (hq : 2 ≤ q) {t s : ZMod m}
    (hts : t ≠ s) (u v) {R : Finset (SquareLatticeVertex L L)} {p : SquareLatticeVertex L L}
    (hp : p ∉ R) (hx : (p.1.val : ZMod m) = t) (hy : (p.2.val : ZMod m) = s) :
    HasExteriorRecord R (markedState hq t u) (markedState hq s v) := by
  have ht : p ∉ unmarked L t := by simp [unmarked, hx]
  have hs : p ∉ unmarked L s := by simp [unmarked, hy]
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by
    intro he
    exact Nat.zero_ne_one (congrArg Fin.val he)
  apply hasExteriorRecord_of_site hp h01
  · intro σ hσ
    exact marker_forces hq t p ht u σ (by simpa [markerBasis, hx] using hσ)
  · intro σ hσ
    exact marker_forces hq s p hs v σ (by simpa [markerBasis, hx, hts] using hσ)

/-- The actual two marker completions have an exterior record for every tested subset. -/
theorem markedState_hasExteriorRecord (hq : 2 ≤ q) (hL : 2 * m ≤ L) (hw : w ≤ m)
    {t s : ZMod m} (hts : t ≠ s) (u v) {x y : ℕ} {R : Finset (SquareLatticeVertex L L)}
    (hR : R ⊆ window L w x y) :
    HasExteriorRecord R (markedState hq t u) (markedState hq s v) := by
  obtain ⟨p, hp, hx, hy⟩ := exists_crossing_outside hL hw t s x y hR
  exact markedState_hasExteriorRecord_of_crossing hq hts u v hp hx hy

/-- Normalized vectors on the different free-site sets become an orthonormal family on the
single original open square. -/
theorem orthonormal_markedState (hq : 2 ≤ q) (hL : 2 * m ≤ L)
    (u : (t : ZMod m) → EuclideanSpace ℂ
      (RegionConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t))) (hu : ∀ t, ‖u t‖ = 1) :
    Orthonormal ℂ (fun t ↦ markedState hq t (u t)) := by
  apply orthonormal_of_exteriorRecords _ (by simpa using hu)
  intro t s hts
  exact ⟨∅, markedState_hasExteriorRecord hq hL (w := 0) (Nat.zero_le _) hts _ _
    (x := 0) (y := 0) (Finset.empty_subset _)⟩

/-- Uniformly superpose the physically marked branches. If each branch agrees with the target
on the tested subsets of its tile data, this one unit vector has full trace-norm error at most
`6w/m` on every subset of every window. -/
theorem markedSum_window_error (hq : 2 ≤ q) (hL : 3 * m ≤ L) (hw : w < m)
    (u : (t : ZMod m) → EuclideanSpace ℂ
      (RegionConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t))) (hu : ∀ t, ‖u t‖ = 1)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1)
    (hmatch : ∀ t i j x y R, R ⊆ window L w x y → R ⊆ dataSites hw t i j →
      regionState (markedState hq t (u t)) R = regionState Ω R) :
    let ψ := ∑ t, (Real.sqrt m : ℂ)⁻¹ • markedState hq t (u t)
    ‖ψ‖ = 1 ∧ ∀ x y R, R ⊆ window L w x y →
      traceNorm (regionState ψ R - regionState Ω R) ≤ 6 * w / m := by
  classical
  let c (_ : ZMod m) : ℂ := (Real.sqrt m : ℂ)⁻¹
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have prob (t : ZMod m) : ‖c t‖ ^ 2 = (m : ℝ)⁻¹ := by
    simp only [c, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hm.le]
  have total : ∑ t, ‖c t‖ ^ 2 = 1 := by simp [prob, ZMod.card, hm.ne']
  have orth := orthonormal_markedState hq (by omega : 2 * m ≤ L) u hu
  dsimp only
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, orth.inner_sum]
    simp only [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, one_pow]
    exact total
  · intro x y R hR
    let bad := badShifts m w x y
    have hb : (bad.card : ℝ) ≤ 3 * (w : ℝ) := by exact_mod_cast card_badShifts_le m w x y
    have he := traceNorm_regionState_sum_sub_le R _ orth c total badᶜ
      (fun _ _ _ hts ↦ markedState_hasExteriorRecord hq (by omega) hw.le hts _ _ hR) Ω hΩ
    have hz (t : ZMod m) (ht : t ∈ badᶜ) :
        regionState (markedState hq t (u t)) R = regionState Ω R := by
      obtain ⟨i, j, h⟩ := window_subset_dataSites hL hw (Finset.mem_compl.mp ht)
      exact hmatch t i j x y R hR (hR.trans h)
    have hsum : (∑ t ∈ badᶜ, ‖c t‖ ^ 2 * traceNorm
        (regionState (markedState hq t (u t)) R - regionState Ω R)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by rw [hz t ht, sub_self, traceNorm_zero, mul_zero]
    rw [hsum, zero_add, compl_compl] at he
    simp only [prob, Finset.sum_const, nsmul_eq_mul] at he
    apply he.trans
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

end TNLean.PEPS.Approximation.ShiftedTiling
