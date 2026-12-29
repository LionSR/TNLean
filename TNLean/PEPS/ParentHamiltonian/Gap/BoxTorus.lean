/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoxAutocorrelation
public import TNLean.PEPS.ParentHamiltonian.Gap.BoxComparison
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a box of bond weights to a gap on a higher-dimensional torus

Compare arbitrary real profiles, including sums of squares. Profiles live
on the integer lattice with zero padding. Reduction modulo the period
leaves every nonzero overlap unchanged if the period exceeds twice the
box length. This isolates the geometric part of a weighted Knabe test from
the operators, which can vary freely from bond to bond.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder

namespace TNLean.PEPS.BoxWeights.Torus

open TNLean.PEPS.BoxWeights.Lattice BoxComparison

variable {d ℓ L : ℕ} {α : Type*}

/-- The bond labelled `(i,x)` enters `x` from `x - axis i`. -/
def cells (ℓ : ℕ) (i : Fin d) : Finset (Vec d) :=
  Fintype.piFinset fun j ↦ Icc (if j = i then 1 else 0) (ℓ : ℤ)

theorem mem_cells {x : Vec d} {i : Fin d} :
    x ∈ cells ℓ i ↔ ∀ j, (if j = i then 1 else 0) ≤ x j ∧ x j ≤ ℓ := by
  simp [cells]

theorem card_cells (i : Fin d) :
    (cells ℓ i).card = ℓ * (ℓ + 1) ^ (d - 1) := by
  rw [cells, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)]
  have he : ∀ j ∈ (univ : Finset (Fin d)).erase i,
      #(Icc (if j = i then 1 else 0) (ℓ : ℤ)) = ℓ + 1 := by
    intro j hj
    rw [ite_eq_right (ne_of_mem_erase hj), Int.card_Icc]
    omega
  rw [prod_congr rfl he, ite_eq_left rfl, Int.card_Icc, prod_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, mul_comm]
  simp

/-- The displacement of the heads of two bonds sharing a vertex. -/
def incident (i j : Fin d) (z : Vec d) : Prop :=
  z = 0 ∨ z = axis j ∨ z = -axis i ∨ z = axis j - axis i

/-- The sum of all profile overlaps at a displacement. -/
def score [Fintype α] (w : Fin d → Vec d → α → ℝ) (i j : Fin d) (z : Vec d) : ℝ :=
  ∑' x, ∑ a, w i x a * w j (x + z) a

/-- Sufficient data for the weighted box comparison. Only one profile needs
a lower bound on its mass. The remaining squares adjust the pair coefficients.
Here `ε` is the maximum error allowed at a collinear touching pair. -/
structure Test [Fintype α] (ℓ : ℕ) (w : Fin d → Vec d → α → ℝ)
    (a : α) (S q k ε : ℝ) : Prop where
  support : ∀ i x, x ∉ cells ℓ i → ∀ b, w i x b = 0
  mass : ∀ i, S ≤ ∑' x, w i x a
  self : ∀ i, score w i i 0 ≤ q
  parallel : ∀ i z, (z = axis i ∨ z = -axis i) → |score w i i z - k| ≤ ε
  corner : ∀ i j, i ≠ j → ∀ z, incident i j z → score w i j z = k
  disjoint : ∀ i j z, ¬ incident i j z → score w i j z ≤ k

/-- The periodic lattice. -/
abbrev Grid (d L : ℕ) := Fin d → ZMod L

/-- Directed representatives of undirected bonds on the torus. -/
abbrev Bond (d L : ℕ) := Fin d × Grid d L

/-- Reduction modulo the period. -/
def reduce (L : ℕ) : Vec d →+ Grid d L where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- All bonds in an open box of `ℓ+1` sites per side, translated by `t`. -/
def window (ℓ : ℕ) [NeZero L] (t : Grid d L) : Finset (Bond d L) :=
  univ.filter fun e ↦ e.2 - t ∈ (cells ℓ e.1).image (reduce L)

/-- Two bonds share no end, in which case their projections must commute. -/
def Separate (e f : Bond d L) : Prop :=
  e.2 ≠ f.2 ∧ e.2 ≠ f.2 - reduce L (axis f.1) ∧
    e.2 - reduce L (axis e.1) ≠ f.2 ∧
    e.2 - reduce L (axis e.1) ≠ f.2 - reduce L (axis f.1)

private def Small (ℓ : ℕ) (z : Vec d) : Prop := ∀ i, -(ℓ : ℤ) ≤ z i ∧ z i ≤ ℓ

private lemma small_sub {x y : Vec d} {i j : Fin d}
    (hx : x ∈ cells ℓ i) (hy : y ∈ cells ℓ j) : Small ℓ (y - x) := by
  intro k
  have := mem_cells.mp hx k
  have := mem_cells.mp hy k
  simp only [Pi.sub_apply]
  split_ifs at * <;> omega

private lemma small_incident (hℓ : 0 < ℓ) {i j : Fin d} {z : Vec d}
    (hz : incident i j z) : Small ℓ z := by
  intro k
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [Pi.zero_apply, Pi.neg_apply, Pi.sub_apply, axis] <;>
    (try split_ifs) <;> omega

private lemma small_injective (hL : 2 * ℓ < L) {x y : Vec d} (hx : Small ℓ x)
    (hy : Small ℓ y) (he : reduce L x = reduce L y) : x = y := by
  funext i
  have hc : (x i : ZMod L) = y i := congrFun he i
  have := hx i
  have := hy i
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc) (by omega))).symm

variable {w : Fin d → Vec d → α → ℝ} {a : α} {S q k ε : ℝ}

private def period (ℓ : ℕ) (w : Fin d → Vec d → α → ℝ)
    (i : Fin d) (x : Grid d L) (b : α) : ℝ :=
  ∑ y ∈ cells ℓ i, if reduce L y = x then w i y b else 0

variable [Fintype α]

private lemma at_lift (T : Test ℓ w a S q k ε) (hL : 2 * ℓ < L)
    {i : Fin d} {x : Vec d} (hx : x ∈ cells ℓ i) {z : Vec d} (hz : Small ℓ z)
    (j : Fin d) (b : α) : period ℓ w j (reduce L x + reduce L z) b = w j (x + z) b := by
  have he (y : Vec d) (hy : y ∈ cells ℓ j) :
      reduce L y = reduce L x + reduce L z ↔ y = x + z := by
    refine ⟨fun h ↦ ?_, by rintro rfl; rw [map_add]⟩
    have hd : reduce L (y - x) = reduce L z := by rw [map_sub, h, add_sub_cancel_left]
    exact (sub_eq_iff_eq_add'.mp (small_injective hL (small_sub hx hy) hz hd))
  unfold period
  rw [sum_congr rfl (g := fun y ↦ if y = x + z then w j y b else 0)
    (fun y hy ↦ by simp only [he y hy]), sum_ite_eq']
  split
  · rfl
  · exact (T.support _ _ ‹_› b).symm


variable [NeZero L]

private def translated (ℓ : ℕ) (w : Fin d → Vec d → α → ℝ)
    (p : Grid d L × α) (e : Bond d L) : ℝ :=
  period ℓ w e.1 (e.2 - p.1) p.2

omit [Fintype α] in
private lemma translated_support (p : Grid d L × α) (e : Bond d L)
    (he : e ∉ window ℓ p.1) : translated ℓ w p e = 0 := by
  simp only [window, mem_filter, mem_univ, true_and] at he
  exact sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦ he (mem_image.mpr ⟨y, hy, h⟩)

omit [Fintype α] in
private lemma period_sum (i : Fin d) (b : α) (F : Grid d L → ℝ) :
    ∑ x, period ℓ w i x b * F x = ∑ y ∈ cells ℓ i, w i y b * F (reduce L y) := by
  simp only [period, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ by simp [ite_mul]

private lemma period_pair (e f : Bond d L) :
    coefficient (translated ℓ w) e f =
      ∑ x ∈ cells ℓ e.1, ∑ b, w e.1 x b *
        period ℓ w f.1 (reduce L x + (f.2 - e.2)) b := by
  let Δ := f.2 - e.2
  have he (t : Grid d L) : f.2 - t = e.2 - t + Δ := by unfold Δ; abel
  simp only [coefficient, translated, Fintype.sum_prod_type]
  conv_lhs => simp only [he]
  rw [sum_comm, sum_comm (s := cells ℓ e.1)]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← period_sum (F := fun x ↦ period ℓ w f.1 (x + (f.2 - e.2)) b)]
  exact (Equiv.subLeft e.2).sum_comp fun x ↦
    period ℓ w e.1 x b * period ℓ w f.1 (x + Δ) b

private lemma coefficient_lift (T : Test ℓ w a S q k ε) (hL : 2 * ℓ < L)
    {e f : Bond d L} {z : Vec d} (hz : Small ℓ z) (he : f.2 - e.2 = reduce L z) :
    coefficient (translated ℓ w) e f = score w e.1 f.1 z := by
  rw [period_pair, he, score, tsum_eq_sum (s := cells ℓ e.1)]
  · exact sum_congr rfl fun _ hx ↦ sum_congr rfl fun b _ ↦ by
      rw [at_lift T hL hx hz]
  · intro x hx
    simp [T.support _ _ hx]

private lemma coefficient_far {e f : Bond d L}
    (h : ¬ ∃ z, Small ℓ z ∧ f.2 - e.2 = reduce L z) :
    coefficient (translated ℓ w) e f = 0 := by
  rw [period_pair]
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
  refine sum_eq_zero fun y hy ↦ ite_eq_right fun he ↦ ?_
  exact h ⟨_, small_sub hx hy, by rw [map_sub, he, add_sub_cancel_left]⟩

variable [DecidableEq α]

private def selected (a : α) (p : Grid d L × α) : ℝ := if a = p.2 then 1 else 0

private lemma translated_mass (T : Test ℓ w a S q k ε) (e : Bond d L) :
    S ≤ ∑ p, selected a p * translated ℓ w p e := by
  simp only [Fintype.sum_prod_type, selected, translated, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  refine (T.mass e.1).trans_eq ?_
  have hp := period_sum (w := w) (ℓ := ℓ) e.1 a (fun _ : Grid d L ↦ 1)
  simp only [mul_one] at hp
  rw [tsum_eq_sum (s := cells ℓ e.1) (fun x hx ↦ T.support _ _ hx a), ← hp]
  exact ((Equiv.subLeft e.2).sum_comp _).symm

/-- Number of translates per bond. -/
def multiplicity (d ℓ : ℕ) : ℝ := (ℓ : ℝ) * (ℓ + 1 : ℝ) ^ (d - 1)

private lemma coverage (a : α) (e : Bond d L) :
    (∑ p : Grid d L × α with e ∈ window ℓ p.1, selected a p ^ 2) ≤ multiplicity d ℓ := by
  have he (t : Grid d L) :
      ∑ b, (if e ∈ window ℓ t then selected a (t, b) ^ 2 else 0) =
      if e.2 - t ∈ (cells ℓ e.1).image (reduce L) then (1 : ℝ) else 0 := by
    simp only [window, mem_filter, mem_univ, true_and]
    split <;> simp [*, selected, ite_pow]
  rw [sum_filter, Fintype.sum_prod_type]
  simp_rw [he]
  let C := (cells ℓ e.1).image (reduce L)
  refine ((Equiv.subLeft e.2).sum_comp (fun x ↦ if x ∈ C then (1 : ℝ) else 0)).trans_le ?_
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hc : C.card ≤ ℓ * (ℓ + 1) ^ (d - 1) := card_image_le.trans_eq (card_cells _)
  unfold multiplicity
  exact_mod_cast hc


omit [NeZero L] in
private lemma meet_iff {e f : Bond d L} :
    ¬ Separate e f ↔ ∃ z, incident e.1 f.1 z ∧ f.2 - e.2 = reduce L z := by
  constructor
  · intro h
    by_cases h₁ : e.2 = f.2
    · exact ⟨0, Or.inl rfl, by rw [h₁, sub_self, map_zero]⟩
    by_cases h₂ : e.2 = f.2 - reduce L (axis f.1)
    · exact ⟨_, Or.inr (Or.inl rfl), by rw [h₂]; abel⟩
    by_cases h₃ : e.2 - reduce L (axis e.1) = f.2
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [← h₃, map_neg]; abel⟩
    have h₄ : e.2 - reduce L (axis e.1) = f.2 - reduce L (axis f.1) :=
      by_contra fun h₄ ↦ h ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by rw [map_sub, sub_eq_iff_eq_add.mp h₄.symm]; abel⟩
  · rintro ⟨z, hz, he⟩ ⟨h₁, h₂, h₃, h₄⟩
    rcases hz with rfl | rfl | rfl | rfl
    · rw [map_zero] at he
      exact h₁ (sub_eq_zero.mp he).symm
    · exact h₂ (by rw [sub_eq_iff_eq_add.mp he]; abel)
    · rw [map_neg] at he
      exact h₃ (by rw [sub_eq_iff_eq_add.mp he]; abel)
    · rw [map_sub] at he
      exact h₄ (by rw [sub_eq_iff_eq_add.mp he]; abel)

private def nextTo (e : Bond d L) : Finset (Bond d L) :=
  {(e.1, e.2 + reduce L (axis e.1)), (e.1, e.2 - reduce L (axis e.1))}

omit [NeZero L] in
private lemma mem_nextTo {e f : Bond d L} :
    f ∈ nextTo e ↔ f.1 = e.1 ∧
      (f.2 - e.2 = reduce L (axis e.1) ∨ f.2 - e.2 = -reduce L (axis e.1)) := by
  simp only [nextTo, mem_insert, mem_singleton, Prod.ext_iff, sub_eq_iff_eq_add']
  simp only [sub_eq_add_neg, and_or_left]

omit [NeZero L] in
private lemma nextTo_symm (e f : Bond d L) : f ∈ nextTo e ↔ e ∈ nextTo f := by
  rw [mem_nextTo, mem_nextTo]
  by_cases h : f.1 = e.1
  · rw [h, ← neg_sub f.2, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
  · simp [h, Ne.symm h]

omit [NeZero L] in
private lemma nextTo_card (e : Bond d L) : (nextTo e).card ≤ 2 := by
  unfold nextTo
  exact (card_insert_le _ _).trans (by simp)

omit [DecidableEq α] in
private lemma pair {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : Test ℓ w a S q k ε) (hℓ : 0 < ℓ) (hL : 2 * ℓ < L) (hk : 0 < k)
    (P : Bond d L → Module.End ℂ E) (hc : ∀ e f, Separate e f → Commute (P e) (P f))
    (e f : Bond d L) (hef : e ≠ f) :
    (f ∈ nextTo e ∧ |coefficient (translated ℓ w) e f - k| ≤ ε) ∨
    (Commute (P e) (P f) ∧ coefficient (translated ℓ w) e f ≤ k) ∨
    coefficient (translated ℓ w) e f = k := by
  by_cases h : Separate e f
  · refine Or.inr (Or.inl ⟨hc e f h, ?_⟩)
    by_cases hs : ∃ z, Small ℓ z ∧ f.2 - e.2 = reduce L z
    · obtain ⟨z, hz, he⟩ := hs
      rw [coefficient_lift T hL hz he]
      exact T.disjoint _ _ _ fun hi ↦ meet_iff.mpr ⟨z, hi, he⟩ h
    · exact (coefficient_far hs).trans_le hk.le
  obtain ⟨z, hz, he⟩ := meet_iff.mp h
  rw [coefficient_lift T hL (small_incident hℓ hz) he]
  by_cases hd : e.1 = f.1
  · have h₀ : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at he
      exact hef (Prod.ext hd (sub_eq_zero.mp he).symm)
    rw [← hd] at hz ⊢
    have ha : z = axis e.1 ∨ z = -axis e.1 := by
      rcases hz with h | h | h | h
      · exact (h₀ h).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (h₀ (h.trans (sub_self _))).elim
    refine Or.inl ⟨mem_nextTo.mpr ⟨hd.symm, ?_⟩, T.parallel _ _ ha⟩
    rw [he]
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (map_neg _ _)
  · exact Or.inr (Or.inr (T.corner _ _ hd z hz))


omit [DecidableEq α] in
/-- **A weighted box test on the torus.** The hypotheses on the operators
are projections, commutation for disjoint bonds and local spectral gaps on
all translated open boxes. No homogeneity or ground-space assumption enters. -/
theorem Test.gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : Test ℓ w a S q k ε) (hℓ : 0 < ℓ) (hL : 2 * ℓ < L)
    (hS : 0 ≤ S) (hk : 0 < k) (hε : 0 ≤ ε)
    (P : Bond d L → Module.End ℂ E) (hP : ∀ e, (P e).IsSymmetricProjection)
    (hc : ∀ e f, Separate e f → Commute (P e) (P f))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : ∀ t, ∀ μ : ℂ, Module.End.HasEigenvalue (∑ e ∈ window ℓ t, P e) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (∑ e, P e) μ →
      μ = 0 ∨ (((γ * (S ^ 2 / multiplicity d ℓ) - (q - k + 2 * ε)) / k : ℝ) : ℂ) ≤ μ := by
  classical
  have hr : 0 < multiplicity d ℓ := by unfold multiplicity; positivity
  have hq (e : Bond d L) : coefficient (translated ℓ w) e e ≤ q := by
    have hz : Small ℓ (0 : Vec d) := fun i ↦ by simp
    rw [coefficient_lift T hL hz (by rw [sub_self, map_zero])]
    exact T.self _
  have h := uniform_gap (β := Grid d L × α) (ι := Bond d L) (m := 2)
    (r := multiplicity d ℓ) (S := S) (k := k) (ε := ε) (q := q)
    P hP (fun p ↦ window ℓ p.1) (translated ℓ w)
    (translated_support (ℓ := ℓ) (w := w) (L := L))
    hγ (fun p ↦ hg p.1) (selected a) hr hS (coverage (ℓ := ℓ) (L := L) a)
    (translated_mass T) nextTo nextTo_symm nextTo_card hk hε hq (pair T hℓ hL hk P hc)
  rw [Nat.cast_ofNat] at h
  exact h

end TNLean.PEPS.BoxWeights.Torus
