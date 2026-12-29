/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.SectorStorage.Packing
public import TNLean.Spectrum.BinPacking.Classification
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Real.Cardinality

/-!
# Spectral points for exact storage with several costs

A sector of dimension `d` and cost vector `x` contributes a weight `w d x`.
The value of a direct sum is the sum of its weights. Under tensor products
dimensions multiply and costs add. Exact storage may move a sector to a
coordinatewise cheaper output.

The additive, unital, multiplicative values monotone under this comparison
are exactly the sums with weights `d ^ α * exp (-β ⋅ x)`, where `α ≥ 1`
and every component of `β` is nonnegative. No continuity is assumed.
The dimension factor uses the classification for bin packing.
-/

@[expose] public section

noncomputable section
namespace SectorStorage

variable {J : Type*} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Add the contributions of all alternatives, including repeated sectors. -/
def value (w : ℕ+ → (J → ℝ) → ℝ) (D : ι → ℕ+) (a : ι → J → ℝ) : ℝ :=
  ∑ i, w (D i) (a i)

/-- A spectral point is specified by its values on individual sectors.
Only monotonicity on finite exact encodings is required. -/
structure IsSpectral (w : ℕ+ → (J → ℝ) → ℝ) : Prop where
  unit : w 1 0 = 1
  mul : ∀ d e x y, w (d * e) (x + y) = w d x * w e y
  mono : ∀ {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (D : I → ℕ+) (E : K → ℕ+) (a : I → J → ℝ) (b : K → J → ℝ),
    Nonempty (Encoding (fun i ↦ D i) (fun k ↦ E k) (fun k i ↦ a i ≤ b k)) →
      value w E b ≤ value w D a

variable {w : ℕ+ → (J → ℝ) → ℝ}

/-- The product rule on sectors gives the product rule for arbitrary families. -/
theorem IsSpectral.value_prod (h : IsSpectral w) (D : ι → ℕ+) (E : κ → ℕ+)
    (a : ι → J → ℝ) (b : κ → J → ℝ) :
    value w (fun p : ι × κ ↦ D p.1 * E p.2) (fun p ↦ a p.1 + b p.2) =
      value w D a * value w E b := by
  simp only [value, Fintype.sum_prod_type, h.mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- A larger dimension and lower costs can only increase the value. -/
theorem IsSpectral.single (h : IsSpectral w) {d e : ℕ+} {x y : J → ℝ}
    (hd : e ≤ d) (hx : x ≤ y) : w e y ≤ w d x := by
  have he := h.mono (fun _ : Unit ↦ d) (fun _ : Unit ↦ e) (fun _ ↦ x) (fun _ ↦ y)
    (encoding_of_assignment (fun _ ↦ ()) (fun _ ↦ hx)
      (by intro i; cases i; simpa using (PNat.coe_le_coe e d).mpr hd))
  simpa [value] using he

/-- Two scalar sectors fit into one two-dimensional sector. -/
theorem IsSpectral.two_le (h : IsSpectral w) : 2 ≤ w 2 0 := by
  have he := h.mono (fun _ : Unit ↦ 2) (fun _ : Bool ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (encoding_of_assignment (fun _ ↦ ()) (fun _ ↦ le_rfl) (by intro i; cases i; decide))
  simpa [value, h.unit, Fintype.sum_bool, one_add_one_eq_two] using he

/-- The restriction to zero cost has the usual dimension exponent. -/
theorem IsSpectral.dimension (h : IsSpectral w) :
    ∃ α : ℝ, 1 ≤ α ∧ ∀ d : ℕ+, w d 0 = ((d : ℕ) : ℝ) ^ α := by
  have hm : Monotone (fun d ↦ w d 0) := fun _ _ he ↦ h.single he le_rfl
  have hp (d : ℕ+) : 0 < w d 0 := by
    have hh := hm ((PNat.coe_le_coe 1 d).mp d.pos)
    exact lt_of_lt_of_le (by simpa only [h.unit] using zero_lt_one (α := ℝ)) hh
  refine ⟨Real.logb 2 (w 2 0), (Real.le_logb_iff_rpow_le (by norm_num) (hp 2)).mpr
    (by simpa using h.two_le), ?_⟩
  exact BinPacking.eq_rpow_logb_of_monotone_of_map_mul hm
    (fun d e ↦ by simpa only [add_zero] using h.mul d e 0 0) hp

/-- Reversing all costs gives an inverse. Halving them gives a square root. -/
theorem IsSpectral.pos (h : IsSpectral w) (x : J → ℝ) : 0 < w 1 x := by
  have hn : w 1 x ≠ 0 := by
    intro he
    have hu := h.mul 1 1 x (-x)
    simp [he, h.unit] at hu
  have ha : (fun j ↦ x j / 2) + (fun j ↦ x j / 2) = x := by
    ext j
    simp [add_halves]
  have hs := h.mul 1 1 (fun j ↦ x j / 2) (fun j ↦ x j / 2)
  rw [one_mul, ha] at hs
  exact lt_of_le_of_ne (hs.symm ▸ mul_self_nonneg _) (Ne.symm hn)

/-- The cost dependence at dimension one is an additive functional after taking logs. -/
def IsSpectral.price (h : IsSpectral w) : (J → ℝ) →+ ℝ where
  toFun x := -Real.log (w 1 x)
  map_zero' := by simp [h.unit]
  map_add' x y := by
    have hm := h.mul 1 1 x y
    rw [one_mul] at hm
    rw [hm, Real.log_mul (h.pos x).ne' (h.pos y).ne', neg_add]

theorem IsSpectral.monotone_price (h : IsSpectral w) : Monotone h.price := by
  intro x y he
  exact neg_le_neg (Real.log_le_log (h.pos y) (h.single le_rfl he))

private theorem linear_of_monotone (g : ℝ →+ ℝ) (hg : Monotone g) (x : ℝ) :
    g x = g 1 * x := by
  have hc : ∃ t, ContinuousAt g t := by
    by_contra! h
    exact Set.not_countable_univ (α := ℝ)
      (hg.countable_not_continuousAt.mono fun t _ ↦ h t)
  obtain ⟨t, ht⟩ := hc
  have hz : Continuous g := by
    apply continuous_of_continuousAt_zero g
    have h' : ContinuousAt (fun y ↦ g (y + t) - g t) 0 :=
      (ContinuousAt.comp (f := fun y : ℝ ↦ y + t) (g := g)
        (by simpa using ht) (continuousAt_id.add continuousAt_const)).sub continuousAt_const
    simpa only [map_add, add_sub_cancel_right] using h'
  rw [mul_comm (g 1) x]
  simpa only [smul_eq_mul, mul_one] using map_real_smul g hz x 1

variable [Fintype J]

/-- Every cost carries a nonnegative price, with no regularity assumption. -/
theorem IsSpectral.price_eq (h : IsSpectral w) :
    ∃ β : J → ℝ, 0 ≤ β ∧ ∀ x : J → ℝ, h.price x = ∑ j, β j * x j := by
  classical
  refine ⟨fun j ↦ h.price (Pi.single j 1), ?_, ?_⟩
  · intro j
    simpa using h.monotone_price (show 0 ≤ Pi.single (M := fun _ : J ↦ ℝ) j 1 from
      Pi.single_nonneg.mpr zero_le_one)
  intro x
  calc
    h.price x = h.price (∑ j, Pi.single j (x j)) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      let g : ℝ →+ ℝ := {
        toFun := fun t ↦ h.price (Pi.single j t)
        map_zero' := by simp
        map_add' := fun a b ↦ by rw [Pi.single_add, map_add] }
      exact linear_of_monotone g (fun _ _ he ↦ h.monotone_price (Pi.single_le_single.mpr he)) _

/-- The contribution of a sector to a partition sum. -/
def weight (α : ℝ) (β : J → ℝ) (d : ℕ+) (x : J → ℝ) : ℝ :=
  ((d : ℕ) : ℝ) ^ α * Real.exp (-(∑ j, β j * x j))

/-- The inequality for arbitrary finite families allows a separate cost
for each coordinate of each input and output sector. -/
theorem value_le_of_encoding [DecidableEq κ] {α : ℝ} {β : J → ℝ}
    (hα : 1 ≤ α) (hβ : 0 ≤ β) {D : ι → ℕ+} {E : κ → ℕ+}
    {a : ι → J → ℝ} {b : κ → J → ℝ}
    (h : Nonempty (Encoding (fun i ↦ D i) (fun k ↦ E k) (fun k i ↦ a i ≤ b k))) :
    value (weight α β) E b ≤ value (weight α β) D a := by
  classical
  obtain ⟨f, ha, hf⟩ := encoding_iff_assignment.mp h
  unfold value weight
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let X : κ → ℝ := fun k ↦ (E k : ℕ)
  let W := Real.exp (-(∑ j, β j * a i j))
  have hx (k : κ) : 0 ≤ X k := Nat.cast_nonneg _
  calc
    _ ≤ ∑ k with f k = i, X k ^ α * W := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
        (Real.rpow_nonneg (hx k) _)
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hβ j)
      rw [← (Finset.mem_filter.mp hk).2]
      exact ha k j
    _ ≤ ((D i : ℕ) : ℝ) ^ α * W := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine (Real.sum_rpow_le_rpow_sum _ (fun k _ ↦ hx k) hα).trans ?_
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ hx k) ?_ (zero_le_one.trans hα)
      dsimp only [X]
      exact_mod_cast hf i

/-- All the displayed weights are unital, multiplicative and monotone. -/
theorem isSpectral_weight {α : ℝ} {β : J → ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    IsSpectral (weight α β) where
  unit := by simp [weight]
  mul d e x y := by
    simp only [weight, PNat.mul_coe, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _)
      (Nat.cast_nonneg _), Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add, Real.exp_add]
    ring
  mono _ _ _ _ he := value_le_of_encoding hα hβ he

/-- Classification of additive, multiplicative monotones for exact storage.
The only parameters are a dimension exponent at least one and a nonnegative
price for each cost. -/
theorem isSpectral_iff :
    IsSpectral w ↔ ∃ α : ℝ, ∃ β : J → ℝ, 1 ≤ α ∧ 0 ≤ β ∧ w = weight α β := by
  constructor
  · intro h
    obtain ⟨α, hα, hd⟩ := h.dimension
    obtain ⟨β, hβ, hb⟩ := h.price_eq
    refine ⟨α, β, hα, hβ, ?_⟩
    funext d x
    have hm := h.mul d 1 0 x
    rw [mul_one, zero_add, hd] at hm
    rw [hm, weight, ← hb]
    simp only [IsSpectral.price, AddMonoidHom.coe_mk, ZeroHom.coe_mk, neg_neg,
      Real.exp_log (h.pos x)]
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact isSpectral_weight hα hβ

end SectorStorage
