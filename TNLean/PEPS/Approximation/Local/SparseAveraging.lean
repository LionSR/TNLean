/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.SparseGeometry
public import QICLean.Analysis.Norm.SchattenNorm
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Average over distances to physical cuts

Increasing the exclusion distance by one adds at most four shifts per tested site.
Sum a geometric clustering estimate over these layers after a chosen initial distance.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m k : ℕ} [NeZero m]

omit [NeZero m] in
private theorem cutOffsets_succ (n : ℕ) :
    cutOffsets m (n + 1) = cutOffsets m n ∪ {(n : ZMod m), -(n : ZMod m)} := by
  ext t
  simp only [cutOffsets, Finset.range_add_one, Finset.image_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

omit [NeZero m] in
private theorem exclusions_succ (R : Finset (SquareLatticeVertex L L)) (n : ℕ) :
    let band : Finset (ZMod m) := {(n : ZMod m), -(n : ZMod m)}
    sparseExclusions m k (n + 1) R = sparseExclusions m k n R ∪ sparseBadShifts R band band := by
  dsimp only
  have hrow : (cutOffsets m (n + 1) ∪ (Finset.range (k + 1)).image Nat.cast) =
      (cutOffsets m n ∪ (Finset.range (k + 1)).image Nat.cast) ∪ {(n : ZMod m), -(n : ZMod m)} := by
    rw [cutOffsets_succ, Finset.union_right_comm]
  change sparseBadShifts R (cutOffsets m (n + 1))
    (cutOffsets m (n + 1) ∪ (Finset.range (k + 1)).image Nat.cast) =
    sparseBadShifts R (cutOffsets m n) (cutOffsets m n ∪ (Finset.range (k + 1)).image Nat.cast) ∪ _
  rw [hrow, cutOffsets_succ]
  ext t
  simp only [sparseBadShifts, Finset.mem_union, Finset.mem_biUnion,
    Finset.image_union]
  constructor
  · rintro ⟨v,hv,(hx | hx) | (hy | hy)⟩
    · exact Or.inl ⟨v,hv,Or.inl hx⟩
    · exact Or.inr ⟨v,hv,Or.inl hx⟩
    · exact Or.inl ⟨v,hv,Or.inr hy⟩
    · exact Or.inr ⟨v,hv,Or.inr hy⟩
  · rintro (⟨v,hv,hx | hy⟩ | ⟨v,hv,hx | hy⟩)
    · exact ⟨v,hv,Or.inl (Or.inl hx)⟩
    · exact ⟨v,hv,Or.inr (Or.inl hy)⟩
    · exact ⟨v,hv,Or.inl (Or.inr hx)⟩
    · exact ⟨v,hv,Or.inr (Or.inr hy)⟩

omit [NeZero m] in
/-- Enlarging the cut radius by one excludes at most four new shifts per tested site,
in addition to all shifts already excluded. -/
theorem sparseExclusions_layer (R : Finset (SquareLatticeVertex L L)) (k n : ℕ) :
    sparseExclusions m k n R ⊆ sparseExclusions m k (n + 1) R ∧
    ((sparseExclusions m k (n + 1) R) \ (sparseExclusions m k n R)).card ≤ 4 * R.card := by
  classical
  rw [exclusions_succ]
  refine ⟨Finset.subset_union_left, ?_⟩
  let B : Finset (ZMod m) := {(n : ZMod m), -(n : ZMod m)}
  have hc : B.card ≤ 2 := by exact (Finset.card_insert_le ..).trans_eq (by simp)
  have hs : ((sparseExclusions m k n R ∪ sparseBadShifts R B B) \ sparseExclusions m k n R) ⊆
      sparseBadShifts R B B := by
    intro t ht
    exact (Finset.mem_union.mp (Finset.mem_sdiff.mp ht).1).resolve_left (Finset.mem_sdiff.mp ht).2
  exact (Finset.card_le_card hs).trans ((card_sparseBadShifts_le R B B).trans
    (by linarith [Nat.mul_le_mul_left R.card (Nat.add_le_add hc hc)]))

private theorem exclusions_full (R : Finset (SquareLatticeVertex L L)) (hR : R.Nonempty)
    {n : ℕ} (hn : m ≤ n) : sparseExclusions m k n R = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro t
  obtain ⟨v,hv⟩ := hR
  let a : ZMod m := (v.1.val : ZMod m) - t
  have ha : a ∈ cutOffsets m n := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr (a.val_lt.trans_le hn),
      ZMod.natCast_zmod_val a⟩)
  exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨a,ha,sub_sub_cancel _ _⟩)⟩

/-- Sum the errors of the surviving shifts over all distances. The bound is independent of the size
of the square and of the total number of shifts. -/
theorem sparse_geometric_tail (R : Finset (SquareLatticeVertex L L)) (hR : R.Nonempty)
    (b : ℕ) (ρ A : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (f : ZMod m → ℝ)
    (hdec : ∀ (j : ℕ) (t : ZMod m), t ∉ sparseExclusions m k (b + j) R → f t ≤ A * ρ ^ j) :
    ∑ t ∈ (sparseExclusions m k b R)ᶜ, f t ≤ 4 * R.card * A * (1 - ρ)⁻¹ := by
  classical
  let E (j : ℕ) := sparseExclusions m k (b + j) R
  let mass (j : ℕ) := ∑ t ∈ (E j)ᶜ, f t
  have step (j : ℕ) : mass j ≤ 4 * R.card * A * ρ ^ j + mass (j + 1) := by
    obtain ⟨hsub,hcard⟩ := sparseExclusions_layer (m := m) R k (b + j)
    have hs : (E (j + 1))ᶜ ⊆ (E j)ᶜ := Finset.compl_subset_compl.mpr hsub
    have eq : (E j)ᶜ \ (E (j + 1))ᶜ = E (j + 1) \ E j := by ext t; simp; tauto
    have bound : ∑ t ∈ E (j + 1) \ E j, f t ≤ (4 * R.card : ℝ) * (A * ρ ^ j) := calc
      _ ≤ ∑ _t ∈ E (j + 1) \ E j, A * ρ ^ j :=
        Finset.sum_le_sum fun t ht ↦ hdec j t (Finset.mem_sdiff.mp ht).2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA (pow_nonneg hρ.le _))
        exact_mod_cast hcard
    change (∑ t ∈ (E j)ᶜ, f t) ≤ _
    rw [← Finset.sum_sdiff hs, eq]
    linarith only [bound, mul_assoc (4 * (R.card : ℝ)) A (ρ ^ j)]
  have iter (N : ℕ) : mass 0 ≤ 4 * R.card * A * (∑ j ∈ Finset.range N, ρ ^ j) + mass N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, step N]
  have hend : mass m = 0 := by simp [mass, E, exclusions_full R hR (Nat.le_add_left ..)]
  have h := iter m
  rw [hend, add_zero] at h
  have hg : ∑ j ∈ Finset.range m, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    simpa [Nat.Ico_zero_eq_range] using geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hρ.le hρ'
  exact h.trans (mul_le_mul_of_nonneg_left hg (by positivity))

variable {q : ℕ}

/-- A cut buffer of `c k` sites absorbs the complete matrix dimension factor for
any test of at most `k` sites. The residual decay depends only on additional distance. -/
theorem sparse_decay_after_buffer {κ : ℝ} {c a j : ℕ} (hq : 2 ≤ q)
    (hc : (q : ℝ) ^ 2 ≤ Real.exp (κ * c)) (ha : a ≤ k) :
    (q : ℝ) ^ (2 * a) * Real.exp (-κ * ((c * k + j : ℕ) : ℝ)) ≤ (Real.exp (-κ)) ^ j := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hp : (q : ℝ) ^ (2 * a) ≤ Real.exp ((k : ℝ) * (κ * c)) := by
    rw [Real.exp_natCast_mul, pow_mul]
    exact (pow_le_pow_right₀ (one_le_pow₀ hq') ha).trans (pow_le_pow_left₀ (by positivity) hc k)
  calc
    _ ≤ Real.exp ((k : ℝ) * (κ * c)) * Real.exp (-κ * ((c * k + j : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      push_cast
      congr 1
      ring

/-- For arbitrary normalized marked branches, the geometrically decaying good-branch
estimate yields one normalized superposition with full trace-norm error of order
`k²/m` on every tested set. -/
theorem markedSum_sparse_geometric (hL : 2 * m ≤ L) (hq : 2 ≤ q) (hk : 1 ≤ k)
    {c : ℕ} (hc : 1 ≤ c) {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hcq : (q : ℝ) ^ 2 ≤ Real.exp (κ * c))
    (u : (t : ZMod m) → EuclideanSpace ℂ
      (RegionConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t))) (hu : ∀ t, ‖u t‖ = 1)
    (Ω : EuclideanSpace ℂ (SquareLatticeVertex L L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (hdec : ∀ R : Finset (SquareLatticeVertex L L), R.card ≤ k → ∀ (n : ℕ), 1 ≤ n →
      ∀ t ∉ sparseExclusions m k n R,
      traceNorm (regionState (markedState hq t (u t)) R - regionState Ω R) ≤
        (q : ℝ) ^ (2 * R.card) * (2 * C * R.card * Real.exp (-κ * n))) :
    let ψ := ∑ t, (Real.sqrt m : ℂ)⁻¹ • markedState hq t (u t)
    ‖ψ‖ = 1 ∧ ∀ R : Finset (SquareLatticeVertex L L), R.card ≤ k →
      traceNorm (regionState ψ R - regionState Ω R) ≤
        (8 * C * (1 - Real.exp (-κ))⁻¹ + 8 * c + 4) * k ^ 2 / m := by
  classical
  let cwt (_ : ZMod m) : ℂ := (Real.sqrt m : ℂ)⁻¹
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have prob (t : ZMod m) : ‖cwt t‖ ^ 2 = (m : ℝ)⁻¹ := by
    simp only [cwt, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hm.le]
  have total : ∑ t, ‖cwt t‖ ^ 2 = 1 := by simp [prob, ZMod.card, hm.ne']
  have orth := orthonormal_markedState hq hL u hu
  dsimp only
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, orth.inner_sum]
    simp only [mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, one_pow]
    exact total
  intro R hR
  let b := c * k
  have hb : 0 < b := Nat.mul_pos hc hk
  let E := sparseExclusions m k b R
  let f (t : ZMod m) :=
    traceNorm (regionState (markedState hq t (u t)) R - regionState Ω R)
  let ρ := Real.exp (-κ)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ' : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have herr (j : ℕ) (t : ZMod m) (ht : t ∉ sparseExclusions m k (b + j) R) :
      f t ≤ (2 * C * R.card) * ρ ^ j := by
    apply (hdec R hR (b + j) (by omega) t ht).trans
    have h := sparse_decay_after_buffer (c := c) (j := j) hq hcq hR
    dsimp only [b, ρ]
    nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * C * R.card)]
  have htail : ∑ t ∈ Eᶜ, f t ≤ 4 * R.card * (2 * C * R.card) * (1 - ρ)⁻¹ := by
    by_cases hn : R.Nonempty
    · exact sparse_geometric_tail R hn b ρ (2 * C * R.card) hρ hρ' (by positivity) f herr
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      subst R
      apply (Finset.sum_nonpos (fun t ht ↦ by
        simpa using herr 0 t (Finset.mem_compl.mp ht))).trans_eq
      simp
  have hbad : (E.card : ℝ) ≤ R.card * (4 * (c : ℝ) * k + k + 1) := by
    exact_mod_cast (card_sparseExclusions_le R m k b).trans_eq (by dsimp [b]; ring)
  have he := traceNorm_regionState_sum_sub_le R _ orth cwt total Eᶜ
    (fun _ hi _ hij ↦ sparse_hasExteriorRecord hq (by omega) (X := cutOffsets m b)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hb,Nat.cast_zero⟩))
      (Finset.mem_compl.mp hi) hij _ _) Ω hΩ
  have hkr : (R.card : ℝ) ≤ k := by exact_mod_cast hR
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)
  have hb' : 2 * E.card ≤ (8 * (c : ℝ) + 4) * k ^ 2 := by
    have h := hbad.trans (mul_le_mul_of_nonneg_right hkr (by positivity))
    linarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr hk1)]
  have ht' : ∑ t ∈ Eᶜ, f t ≤ (8 * C * (1 - ρ)⁻¹) * k ^ 2 := by
    apply htail.trans
    have hs := mul_self_le_mul_self (show 0 ≤ (R.card : ℝ) by positivity) hkr
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity : 0 ≤ 8 * C) hden)]
  apply he.trans
  simp only [prob, compl_compl, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  change (m : ℝ)⁻¹ * (∑ t ∈ Eᶜ, f t) + 2 * ((E.card : ℝ) * (m : ℝ)⁻¹) ≤ _
  rw [div_eq_mul_inv]
  dsimp only [ρ] at ht'
  linarith only [mul_le_mul_of_nonneg_right (add_le_add ht' hb') (inv_nonneg.mpr hm.le)]

end TNLean.PEPS.Approximation.ShiftedTiling
