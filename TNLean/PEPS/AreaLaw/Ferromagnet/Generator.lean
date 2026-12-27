/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Interaction
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Normed

/-!
# The converse for ordered heat kernels

Differentiate the lattice inequality against a stationary pair at time zero.
An off-diagonal rate can survive only when one of the two resulting pairs
is diagonal. Testing against different spectators also identifies the rates.
We allow directed rates and deduce reality from the kernels themselves.
-/

@[expose] public section

open Filter Topology NormedSpace Matrix Finset
open scoped Matrix.Norms.Operator

namespace ManyBody.Ferromagnet

noncomputable section

private theorem initial_le {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (h₀ : f 0 = g 0) (h : ∀ t, 0 ≤ t → f t ≤ g t) : a ≤ b := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [zero_add, h₀, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h t ht'.le) le_rfl) (by positivity)

section Derivative

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DistribLattice Ω]
  {L : Matrix Ω Ω ℂ}

omit [DistribLattice Ω] in
private theorem coord_deriv (L : Matrix Ω Ω ℂ) (x y : Ω) :
    HasDerivAt (fun t : ℝ ↦ (exp (t • L) x y).re) (L x y).re 0 ∧
    HasDerivAt (fun t : ℝ ↦ (exp (t • L) x y).im) (L x y).im 0 := by
  have H : HasDerivAt (fun t : ℝ ↦ exp (t • L)) L 0 := by
    simpa using! hasDerivAt_exp_smul_const (𝕂 := ℝ) L (0 : ℝ)
  have hc := (continuous_id (X := Matrix Ω Ω ℂ)).matrix_elem x y
  have hd := (hc.tendsto L).comp H.tendsto_slope_zero
  constructor
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [Function.comp_def] using! (Complex.continuous_re.tendsto _).comp hd
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [Function.comp_def] using! (Complex.continuous_im.tendsto _).comp hd

/-- Real kernels have a real generator. -/
theorem generator_real (h : L.GeneratesMTP2) (x y : Ω) : (L x y).im = 0 := by
  have ht := (coord_deriv L x y).2
  have hz := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  exact le_antisymm (initial_le ht hz ((h 0 le_rfl).1 _ _) fun t ht ↦ ((h t ht).1 x y).le)
    (initial_le hz ht ((h 0 le_rfl).1 _ _).symm fun t ht ↦ ((h t ht).1 x y).ge)

/-- Every off-diagonal generator entry is nonnegative. -/
theorem generator_nonneg (h : L.GeneratesMTP2) {x y : Ω} (hxy : x ≠ y) :
    0 ≤ (L x y).re := by
  exact initial_le (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (coord_deriv L x y).1
    (by simp [hxy]) fun t ht ↦ (h t ht).2.1 (x, y)

private theorem initial_minor (h : L.GeneratesMTP2) (x y z : Ω) :
    (L x y).re + (if x = y then (L z z).re else 0) ≤
      (if x ⊔ z = y ⊔ z then (L (x ⊓ z) (y ⊓ z)).re else 0) +
      (if x ⊓ z = y ⊓ z then (L (x ⊔ z) (y ⊔ z)).re else 0) := by
  have hf := (coord_deriv L x y).1.mul (coord_deriv L z z).1
  have hg := (coord_deriv L (x ⊓ z) (y ⊓ z)).1.mul (coord_deriv L (x ⊔ z) (y ⊔ z)).1
  have he : (x ⊔ z = y ⊔ z ∧ x ⊓ z = y ⊓ z) ↔ x = y :=
    ⟨fun ⟨a, b⟩ ↦ eq_of_inf_eq_sup_eq b a, by rintro rfl; simp⟩
  have H := initial_le hf hg (by
    simp [Matrix.one_apply, apply_ite Complex.re, mul_ite, ← ite_and, he])
    fun t ht ↦ (h t ht).2.2 (x, y) (z, z)
  simpa [Matrix.one_apply, apply_ite Complex.re, mul_ite, ite_mul] using H

variable {σ : Type} [DistribLattice σ] {m : ℕ}
  (e : Fin m × σ ≃o Ω)

private theorem rate_le [DecidableEq σ] (h : L.GeneratesMTP2) {a b : Fin m} (hab : a ≠ b)
    (u v : σ) (c : Fin m) (w : σ) :
    (L (e (a, u)) (e (b, v))).re ≤
      (if a ⊔ c = b ⊔ c ∧ u ⊔ w = v ⊔ w then
        (L (e (a ⊓ c, u ⊓ w)) (e (b ⊓ c, v ⊓ w))).re else 0) +
      (if a ⊓ c = b ⊓ c ∧ u ⊓ w = v ⊓ w then
        (L (e (a ⊔ c, u ⊔ w)) (e (b ⊔ c, v ⊔ w))).re else 0) := by
  simpa only [← e.map_inf, ← e.map_sup, e.injective.eq_iff, Prod.mk_inf_mk, Prod.mk_sup_mk,
    Prod.mk.injEq, hab, false_and, ite_false, add_zero] using
    initial_minor h (e (a, u)) (e (b, v)) (e (c, w))

/-- A change in two different factors has zero rate. -/
theorem no_simultaneous (h : L.GeneratesMTP2) {a b : Fin m} (hab : a ≠ b)
    {u v : σ} (huv : u ≠ v) : L (e (a, u)) (e (b, v)) = 0 := by
  classical
  have hne : e (a, u) ≠ e (b, v) := by simp [hab]
  refine Complex.ext (le_antisymm ?_ (generator_nonneg h hne)) (generator_real h _ _)
  simpa [sup_eq_left.mpr (inf_le_left (a := u) (b := v)),
    sup_eq_left.mpr (inf_le_right (a := u) (b := v)),
    inf_eq_left.mpr (le_sup_left (a := a) (b := b)),
    inf_eq_left.mpr (le_sup_right (a := a) (b := b)), hab, huv] using
    rate_le e h hab u v (a ⊔ b) (u ⊓ v)

private theorem same_ordered (h : L.GeneratesMTP2) {a b : Fin m} (hab : a ≠ b)
    {u v : σ} (huv : u ≤ v) :
    (L (e (a, u)) (e (b, u))).re = (L (e (a, v)) (e (b, v))).re := by
  classical
  apply le_antisymm
  · simpa [sup_eq_right.mpr huv, sup_eq_left.mpr (inf_le_left (a := a) (b := b)),
      sup_eq_left.mpr (inf_le_right (a := a) (b := b)),
      inf_eq_right.mpr inf_le_left, inf_eq_right.mpr inf_le_right, hab] using
      rate_le e h hab u u (a ⊓ b) v
  · simpa [inf_eq_right.mpr huv, inf_eq_left.mpr (le_sup_left (a := a) (b := b)),
      inf_eq_left.mpr (le_sup_right (a := a) (b := b)),
      sup_eq_right.mpr le_sup_left, sup_eq_right.mpr le_sup_right, hab] using
      rate_le e h hab v v (a ⊔ b) u

/-- The rate of a move is independent of all the other sites. -/
theorem spectator_independent (h : L.GeneratesMTP2) {a b : Fin m} (hab : a ≠ b)
    (u v : σ) : (L (e (a, u)) (e (b, u))).re = (L (e (a, v)) (e (b, v))).re :=
  (same_ordered e h hab (inf_le_left (b := v))).symm.trans (same_ordered e h hab inf_le_right)

/-- Skipping an intermediate level has zero rate, in either direction. -/
theorem no_skip (h : L.GeneratesMTP2) {a b c : Fin m}
    (hc : a < c ∧ c < b ∨ b < c ∧ c < a) (u : σ) :
    (L (e (a, u)) (e (b, u))).re = 0 := by
  classical
  have hab : a ≠ b := by omega
  have h₁ : a ⊔ c ≠ b ⊔ c := by
    rcases hc with ⟨l, r⟩ | ⟨l, r⟩
    · rw [sup_eq_right.mpr l.le, sup_eq_left.mpr r.le]; exact r.ne
    · rw [sup_eq_left.mpr r.le, sup_eq_right.mpr l.le]; exact r.ne'
  have h₂ : a ⊓ c ≠ b ⊓ c := by
    rcases hc with ⟨l, r⟩ | ⟨l, r⟩
    · rw [inf_eq_left.mpr l.le, inf_eq_right.mpr r.le]; exact l.ne
    · rw [inf_eq_right.mpr r.le, inf_eq_left.mpr l.le]; exact l.ne'
  refine le_antisymm ?_ (generator_nonneg h (by simp [hab]))
  simpa [h₁, h₂] using rate_le e h hab u u c u

end Derivative

section Sites

variable {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ}
  {L : Matrix (Config fun i ↦ Fin (n i)) (Config fun i ↦ Fin (n i)) ℂ}

open SpinModel

private def readTransition (h : L.GeneratesMTP2) (i : V)
    (u : ∀ j : {v // v ≠ i}, Fin (n j.val)) : Transition (n i) where
  rate a b := if a = b then 0 else
    (L ((splitSite n i).symm (a, u)) ((splitSite n i).symm (b, u))).re
  diag a := by simp
  nonneg a b := by
    split
    · exact le_rfl
    · rename_i hab
      exact generator_nonneg h (by simp [hab])
  band a b hab := by
    by_contra! hb
    obtain ⟨c, hc⟩ : ∃ c : Fin (n i), a < c ∧ c < b ∨ b < c ∧ c < a := by
      by_cases hlt : a < b
      · exact ⟨⟨a.val + 1, by omega⟩, by simp only [Fin.lt_def]; omega⟩
      · exact ⟨⟨b.val + 1, by omega⟩, by simp only [Fin.lt_def]; omega⟩
    exact hab (by simp [no_skip (splitSite n i).symm h hc u])

/-- Matrix elements of a single-site transition in the original basis. -/
theorem onSite_entry {i : V} (K : Transition (n i)) (x y : Config fun j ↦ Fin (n j)) :
    K.onSite (splitSite n i) x y =
      (K.rate (x i) (y i) : ℂ) *
      (if (splitSite n i x).2 = (splitSite n i y).2 then 1 else 0) := by
  simp only [Transition.onSite, submatrix_apply, kroneckerMap_apply]
  rfl

private theorem recover_rates (h : L.GeneratesMTP2) :
    ∃ K : ∀ i, Transition (n i),
    L = diagonal (fun x ↦ ((L x x).re : ℂ)) + ∑ i, (K i).onSite (splitSite n i) := by
  cases isEmpty_or_nonempty (Config fun i ↦ Fin (n i)) with
  | inl hem =>
    exact ⟨fun _ ↦ Transition.adjacent (fun _ ↦ 0) (fun _ ↦ le_rfl),
      Matrix.ext fun x ↦ isEmptyElim x⟩
  | inr hex =>
    obtain ⟨z⟩ := hex
    let K := fun i ↦ readTransition h i (splitSite n i z).2
    refine ⟨K, ?_⟩
    apply Matrix.ext
    intro x y
    rw [Matrix.add_apply, Matrix.sum_apply]
    by_cases he : x = y
    · subst y
      simp [onSite_entry, Transition.diag, Complex.ext_iff, generator_real h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    rw [diagonal_apply_ne _ he, zero_add, sum_eq_single i, onSite_entry]
    · let e := splitSite n i
      by_cases hs : (e x).2 = (e y).2
      · have H := spectator_independent e.symm h (a := x i) (b := y i) hi (e x).2 (e z).2
        have hx : e.symm (x i, (e x).2) = x := e.symm_apply_apply x
        have hy : e.symm (y i, (e x).2) = y := by rw [hs]; exact e.symm_apply_apply y
        rw [hx, hy] at H
        rw [ite_eq_left hs, mul_one]
        exact Complex.ext (by simpa [K, readTransition, hi, e] using H) (generator_real h _ _)
      · rw [ite_eq_right hs, mul_zero]
        simpa using no_simultaneous e.symm h (a := (e x).1) (b := (e y).1) hi hs
    · intro j _ hji
      have hj : (splitSite n j x).2 ≠ (splitSite n j y).2 :=
        fun hxy ↦ hi (congrFun hxy ⟨i, hji.symm⟩)
      rw [onSite_entry, ite_eq_right hj, mul_zero]
    · simp

/-- **Heat-kernel characterization in the specified order.** The diagonal
of the generator is supermodular. Every off-diagonal entry is a one-site
nearest-level rate, the same for every spectator configuration. In particular
the equivalence applies to the negative of a real symmetric Hamiltonian. -/
theorem generatesMTP2_iff_sites :
    L.GeneratesMTP2 ↔
      (∀ x y, (L x x).re + (L y y).re ≤
        (L (x ⊓ y) (x ⊓ y)).re + (L (x ⊔ y) (x ⊔ y)).re) ∧
      ∃ K : ∀ i, Transition (n i),
        L = diagonal (fun x ↦ ((L x x).re : ℂ)) + ∑ i, (K i).onSite (splitSite n i) := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_, recover_rates h⟩, ?_⟩
  · simpa using initial_minor h x x y
  · rintro ⟨hd, K, he⟩
    exact he.symm ▸ (generatesMTP2_diagonal hd).add
      (GeneratesMTP2.sum _ _ fun i _ ↦ (K i).onSite_generates (splitSite n i))

/-- On products of finite chains the original sufficient model class is exact. -/
theorem isTransverseFerromagnet_iff_generatesMTP2 :
    IsTransverseFerromagnet L ↔ (-L).GeneratesMTP2 := by
  refine ⟨IsTransverseFerromagnet.generates, fun h ↦ ?_⟩
  obtain ⟨hd, K, he⟩ := generatesMTP2_iff_sites.mp h
  exact ⟨fun x ↦ ((-L) x x).re, hd, V, ‹_›, n,
    fun i ↦ ∀ j : {v // v ≠ i}, Fin (n j.val), inferInstance, inferInstance,
    K, splitSite n, he⟩

end Sites

end

end ManyBody.Ferromagnet
