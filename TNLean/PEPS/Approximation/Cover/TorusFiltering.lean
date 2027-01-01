/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.TorusStripCover
public import TNLean.PEPS.Approximation.Cover.StripPropagation

/-!
# Alternating strip filters on an actual torus

The output of a common number of sweeps on two arbitrary subunit
vectors is approximately invariant under all partial evolutions.
The estimate depends only on geometry, local interaction bounds,
and the choices of filter precision and maximum number of sweeps.
-/

@[expose] public section

open ManyBody Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {a l d r : ℕ} {b δ : ℝ} {s : ℝ≥0}

section General

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {X : V → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : ι → Finset V} {Φ : Interaction X S} {g : SimpleGraph V}
    {v : EuclideanSpace ℂ (Config X)}

omit [Fintype ι] in
theorem StableWithin.mono {ε η : ℝ → ℝ} (h : StableWithin Φ ε v)
    (he : ∀ T, 0 ≤ T → ε T ≤ η T) : StableWithin Φ η v :=
  fun W T t ht ↦ (h W T t ht).trans (he T ((abs_nonneg _).trans ht))

theorem TermBounds.total (h : TermBounds g Φ a l b)
    {x : ι → V} (hx : ∀ i, x i ∈ S i) (J : Finset ι) :
    ∑ i ∈ J, ‖Φ.term i‖ ≤ Fintype.card V * b := by
  calc
    _ = ∑ y : V, ∑ i ∈ J.filter (fun i ↦ x i = y), ‖Φ.term i‖ := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _ : V, b := by
      refine Finset.sum_le_sum fun y _ ↦ le_trans ?_ (h.budget y)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ norm_nonneg _)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ hx i⟩
    _ = _ := by simp

end General

variable {n h m : ℕ} [Fact (1 < n)] [Fact (1 < h)] [NeZero m]
    {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex n h)}
    {x : ι → TorusVertex n h}
    {X : TorusVertex n h → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Φ : Interaction X S} {u v : EuclideanSpace ℂ (Config X)}

/-- The volume-dependent propagation term, stopping cost and energy cost. -/
noncomputable def stripDefect (n h l d m r : ℕ) (b δ T : ℝ) : ℝ :=
  2 * ((n * h : ℕ) * b) * (2 * l * b) ^ (d + 1) * T ^ (d + 2) / (d + 2).factorial +
    2 * Real.sqrt (2 / r) + 3 * Real.sqrt (2 * T * (m * δ))

/-- The same two families are applied to both inputs, in the same order. -/
noncomputable def torusSweep (Φ : Interaction X S) (x : ι → TorusVertex n h)
    (m : ℕ) [NeZero m] (s : ℝ≥0) :=
  sweep (stripTerms Φ (bands x m 10)) (stripTerms Φ (bands x m 0)) s

private theorem torus_error (hx : ∀ i, x i ∈ S i)
    (hb : TermBounds (torusGraph n h) Φ a l b)
    (hn : 20 * m * ((d + 1) * a) ≤ n) (T : ℝ) (hT : 0 ≤ T) :
    (torusCover hx hb.diam hn).error Φ l r b δ T ≤ stripDefect n h l d m r b δ T := by
  let c := torusCover hx hb.diam hn
  have he : ∑ i ∈ c.omitted, ‖Φ.term i‖ ≤ (n * h : ℕ) * b := by
    simpa only [TorusVertex, Fintype.card_prod, ZMod.card] using hb.total hx c.omitted
  have hl : c.centers.length = m := length_bands _ _ _
  have hk : c.endpoints.length = m := length_bands _ _ _
  change c.error _ _ _ _ _ _ ≤ _
  rw [StripCover.error, hl, hk, propagationError, stripDefect,
    add_assoc _ (Real.sqrt _) (2 * Real.sqrt _), ← one_add_mul]
  norm_num
  have := hb.pos
  gcongr
  simpa only [Nat.cast_mul] using he

/-- **Uniform subfamily estimate.** The number of sweeps is chosen
before the partial Hamiltonian and even before the time budget. -/
theorem exists_stable_torus_pair (hx : ∀ i, x i ∈ S i)
    (hb : TermBounds (torusGraph n h) Φ a l b)
    (hn : 20 * m * ((d + 1) * a) ≤ n)
    (hδ : 0 < δ) (hs : 1 ≤ (s : ℝ) * δ ^ 2)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hr : 0 < r) :
    let f := torusSweep Φ x m s
    let ε := stripDefect n h l d m r b δ
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      StableWithin Φ ε (f^[j] u) ∧ StableWithin Φ ε (f^[j] v) := by
  obtain ⟨j, hj, hj', hu', hv'⟩ := (torusCover hx hb.diam hn).exists_stable_pair
    hb hδ hs hu hv hr
  exact ⟨j, hj, hj', hu'.mono (torus_error hx hb hn), hv'.mono (torus_error hx hb hn)⟩

end TNLean.PEPS.TorusCover
