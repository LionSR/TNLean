/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.ParentGap

/-!
# Comparing the microscopic parent with the coarse parent

The comparison uses distortion of distances to subspaces only on a fixed
block and its circuit light cone. In particular it never uses the condition
number of the filter on the entire box.
-/

@[expose] public section

noncomputable section

open Finset ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires.Parent

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {T : E →L[ℂ] E} {U : Submodule ℂ E}

/-- Orthogonalizing after transporting all the kernels preserves the
unique common ground vector up to application of the filter. -/
theorem ground [Fintype ι] [Nonempty ι] (A : ι → Submodule ℂ E)
    (ht : Function.Injective T) {Ω : E} (h : (⨅ i, A i) = Submodule.span ℂ {Ω}) :
    LinearMap.ker (hamiltonian fun i ↦ image T (A i)) = Submodule.span ℂ {T Ω} := by
  simp only [kernel, image, ← Submodule.map_iInf T.toLinearMap ht, h, Submodule.map_span,
    Set.image_singleton]
  rfl

/-- An elementary estimate by distance to any member of the subspace. -/
theorem dist_le (x : E) {y : E} (hy : y ∈ U) : ‖Uᗮ.starProjection x‖ ≤ ‖x - y‖ := by
  have he : Uᗮ.starProjection y = 0 :=
    Uᗮ.starProjection_apply_eq_zero_iff.mpr (U.le_orthogonal_orthogonal hy)
  simpa only [map_sub, he, sub_zero] using Uᗮ.norm_starProjection_apply_le (x - y)

theorem dist_image_le (hT : ‖T - 1‖ ≤ 1 / 2) (x : E) :
    ‖(image T U)ᗮ.starProjection (T x)‖ ≤ 2 * ‖Uᗮ.starProjection x‖ := by
  refine (dist_le _ (show T (U.starProjection x) ∈ image T U from
    ⟨_, U.starProjection_apply_mem _, rfl⟩)).trans ?_
  rw [← map_sub, ← Submodule.starProjection_orthogonal_val]
  have h := movement hT (Uᗮ.starProjection x)
  exact (norm_le_norm_sub_add _ (Uᗮ.starProjection x)).trans
    (by linarith only [h, norm_nonneg (Uᗮ.starProjection x)])

theorem dist_le_image (hT : ‖T - 1‖ ≤ 1 / 2) (x : E) :
    ‖Uᗮ.starProjection x‖ ≤ 2 * ‖(image T U)ᗮ.starProjection (T x)‖ := by
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp ((image T U).starProjection_apply_mem (T x))
  change T y = _ at he
  refine (dist_le x hy).trans ((lower hT le_rfl _).trans_eq ?_)
  rw [map_sub, he, Submodule.starProjection_orthogonal_val]

/-- A two-chunk block and the microscopic checks it covers. The open input
gap is given in projection form, including inherited endpoint checks. -/
structure Patch (U : Submodule ℂ E) (A : κ → Submodule ℂ E) (S : Finset κ) (g : ℝ) where
  T : E →L[ℂ] E
  close : ‖T - 1‖ ≤ 1 / 2
  B : Submodule ℂ E
  V : κ → Submodule ℂ E
  sub : ∀ j ∈ S, B ≤ V j
  gap : ∀ x : E, g * ‖Bᗮ.starProjection x‖ ^ 2 ≤ ∑ j ∈ S, ‖(V j)ᗮ.starProjection x‖ ^ 2
  coarse : U = image T B
  micro : ∀ j ∈ S, A j = image T (V j)

variable {A : κ → Submodule ℂ E} {S : Finset κ} {g : ℝ}

theorem Patch.le (p : Patch U A S g) {j : κ} (hj : j ∈ S) : U ≤ A j := by
  rw [p.coarse, p.micro j hj]
  exact Submodule.map_mono (p.sub _ hj)

theorem Patch.compare (p : Patch U A S g) (hg : 0 ≤ g) (y : E) :
    g * ‖Uᗮ.starProjection y‖ ^ 2 ≤ 16 * ∑ j ∈ S, ‖(A j)ᗮ.starProjection y‖ ^ 2 := by
  obtain ⟨T, close, B, V, _, gap, rfl, micro⟩ := p
  have ht : Function.Injective T.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have h := lower close le_rfl x
    change T x = 0 at hx
    simpa [hx] using h
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective ht y
  change T x = y at hx
  rw [← hx]
  have hs : ∑ j ∈ S, ‖(V j)ᗮ.starProjection x‖ ^ 2 ≤
      4 * ∑ j ∈ S, ‖(A j)ᗮ.starProjection (T x)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [micro _ hj]
    exact (pow_le_pow_left₀ (norm_nonneg _) (dist_le_image close x) 2).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (dist_image_le close x) 2) hg).trans ?_
  linarith only [gap x, hs]

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem sum_cover (C : ι → Finset κ) (f : κ → ℝ) (hf : ∀ j, 0 ≤ f j)
    {r : ℕ} (h : ∀ j, (univ.filter fun i ↦ j ∈ C i).card ≤ r) :
    ∑ i, ∑ j ∈ C i, f j ≤ r * ∑ j, f j := by
  have he (i : ι) : ∑ j ∈ C i, f j = ∑ j, if j ∈ C i then f j else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [he]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h j)) (hf j)

/-- In particular, when a microscopic term is covered at most twice the
half-gap transfers with coefficient `g / 64`. -/
theorem microscopic_gap {U : ι → Submodule ℂ E} (hc : Gap U (1 / 2))
    (C : ι → Finset κ) (hp : ∀ i, Patch (U i) A (C i) g) (hg : 0 < g)
    (hcover : ∀ j, ∃ i, j ∈ C i) {r : ℕ} (hr : 0 < r)
    (hcount : ∀ j, (univ.filter fun i ↦ j ∈ C i).card ≤ r) : Gap A (g / (32 * r)) := by
  intro v hv
  have hsub : (⨅ i, U i) ≤ ⨅ j, A j := by
    refine le_iInf fun j ↦ ?_
    obtain ⟨i, hi⟩ := hcover j
    exact (iInf_le U i).trans ((hp i).le hi)
  have he := hc v (Submodule.orthogonal_le hsub hv)
  have ha := sum_le_sum (s := univ) (fun i _ ↦ (hp i).compare hg.le v)
  rw [← mul_sum, ← mul_sum] at ha
  have hs := sum_cover C (fun j ↦ ‖(A j)ᗮ.starProjection v‖ ^ 2) (fun _ ↦ sq_nonneg _) hcount
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [ha, hs, mul_le_mul_of_nonneg_left he hg.le]

end TNLean.MPS.AreaLaw.FilteredWires.Parent

end
