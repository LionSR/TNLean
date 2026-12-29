/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Prefix

/-!
# Returning after one period

For two equal windows a distance \(p\) apart, put \(u\) equal to the
intervening word. In the row space at distance \(p\) beyond the end of
the word, require successively longer prefixes \(1,u,u^2,\ldots,u^{K+1}\).
One inclusion is an equality. Hence every row after \(p\) further steps
can be obtained by prepending \(u\) to an earlier row from the same
restricted family. A linear section suffices, even when the shift has a kernel.
-/

@[expose] public section

noncomputable section

open Module Submodule
namespace MPSTensor.UniformBoundary

variable {d K N : ℕ}

variable {p : ℕ} {f : Series d} {v : List (Fin d)}

/-- Rows whose prefix begins with a specified word. -/
def starts (f : Series d) (z : List (Fin d)) (n : ℕ) :=
  span ℂ (row f '' {w | w.length = n ∧ z <+: w})

theorem starts_le (f : Series d) (z : List (Fin d)) (n : ℕ) :
    starts f z n ≤ rows f n := by
  refine span_le.mpr ?_
  rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
  exact row_mem_rows f hw

instance (f : Series d) (z : List (Fin d)) (n : ℕ) : FiniteDimensional ℂ (starts f z n) :=
  finiteDimensional_of_le (starts_le f z n)

/-- Reading one letter preserves the restriction on the initial segment. -/
theorem read_mem_starts (f : Series d) (z : List (Fin d)) (n : ℕ) (a : Fin d)
    {g : Series d} (hg : g ∈ starts f z n) : readWord [a] g ∈ starts f z (n + 1) := by
  refine (show starts f z n ≤ (starts f z (n + 1)).comap (readWord [a]) from
    span_le.mpr ?_) hg
  rintro _ ⟨w, ⟨hw, hp⟩, rfl⟩
  rw [SetLike.mem_coe, mem_comap, readWord_row]
  exact subset_span ⟨w ++ [a], ⟨by simp [hw], hp.trans ⟨[a], rfl⟩⟩, rfl⟩

private theorem starts_append (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (u z : List (Fin d)) (n : ℕ) :
    starts f (u ++ z) (n + u.length) ≤ (starts f z n).map (addEnd u) := by
  refine span_le.mpr ?_
  rintro _ ⟨w, ⟨hw, ⟨t, rfl⟩⟩, rfl⟩
  simp only [List.length_append] at hw
  exact ⟨row f (z ++ t), subset_span ⟨z ++ t, ⟨by rw [List.length_append]; omega,
    ⟨t, rfl⟩⟩, rfl⟩, (addEnd_row hc _ _).trans (by rw [List.append_assoc])⟩

private theorem exists_equal {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : ℕ → Submodule ℂ V) [∀ i, FiniteDimensional ℂ (U i)]
    (hle : ∀ i, U (i + 1) ≤ U i) (hr : finrank ℂ (U 0) ≤ K) :
    ∃ i ≤ K, U i = U (i + 1) := by
  by_contra! hn
  have hs (i : ℕ) (hi : i ≤ K + 1) : finrank ℂ (U i) + i ≤ K := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have hlt := finrank_lt_finrank_of_lt (lt_of_le_of_ne (hle i) (hn i (by omega)).symm)
      specialize ih (by omega)
      omega
  have := hs (K + 1) le_rfl
  omega

/-- The short period of the windows gives a surjection at the end of a block.
Only the dimension at this one further cut is used for stabilization. -/
theorem exists_return (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hr : finrank ℂ (rows f (v.length + p)) ≤ K)
    (hp : p ≤ K) (hv : K ^ 2 + p ≤ v.length)
    (he : v.take (K ^ 2) = (v.drop p).take (K ^ 2)) :
    ∃ z, z <+: v ∧ starts f z (v.length + p) ≤
      (starts f z v.length).map (addEnd (v.take p)) := by
  let U (i : ℕ) := starts f (v.take (i * p)) (v.length + p)
  have hle (i : ℕ) : U (i + 1) ≤ U i := by
    refine span_le.mpr ?_
    rintro _ ⟨w, ⟨hw, hpre⟩, rfl⟩
    have h : v.take (i * p) <+: v.take ((i + 1) * p) := by
      simpa only [List.take_take, min_eq_left (Nat.mul_le_mul_right p (Nat.le_succ i))]
        using List.take_prefix (i * p) (v.take ((i + 1) * p))
    exact subset_span ⟨w, ⟨hw, h.trans hpre⟩, rfl⟩
  obtain ⟨i, hi, h⟩ := exists_equal U hle ((finrank_mono (starts_le _ _ _)).trans hr)
  refine ⟨v.take (i * p), List.take_prefix _ _, ?_⟩
  change U i ≤ _
  rw [h]
  have hip : i * p ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul hi hp
  have htake := congrArg (List.take (i * p)) he.symm
  simp only [List.take_take, min_eq_left hip] at htake
  unfold U
  rw [Nat.add_mul, one_mul, Nat.add_comm (i * p), List.take_add, htake]
  simpa only [List.length_take, min_eq_left (by omega : p ≤ v.length)] using
    starts_append hc (v.take p) (v.take (i * p)) v.length

/-- A linear choice of preimages in the smaller space. -/
theorem lift_linear {V W X : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (g : V →ₗ[ℂ] X) (h : W →ₗ[ℂ] X) (hsub : LinearMap.range g ≤ LinearMap.range h) :
    ∃ L : V →ₗ[ℂ] W, ∀ x, h (L x) = g x := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective h.rangeRestrict
    (LinearMap.range_rangeRestrict h)
  let F := g.codRestrict (LinearMap.range h) (fun x ↦ hsub ⟨x, rfl⟩)
  exact ⟨s ∘ₗ F, fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hs (F x))⟩

end MPSTensor.UniformBoundary
