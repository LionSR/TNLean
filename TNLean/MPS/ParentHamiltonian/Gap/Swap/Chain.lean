/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Swap.Comparison
public import TNLean.Algebra.CyclePoincare

/-!
# Sharp lower bounds for swap chains

An open chain with positive edge weights and an optional nonnegative
closing weight is series-reducible. Thus the scalar spectral gap bounds
the swap gap in every finite-dimensional unitary representation. For
unit edges the results below give the finite-size constants explicitly.
-/

@[expose] public section

noncomputable section

open Equiv ZMod
open scoped BigOperators InnerProductSpace

namespace ManyBody.Swap

variable {V : Type*} {n : ℕ}

/-- The list of bonds along the sites `f 0, …, f n` with internal weights
`w` and a closing weight `p`. The zero closing weight gives an open chain. -/
def chain (f : Fin (n + 1) → V) (w : Fin n → ℝ) (p : ℝ) : List (Edge V) :=
  ⟨f (Fin.last n), f 0, p⟩ ::
    List.ofFn fun i : Fin n ↦ ⟨f i.castSucc, f i.succ, w i⟩

/-- Successively eliminate sites from the beginning of the chain, leaving
one vertex and a loop. The weights in the interior may vary arbitrarily. -/
theorem isSeriesReducible_chain [DecidableEq V] {f : Fin (n + 1) → V}
    {w : Fin n → ℝ} {p : ℝ} (hf : Function.Injective f) (hw : ∀ i, 0 < w i) (hp : 0 ≤ p) :
    IsSeriesReducible (Finset.univ.image f) (chain f w p) := by
  induction n generalizing p with
  | zero =>
    have he : Finset.univ.image f = {f 0} := by ext; simp
    rw [he, chain, List.ofFn_zero]
    exact IsSeriesReducible.single _ _
  | succ n ih =>
    let g := f ∘ Fin.succ
    have hg : Function.Injective g := hf.comp (Fin.succ_injective _)
    have h₀ : f 0 ∉ Finset.univ.image g := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact Fin.succ_ne_zero i (hf hi)
    have he : Finset.univ.image f = insert (f 0) (Finset.univ.image g) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
    have ht := add_pos_of_nonneg_of_pos hp (hw 0)
    rw [he, chain, List.ofFn_succ]
    refine IsSeriesReducible.series h₀ hp (hw 0).le ht ?_
    exact ih hg (w := w ∘ Fin.succ) (fun i ↦ hw i.succ)
      (div_nonneg (mul_nonneg hp (hw 0).le) ht.le)

theorem edgeSum_chain (f : Fin (n + 1) → V) (w : Fin n → ℝ) (p : ℝ) (d : V → V → ℝ) :
    edgeSum (chain f w p) d = p * d (f (Fin.last n)) (f 0) +
      ∑ i : Fin n, w i * d (f i.castSucc) (f i.succ) := by
  simp [edgeSum, chain, List.map_ofFn, List.sum_ofFn]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (ρ : Perm (Fin (n + 1)) →* E ≃ₗᵢ[ℂ] E)

/-- Action of the weighted chain with its closing edge displayed separately. -/
theorem laplacian_chain_apply (w : Fin n → ℝ) (p : ℝ) (x : E) :
    laplacian ρ (chain id w p) x =
      (p : ℂ) • (x - ρ (swap (Fin.last n) 0) x) +
      ∑ i : Fin n, (w i : ℂ) • (x - ρ (swap i.castSucc i.succ) x) := by
  simp [laplacian, chain, List.map_ofFn, List.sum_ofFn, LinearMap.sum_apply]

/-- All edges of a ring, written using cyclic successors. -/
theorem laplacian_ring_apply (x : E) :
    laplacian ρ (chain id (fun _ ↦ 1) 1) x =
      ∑ i : Fin (n + 1), (x - ρ (swap i (i + 1)) x) := by
  rw [laplacian_chain_apply, Fin.sum_univ_castSucc, add_comm]
  simp only [Complex.ofReal_one, one_smul, Fin.last_add_one, Fin.coeSucc_eq_succ]

variable [FiniteDimensional ℂ E] {x : E}

/-- The scalar lower bound transfers with no loss on a weighted chain
with an arbitrary nonnegative closing weight. -/
theorem chain_re_inner_ge {w : Fin n → ℝ} {p δ : ℝ} (hw : ∀ i, 0 < w i)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (h : ∀ f : Fin (n + 1) → ℂ, ∃ c : ℂ, δ * (∑ i, ‖f i - c‖ ^ 2) ≤
      p * ‖f (Fin.last n) - f 0‖ ^ 2 +
      ∑ i : Fin n, w i * ‖f i.castSucc - f i.succ‖ ^ 2)
    (hx : x ∈ (fixedSpace ρ Finset.univ)ᗮ) :
    δ * ‖x‖ ^ 2 ≤ (⟪x, laplacian ρ (chain id w p) x⟫_ℂ).re := by
  have hr := isSeriesReducible_chain (V := Fin (n + 1)) Function.injective_id hw hp
  rw [Finset.image_id] at hr
  refine hr.re_inner_ge ρ hδ ?_ hx
  intro f
  simpa only [edgeSum_chain, id_eq] using h f

/-- The open-chain gap bound for the sum of identity minus swap. -/
theorem path_re_inner_ge (hx : x ∈ (fixedSpace ρ Finset.univ)ᗮ) :
    2 * cycleFourierGap (n + 1 + (n + 1)) * ‖x‖ ^ 2 ≤
      (⟪x, laplacian ρ (chain id (fun _ ↦ 1) 0) x⟫_ℂ).re := by
  refine chain_re_inner_ge ρ (fun _ ↦ one_pos) le_rfl
    (mul_nonneg zero_le_two (cycleFourierGap_pos (by omega)).le) ?_ hx
  intro f
  simpa using Fin.path_poincare f

/-- The ring gap bound for the sum of identity minus swap. -/
theorem ring_re_inner_ge (hn : 2 ≤ n + 1) (hx : x ∈ (fixedSpace ρ Finset.univ)ᗮ) :
    2 * cycleFourierGap (n + 1) * ‖x‖ ^ 2 ≤
      (⟪x, laplacian ρ (chain id (fun _ ↦ 1) 1) x⟫_ℂ).re := by
  refine chain_re_inner_ge ρ (fun _ ↦ one_pos) zero_le_one
    (mul_nonneg zero_le_two (cycleFourierGap_pos hn).le) ?_ hx
  intro f
  obtain ⟨c, h⟩ := Fin.cycle_poincare f
  refine ⟨c, ?_⟩
  conv_rhs at h => rw [Fin.sum_univ_castSucc, add_comm]
  simpa only [one_mul, Fin.coeSucc_eq_succ, Fin.last_add_one] using h

end ManyBody.Swap
