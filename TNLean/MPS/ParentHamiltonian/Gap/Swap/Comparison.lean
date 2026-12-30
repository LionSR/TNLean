/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Swap.Orbit
import QICLean.Analysis.Order.LowEnergyPerturbation

/-!
# From the scalar graph gap to the swap gap

For networks reducible by series elimination, every Poincaré lower bound
for the scalar Laplacian holds unchanged for the weighted sum of
`1 - ρ (swap i j)` on the orthogonal complement of the fixed vectors,
in every finite-dimensional unitary representation of the permutations.
The graph may involve just a subset of the sites of the representation.

This is the series-reducible case of Aldous' spectral gap comparison.
The proof combines the two-edge inequality with the scalar profile of a
vector invariant away from one site. Paths and rings are applications.
-/

@[expose] public section

noncomputable section

open Equiv
open scoped BigOperators InnerProductSpace

namespace ManyBody.Swap

variable {V E : Type*} [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {δ : ℝ}

private theorem re_inner_ge_of_eigenvectors {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    {U : Submodule ℂ E} (hU : U ≤ LinearMap.ker H)
    (he : ∀ y ∈ Uᗮ, y ≠ 0 → ∀ μ : ℝ, H y = (μ : ℂ) • y → δ ≤ μ)
    {x : E} (hx : x ∈ Uᗮ) :
    δ * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  have hi (y) (_ : y ∈ Uᗮ) : H y ∈ Uᗮ := by
    intro z hz
    rw [← hH, LinearMap.mem_ker.mp (hU hz), inner_zero_left]
  have hs := hH.restrict_invariant hi
  let b := hs.eigenvectorBasis rfl
  let μ := hs.eigenvalues rfl
  let w : Uᗮ := ⟨x, hx⟩
  have hm (i) : δ ≤ μ i := by
    apply he (b i) (b i).property _ _ (congrArg Subtype.val (hs.apply_eigenvectorBasis rfl i))
    exact fun h ↦ b.orthonormal.ne_zero i (Subtype.ext h)
  have hw : ‖w‖ ^ 2 = ∑ i, ‖(b.repr w) i‖ ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
  change δ * ‖w‖ ^ 2 ≤ (⟪w, H.restrict hi w⟫_ℂ).re
  rw [hw, b.re_inner_apply_eq_sum_of_eigen μ _ (hs.apply_eigenvectorBasis rfl), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

variable {S : Finset V} {G : List (Edge V)} (ρ : Perm V →* E ≃ₗᵢ[ℂ] E)

omit [FiniteDimensional ℂ E] in
private theorem edgeSum_series_le (x : E) (a v b : V) (G : List (Edge V))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
    edgeSum (⟨a, b, p * q / (p + q)⟩ :: G) (fun i j ↦ ‖x - ρ (swap i j) x‖ ^ 2) ≤
    edgeSum (⟨a, v, p⟩ :: ⟨v, b, q⟩ :: G) (fun i j ↦ ‖x - ρ (swap i j) x‖ ^ 2) := by
  simp only [edgeSum_cons, ← add_assoc]
  exact add_le_add_left (series_le ρ x a v b hp hq hpq) _

/-- Comparison with the single-particle Laplacian. The sum of squared
displacements is twice the quadratic form of the swap Laplacian. -/
theorem IsSeriesReducible.energy_ge (h : IsSeriesReducible S G) (hδ : 0 ≤ δ)
    (hp : HasPoincareBound G S δ) {x : E} (hx : x ∈ (fixedSpace ρ S)ᗮ) :
    2 * δ * ‖x‖ ^ 2 ≤ edgeSum G fun a b ↦ ‖x - ρ (swap a b) x‖ ^ 2 := by
  induction h generalizing x with
  | single a p =>
    have hm : x ∈ fixedSpace ρ {a} := by
      intro i hi j hj
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj,
        show swap a a = (1 : Perm V) from swap_self a, map_one]
      rfl
    have hz := inner_self_eq_zero.mp (hx _ hm)
    simp [hz, edgeSum]
  | @congr S G G' h hs he ih =>
    have hp' : HasPoincareBound G S δ := by
      intro f
      obtain ⟨c, hc⟩ := hp f
      refine ⟨c, ?_⟩
      rwa [he _ (by simp) (fun _ _ ↦ by rw [norm_sub_rev])]
    refine (ih hp' hx).trans_eq (he _ ?_ (fun i j ↦ by rw [swap_comm i j]))
    intro i
    rw [show swap i i = (1 : Perm V) from swap_self i, map_one, LinearIsometryEquiv.coe_one,
      id_eq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  | @series S G a b v p q hv h₁ h₂ h₃ h ih =>
    have hs := (IsSeriesReducible.series hv h₁ h₂ h₃ h).supportedOn
    obtain ⟨⟨ha, hb⟩, hG⟩ := supportedOn_cons.mp h.supportedOn
    have hp' := hp.series hδ hG ha hb hv h₃
    rw [← laplacian_energy, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine re_inner_ge_of_eigenvectors (isSymmetric_laplacian ρ _) (fixedSpace_le_ker ρ hs)
      ?_ hx
    intro y hy hy₀ μ he
    rcases le_eigenvalue_or_orthogonal hs hδ hp hy he with hbound | hy'
    · exact hbound
    have hm := (ih hp' hy').trans (edgeSum_series_le ρ y a v b G h₁ h₂ h₃)
    rw [← laplacian_energy, he, inner_smul_right, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, mul_assoc] at hm
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left hm zero_lt_two)
      (pow_pos (norm_pos_iff.mpr hy₀) _)

/-- Every scalar gap bound on a series-reducible graph transfers to
the swap Hamiltonian, with constant one. -/
theorem IsSeriesReducible.re_inner_ge (h : IsSeriesReducible S G) (hδ : 0 ≤ δ)
    (hp : HasPoincareBound G S δ) {x : E} (hx : x ∈ (fixedSpace ρ S)ᗮ) :
    δ * ‖x‖ ^ 2 ≤ (⟪x, laplacian ρ G x⟫_ℂ).re := by
  have he := h.energy_ge ρ hδ hp hx
  rw [← laplacian_energy, mul_assoc] at he
  exact le_of_mul_le_mul_left he zero_lt_two

/-- When the scalar bound is positive the kernel consists precisely of
the fixed vectors. This also covers representations without fixed vectors. -/
theorem IsSeriesReducible.ker_laplacian (h : IsSeriesReducible S G) (hδ : 0 < δ)
    (hp : HasPoincareBound G S δ) :
    LinearMap.ker (laplacian ρ G) = fixedSpace ρ S := by
  let U := fixedSpace ρ S
  have hU := fixedSpace_le_ker ρ h.supportedOn
  refine le_antisymm (fun x hx ↦ ?_) hU
  have hz : laplacian ρ G (x - U.starProjection x) = 0 := by
    rw [map_sub, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp (hU (U.starProjection_apply_mem x)),
      sub_zero]
  have he := h.re_inner_ge ρ hδ.le hp (U.sub_starProjection_mem_orthogonal x)
  rw [hz, inner_zero_right, Complex.zero_re] at he
  rw [← U.starProjection_eq_self_iff, eq_comm, ← sub_eq_zero]
  by_contra hne
  exact (mul_pos hδ (pow_pos (norm_pos_iff.mpr hne) _)).not_ge he

end ManyBody.Swap
