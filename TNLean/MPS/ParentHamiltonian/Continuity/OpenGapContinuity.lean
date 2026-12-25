/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.Algebra.HasGapAboveKernel
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenFiniteRangeKnabeGap
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Topology.MatrixRankClosed
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates

/-!
# Stability of the gap of translates of a projection on open chains

Let `P x` be orthogonal projections on `R` consecutive sites depending continuously on a
parameter, and let `H_N x` be the sum of the translates of `P x` along the open chain of `N`
sites. If `H_N x₀` has a gap above its kernel that does not depend on `N`, and near `x₀` the kernel
of `H_N x` is, for each fixed `N`, at least as large as at `x₀`, then one positive gap serves for
all `N ≥ R` and all `x` near `x₀`. On a compact set of parameters one gap serves for all lengths
and all parameters.

The finite-size criterion of `docs/paper-gaps/knabe88_finite_range_coefficient.tex` reduces a gap
on all chains to a gap on finitely many of them, and each of these finitely many conditions is
open in the parameter as long as the kernel does not shrink. The kernel is assumed nowhere to be
given by matrix product vectors.

This is the finite-window compactness argument of arXiv:1010.3732, Appendix A, lines 2475–2580.
Bachmann and Nachtergaele, arXiv:1212.3718, use uniform gaps of this kind along paths of product
vacua with boundary states and along a path from the AKLT model to such a model.

## Main results

* `ManyBody.eventually_hasGapAboveKernel_of_finrank_ker_le`: a gap persists as long as the kernel
  does not shrink.
* `ManyBody.Interaction.exists_eventually_hasGapAboveKernel_chainTranslates`: one gap for all
  lengths near a parameter.
* `ManyBody.Interaction.exists_uniform_hasGapAboveKernel_chainTranslates`: one gap for all lengths
  on a compact set of parameters.

These theorems do not mention matrix product states. They belong in QICLean, next to its results on
spectral gaps, and are to move there together with the finite-size criterion for open chains.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Topology

namespace ManyBody

/-- **Persistence of a gap when the kernel does not shrink.** Let `H x` be positive semidefinite
matrices continuous at `x₀`, such that near `x₀` the kernel of `H x` has at least the dimension of
the kernel of `H x₀`. If `H x₀` has gap `γ` above its kernel, then every smaller gap `δ < γ` holds
near `x₀`. -/
theorem eventually_hasGapAboveKernel_of_finrank_ker_le {n X : Type*} [Fintype n] [DecidableEq n]
    [TopologicalSpace X] {H : X → Matrix n n ℂ} {x₀ : X} (hH : ContinuousAt H x₀)
    (hpos : ∀ x, (H x).PosSemidef)
    (hrank : ∀ᶠ x in 𝓝 x₀, Module.finrank ℂ (LinearMap.ker (toEuclideanLin (H x₀))) ≤
      Module.finrank ℂ (LinearMap.ker (toEuclideanLin (H x))))
    {γ δ : ℝ} (hγ : HasGapAboveKernel (H x₀) γ) (hδ : δ < γ) :
    ∀ᶠ x in 𝓝 x₀, HasGapAboveKernel (H x) δ := by
  have hT : ContinuousAt (fun x ↦ toEuclideanCLM (n := n) (𝕜 := ℂ) (H x)) x₀ :=
    ((toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
      ).continuousAt.comp hH
  have hnear := Metric.continuousAt_iff'.mp hT (γ - δ) (sub_pos.mpr hδ)
  filter_upwards [hrank, hnear] with x hx hdist z hz
  rw [dist_eq_norm] at hdist
  obtain ⟨v, hv, hv0⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  have hsymm := (Matrix.isPositive_toEuclideanLin_iff.mpr (hpos x)).isSymmetric
  have hz_nonneg : 0 ≤ z := by
    obtain ⟨Δ, hΔ, h⟩ := exists_pos_forall_hasEigenvalue (hpos x)
    exact (h z hz).elim (fun h ↦ h.ge) (Complex.zero_le_real.mpr hΔ.le).trans
  refine or_iff_not_imp_left.mpr fun hz0 ↦ ?_
  let K := LinearMap.ker (toEuclideanLin (H x))
  let K₀ := LinearMap.ker (toEuclideanLin (H x₀))
  have hvK (k) (hk : k ∈ K) : ⟪k, v⟫_ℂ = 0 := by
    have h := hsymm k v
    rw [LinearMap.mem_ker.mp hk, inner_zero_left, hv, inner_smul_right] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hz0
  -- The span of `v` and the kernel of `H x` meets the complement of the kernel of `H x₀`.
  have hvnot : v ∉ K := fun h ↦ hv0 (inner_self_eq_zero.mp (hvK v h))
  have hdim : Module.finrank ℂ K < Module.finrank ℂ (K ⊔ ℂ ∙ v : Submodule ℂ _) :=
    Submodule.finrank_lt_finrank_of_lt (left_lt_sup.mpr fun h ↦
      hvnot (h (Submodule.mem_span_singleton_self v)))
  obtain ⟨w, hwW, hwK₀, hw0⟩ : ∃ w ∈ K ⊔ ℂ ∙ v, w ∈ K₀ᗮ ∧ w ≠ 0 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ ℂ ∙ v) K₀ᗮ
    have hK₀ := K₀.finrank_add_finrank_orthogonal
    have hle := Submodule.finrank_le ((K ⊔ ℂ ∙ v) ⊔ K₀ᗮ)
    have hne : (K ⊔ ℂ ∙ v) ⊓ K₀ᗮ ≠ ⊥ := fun h ↦ by
      rw [h, finrank_bot] at hsum
      have : Module.finrank ℂ K₀ ≤ Module.finrank ℂ K := hx
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨w, hw.1, hw.2, hw0⟩
  obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.mp hwW
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hupper : ‖toEuclideanLin (H x) (k + a • v)‖ ≤ ‖z‖ * ‖k + a • v‖ := by
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add, map_smul, hv, smul_comm, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    have h := norm_add_sq (𝕜 := ℂ) k (a • v)
    rw [inner_smul_right, hvK k hk, mul_zero, map_zero, mul_zero, add_zero] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖k‖])
  have hlower := (forall_hasEigenvalue_iff_norm (hpos x₀)).mp hγ _ hwK₀
  have hdiff : ‖toEuclideanLin (H x) (k + a • v) - toEuclideanLin (H x₀) (k + a • v)‖ ≤
      ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (H x) - toEuclideanCLM (n := n) (𝕜 := ℂ) (H x₀)‖ *
        ‖k + a • v‖ :=
    ContinuousLinearMap.le_opNorm
      (toEuclideanCLM (n := n) (𝕜 := ℂ) (H x) - toEuclideanCLM (n := n) (𝕜 := ℂ) (H x₀)) _
  have hpos' : 0 < ‖k + a • v‖ := norm_pos_iff.mpr hw0
  have htri := norm_sub_norm_le (toEuclideanLin (H x₀) (k + a • v))
    (toEuclideanLin (H x) (k + a • v))
  rw [norm_sub_rev] at htri
  have hzδ : δ ≤ ‖z‖ := by
    refine le_of_mul_le_mul_right ?_ hpos'
    nlinarith [mul_lt_mul_of_pos_right hdist hpos']
  rw [← Complex.norm_of_nonneg' hz_nonneg]
  exact_mod_cast hzδ

namespace Interaction

variable {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}

/-- **Stability of the gap.** Let `P x` be orthogonal projections on `R ≥ 1` consecutive sites,
continuous at `x₀`. Suppose that the open chains at `x₀` have a gap `γ > 0` above the kernel for
all lengths `N ≥ R`, and that for each `N` the dimension of the kernel near `x₀` is at least that
at `x₀`. Then one positive gap serves for all lengths `N ≥ R` and all parameters near `x₀`.
arXiv:1010.3732, Appendix A, lines 2475–2580. -/
theorem exists_eventually_hasGapAboveKernel_chainTranslates {X : Type*} [TopologicalSpace X]
    {P : X → Matrix (Fin R → α) (Fin R → α) ℂ} (hP : ∀ x, IsStarProjection (P x)) {x₀ : X}
    (hcont : ContinuousAt P x₀) (hR : 1 ≤ R)
    (hrank : ∀ N : ℕ, R ≤ N → ∀ᶠ x in 𝓝 x₀,
      Module.finrank ℂ (LinearMap.ker (toEuclideanLin (chainTranslates R N (P x₀)).hamiltonian)) ≤
        Module.finrank ℂ (LinearMap.ker (toEuclideanLin (chainTranslates R N (P x)).hamiltonian)))
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ N : ℕ, R ≤ N → HasGapAboveKernel (chainTranslates R N (P x₀)).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 x₀, ∀ N : ℕ, R ≤ N →
      HasGapAboveKernel (chainTranslates R N (P x)).hamiltonian δ := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul (half_pos hγ) (((R : ℝ) - 1) ^ 2)
  have hnum : ((R : ℝ) - 1) ^ 2 < ((n + R : ℕ) : ℝ) * (γ / 2) :=
    hn.trans_le (by simpa only [nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right n R)) (half_pos hγ).le)
  have hnear : ∀ W ∈ Finset.Icc R (n + R + R - 1), ∀ᶠ x in 𝓝 x₀,
      HasGapAboveKernel (chainTranslates R W (P x)).hamiltonian (γ / 2) := fun W hW ↦
    have hRW := (Finset.mem_Icc.mp hW).1
    eventually_hasGapAboveKernel_of_finrank_ker_le
      ((continuous_hamiltonian_chainTranslates R W).continuousAt.comp hcont)
      (fun x ↦ posSemidef_hamiltonian_chainTranslates
        (Matrix.nonneg_iff_posSemidef.mp (hP x).nonneg) W)
      (hrank W hRW) (hgap W hRW) (half_lt_self hγ)
  have hcrit (x : X) := hamiltonian_chainTranslates_gap_of_finite_open_gaps (hP x) hR
    (Nat.le_add_left R n) hnum
  have hden : (0 : ℝ) < ((n + R : ℕ) : ℝ) - R + 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨_, div_pos (sub_pos.mpr hnum) hden, ?_⟩
  filter_upwards [(Finset.Icc R (n + R + R - 1)).eventually_all.2 hnear] with x hx
  exact (hcrit x fun W h₁ h₂ ↦ hx W (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)).2

/-- **A uniform gap on a compact set of parameters.** Let `P` be a continuous family of
orthogonal projections on `R ≥ 1` consecutive sites over a compact set `S`, such that the kernel
dimension of each open chain is constant on `S`. If at every parameter of `S` the open chains have
a positive gap independent of the length, then one positive gap serves for all parameters and all
lengths `N ≥ R`. arXiv:1010.3732, Appendix A, lines 2475–2580. -/
theorem exists_uniform_hasGapAboveKernel_chainTranslates {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S) {P : X → Matrix (Fin R → α) (Fin R → α) ℂ}
    (hP : ∀ x ∈ S, IsStarProjection (P x)) (hcont : ContinuousOn P S) (hR : 1 ≤ R)
    (hrank : ∀ N : ℕ, R ≤ N → ∀ x ∈ S, ∀ y ∈ S,
      Module.finrank ℂ (LinearMap.ker (toEuclideanLin (chainTranslates R N (P x)).hamiltonian)) =
        Module.finrank ℂ (LinearMap.ker (toEuclideanLin (chainTranslates R N (P y)).hamiltonian)))
    (hgap : ∀ x ∈ S, ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, R ≤ N →
      HasGapAboveKernel (chainTranslates R N (P x)).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ N : ℕ, R ≤ N →
      HasGapAboveKernel (chainTranslates R N (P x)).hamiltonian δ := by
  have := isCompact_iff_compactSpace.mp hS
  obtain ⟨δ, hδ, -, h⟩ := (isCompact_univ (X := S)).exists_uniform_pos_nat_bounds
    (fun δ _ x ↦ ∀ N : ℕ, R ≤ N → HasGapAboveKernel (chainTranslates R N (P x)).hamiltonian δ)
    (fun {_ _ _ _} hle h N hN ↦ forall_hasEigenvalue_mono hle (h N hN))
    (fun {_ _ _ _} _ h ↦ h) fun x _ ↦ by
      obtain ⟨γ, hγ, h⟩ := hgap x x.property
      obtain ⟨δ, hδ, hev⟩ := exists_eventually_hasGapAboveKernel_chainTranslates
        (P := fun y : S ↦ P y) (fun y ↦ hP y y.property)
        (continuousOn_iff_continuous_domRestrict.mp hcont).continuousAt hR
        (fun N hN ↦ .of_forall fun y ↦ (hrank N hN x x.property y y.property).le) hγ h
      exact ⟨δ, hδ, 0, hev⟩
  exact ⟨δ, hδ, fun x hx ↦ h ⟨x, hx⟩ (Set.mem_univ _)⟩

end Interaction

end ManyBody
