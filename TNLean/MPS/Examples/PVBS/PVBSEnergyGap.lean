/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Examples.PVBS.PVBS
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.Examples.PVBS.PVBSHamiltonian
import TNLean.MPS.Examples.PVBS.PVBSPeriodicGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# The uniform periodic gap of the one-species PVBS parent Hamiltonian

On a ring, the PVBS Hamiltonian at `q` is a nonnegative multiple of the parent Hamiltonian at a
unit-modulus parameter plus `c(|q|) 𝒩`, with `c(μ) = (μ - 1)² / (1 + μ²)` and `𝒩` the particle
number. Since `𝒩 ≥ 1` away from the vacuum, the Hamiltonian is gapped above its zero ground energy
(`ManyBody.IsGapped`) by `c(|q|)`, for every complex `q` and every ring of at least two sites.

The bound is attained or attained asymptotically
(`TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion`), the gap on the open chain is in
`TNLean.MPS.Examples.PVBS.PVBSOpenChainGap`, and the models with
several species are in `TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicGap`.

## References

Bachmann–Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8).
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace ComplexConjugate

namespace MPSTensor

/-- The energy of the PVBS Hamiltonian at `r u`, `‖u‖ = 1`, is a multiple of the energy at `u` plus
the hopping-imbalance coefficient times the expectation of the particle number. -/
theorem hamiltonian_parentRingInteraction_pvbs_energy_decomposition (r : ℝ) {u : ℂ}
    (hu : ‖u‖ = 1) {N : ℕ} (hN : 2 ≤ N) (v : EuclideanSpace ℂ (Cfg 2 N)) :
    haveI : NeZero N := ⟨by omega⟩;
    (⟪v, Matrix.toEuclideanLin
        (parentRingInteraction (pvbsTensor (r * u)) 2 N).hamiltonian v⟫_ℂ).re =
      (2 * r / (1 + r ^ 2)) *
        (⟪v, Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor u) 2 N).hamiltonian v⟫_ℂ).re +
      ((r - 1) ^ 2 / (1 + r ^ 2)) *
        ∑ σ : Cfg 2 N, (∑ i : Fin N, ((σ i).val : ℝ)) * ‖v σ‖ ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  let w : EuclideanSpace ℂ (Cfg 2 N) :=
    WithLp.toLp 2 (fun σ => (∑ i : Fin N, ((σ i).val : ℂ)) * v σ)
  have hw : (⟪v, w⟫_ℂ).re =
      ∑ σ : Cfg 2 N, (∑ i : Fin N, ((σ i).val : ℝ)) * ‖v σ‖ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro σ _
    change (((∑ i : Fin N, ((σ i).val : ℂ)) * v σ) * conj (v σ)).re = _
    rw [mul_assoc, Complex.mul_conj]
    simp [Complex.sq_norm]
  have hH : Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor (r * u)) 2 N).hamiltonian v =
      ((2 * r / (1 + r ^ 2) : ℝ) : ℂ) •
        Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor u) 2 N).hamiltonian v +
      (((r - 1) ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) • w := by
    ext σ
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc] using
      toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_decomposition r hu hN v σ
  rw [hH, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hw]

private theorem one_le_particle_count {N : ℕ} {σ : Cfg 2 N} (hσ : σ ≠ 0) :
    (1 : ℝ) ≤ ∑ i : Fin N, ((σ i).val : ℝ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
  have hp : 0 < (σ i).val := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
  have h1 : (1 : ℝ) ≤ (σ i).val := by exact_mod_cast Nat.succ_le_of_lt hp
  exact h1.trans (Finset.single_le_sum (fun j _ => Nat.cast_nonneg ((σ j).val))
    (Finset.mem_univ i))

/-- A state with zero vacuum amplitude has particle-number expectation at least
its squared norm. -/
theorem pvbs_particle_number_ge_norm_sq {N : ℕ} (v : EuclideanSpace ℂ (Cfg 2 N))
    (hv : v 0 = 0) :
    ‖v‖ ^ 2 ≤ ∑ σ : Cfg 2 N, (∑ i : Fin N, ((σ i).val : ℝ)) * ‖v σ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro σ _
  by_cases hσ : σ = 0
  · simp [hσ, hv]
  · simpa using mul_le_mul_of_nonneg_right (one_le_particle_count hσ) (sq_nonneg ‖v σ‖)

/-- The periodic PVBS energy controls the norm on the vacuum-orthogonal space, with a constant
independent of the ring length. -/
theorem hamiltonian_parentRingInteraction_pvbs_energy_lower_bound (q : ℂ) {N : ℕ} (hN : 2 ≤ N)
    (v : EuclideanSpace ℂ (Cfg 2 N)) (hv : v 0 = 0) :
    haveI : NeZero N := ⟨by omega⟩;
    ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)) * ‖v‖ ^ 2 ≤
      (⟪v, Matrix.toEuclideanLin
        (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian v⟫_ℂ).re := by
  have : NeZero N := ⟨by omega⟩
  nth_rw 3 [← Complex.norm_mul_exp_arg_mul_I q]
  rw [hamiltonian_parentRingInteraction_pvbs_energy_decomposition ‖q‖
    (Complex.norm_exp_ofReal_mul_I q.arg) hN]
  have hcrit := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentRingInteraction
      (pvbsTensor (Complex.exp (q.arg * Complex.I))) 2 N)).re_inner_nonneg_right v
  exact (mul_le_mul_of_nonneg_left (pvbs_particle_number_ge_norm_sq v hv) (by positivity)).trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hcrit))

/-- Orthogonality to the actual parent kernel implies zero vacuum amplitude. -/
theorem pvbs_zero_of_mem_orthogonal_parent_kernel (q : ℂ) {N : ℕ} (hN : 2 ≤ N)
    {v : EuclideanSpace ℂ (Cfg 2 N)}
    (hv : haveI : NeZero N := ⟨by omega⟩; v ∈ (LinearMap.ker
      (Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian))ᗮ) :
    v 0 = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hraw := pvbsVacuum_mem_chainGroundSpace q hN
  rw [← ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ (by omega) hN,
    LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hraw
  have hΩ : WithLp.toLp 2 (pvbsVacuum N) ∈ LinearMap.ker
      (Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian) := by
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hraw, WithLp.toLp_zero]
  rw [Submodule.mem_orthogonal] at hv
  have h := hv (WithLp.toLp 2 (pvbsVacuum N)) hΩ
  simpa [pvbsVacuum, PiLp.inner_apply, RCLike.inner_apply, Pi.single_apply] using h

/-- **The uniform periodic gap.** For every complex `q` and every ring of `N ≥ 2` sites, the
one-species PVBS parent Hamiltonian is gapped above its zero ground energy by
`(‖q‖ - 1)² / (1 + ‖q‖²)`, which is positive when `‖q‖ ≠ 1`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8). -/
theorem isGapped_hamiltonian_parentRingInteraction_pvbs (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0
      ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)) := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.isGapped_zero_iff_inner
    (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N), ManyBody.groundSpace_zero]
  refine ⟨fun hbot ↦ ?_, fun v hv ↦ hamiltonian_parentRingInteraction_pvbs_energy_lower_bound q hN v
    (pvbs_zero_of_mem_orthogonal_parent_kernel q hN hv)⟩
  have h := pvbs_zero_of_mem_orthogonal_parent_kernel q hN (v := WithLp.toLp 2 (pvbsVacuum N))
    (by rw [hbot, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  exact one_ne_zero ((pvbsVacuum_zero N).symm.trans h)

end MPSTensor
