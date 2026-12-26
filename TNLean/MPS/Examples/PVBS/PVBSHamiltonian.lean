/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBS
public import TNLean.MPS.Tensor.GroundSpace.CyclicWindow
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicWindowPermutation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.Algebra.Combinatorics.TupleEquiv
import TNLean.MPS.Examples.PVBS.PVBSGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CoefficientPairing

/-!
# The one-species PVBS parent Hamiltonian

For the one-species PVBS tensor at a complex parameter `q`, the canonical nearest-neighbour parent
interaction is the normalized occupation/hopping projector
`|11⟩⟨11| + (|01⟩ - q̄|10⟩)(⟨01| - q⟨10|) / (1 + |q|²)`. On a ring, the diagonal parts at the two
ends of the bonds add up to the particle number `𝒩`, so that for `r` real and `|u| = 1`
`H_{ru} = (2r / (1 + r²)) H_u + ((r - 1)² / (1 + r²)) 𝒩`.

## Main results

* `MPSTensor.parentInteraction_pvbs_two_apply`: the normalized local projector.
* `MPSTensor.toEuclideanLin_parentRingInteraction_term_pvbs_apply`: its translate at a cyclic bond.
* `MPSTensor.toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_decomposition`: the decomposition
  of the periodic Hamiltonian.

## References

Bachmann–Nachtergaele, arXiv:1112.4097, Section II, equations (1)–(8), with one species and
left-to-right matrix products.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace

namespace MPSTensor

theorem mul_star_eq_norm_sq (q : ℂ) : q * star q = (‖q‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Explicit normalized occupation/hopping formula for the canonical two-site PVBS parent
projector at an arbitrary complex parameter `q : ℂ`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(7). -/
theorem parentInteraction_pvbs_two_apply (q : ℂ) (v : NSiteSpace (Fin 2) 2)
    (σ : Cfg 2 2) :
    parentInteraction (pvbsTensor q) 2 v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ 0).val + (σ 1).val) * v σ -
        (if σ 0 = σ 1 then 0
          else (if σ 0 = 0 then q else star q) * v (σ ∘ Equiv.swap 0 1))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hd : (1 + (‖q‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖q‖ ^ 2).ne'
  let z := (v ![0, 1] - q * v ![1, 0]) / (1 + (‖q‖ : ℂ) ^ 2)
  let w : NSiteSpace (Fin 2) 2 := fun τ =>
    if τ 0 = 0 then (if τ 1 = 0 then 0 else z)
    else if τ 1 = 0 then -(star q) * z else v ![1, 1]
  let e := WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) 2)
  let G := (groundSpace (pvbsTensor q) 2).map e.symm.toLinearMap
  have hw : w = parentInteraction (pvbsTensor q) 2 v := by
    change w = e (Gᗮ.starProjection (e.symm v))
    rw [Submodule.eq_starProjection_of_mem_orthogonal ?_ (Submodule.le_orthogonal_orthogonal G ?_),
      e.apply_symm_apply]
    · rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨a, b, hab⟩ := (mem_groundSpace_pvbsTensor_iff q 2 (e u)).mp
        ((mem_map_groundSpace_iff _ _ u).mp hu)
      rw [← e.symm_apply_apply u, inner_withLpLinearEquiv_symm, hab]
      simp only [sum_cfg_two, Fin.sum_univ_two]
      simp [w, pvbsVacuum, pvbsEdge, Pi.single_apply, funext_iff, Fin.forall_fin_succ,
        Fin.tail, map_mul]; ring
    · rw [mem_map_groundSpace_iff]; apply (mem_groundSpace_pvbs_two_iff q (v - w)).mpr
      refine ⟨by simp [w], ?_⟩
      simp only [Pi.sub_apply, w, Fin.cons_zero, Fin.cons_one, one_ne_zero, ↓reduceIte, z]
      rw [show (Fin.cons 0 (Fin.cons 1 (0 : Cfg 2 0)) : Cfg 2 2) = ![0, 1] by decide,
        show (Fin.cons 1 (Fin.cons 0 (0 : Cfg 2 0)) : Cfg 2 2) = ![1, 0] by decide]
      field_simp [hd]; rw [← mul_star_eq_norm_sq q]; ring
  have hswap (a b : Fin 2) : (![a, b] : Cfg 2 2) ∘ Equiv.swap 0 1 = ![b, a] := by
    ext k; fin_cases k <;> simp
  rw [← hw]
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, σ = ![a, b] := ⟨σ 0, σ 1, Matrix.eq_vecCons_fin_two σ⟩
  fin_cases a <;> fin_cases b <;> simp [w, z, hswap] <;> field_simp [hd]
  · rw [← RCLike.star_def, ← mul_star_eq_norm_sq q]; ring
  · ring

/-- The translated complex-phase PVBS parent interaction term at cyclic bond `i`, including both
orientations on a two-site ring. -/
theorem toEuclideanLin_parentRingInteraction_term_pvbs_apply (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin N) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin ((parentRingInteraction (pvbsTensor q) 2 N).term i) v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ i).val + (σ (cyclicForwardSite i 1)).val) * v σ -
        (if σ i = σ (cyclicForwardSite i 1) then 0
          else (if σ i = 0 then q else star q) *
            v (σ ∘ Equiv.swap i (cyclicForwardSite i 1)))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  rw [toEuclideanLin_parentRingInteraction_term_apply _ hN,
    toEuclideanLin_toMatrix'_parentInteraction]
  change parentInteraction (pvbsTensor q) 2
    (fun τ => v (replaceWindow 2 i σ τ)) (extractWindow 2 i σ) = _
  rw [parentInteraction_pvbs_two_apply, replaceWindow_extractWindow,
    replaceWindow_extractWindow_comp_swap hN]
  simp [extractWindow, cyclicForwardSite, Nat.mod_eq_of_lt i.isLt]

private theorem sum_cyclicForwardSite_val {N : ℕ} [NeZero N] (σ : Cfg 2 N) :
    ∑ i : Fin N, ((σ (cyclicForwardSite i 1)).val : ℂ) = ∑ i : Fin N, ((σ i).val : ℂ) := by
  simpa only [cyclicSuccessorEquiv_apply] using
    Equiv.sum_comp (cyclicSuccessorEquiv N) (fun i => ((σ i).val : ℂ))

/-- **Decomposition of the periodic PVBS Hamiltonian.** For `r` real and `u` of unit modulus,
`H_{ru} = (2r / (1 + r²)) H_u + ((r - 1)² / (1 + r²)) 𝒩` on every ring of `N ≥ 2` sites, with `𝒩`
the particle number. Every `q` is of this form with `r = ‖q‖`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8). -/
theorem toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_decomposition (r : ℝ) {u : ℂ}
    (hu : ‖u‖ = 1) {N : ℕ} (hN : 2 ≤ N) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor (r * u)) 2 N).hamiltonian v σ =
      ((2 * r / (1 + r ^ 2) : ℝ) : ℂ) *
        Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor u) 2 N).hamiltonian v σ +
      ((((r - 1) ^ 2 / (1 + r ^ 2) : ℝ) : ℂ) * (∑ i : Fin N, ((σ i).val : ℂ))) * v σ := by
  let : NeZero N := ⟨by omega⟩
  have hd : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  have hr : ‖(r : ℂ) * u‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm (i : Fin N) :
      Matrix.toEuclideanLin ((parentRingInteraction (pvbsTensor (r * u)) 2 N).term i) v σ =
        ((2 * r / (1 + r ^ 2) : ℝ) : ℂ) *
            Matrix.toEuclideanLin ((parentRingInteraction (pvbsTensor u) 2 N).term i) v σ +
          ((((r ^ 2 - r) / (1 + r ^ 2) : ℝ) : ℂ) * (σ i).val +
            (((1 - r) / (1 + r ^ 2) : ℝ) : ℂ) * (σ (cyclicForwardSite i 1)).val) * v σ := by
    rw [toEuclideanLin_parentRingInteraction_term_pvbs_apply _ hN,
      toEuclideanLin_parentRingInteraction_term_pvbs_apply u hN, hr, hu,
      show star ((r : ℂ) * u) = r * star u by simp [RCLike.star_def]]
    norm_num only [one_pow, one_mul]; push_cast
    split_ifs <;> field_simp <;> ring
  rw [ManyBody.LocalInteraction.hamiltonian, ManyBody.LocalInteraction.hamiltonian, map_sum,
    map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, hterm,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_cyclicForwardSite_val]
  push_cast; ring

end MPSTensor
