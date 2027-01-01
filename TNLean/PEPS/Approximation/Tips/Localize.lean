/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Propagation
public import TNLean.PEPS.Approximation.Tips.TwistedEvolution
import QICLean.ManyBody.Sites.Twirl

/-!
# Localizing a filter at different distances on different sites

A representative of the twist can be chosen separately for each
site. Summing the single-site errors gives a weighted estimate
independent of the number of spins outside the cores.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open GaussianFilter
open scoped NNReal

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {d : V → V → ℝ} {v : ℝ}
  {H K W : Matrix (V → Fin q) (V → Fin q) ℂ}

private theorem pointwise (hp : Propagates H d v) (hv : 0 ≤ v)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (η : ℝ≥0) (T : ℝ) (x : V) {U : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hU : U ∈ supportedOperators (fun _ ↦ Fin q) {x}) (hu : U ∈ unitary _)
    (Y : Finset V) (hx : x ∉ Y) (hW : W ∈ supportedOperators (fun _ ↦ Fin q) Y)
    (D : Matrix (V → Fin q) (V → Fin q) ℂ) (hD : D ∈ unitaryGroup _ ℂ)
    (hs : D ∈ supportedOperators (fun _ ↦ Fin q) Y) (ht : K = D * H * Dᴴ)
    (r : ℝ) (hd : ∀ y ∈ Y, r ≤ d x y) :
    let M := gaussianIntertwinerTruncated η T K H W
    ‖M * U - U * M‖ ≤ ‖W‖ * 4 * Real.exp (v * T) * Real.exp (-r) := by
  apply filter_commutator hK hH η T W (by positivity)
  intro t htime
  have hc := commute_of_mem_supportedOperators_of_disjoint hU hs
    (Finset.disjoint_singleton_left.mpr hx)
  dsimp only
  rw [twist_commutator hH ht hD hc]
  have hb : Dᴴ * W ∈ supportedOperators (fun _ ↦ Fin q) Y := mul_mem (star_mem hs) hW
  have he := hp x U hU hu Y _ hb r hd (-t)
  have hD' : Dᴴ ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hD)
  rw [abs_neg, CStarRing.norm_mem_unitary_mul _ hD'] at he
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add, mul_comm ‖W‖, ← sub_eq_add_neg]
  exact he.trans (by gcongr)

/-- Localize off `S` at a site-dependent cost. Only a single-site
propagation estimate for `H` is used. -/
theorem Propagates.localize (hp : Propagates H d v) (hv : 0 ≤ v)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (η : ℝ≥0) (T : ℝ)
    (S : Finset V) (r : V → ℝ)
    (ht : ∀ x ∈ S, ∃ (Y : Finset V) (D : Matrix (V → Fin q) (V → Fin q) ℂ),
      x ∉ Y ∧ W ∈ supportedOperators (fun _ ↦ Fin q) Y ∧ D ∈ unitaryGroup _ ℂ ∧
      D ∈ supportedOperators (fun _ ↦ Fin q) Y ∧ K = D * H * Dᴴ ∧ ∀ y ∈ Y, r x ≤ d x y) :
    ∃ M ∈ supportedOperators (fun _ ↦ Fin q) Sᶜ, ‖M‖ ≤ ‖W‖ ∧
      ‖M - gaussianIntertwinerTruncated η T K H W‖ ≤
        ‖W‖ * 4 * Real.exp (v * T) * ∑ x ∈ S, Real.exp (-r x) := by
  let B := gaussianIntertwinerTruncated η T K H W
  refine ⟨_, regionExpectation_mem_supportedOperators Sᶜ B, (norm_regionExpectation_le _).trans
    (norm_gaussianIntertwinerTruncated_le η T hK hH W), ?_⟩
  rw [norm_sub_rev, Finset.mul_sum]
  have h := norm_sub_regionExpectation_le (X := fun _ ↦ Fin q) Sᶜ B
    (fun x ↦ ‖W‖ * 4 * Real.exp (v * T) * Real.exp (-r x))
  rw [compl_compl] at h
  apply h
  intro x hx U hU hu
  obtain ⟨Y, D, hy, hw, hD, hs, he, hd⟩ := ht x (by simpa using hx)
  exact pointwise hp hv hH hK η T x hU hu Y hy hw D hD hs he (r x) hd

end TNLean.PEPS.Approximation.Tips
