/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Placement
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Penalties

/-!
# Sharp penalty for extending periodic interactions

A newly available local state lies in exactly `k` windows of length
`k`. For a positive term with a zero-energy ground state the first new
energy is therefore `k` times the penalty. This applies to all
`1 ≤ k ≤ N`, including the case in which every support is the full ring.
These are project results.
-/

@[expose] public section

noncomputable section

open Fin.CommRing Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {k N : ℕ} [NeZero N]

/-- Exactly `k` windows of length `k` contain a fixed site. -/
theorem sum_ringWindow_incident (hk : k ≤ N) (v : Fin N) (c : ℝ) :
    ∑ i : Fin N with v ∈ (range k).image (fun j : ℕ ↦ i + (j : Fin N)), c = k * c := by
  let f (i : Fin k) : Fin N := v - i.castLE hk
  have hf : Function.Injective f := fun i j he ↦
    (Fin.castLE_injective hk) (sub_right_injective he)
  have he : ({i : Fin N | v ∈ (range k).image fun j : ℕ ↦ i + (j : Fin N)} : Finset (Fin N)) =
      univ.image f := by
    ext i
    rw [mem_filter, ← map_ringWindow hk]
    simp only [mem_univ, mem_map, true_and, mem_image, ringWindow_apply, f]
    exact exists_congr fun j ↦ by rw [sub_eq_iff_eq_add, eq_comm]
  rw [he, sum_const, card_image_of_injective _ hf, card_univ, Fintype.card_fin, nsmul_eq_mul]

namespace Interaction

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Nonempty α] {h : Matrix (Fin k → α) (Fin k → α) ℂ} {U : Matrix β α ℂ} {c Δ : ℝ}

/-- On a ring, extending a positive term with a positive penalty
preserves the whole kernel, including the zero-dimensional case. -/
theorem groundSpace_translationInvariant_extendBy (hU : U.IsIsometry)
    (hp : 0 ≤ h) (hk : k ≤ N) (hk₀ : 0 < k) (hc : 0 < c) :
    groundSpace (translationInvariant N
      ((piKronecker fun _ : Fin k ↦ U).extendBy c h)).hamiltonian 0 =
    Submodule.map (toEuclideanLin (piKronecker fun _ : Fin N ↦ U))
      (groundSpace (translationInvariant N h).hamiltonian 0) := by
  rw [← extendSites_translationInvariant h hk]
  apply groundSpace_extendSites_zero_eq_map (fun _ ↦ hU)
    (fun _ ↦ translationInvariant_term_nonneg hp _) (fun _ ↦ hc.le)
  intro v _
  rw [sum_ringWindow_incident hk]
  positivity

/-- **Exact periodic gap.** If the local space grows, the first
extra level is `k * c`. With a unitary change of coordinates the
gap is unchanged. -/
theorem isGapped_translationInvariant_extendBy_iff (hU : U.IsIsometry)
    (hp : 0 ≤ h) (hk : k ≤ N) (hk₀ : 0 < k) (hc : 0 < c) (hΔ : 0 < Δ) :
    IsGapped (translationInvariant N
      ((piKronecker fun _ : Fin k ↦ U).extendBy c h)).hamiltonian 0 Δ ↔
    IsGapped (translationInvariant N h).hamiltonian 0 Δ ∧
      (Fintype.card α < Fintype.card β → Δ ≤ k * c) := by
  rw [← extendSites_translationInvariant h hk]
  have hpos (v : Fin N) : 0 <
      ∑ i : Fin N with v ∈ (range k).image (fun j : ℕ ↦ i + (j : Fin N)), c := by
    rw [sum_ringWindow_incident hk]
    positivity
  rw [isGapped_extendSites_zero_iff (fun _ ↦ hU)
    (fun _ ↦ translationInvariant_term_nonneg hp _) (fun _ ↦ hc.le) hΔ (fun v _ ↦ hpos v)]
  simp only [sum_ringWindow_incident hk, forall_const]

end Interaction

end ManyBody
