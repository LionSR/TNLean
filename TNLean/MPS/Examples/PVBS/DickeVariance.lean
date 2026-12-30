/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeDirichlet
public import TNLean.Algebra.CenteredProfile

/-!
# Variational bounds in terms of local variances

A complex site profile tests the gap of a Hamiltonian with a Dicke
ground state. Center it separately on each support. The energy cost is
bounded by a variance plus a fourth-moment term. If each term has the
Dicke state as an eigenvector, the variance alone suffices. In the latter
case a support of size `d` contributes a clique with a factor `1 / d`.

These are project results. Supports may be enlarged independently.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator Real

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] {D : Finset V}
  {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} {k : ℕ} {E Δ : ℝ} {z : V → ℂ}

/-- The energy of the density mode depends only on profile differences
inside the support. This holds row by row on each fixed-weight sector. -/
theorem sectorRow_dirichletKernel_eq (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    {w : V → ℂ} {c : ℂ} (hw : ∀ i ∈ D, w i = z i - c) (b : Finset V) :
    sectorRow (H.dirichletKernel (densityProfile z)) true b =
      sectorRow (H.dirichletKernel (densityProfile w)) true b := by
  rw [sectorRow_eq_local (dirichletKernel_mem_supportedOperators hH z),
    sectorRow_eq_local (dirichletKernel_mem_supportedOperators hH w)]
  have he (A : Finset V) (ha : A ⊆ D) :
      ∑ i ∈ A, w i = (∑ i ∈ A, z i) - A.card * c := by
    rw [sum_congr rfl (fun i h ↦ hw i (ha h)), sum_sub_distrib, sum_const, nsmul_eq_mul]
  refine sum_congr rfl fun A ha ↦ ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
  simp only [dirichletKernel, Matrix.of_apply, densityProfile_sectorConfig,
    he (b ∩ D) inter_subset_right, he A hs, hc, sub_sub_sub_cancel_right]

/-- Sharp local estimate when the Dicke state is a termwise eigenvector. -/
theorem re_inner_dirichletKernel_le_of_eigenvector
    (hs : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D) (hH : H.IsHermitian)
    (hk : 0 < k) (hk' : k < Fintype.card V) (hψ : state V k ∈ groundSpace H E)
    (z : V → ℂ) :
    (⟪state V k, toEuclideanLin (H.dirichletKernel (densityProfile z)) (state V k)⟫_ℂ).re ≤
      pairCount (Fintype.card V) k * (‖H - (E : ℂ) • 1‖ * D.centeredSumSq z) := by
  let w (i : V) := if i ∈ D then z i - D.expect z else 0
  have hw : ∑ i, w i = 0 := by
    simp only [w, sum_ite_mem, univ_inter, sum_sub_expect_eq_zero]
  have hw' : ∑ i, ‖w i‖ ^ 2 = D.centeredSumSq z := by
    simp only [w, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      sum_ite_mem, univ_inter, centeredSumSq]
  have he : (⟪state V k, toEuclideanLin (H.dirichletKernel (densityProfile z)) (state V k)⟫_ℂ).re =
      (⟪state V k, toEuclideanLin (H.dirichletKernel (densityProfile w)) (state V k)⟫_ℂ).re := by
    have ht := sum_congr (s₁ := (univ : Finset V).powersetCard k) rfl (fun A _ ↦
      sectorRow_dirichletKernel_eq hs (z := z) (w := w) (c := D.expect z)
        (fun i hi ↦ ite_eq_left hi) A)
    rw [sum_sectorRow _ true hk'.le, sum_sectorRow _ true hk'.le] at ht
    exact ht
  have hh : (H - (E : ℂ) • 1).IsHermitian :=
    hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  rw [groundSpace_eq_ker, LinearMap.mem_ker] at hψ
  rw [he, ← dirichletKernel_sub_smul_one H (E : ℂ)]
  refine (Matrix.re_inner_dirichletKernel_le_of_ker hh hψ (densityProfile w)).trans_eq ?_
  rw [norm_modulate_densityProfile_sq hk hk' hw, hw', mul_left_comm]

variable [Fintype ι] {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}

private theorem gap_le_of_dirichletKernel_le (hk : 0 < k) (hk' : k < Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough ψ.ofLp weight)
    (hz : ∑ i, z i = 0) (B : ι → ℝ)
    (hB : ∀ t, (⟪state V k, toEuclideanLin ((Φ.term t).dirichletKernel
      (densityProfile z)) (state V k)⟫_ℂ).re ≤ pairCount (Fintype.card V) k * B t) :
    Δ * (∑ i, ‖z i‖ ^ 2) ≤ ∑ t, B t := by
  have h := gap_le_dirichletKernel hk hk' hH hg hψ hsymm hz
  apply le_of_mul_le_mul_left _ (pairCount_pos hk hk')
  rw [mul_left_comm]
  conv_rhs => rw [mul_sum]
  simp only [LocalInteraction.hamiltonian, dirichletKernel_sum, map_sum, LinearMap.sum_apply,
    inner_sum, Complex.re_sum] at h
  exact h.trans (sum_le_sum fun t _ ↦ hB t)

/-- **Variance bound for arbitrary interactions.** Only the sum must be
Hermitian, and each term admits an arbitrary complex scalar shift. -/
theorem gap_le_local_moments (hk : 0 < k) (hk' : k < Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough ψ.ofLp weight)
    (c : ι → ℂ) (z : V → ℂ) (hz : ∑ i, z i = 0)
    (D : ι → Finset V) (hD : ∀ t, T t ⊆ D t) :
    Δ * (∑ i, ‖z i‖ ^ 2) ≤ ∑ t, ‖Φ.term t - c t • 1‖ *
      ((D t).centeredSumSq z + (D t).fourthMomentCost z) := by
  refine gap_le_of_dirichletKernel_le hk hk' hH hg hψ hsymm hz _ fun t ↦ ?_
  refine re_inner_dirichletKernel_le (supportedOperators_mono (hD t) (Φ.mem t)) hk hk' (c t)
    (sum_sub_expect_eq_zero _ _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [fourthMomentCost_sq]
    exact le_max_left _ _
  · rw [fourthMomentCost_sq]
    exact le_max_right _ _

/-- **Variance bound for a common eigenvector.** It applies to all
frustration-free families with the indicated ground vector. No order
assumption on the individual terms is needed. -/
theorem gap_le_local_variance (hk : 0 < k) (hk' : k < Fintype.card V)
    (hH : ∀ t, (Φ.term t).IsHermitian) {e : ι → ℝ}
    (hψ : ∀ t, state V k ∈ groundSpace (Φ.term t) (e t))
    (hg : IsGapped Φ.hamiltonian (∑ t, e t) Δ)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian (∑ t, e t), Function.FactorsThrough ψ.ofLp weight)
    (z : V → ℂ) (hz : ∑ i, z i = 0) (D : ι → Finset V) (hD : ∀ t, T t ⊆ D t) :
    Δ * (∑ i, ‖z i‖ ^ 2) ≤
      ∑ t, ‖Φ.term t - (e t : ℂ) • 1‖ * (D t).centeredSumSq z :=
  gap_le_of_dirichletKernel_le hk hk' (Interaction.isHermitian_hamiltonian hH) hg
    (Φ.mem_groundSpace_hamiltonian hψ) hsymm hz _ fun t ↦
    re_inner_dirichletKernel_le_of_eigenvector
      (supportedOperators_mono (hD t) (Φ.mem t)) (hH t) hk hk' (hψ t) z

end MPSTensor.Dicke
