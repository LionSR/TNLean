/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSOpenSpectrum
import TNLean.Algebra.InstanceShortcuts

/-!
# Uniform gap and reversal of the open one-species PVBS model

Specializing the exact many-body spectrum gives the optimal gap at zero
hopping and the uniform positive gap criterion. Reversing the order of
sites conjugates the nonzero parameter to its reciprocal.

## References

* Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8).
* See `docs/paper-gaps/bn12_pvbs_periodic_gap.tex` for the full one-species and multi-species
  spectral-gap summary.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace ComplexOrder ComplexConjugate

namespace MPSTensor

/-! ### Exact gap at zero hopping -/

/-- At `q = 0`, the open-chain PVBS parent Hamiltonian is the diagonal occupation operator
counting particles on all sites after site `0`. -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply {N : ℕ} (hN : 2 ≤ N)
    (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v σ =
      (∑ i : Fin (N + 1 - 2), ((σ ⟨i.val + 1, by omega⟩).val : ℂ)) * v σ := by
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_pvbs_apply 0 hN]
  simp [← Finset.sum_mul]

/-- At `q = 0`, the open-chain PVBS parent Hamiltonian has uniform spectral gap `1` across
all multi-particle sectors and every chain length `N ≥ 2`. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_zero {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 1 := by
  rw [isGapped_hamiltonian_parentChainInteraction_pvbs_iff 0 hN]
  simp [pvbsOpenGap]

/-- At `q = 0`, `1` is the exact open-chain spectral gap for every `N ≥ 2`. -/
theorem hamiltonian_parentChainInteraction_pvbs_zero_gap_exact {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 1 ∧
      ∀ γ : ℝ, ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 γ →
        γ ≤ 1 :=
  ⟨isGapped_hamiltonian_parentChainInteraction_pvbs_zero hN, fun _ hgap => by
    simpa using hamiltonian_parentChainInteraction_pvbs_gap_le_open_oneParticle 0 hN hgap⟩

/-! ### Spatial reversal symmetry `q ↔ q⁻¹` for nonzero `q` -/

/-- Spatial site-reversal linear isometry on `EuclideanSpace ℂ (Cfg 2 N)`, sending
`v ↦ (σ ↦ v (σ ∘ Fin.rev))`. -/
noncomputable def pvbsSiteReverseEquiv (N : ℕ) :
    EuclideanSpace ℂ (Cfg 2 N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cfg 2 N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2)))

private theorem pvbsSiteReverseEquiv_symm_apply (N : ℕ) (v : EuclideanSpace ℂ (Cfg 2 N))
    (σ : Cfg 2 N) : (pvbsSiteReverseEquiv N).symm v σ = v (σ ∘ Fin.rev) := by
  rw [pvbsSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

private theorem pvbsSiteReverseEquiv_conj_apply (N : ℕ)
    (T : EuclideanSpace ℂ (Cfg 2 N) →ₗ[ℂ] EuclideanSpace ℂ (Cfg 2 N))
    (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    ((pvbsSiteReverseEquiv N).toLinearEquiv.conj T v) σ =
      T ((pvbsSiteReverseEquiv N).symm v) (σ ∘ Fin.rev) := by
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.coe_symm_toLinearEquiv]
  rw [pvbsSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

private theorem pvbs_term_rev_alg (q : ℂ) (hq : q ≠ 0) (a b : Fin 2) (x y : ℂ) :
    ((((‖q‖ ^ 2 : ℝ) : ℂ) * b.val + a.val) * x -
      (if b = a then 0 else (if b = 0 then q else star q) * y)) /
      (1 + (‖q‖ ^ 2 : ℝ) : ℂ) =
    ((((‖q⁻¹‖ ^ 2 : ℝ) : ℂ) * a.val + b.val) * x -
      (if a = b then 0 else (if a = 0 then q⁻¹ else star q⁻¹) * y)) /
      (1 + (‖q⁻¹‖ ^ 2 : ℝ) : ℂ) := by
  have hnq : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hq).ne'
  have hsq : (starRingEnd ℂ) q ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hq
  have hd : (1 + (‖q‖ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖q‖ ^ 2).ne'
  have hd' : (1 + ((‖q‖ : ℂ) ^ 2)⁻¹) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (‖q‖ ^ 2)⁻¹).ne'
  have hmul : q * (starRingEnd ℂ) q = (‖q‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [norm_inv, inv_pow]; push_cast; rw [div_eq_div_iff hd hd']
  fin_cases a <;> fin_cases b <;> simp
  · field_simp [hnq, hq]; linear_combination -y * (1 + (‖q‖ : ℂ) ^ 2) * hmul
  · field_simp [hnq, hsq]; linear_combination -y * (1 + (‖q‖ : ℂ) ^ 2) * hmul
  · field_simp [hnq]; ring

/-- Spatial site reversal conjugates the open-chain PVBS parent Hamiltonian at any nonzero `q : ℂ`
exactly to the open-chain PVBS parent Hamiltonian at `q⁻¹`. -/
theorem pvbsSiteReverseEquiv_conj_hamiltonian_parentChainInteraction
    (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    (pvbsSiteReverseEquiv N).toLinearEquiv.conj
        (Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian) =
      Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q⁻¹) 2 N).hamiltonian := by
  apply LinearMap.ext; intro v; apply PiLp.ext; intro σ
  rw [pvbsSiteReverseEquiv_conj_apply, ManyBody.LocalInteraction.hamiltonian,
    ManyBody.LocalInteraction.hamiltonian, map_sum, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_pvbs_apply _ hN]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have hj0 : Fin.rev (⟨i.val, by omega⟩ : Fin N) = ⟨(Fin.rev i).val + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hj1 : Fin.rev (⟨i.val + 1, by omega⟩ : Fin N) = ⟨(Fin.rev i).val, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hrev2 : (σ ∘ Fin.rev) ∘ Fin.rev = σ := funext fun k => by simp
  have hswap : ((σ ∘ Fin.rev) ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩) ∘
      Fin.rev = σ ∘ Equiv.swap (⟨(Fin.rev i).val, by omega⟩ : Fin N)
        ⟨(Fin.rev i).val + 1, by omega⟩ := by
    funext k; simp only [Function.comp_apply]
    by_cases hk0 : k = ⟨(Fin.rev i).val, by omega⟩
    · subst hk0
      rw [show Fin.rev (⟨(Fin.rev i).val, by omega⟩ : Fin N) = ⟨i.val + 1, by omega⟩ by
            rw [← hj1, Fin.rev_rev],
        Equiv.swap_apply_right, Equiv.swap_apply_left, hj0]
    · by_cases hk1 : k = ⟨(Fin.rev i).val + 1, by omega⟩
      · subst hk1
        rw [show Fin.rev (⟨(Fin.rev i).val + 1, by omega⟩ : Fin N) = ⟨i.val, by omega⟩ by
              rw [← hj0, Fin.rev_rev],
          Equiv.swap_apply_left, Equiv.swap_apply_right, hj1]
      · have hr0 : Fin.rev k ≠ ⟨i.val, by omega⟩ := fun h =>
          hk1 (by simpa [hj0] using congrArg Fin.rev h)
        have hr1 : Fin.rev k ≠ ⟨i.val + 1, by omega⟩ := fun h =>
          hk0 (by simpa [hj1] using congrArg Fin.rev h)
        rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1, Equiv.swap_apply_of_ne_of_ne hk0 hk1, Fin.rev_rev]
  simp only [pvbsSiteReverseEquiv_symm_apply, Function.comp_apply, hj0, hj1, hswap, hrev2,
    Fin.revPerm_apply]
  exact pvbs_term_rev_alg q hq _ _ _ _

/-- For every nonzero complex parameter `q : ℂ` and `N ≥ 2`, the open-chain PVBS parent
Hamiltonians at `q` and `q⁻¹` have the exact same spectral gaps. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_inv_iff
    (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ ↔
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q⁻¹) 2 N).hamiltonian 0 γ := by
  rw [isGapped_hamiltonian_parentChainInteraction_pvbs_iff q hN,
    isGapped_hamiltonian_parentChainInteraction_pvbs_iff q⁻¹ hN,
    pvbsOpenGap, pvbsOpenGap, norm_inv]
  have hn := (norm_pos_iff.mpr hq).ne'
  rw [show 2 * ‖q‖⁻¹ / (1 + ‖q‖⁻¹ ^ 2) = 2 * ‖q‖ / (1 + ‖q‖ ^ 2) by
    field_simp
    ring]

/-- The uniform positive gap criterion on the entire open spin chain
follows by testing positivity of the optimal uniform gap. -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_iff (q : ℂ) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) ↔
      ‖q‖ ≠ 1 := by
  constructor
  · rintro ⟨γ, hγ, h⟩ he
    have hle := (forall_isGapped_hamiltonian_parentChainInteraction_pvbs_iff q).mp h
    exact hγ.not_ge (by simpa [he] using hle)
  intro h
  exact ⟨_, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by positivity),
    (forall_isGapped_hamiltonian_parentChainInteraction_pvbs_iff q).mpr le_rfl⟩

end MPSTensor
