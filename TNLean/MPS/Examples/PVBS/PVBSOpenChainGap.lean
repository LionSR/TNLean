/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Examples.PVBS.PVBS
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesOpenGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Spectral.Gap.IsometricConjugationGap
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Examples.PVBS.PVBSGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Uniform multi-particle open-chain spectral gap for the one-species PVBS model

Proves that the canonical nearest-neighbour open-chain PVBS parent Hamiltonian
`parentChainInteraction (pvbsTensor q) 2 N` has a uniform positive spectral gap across the full
`2^N`-dimensional multi-particle Hilbert space for every complex parameter `q : ℂ` with `‖q‖ ≠ 1`
and every chain length `N ≥ 2`:

1. **`q = 0`:** the local terms collapse to `I ⊗ |1⟩⟨1|`, giving exact uniform gap `1`.
2. **Spatial reversal duality (`q ≠ 0`):** site reversal conjugates `H^{open}_{q, N}` directly to
   `H^{open}_{q⁻¹, N}`, preserving the full multi-particle spectrum.
3. **Uniform gap and phase-diagram dichotomy:** specializing the general `n`-species open-chain
   phase-diagram theorem (`PVBSMultiSpeciesOpenGap`) to `n = 1` via
   `pvbsMultiLocalMatrix_one_eq_parentInteraction` establishes that a uniform positive open-chain
   spectral gap exists across all `N ≥ 2` if and only if `‖q‖ ≠ 1`.

## References

* Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8).
* See `docs/paper-gaps/bn12_pvbs_periodic_gap.tex` for the full one-species and multi-species
  spectral-gap summary.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace ComplexOrder ComplexConjugate

namespace MPSTensor

/-! ### Section 1: Open-chain local terms and exact gap at `q = 0` -/

/-- Explicit occupation/hopping action of a single nearest-neighbour bond term of the canonical
open-chain PVBS parent Hamiltonian at an arbitrary complex parameter `q : ℂ`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(7). -/
theorem toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin (N + 1 - 2)) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin ((parentChainInteraction (pvbsTensor q) 2 N).term i) v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ ⟨i.val, by omega⟩).val + (σ ⟨i.val + 1, by omega⟩).val) * v σ -
        (if σ ⟨i.val, by omega⟩ = σ ⟨i.val + 1, by omega⟩ then 0
          else (if σ ⟨i.val, by omega⟩ = 0 then q else star q) *
            v (σ ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  let : NeZero N := ⟨by omega⟩
  rw [ManyBody.Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
    toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply q hN,
    show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
      Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]

/-- At `q = 0`, the open-chain PVBS parent Hamiltonian is the diagonal occupation operator
counting particles on all sites after site `0`. -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply {N : ℕ} (hN : 2 ≤ N)
    (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v σ =
      (∑ i : Fin (N + 1 - 2), ((σ ⟨i.val + 1, by omega⟩).val : ℂ)) * v σ := by
  rw [ManyBody.Interaction.hamiltonian, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply 0 hN]
  simp [← Finset.sum_mul]

private theorem groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) :
    ManyBody.groundSpace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 ≠ ⊥ := by
  rw [ManyBody.groundSpace_zero]; intro hbot
  have h := finrank_ker_hamiltonian_parentChainInteraction_pvbs q hN
  rw [hbot, finrank_bot] at h; omega

/-- At `q = 0`, the open-chain PVBS parent Hamiltonian has uniform spectral gap `1` across
all multi-particle sectors and every chain length `N ≥ 2`. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_zero {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 1 := by
  rw [ManyBody.isGapped_zero_iff_inner
    (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor 0) 2 N)]
  refine ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot 0 hN, fun v hv => ?_⟩
  have hre : (⟪v, Matrix.toEuclideanLin
      (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v⟫_ℂ).re =
      ∑ σ : Cfg 2 N, (∑ i : Fin (N + 1 - 2), ((σ ⟨i.val + 1, by omega⟩).val : ℝ)) * ‖v σ‖ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Matrix.toEuclideanLin
        (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v σ) * conj (v σ)).re = _
    rw [toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply hN, mul_assoc,
      Complex.mul_conj]; simp [Complex.sq_norm]
  rw [hre, one_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases htail : ∀ i : Fin (N + 1 - 2), σ ⟨i.val + 1, by omega⟩ = 0
  · have hker : WithLp.toLp 2 (Pi.single σ (1 : ℂ)) ∈ LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian) := by
      rw [LinearMap.mem_ker]; ext τ
      rw [toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply hN]
      by_cases hτσ : τ = σ
      · subst hτσ; simp [htail]
      · simp [Pi.single_eq_of_ne hτσ]
    have hvσ : v σ = 0 := by
      have h := (Submodule.mem_orthogonal _ _).mp hv _ hker
      simpa [PiLp.inner_apply, RCLike.inner_apply, Pi.single_apply] using h
    simp [hvσ]
  · push Not at htail; obtain ⟨i, hi⟩ := htail
    have hpos : (1 : ℝ) ≤ (σ ⟨i.val + 1, by omega⟩).val := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))
    have hge : (1 : ℝ) ≤ ∑ j : Fin (N + 1 - 2), ((σ ⟨j.val + 1, by omega⟩).val : ℝ) :=
      hpos.trans (Finset.single_le_sum
        (f := fun j : Fin (N + 1 - 2) => ((σ ⟨j.val + 1, by omega⟩).val : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    simpa using mul_le_mul_of_nonneg_right hge (sq_nonneg ‖v σ‖)

/-- At `q = 0`, `1` is the exact open-chain spectral gap for every `N ≥ 2`. -/
theorem hamiltonian_parentChainInteraction_pvbs_zero_gap_exact {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 1 ∧
      ∀ γ : ℝ, ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 γ →
        γ ≤ 1 :=
  ⟨isGapped_hamiltonian_parentChainInteraction_pvbs_zero hN, fun _ hgap => by
    simpa using hamiltonian_parentChainInteraction_pvbs_gap_le_open_oneParticle 0 hN hgap⟩

/-! ### Section 2: Spatial reversal symmetry `q ↔ q⁻¹` for nonzero `q` -/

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
  rw [pvbsSiteReverseEquiv_conj_apply, ManyBody.Interaction.hamiltonian,
    ManyBody.Interaction.hamiltonian, map_sum, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply _ hN]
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
  have hconj := pvbsSiteReverseEquiv_conj_hamiltonian_parentChainInteraction q hq hN
  rw [ManyBody.isGapped_zero_iff, ManyBody.isGapped_zero_iff]
  refine ⟨fun h => ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot q⁻¹ hN,
      fun μ hμ => h.right μ
        (((pvbsSiteReverseEquiv N).hasEigenvalue_iff_of_conj _ _ hconj μ).mpr hμ)⟩,
    fun h => ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot q hN,
      fun μ hμ => h.right μ
        (((pvbsSiteReverseEquiv N).hasEigenvalue_iff_of_conj _ _ hconj μ).mp hμ)⟩⟩

/-! ### Section 3: Uniform multi-particle open-chain gap and phase-diagram dichotomy -/

private theorem pvbsMultiOpenInteraction_one_eq_parentChainInteraction (q : ℂ) (N : ℕ) :
    pvbsMultiOpenInteraction (fun _ : Fin 1 => q) (fun _ _ : Fin 1 => (1 : ℂ)) N =
      parentChainInteraction (pvbsTensor q) 2 N := by
  simp only [pvbsMultiOpenInteraction, parentChainInteraction,
    pvbsMultiLocalMatrix_one_eq_parentInteraction _ (isPVBSExchangePhase_one 1)]

/-- Complete open-chain phase-diagram characterization for the one-species PVBS model: the
nearest-neighbour open-chain parent Hamiltonian has a uniform positive multi-particle spectral gap
across all `N ≥ 2` if and only if `‖q‖ ≠ 1`. Obtained by specializing `PVBSMultiSpeciesOpenGap`
to `n = 1` via `pvbsMultiLocalMatrix_one_eq_parentInteraction`. -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_iff (q : ℂ) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) ↔
      ‖q‖ ≠ 1 := by
  have h := exists_pos_isGapped_pvbsMultiOpen_iff (fun _ : Fin 1 => q) (isPVBSExchangePhase_one 1)
  simpa [pvbsMultiOpenInteraction_one_eq_parentChainInteraction] using h

/-- **Full open-chain multi-particle uniform spectral gap for the one-species PVBS model:**
for every noncritical complex parameter `q : ℂ` (`‖q‖ ≠ 1`), there exists `γ > 0` such that the
canonical nearest-neighbour open-chain PVBS parent Hamiltonian on `N` sites is gapped above `0`
with gap `γ` across all particle-number sectors for every `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8). -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs
    (q : ℂ) (hq : ‖q‖ ≠ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ :=
  (exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_iff q).mpr hq

/-- Uniform multi-particle open-chain spectral gap in the right-localized regime `1 < ‖q‖`,
covering every chain length `N ≥ 2`. -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_one_lt_norm
    (q : ℂ) (hq : 1 < ‖q‖) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ :=
  exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs q hq.ne'

/-- At every unit-modulus parameter `‖q‖ = 1` (arbitrary phase), the open-chain PVBS parent
Hamiltonian has no positive uniform spectral gap across all `N ≥ 2`. -/
theorem not_exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_norm_eq_one
    (q : ℂ) (hq : ‖q‖ = 1) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ :=
  fun h => (exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_iff q).mp h hq

end MPSTensor
