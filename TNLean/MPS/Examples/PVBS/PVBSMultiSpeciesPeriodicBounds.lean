/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPartition
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesZeroParameters
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# General Multi-Species Periodic PVBS: Zero-Parameter Elimination and Vacuum Uniqueness

Establishes the structural periodic-ring foundations for the general `n`-species PVBS model of
Bachmann and Nachtergaele (`arXiv:1112.4097` / PRB 86, 035149, Section II; `arXiv:1212.3718` /
CMP 329, 509–544, Sections 2–3) for every `n : ℕ`, every admissible exchange phase `η`, and every
complex parameter vector `q : Fin n → ℂ`:

1. **Ring decomposition and orthogonal projections:** decomposes the periodic Hamiltonian on a ring
   of length `N ≥ 2` into the open-chain Hamiltonian plus the closing bond `(N - 1, 0)`, proves
   each periodic bond term is an orthogonal projection, and verifies `|0⋯0⟩ ∈ ker H^{ring}_{q,η,N}`.
2. **Zero-parameter periodic elimination:** proves the global operator lower bound
   `H^{ring}_{q, η, N} ≥ ∑_{q i = 0} 𝒩_i` on every ring `N ≥ 2`, yielding an exact reduction of
   both periodic ground-space uniqueness and periodic spectral gaps to the nonzero-parameter
   submodel.
3. **Exact periodic vacuum uniqueness (`N > n`):** proves that whenever `∀ i, ‖q i‖ ≠ 1`, `N ≥ 2`,
   and `n < N`, the periodic ground space is precisely the one-dimensional vacuum span
   `ℂ · |0⋯0⟩`, matching the sharp `2 ≤ N ≤ n` degeneracy obstruction in `PVBSMultiSpecies`.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097, Section II, equations (1)–(8).
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509–544 (2014), arXiv:1212.3718, Sections 2–3.
-/

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)
open EuclideanSpace (single)

open scoped PVBS

variable {n : ℕ}

/-! ### Section 1: Periodic ring decomposition, orthogonal projections, and vacuum membership -/

private theorem posSemidef_ring_term (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) {N : ℕ} [NeZero N]
    (k : Fin N) : ((Hring q η N).term k).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp <|
    Interaction.translationInvariant_term_nonneg (N := N)
      (posSemidef_pvbsMultiLocalMatrix q η).nonneg k

/-- The periodic `n`-species PVBS Hamiltonian is positive semidefinite for every ring length
`N ≥ 1`. -/
theorem posSemidef_pvbsMultiRingInteraction_hamiltonian (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {N : ℕ} [NeZero N] : (Hring q η N).hamiltonian.PosSemidef :=
  Interaction.posSemidef_hamiltonian_translationInvariant (posSemidef_pvbsMultiLocalMatrix q η)

/-- Decomposition of the periodic `n`-species PVBS Hamiltonian (`N ≥ 2`) into the open-chain
Hamiltonian plus the closing bond `(N - 1, 0)`. -/
theorem pvbsMultiRingInteraction_hamiltonian_eq_open_add_closing (q : Fin n → ℂ)
    (η : Fin n → Fin n → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (Hring q η N).hamiltonian =
      (Hopen q η N).hamiltonian + (Hring q η N).term ⟨N - 1, by omega⟩ := by
  let : NeZero N := ⟨by omega⟩
  let eL : Fin N := ⟨N - 1, by omega⟩
  rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ eL), add_comm ((Hring q η N).term eL)]
  congr 1; symm
  refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin N))
    (fun j _ => Finset.mem_erase.mpr
      ⟨Fin.ne_of_val_ne (by have := j.isLt; dsimp [eL]; omega), Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun k hk => ⟨⟨k.val, by
      have hne : k.val ≠ N - 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have := k.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => Interaction.chainTranslates_term_eq_translationInvariant_term _
      (by omega : 0 < 2) j)

/-- The all-vacuum state `|0⋯0⟩` lies in the kernel of the periodic `n`-species PVBS Hamiltonian
(`N ≥ 2`). -/
theorem vacuum_mem_ker_pvbsMultiRingInteraction (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    single (0 : Cfg (n + 1) N) (1 : ℂ) ∈ ker (toEuclideanLin (Hring q η N).hamiltonian) := by
  let : NeZero N := ⟨by omega⟩
  rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff (posSemidef_ring_term q η)]
  intro k; ext σ
  rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k, PiLp.zero_apply]
  by_cases h0 : σ = 0
  · subst h0; simp [pvbsLocalStep]
  · have hsw : σ ∘ Equiv.swap k (cyclicForwardSite k 1) ≠ 0 := fun h => h0 (funext fun x => by
      have := congrFun h (Equiv.swap k (cyclicForwardSite k 1) x)
      rwa [Function.comp_apply, Equiv.swap_apply_self] at this)
    simp [h0, hsw, pvbsLocalStep]

/-- The all-vacuum state `|0⋯0⟩` ensures the zero-energy ground space of the periodic `n`-species
PVBS Hamiltonian (`N ≥ 2`) is nontrivial. -/
theorem groundSpace_pvbsMultiRingInteraction_ne_bot (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; ManyBody.groundSpace (Hring q η N).hamiltonian 0 ≠ ⊥ := by
  let : NeZero N := ⟨by omega⟩
  intro hbot
  have hmem : single (0 : Cfg (n + 1) N) (1 : ℂ) ∈
      ManyBody.groundSpace (Hring q η N).hamiltonian 0 := by
    rw [ManyBody.groundSpace_zero]
    exact vacuum_mem_ker_pvbsMultiRingInteraction q hη hN
  rw [hbot, Submodule.mem_bot] at hmem
  simpa using congrArg (fun u : MSpace n N => u 0) hmem

/-! ### Section 2: Zero-parameter periodic elimination -/

/-- Global zero-parameter lower bound on the periodic ring (`N ≥ 2`):
`Re ⟨v, H^{ring}_{q, η, N} v⟩ ≥ ∑_σ |{x : q_{σ(x)} = 0}| ‖v(σ)‖²`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, eqs. (4)–(7). -/
theorem re_inner_pvbsMultiRingInteraction_ge_zeroParamCount (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (v : MSpace n N) :
    haveI : NeZero N := ⟨by omega⟩;
    (∑ σ : Cfg (n + 1) N,
      ((univ.filter fun x : Fin N => extP q (σ x) = 0).card : ℝ) * ‖v σ‖ ^ 2) ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
  let : NeZero N := ⟨by omega⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
    (sum_card_mul_norm_sq_le_re_inner (isStarProjection_pvbsMultiRingInteraction_term q η hN)
      (fun k σ => extP q (σ (cyclicForwardSite k 1)) = 0) v fun k σ hσ => by
        rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
        exact pvbsLocalStep_of_right_zero q η hσ _ _)
  congr 2
  exact (Finset.card_equiv (cyclicSuccessorEquiv N) fun k => by
    simp only [Finset.mem_filter_univ, cyclicSuccessorEquiv_apply]).symm

/-- On the subspace where every occupied configuration contains a zero-parameter species
(`∑_{q i = 0} 𝒩_i ≥ 1`), the periodic PVBS Hamiltonian satisfies `H^{ring}_{q, η, N} ≥ I`. -/
theorem re_inner_pvbsMultiRingInteraction_ge_norm_sq_of_zeroParam_support (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) {v : MSpace n N}
    (hv : ∀ σ : Cfg (n + 1) N, (∀ x : Fin N, extP q (σ x) ≠ 0) → v σ = 0) :
    haveI : NeZero N := ⟨by omega⟩;
    ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
  classical
  let : NeZero N := ⟨by omega⟩
  refine le_trans ?_ (re_inner_pvbsMultiRingInteraction_ge_zeroParamCount q hη hN v)
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hall : ∀ x : Fin N, extP q (σ x) ≠ 0
  · simp [hv σ hall]
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have h1 : (1 : ℝ) ≤ ((univ.filter fun x : Fin N => extP q (σ x) = 0).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    nlinarith [sq_nonneg ‖v σ‖]

/-- Reduction of periodic vacuum uniqueness and periodic spectral gaps to the nonzero-parameter
submodel obtained by restricting `q` and `η` to `{i : Fin n // q i ≠ 0}`. -/
theorem pvbsMultiRing_zeroParam_reduction (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) :
    let NZ := {i : Fin n // q i ≠ 0}
    let m := Fintype.card NZ
    let e : Fin m ≃ NZ := (Fintype.equivFin NZ).symm
    let q' : Fin m → ℂ := fun j => q (e j).val
    let η' : Fin m → Fin m → ℂ := fun j k => η (e j).val (e k).val
    m ≤ n ∧ (∀ j, q' j ≠ 0) ∧ (∀ j, ‖q' j‖ = ‖q (e j).val‖) ∧ IsPVBSExchangePhase η' ∧
      (∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
        (ker (toEuclideanLin (Hring q' η' N).hamiltonian) =
          Submodule.span ℂ {single (0 : Cfg (m + 1) N) (1 : ℂ)} →
          ker (toEuclideanLin (Hring q η N).hamiltonian) =
            Submodule.span ℂ {single (0 : Cfg (n + 1) N) (1 : ℂ)}) ∧
        (∀ {γ' : ℝ}, ManyBody.IsGapped (Hring q' η' N).hamiltonian 0 γ' →
          ManyBody.IsGapped (Hring q η N).hamiltonian 0 (min 1 γ'))) := by
  classical
  intro NZ m e q' η'
  have hη' : IsPVBSExchangePhase η' :=
    ⟨fun _ _ => hη.norm_eq_one _ _, fun _ _ => hη.conj_symm _ _, fun _ => hη.diag_eq_one _⟩
  refine ⟨(Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n), fun j => (e j).property,
    fun _ => rfl, hη', fun N hN => ?_⟩
  let : NeZero N := ⟨by omega⟩
  let res (v : MSpace n N) : MSpace m N := WithLp.toLp 2 fun ρ => v (pvbsNonzeroLift e ∘ ρ)
  have hres (v : MSpace n N) : toEuclideanLin (Hring q' η' N).hamiltonian (res v) =
      res (toEuclideanLin (Hring q η N).hamiltonian v) := by
    ext ρ
    simp only [res, LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k,
      toEuclideanLin_pvbsMultiRingInteraction_term_apply q' hη' hN k]
    exact (pvbsLocalStep_pvbsNonzeroLift e η _ _ _ _).symm
  have hzero {v : MSpace n N} (hv : res v = 0) :
      ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
    refine re_inner_pvbsMultiRingInteraction_ge_norm_sq_of_zeroParam_support q hη hN fun σ hσ => ?_
    choose ρ hρ using fun x => exists_pvbsNonzeroLift_eq e (σ x) (hσ x)
    rw [← funext hρ]
    exact congrArg (fun u : MSpace m N => u ρ) hv
  constructor
  · intro hker'
    have hvac := vacuum_mem_ker_pvbsMultiRingInteraction q hη hN
    refine le_antisymm (fun v hv => ?_) (by simpa using hvac)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker' ▸ (show res v ∈ ker _ by
      rw [LinearMap.mem_ker, hres, LinearMap.mem_ker.mp hv]; rfl))
    refine Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp ?_).symm⟩
    have h := hzero (v := v - c • single 0 1) (by
      ext ρ
      have h1 := congrArg (fun u : MSpace m N => u ρ) hc
      have h0 : pvbsNonzeroLift e ∘ ρ = 0 ↔ ρ = 0 :=
        (pvbsNonzeroLift_injective e).comp_left.eq_iff (b := (0 : Cfg (m + 1) N))
      simp only [res, PiLp.smul_apply, PiLp.single_apply, PiLp.sub_apply, h0,
        PiLp.zero_apply] at h1 ⊢
      rw [← h1, sub_self])
    rw [LinearMap.mem_ker.mp (sub_mem hv (Submodule.smul_mem _ c hvac)), inner_zero_right,
      Complex.zero_re] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _)))
  · intro γ' hgap'
    rw [ManyBody.isGapped_zero_iff] at hgap' ⊢
    refine ⟨groundSpace_pvbsMultiRingInteraction_ne_bot q hη hN, fun μ hμ => ?_⟩
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv
    by_cases h0 : res v = 0
    · exact .inr ((Complex.real_le_real.mpr (min_le_left 1 γ')).trans (by
        simpa using one_le_of_norm_sq_le_re_inner
          (posSemidef_pvbsMultiRingInteraction_hamiltonian q η) hv0 hv (hzero h0)))
    · exact (hgap'.2 μ (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [hres, hv]; rfl), h0⟩)).imp_right
          (Complex.real_le_real.mpr (min_le_right 1 γ')).trans

/-! ### Section 3: Closing-bond weight relations and exact periodic vacuum uniqueness (`N > n`) -/

/-- Modulus formula for the multi-species PVBS configuration weight:
`‖pvbsMultiWeight q η σ‖ = ∏_x ‖q_{σ(x)}‖^x`. -/
theorem norm_pvbsMultiWeight (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (σ : Cfg (n + 1) N) :
    ‖wt q η σ‖ = ∏ x : Fin N, ‖extP q (σ x)‖ ^ x.val := by
  unfold pvbsMultiWeight
  have hinv : ‖∏ p : Fin N × Fin N,
      if p.1 < p.2 ∧ σ p.2 < σ p.1 then extE η (σ p.2) (σ p.1) else 1‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun _ _ => by
      split_ifs; exacts [norm_pvbsMultiExtPhase_eq_one hη _ _, norm_one]
  rw [norm_mul, hinv, mul_one, norm_prod]
  exact Finset.prod_congr rfl fun _ _ => norm_pow _ _

/-- Endpoint-swap modulus relation on a chain of length `N ≥ 2`:
`‖q_{σ(N-1)}‖^{N-1} ‖wt(σ ∘ swap(N-1, 0))‖ = ‖q_{σ(0)}‖^{N-1} ‖wt(σ)‖`. -/
theorem norm_pvbsMultiWeight_swap_ends (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (σ : Cfg (n + 1) N) :
    ‖extP q (σ ⟨N - 1, by omega⟩)‖ ^ (N - 1) *
        ‖wt q η (σ ∘ Equiv.swap ⟨N - 1, by omega⟩ ⟨0, by omega⟩)‖ =
      ‖extP q (σ ⟨0, by omega⟩)‖ ^ (N - 1) * ‖wt q η σ‖ := by
  let eL : Fin N := ⟨N - 1, by omega⟩
  let e0 : Fin N := ⟨0, by omega⟩
  have hne : eL ≠ e0 := Fin.ne_of_val_ne (by dsimp [eL, e0]; omega)
  rw [norm_pvbsMultiWeight q hη, norm_pvbsMultiWeight q hη,
    ← Finset.mul_prod_erase univ _ (Finset.mem_univ eL),
    ← Finset.mul_prod_erase univ (fun x : Fin N => ‖extP q (σ x)‖ ^ x.val) (Finset.mem_univ eL),
    ← Finset.mul_prod_erase (univ.erase eL) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e0⟩),
    ← Finset.mul_prod_erase (univ.erase eL) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e0⟩)]
  have hrest : (∏ x ∈ (univ.erase eL).erase e0, ‖extP q ((σ ∘ Equiv.swap eL e0) x)‖ ^ x.val) =
      ∏ x ∈ (univ.erase eL).erase e0, ‖extP q (σ x)‖ ^ x.val :=
    Finset.prod_congr rfl fun x hx => by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]
  rw [hrest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, eL, e0, pow_zero,
    one_mul]
  ring

/-- Swapping any two sites preserves single-occupancy and the occupied species subset. -/
theorem noDuplicateSpecies_and_pvbsSpeciesSet_comp_swap {N : ℕ} (σ : Cfg (n + 1) N) (a b : Fin N)
    (S : Finset (Fin n)) :
    (NoDuplicateSpecies (σ ∘ Equiv.swap a b) ∧ pvbsSpeciesSet (σ ∘ Equiv.swap a b) = S) ↔
      (NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S) := by
  let τ := Equiv.swap a b
  refine and_congr ⟨fun h x y hx hxy => τ.injective (h (τ x) (τ y) (by simpa [τ] using hx)
      (by simpa [τ] using hxy)), fun h x y hx hxy => τ.injective (h _ _ hx hxy)⟩ ?_
  rw [show pvbsSpeciesSet (σ ∘ τ) = pvbsSpeciesSet σ by
    ext i
    simp only [pvbsSpeciesSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨τ x, hx⟩, fun ⟨y, hy⟩ => ⟨τ y, by simpa [τ] using hy⟩⟩]

/-- On a ring, the forward neighbour of the last site is the first site. -/
theorem cyclicForwardSite_last {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    cyclicForwardSite (⟨N - 1, by omega⟩ : Fin N) 1 = ⟨0, by omega⟩ :=
  Fin.ext (by simp [cyclicForwardSite, show N - 1 + 1 = N by omega])

private theorem closingBond_psiOpen_support (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin n)) (σ : Cfg (n + 1) N)
    (hnot : ¬ (NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S)) :
    haveI : NeZero N := ⟨by omega⟩;
    toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S) σ = 0 := by
  classical
  let : NeZero N := ⟨by omega⟩
  rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN, cyclicForwardSite_last hN]
  have hsw := mt (noDuplicateSpecies_and_pvbsSpeciesSet_comp_swap σ
    ⟨N - 1, by omega⟩ ⟨0, by omega⟩ S).mp hnot
  simp only [pvbsMultiOpenGroundState, hnot, hsw, ↓reduceIte, pvbsLocalStep]
  split_ifs <;> simp

/-- Distinct species subsets remain orthogonal under the closing-bond projector `h_{N-1, 0}`. -/
theorem inner_closingBond_pvbsMultiOpenGroundState_eq_zero (q : Fin n → ℂ)
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ≠ S₂) :
    haveI : NeZero N := ⟨by omega⟩;
    ⟪toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S₁),
      toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S₂)⟫_ℂ = 0 := by
  let : NeZero N := ⟨by omega⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases h1 : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S₁
  · rw [closingBond_psiOpen_support q hη hN S₂ σ (fun h => hS (h1.2.symm.trans h.2)), zero_mul]
  · rw [closingBond_psiOpen_support q hη hN S₁ σ h1, map_zero, mul_zero]

/-- The empty-subset open-chain ground state equals the all-vacuum basis vector `|0⋯0⟩`. -/
theorem pvbsMultiOpenGroundState_empty_eq_vacuum (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (N : ℕ) : ψOpen q η N ∅ = single (0 : Cfg (n + 1) N) (1 : ℂ) := by
  classical
  ext σ; by_cases h0 : σ = 0
  · subst h0
    have hnd : NoDuplicateSpecies (0 : Cfg (n + 1) N) := fun _ _ hx => absurd rfl hx
    have hset : pvbsSpeciesSet (0 : Cfg (n + 1) N) = ∅ := by
      ext i; simp [pvbsSpeciesSet, (Fin.succ_ne_zero i).symm]
    simp [pvbsMultiOpenGroundState, hnd, hset, pvbsMultiWeight, pvbsMultiExtParam]
  · have hset : pvbsSpeciesSet σ ≠ ∅ := fun he => h0 (funext fun x => by
      by_contra hx; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
      have : i ∈ pvbsSpeciesSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
      simp [he] at this)
    simp [pvbsMultiOpenGroundState, hset, h0]

private theorem closingBond_psiOpen_ne_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (hnN : n < N) {S : Finset (Fin n)} (hS : S.Nonempty) :
    haveI : NeZero N := ⟨by omega⟩;
    toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S) ≠ 0 := by
  classical
  let : NeZero N := ⟨by omega⟩
  obtain ⟨a, ha⟩ := hS
  let T := S.erase a
  have hTcard : T.card + 1 = S.card := by
    rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨a, ha⟩; omega
  have hScard : S.card ≤ n := by simpa using S.card_le_univ
  let σ : Cfg (n + 1) N := fun x =>
    if x.val = 0 then a.succ
    else if hx : x.val - 1 < T.card then (T.orderEmbOfFin rfl ⟨x.val - 1, hx⟩).succ else 0
  have hσ0 : σ ⟨0, by omega⟩ = a.succ := by simp [σ]
  have hσL : σ ⟨N - 1, by omega⟩ = 0 := by
    simp [σ, show N - 1 ≠ 0 by omega, show ¬ N - 1 - 1 < T.card by omega]
  have hnd : NoDuplicateSpecies σ := fun x y hx hxy => by
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact Fin.ext (hx0.trans hy0.symm)
    · simp only [σ, hx0, hy0, ↓reduceIte] at hxy; split_ifs at hxy with hyT
      · have hmem : a ∈ T := by
          rw [Fin.succ_injective n hxy]; exact Finset.orderEmbOfFin_mem T rfl _
        exact absurd hmem (Finset.notMem_erase a S)
      · exact absurd hxy (Fin.succ_ne_zero _)
    · simp only [σ, hx0, hy0, ↓reduceIte] at hxy; split_ifs at hxy with hxT
      · have hmem : a ∈ T := by
          rw [← Fin.succ_injective n hxy]; exact Finset.orderEmbOfFin_mem T rfl _
        exact absurd hmem (Finset.notMem_erase a S)
      · exact absurd hxy (Fin.succ_ne_zero _).symm
    · simp only [σ, hx0, hy0, ↓reduceIte] at hx hxy; split_ifs at hx hxy with hxT hyT
      · have := congrArg Fin.val ((T.orderEmbOfFin rfl).injective (Fin.succ_injective n hxy))
        exact Fin.ext (by dsimp at this; omega)
      · exact absurd hxy (Fin.succ_ne_zero _)
      · exact absurd rfl hx
      · exact absurd rfl hx
  have hset : pvbsSpeciesSet σ = S := by
    ext i; simp only [pvbsSpeciesSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx⟩ => by
        dsimp only [σ] at hx; split_ifs at hx
        · exact Fin.succ_injective n hx ▸ ha
        · exact Finset.erase_subset a S
            (Fin.succ_injective n hx ▸ Finset.orderEmbOfFin_mem T rfl _)
        · exact absurd hx (Fin.succ_ne_zero _).symm,
      fun hi => by
        by_cases hia : i = a
        · exact ⟨⟨0, by omega⟩, hia ▸ hσ0⟩
        · obtain ⟨r, hr⟩ : i ∈ Set.range (T.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_erase.mpr ⟨hia, hi⟩
          exact ⟨⟨r.val + 1, by omega⟩, by simp [σ, r.isLt, hr]⟩⟩
  intro hzero
  have hval := congrArg (fun u : MSpace n N => u σ) hzero
  rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN, cyclicForwardSite_last hN,
    PiLp.zero_apply] at hval
  have hsw := (noDuplicateSpecies_and_pvbsSpeciesSet_comp_swap σ
    ⟨N - 1, by omega⟩ ⟨0, by omega⟩ S).mpr ⟨hnd, hset⟩
  have hd_ne : (1 + ‖q a‖ ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [pvbsMultiOpenGroundState, hnd, hset, hsw, and_self, ↓reduceIte, hσL, hσ0,
    pvbsLocalStep, (Fin.succ_ne_zero a).symm, pvbsMultiExtParam, Fin.cases_zero, Fin.cases_succ,
    pvbsMultiExtPhase, norm_one, one_pow, hd_ne, Complex.ofReal_one, one_mul, star_one,
    div_eq_zero_iff, Complex.ofReal_eq_zero, or_false] at hval
  have hnorm_rel := congrArg norm (sub_eq_zero.mp hval); rw [norm_mul] at hnorm_rel
  have hswap := norm_pvbsMultiWeight_swap_ends q hη hN σ; rw [hσL, hσ0] at hswap
  simp only [pvbsMultiExtParam, Fin.cases_zero, Fin.cases_succ, norm_one, one_pow, one_mul] at hswap
  rw [hswap, ← mul_assoc, ← pow_succ', show N - 1 + 1 = N by omega] at hnorm_rel
  have hwt_pos : 0 < ‖wt q η σ‖ := by
    rw [norm_pvbsMultiWeight q hη]
    exact Finset.prod_pos fun x _ => pow_pos (norm_pos_iff.mpr
      (show extP q (σ x) ≠ 0 from Fin.cases one_ne_zero hq0 (σ x))) _
  exact hq1 a ((pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : N ≠ 0)).mp
    (by rw [one_pow]; nlinarith))

/-- Orthogonal expansion of any open-chain PVBS ground state (`n ≤ N`, `∀ i, q i ≠ 0`) in the
orthogonal basis `{pvbsMultiOpenGroundState q η N S}` indexed by species subsets `S ⊆ Fin n`. -/
theorem ker_pvbsMultiOpenInteraction_expand {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {N : ℕ} (hnN : n ≤ N) {u : MSpace n N}
    (hu : u ∈ ker (toEuclideanLin (Hopen q η N).hamiltonian)) :
    u = ∑ S : Finset (Fin n),
      (⟪ψOpen q η N S, u⟫_ℂ / (pvbsPartitionFn q N S : ℂ)) • ψOpen q η N S := by
  classical
  let c (S : Finset (Fin n)) : ℂ := ⟪ψOpen q η N S, u⟫_ℂ / (pvbsPartitionFn q N S : ℂ)
  have hZpos (S : Finset (Fin n)) : 0 < pvbsPartitionFn q N S :=
    pvbsPartitionFn_pos hq0 ((by simpa using S.card_le_univ : S.card ≤ n).trans hnN)
  have hspan : u - ∑ S : Finset (Fin n), c S • ψOpen q η N S ∈
      Submodule.span ℂ
        (Set.range fun S : {S : Finset (Fin n) // S.card ≤ N} => ψOpen q η N S.val) := by
    rw [← ker_pvbsMultiOpenInteraction_eq_span hq0 hη N]
    exact Submodule.sub_mem _ hu (Submodule.sum_mem _ fun S _ =>
      Submodule.smul_mem _ _ (pvbsMultiOpenGroundState_mem_ker hq0 hη N S))
  refine sub_eq_zero.mp (inner_self_eq_zero.mp (Submodule.span_induction
    (p := fun y _ => ⟪y, u - ∑ S : Finset (Fin n), c S • ψOpen q η N S⟫_ℂ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
    (fun _ _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hspan))
  rintro _ ⟨S, rfl⟩
  simp only [inner_sub_right, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single S.val (fun T _ hTS => by
      rw [inner_pvbsMultiOpenGroundState_eq_zero q η N hTS.symm, mul_zero]) (by simp),
    inner_pvbsMultiOpenGroundState_self q hη]
  dsimp [c]
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hZpos S.val).ne'), sub_self]

private theorem ker_ring_eq_vacuum_of_ne_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 2 ≤ N) (hnN : n < N) :
    haveI : NeZero N := ⟨by omega⟩;
    ker (toEuclideanLin (Hring q η N).hamiltonian) =
      Submodule.span ℂ {single (0 : Cfg (n + 1) N) (1 : ℂ)} := by
  classical
  let : NeZero N := ⟨by omega⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hw => by
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact vacuum_mem_ker_pvbsMultiRingInteraction q hη hN)
  intro v hv
  have hterms := (Interaction.mem_ker_toEuclideanLin_hamiltonian_iff
    (posSemidef_ring_term q η)).mp hv
  have hv_open : v ∈ ker (toEuclideanLin (Hopen q η N).hamiltonian) := by
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff fun j =>
      Matrix.nonneg_iff_posSemidef.mp <| Interaction.ofPlaceAlong_term_nonneg _
        (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) j]
    intro j
    rw [Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2)]
    exact hterms ⟨j.val, by omega⟩
  let c (S : Finset (Fin n)) : ℂ := ⟪ψOpen q η N S, v⟫_ℂ / (pvbsPartitionFn q N S : ℂ)
  have hv_eq : v = ∑ S : Finset (Fin n), c S • ψOpen q η N S :=
    ker_pvbsMultiOpenInteraction_expand hq0 hη (by omega) hv_open
  have hPnorm : 0 = ∑ S : Finset (Fin n),
      ‖c S • toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S)‖ ^ 2 := by
    have hlin : toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) v =
        ∑ S : Finset (Fin n),
          c S • toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N S) := by
      conv_lhs => rw [hv_eq]
      rw [map_sum]; exact Finset.sum_congr rfl fun S _ => map_smul _ (c S) _
    rw [← norm_sq_sum_of_inner_eq_zero fun S₁ _ S₂ _ hne => by
        rw [inner_smul_left, inner_smul_right,
          inner_closingBond_pvbsMultiOpenGroundState_eq_zero q hη hN hne, mul_zero, mul_zero],
      ← hlin, hterms ⟨N - 1, by omega⟩, norm_zero, zero_pow two_ne_zero]
  have hc_zero (S : Finset (Fin n)) (hS : S ≠ ∅) : c S = 0 := by
    have hle := Finset.single_le_sum (f := fun T : Finset (Fin n) =>
        ‖c T • toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩) (ψOpen q η N T)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ S)
    have h0 : ‖c S • toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩)
        (ψOpen q η N S)‖ = 0 := by
      nlinarith [norm_nonneg (c S • toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩)
        (ψOpen q η N S))]
    rw [norm_smul, mul_eq_zero] at h0
    exact norm_eq_zero.mp (h0.resolve_right (norm_ne_zero_iff.mpr
      (closingBond_psiOpen_ne_zero hq0 hq1 hη hN hnN (Finset.ne_empty_iff_nonempty.mp hS))))
  refine Submodule.mem_span_singleton.mpr ⟨c ∅, ?_⟩
  rw [hv_eq, Finset.sum_eq_single ∅ (fun S _ hS => by rw [hc_zero S hS, zero_smul]) (by simp),
    pvbsMultiOpenGroundState_empty_eq_vacuum]

/-- **Exact periodic vacuum uniqueness for all `N > n` (`N ≥ 2`).**
For every `n : ℕ`, every admissible exchange phase `η`, and every noncritical parameter vector
`q : Fin n → ℂ` (`∀ i, ‖q i‖ ≠ 1`, including arbitrary zero parameters), the periodic ground space
on any ring of length `N > n` (`N ≥ 2`) is precisely the one-dimensional vacuum span `ℂ · |0⋯0⟩`.
Matches the sharp `2 ≤ N ≤ n` obstruction `pvbsMultiRingSymmState_mem_ker_and_finrank_ge_two`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II; arXiv:1212.3718, Sections 2–3. -/
theorem ker_pvbsMultiRingInteraction_eq_vacuum {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (hnN : n < N) :
    haveI : NeZero N := ⟨by omega⟩;
    ker (toEuclideanLin (Hring q η N).hamiltonian) =
      Submodule.span ℂ {single (0 : Cfg (n + 1) N) (1 : ℂ)} := by
  obtain ⟨hmle, hq0', hnorm', hη', hred⟩ := pvbsMultiRing_zeroParam_reduction q hη
  exact (hred N hN).1 (ker_ring_eq_vacuum_of_ne_zero hq0'
    (fun j => hnorm' j ▸ hq1 _) hη' hN (lt_of_le_of_lt hmle hnN))

/-- Exact dimension `1` of the periodic `n`-species PVBS ground space for all `N > n` (`N ≥ 2`)
and all noncritical parameters `q : Fin n → ℂ` (`∀ i, ‖q i‖ ≠ 1`). -/
theorem finrank_ker_pvbsMultiRingInteraction_eq_one {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 2 ≤ N) (hnN : n < N) :
    haveI : NeZero N := ⟨by omega⟩;
    Module.finrank ℂ (ker (toEuclideanLin (Hring q η N).hamiltonian)) = 1 := by
  let : NeZero N := ⟨by omega⟩
  rw [ker_pvbsMultiRingInteraction_eq_vacuum hq1 hη hN hnN]
  exact finrank_span_singleton fun h => by
    simpa using congrArg (fun u : MSpace n N => u 0) h

end MPSTensor
