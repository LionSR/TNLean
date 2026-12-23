/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesOpenGap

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

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)
open EuclideanSpace (single)

/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hring" => pvbsMultiRingInteraction
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase
local notation "wt" => pvbsMultiWeight
local notation "ψOpen" => pvbsMultiOpenGroundState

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

/-- Each nearest-neighbour bond term of the periodic `n`-species PVBS interaction (`N ≥ 2`) is an
orthogonal projection. -/
theorem isStarProjection_pvbsMultiRingInteraction_term (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    haveI : NeZero N := ⟨by omega⟩; IsStarProjection ((Hring q η N).term k) := by
  let : NeZero N := ⟨by omega⟩
  have hloc := isStarProjection_pvbsMultiLocalMatrix q η
  rw [Interaction.translationInvariant_term_of_le _ hN k]
  refine ⟨by
      change placeAlong _ _ * placeAlong _ _ = _
      rw [← placeAlong_mul, hloc.1.eq],
    by
      change star (placeAlong _ _) = _
      rw [Matrix.star_eq_conjTranspose, ← placeAlong_conjTranspose,
        ← Matrix.star_eq_conjTranspose, hloc.2.star_eq]⟩

/-- Decomposition of the periodic `n`-species PVBS Hamiltonian (`N ≥ 2`) into the open-chain
Hamiltonian plus the closing bond `(N - 1, 0)`. -/
theorem pvbsMultiRingInteraction_hamiltonian_eq_open_add_closing (q : Fin n → ℂ)
    (η : Fin n → Fin n → ℂ) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (Hring q η N).hamiltonian =
      (Hopen q η N).hamiltonian + (Hring q η N).term ⟨N - 1, by omega⟩ := by
  let : NeZero N := ⟨by omega⟩
  let eL : Fin N := ⟨N - 1, by omega⟩
  rw [Interaction.hamiltonian, Interaction.hamiltonian,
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
  classical
  let : NeZero N := ⟨by omega⟩
  have hterm (k : Fin N) :
      (∑ σ : Cfg (n + 1) N,
        if extP q (σ (cyclicForwardSite k 1)) = 0 then ‖v σ‖ ^ 2 else 0) ≤
      (⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ).re := by
    let xk := cyclicForwardSite k 1
    let v₁ : MSpace n N := WithLp.toLp 2 fun σ => if extP q (σ xk) = 0 then v σ else 0
    let v₂ : MSpace n N := WithLp.toLp 2 fun σ => if extP q (σ xk) = 0 then 0 else v σ
    have hv_eq : v = v₁ + v₂ := by
      ext σ; simp only [PiLp.add_apply, v₁, v₂]; split_ifs <;> simp
    have htv₁ : toEuclideanLin ((Hring q η N).term k) v₁ = v₁ := by
      ext σ; rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
      change pvbsLocalStep q η (σ k) (σ xk) (v₁ σ) (v₁ (σ ∘ Equiv.swap k xk)) = v₁ σ
      by_cases hb : extP q (σ xk) = 0
      · exact pvbsLocalStep_of_right_zero q η hb _ _
      · by_cases ha : extP q (σ k) = 0
        · rw [pvbsLocalStep_of_left_zero q η ha hb]; simp [v₁, hb]
        · have hsw : extP q ((σ ∘ Equiv.swap k xk) xk) ≠ 0 := by
            rw [Function.comp_apply, Equiv.swap_apply_right]; exact ha
          simp only [v₁, hb, hsw, ↓reduceIte, pvbsLocalStep]; split_ifs <;> simp
    have h12 : ⟪v₁, toEuclideanLin ((Hring q η N).term k) v₂⟫_ℂ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hb : extP q (σ xk) = 0
      · rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
        change pvbsLocalStep q η (σ k) (σ xk) (v₂ σ) _ * _ = 0
        rw [pvbsLocalStep_of_right_zero q η hb]; simp [v₂, hb]
      · simp [v₁, hb]
    have h21 : ⟪v₂, toEuclideanLin ((Hring q η N).term k) v₁⟫_ℂ = 0 := by
      rw [htv₁]; simp only [PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_eq_zero fun σ _ => by
        by_cases hb : extP q (σ xk) = 0 <;> simp [v₁, v₂, hb]
    have hsplit : (⟪v, toEuclideanLin ((Hring q η N).term k) v⟫_ℂ).re =
        ‖v₁‖ ^ 2 + (⟪v₂, toEuclideanLin ((Hring q η N).term k) v₂⟫_ℂ).re := by
      conv_lhs =>
        rw [hv_eq, map_add, inner_add_left, inner_add_right, inner_add_right, h12, h21, htv₁,
          add_zero, zero_add, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp [sq]
    have hnn : 0 ≤ (⟪v₂, toEuclideanLin ((Hring q η N).term k) v₂⟫_ℂ).re :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_ring_term q η k)).re_inner_nonneg_right v₂
    have hn₁ : ‖v₁‖ ^ 2 =
        ∑ σ : Cfg (n + 1) N, if extP q (σ xk) = 0 then ‖v σ‖ ^ 2 else 0 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun σ _ => by dsimp only [v₁]; split_ifs <;> simp
    linarith only [this, hsplit, hnn, hn₁]
  have hsum_le : (∑ k : Fin N, ∑ σ : Cfg (n + 1) N,
        if extP q (σ (cyclicForwardSite k 1)) = 0 then ‖v σ‖ ^ 2 else 0) ≤
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re := by
    rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_le_sum fun k _ => hterm k
  refine le_trans (le_of_eq ?_) hsum_le
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hre : (∑ k : Fin N, if extP q (σ (cyclicForwardSite k 1)) = 0 then ‖v σ‖ ^ 2 else 0) =
      ∑ x : Fin N, if extP q (σ x) = 0 then ‖v σ‖ ^ 2 else 0 := by
    simpa only [cyclicSuccessorEquiv_apply] using Equiv.sum_comp (cyclicSuccessorEquiv N)
      (fun x => if extP q (σ x) = 0 then ‖v σ‖ ^ 2 else 0)
  rw [hre, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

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
    nlinarith only [sq_nonneg ‖v σ‖, h1]

/-- Reduction of periodic vacuum uniqueness and periodic spectral gaps to the nonzero-parameter
submodel obtained by restricting `q` and `η` to `{i : Fin n // q i ≠ 0}`. -/
theorem pvbsMultiRing_zeroParam_reduction (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) :
    let NZ := {i : Fin n // q i ≠ 0}
    let m := Fintype.card NZ
    let e : Fin m ≃ NZ := (Fintype.equivFin NZ).symm
    let q' : Fin m → ℂ := fun j => q (e j).1
    let η' : Fin m → Fin m → ℂ := fun j k => η (e j).1 (e k).1
    m ≤ n ∧ (∀ j, q' j ≠ 0) ∧ (∀ j, ‖q' j‖ = ‖q (e j).1‖) ∧ IsPVBSExchangePhase η' ∧
      (∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
        (ker (toEuclideanLin (Hring q' η' N).hamiltonian) =
          Submodule.span ℂ {single (0 : Cfg (m + 1) N) (1 : ℂ)} →
          ker (toEuclideanLin (Hring q η N).hamiltonian) =
            Submodule.span ℂ {single (0 : Cfg (n + 1) N) (1 : ℂ)}) ∧
        (∀ {γ' : ℝ}, ManyBody.IsGapped (Hring q' η' N).hamiltonian 0 γ' →
          ManyBody.IsGapped (Hring q η N).hamiltonian 0 (min 1 γ'))) := by
  classical
  intro NZ m e q' η'
  refine ⟨(Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n), fun j => (e j).2,
    fun _ => rfl,
    ⟨fun _ _ => hη.norm_eq_one _ _, fun _ _ => hη.conj_symm _ _, fun _ => hη.diag_eq_one _⟩,
    fun N hN => ?_⟩
  let : NeZero N := ⟨by omega⟩
  have hη' : IsPVBSExchangePhase η' :=
    ⟨fun _ _ => hη.norm_eq_one _ _, fun _ _ => hη.conj_symm _ _, fun _ => hη.diag_eq_one _⟩
  let lift : Fin (m + 1) → Fin (n + 1) := Fin.cases 0 fun j => (e j).1.succ
  have hlift_inj : Function.Injective lift := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · exact absurd hab (Fin.succ_ne_zero _).symm
    · exact absurd hab (Fin.succ_ne_zero _)
    · exact congrArg Fin.succ (e.injective (Subtype.ext (Fin.succ_injective n hab)))
  have hlift_extP (a : Fin (m + 1)) : extP q (lift a) = extP q' a :=
    Fin.cases (by simp [lift, pvbsMultiExtParam])
      (fun j => by simp [lift, pvbsMultiExtParam, q']) a
  have hlift_extE (a b : Fin (m + 1)) : extE η (lift a) (lift b) = extE η' a b :=
    Fin.cases (by simp [lift, pvbsMultiExtPhase]) (fun i =>
      Fin.cases (by simp [lift, pvbsMultiExtPhase])
        (fun j => by simp [lift, pvbsMultiExtPhase, η']) b) a
  have hlift_step (a b : Fin (m + 1)) (x y : ℂ) :
      pvbsLocalStep q η (lift a) (lift b) x y = pvbsLocalStep q' η' a b x y := by
    have h0 : (lift a = 0) ↔ (a = 0) :=
      Fin.cases (by simp [lift]) (fun j => by simp [lift]) a
    simp only [pvbsLocalStep, hlift_inj.eq_iff, hlift_extP, hlift_extE, h0]
  have hlift_surj (c : Fin (n + 1)) : extP q c ≠ 0 → ∃ a : Fin (m + 1), lift a = c :=
    Fin.cases (fun _ => ⟨0, rfl⟩) (fun i hc =>
      ⟨(e.symm ⟨i, by simpa [pvbsMultiExtParam] using hc⟩).succ, by simp [lift]⟩) c
  let nzSet : Finset (Cfg (n + 1) N) := univ.filter fun σ => ∀ x : Fin N, extP q (σ x) ≠ 0
  let liftCfg : Cfg (m + 1) N → Cfg (n + 1) N := fun ρ => lift ∘ ρ
  have hliftCfg_inj : Function.Injective liftCfg := fun _ _ h =>
    funext fun x => hlift_inj (congrFun h x)
  have hliftCfg_mem (ρ : Cfg (m + 1) N) : liftCfg ρ ∈ nzSet := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
      fun x => hlift_extP (ρ x) ▸ Fin.cases one_ne_zero (fun j => (e j).2) (ρ x)⟩
  have hliftCfg_surj (σ : Cfg (n + 1) N) (hσ : σ ∈ nzSet) : ∃ ρ, liftCfg ρ = σ := by
    choose ρ hρ using fun x : Fin N => hlift_surj (σ x) ((Finset.mem_filter.mp hσ).2 x)
    exact ⟨ρ, funext hρ⟩
  let splitZ (v : MSpace n N) : MSpace n N :=
    WithLp.toLp 2 fun σ => if σ ∈ nzSet then 0 else v σ
  let splitNZ (v : MSpace n N) : MSpace n N :=
    WithLp.toLp 2 fun σ => if σ ∈ nzSet then v σ else 0
  let pull (v : MSpace n N) : MSpace m N := WithLp.toLp 2 fun ρ => v (liftCfg ρ)
  let push (u : MSpace m N) : MSpace n N :=
    WithLp.toLp 2 fun σ => if h : σ ∈ nzSet then u (hliftCfg_surj σ h).choose else 0
  have hpush_lift (u : MSpace m N) (ρ : Cfg (m + 1) N) : push u (liftCfg ρ) = u ρ := by
    dsimp only [push]; rw [dite_eq_left (hliftCfg_mem ρ)]
    exact congrArg u (hliftCfg_inj (hliftCfg_surj (liftCfg ρ) (hliftCfg_mem ρ)).choose_spec)
  have hpull_push (u : MSpace m N) : pull (push u) = u := by ext ρ; exact hpush_lift u ρ
  have hpush_pull (v : MSpace n N) : push (pull v) = splitNZ v := by
    ext σ; dsimp only [push, pull, splitNZ]; split_ifs with h
    · exact congrArg (fun τ => v τ) (hliftCfg_surj σ h).choose_spec
    · rfl
  have hinner_push (v : MSpace n N) (u : MSpace m N) : ⟪push u, v⟫_ℂ = ⟪u, pull v⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [show (∑ σ : Cfg (n + 1) N, v σ * (starRingEnd ℂ) (push u σ)) =
        ∑ σ ∈ nzSet, v σ * (starRingEnd ℂ) (push u σ) from
      (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => by simp [push, hσ]).symm]
    symm
    refine Finset.sum_bij (fun ρ _ => liftCfg ρ) (fun ρ _ => hliftCfg_mem ρ)
      (fun _ _ _ _ h => hliftCfg_inj h)
      (fun σ hσ => by
        obtain ⟨ρ, rfl⟩ := hliftCfg_surj σ hσ
        exact ⟨ρ, Finset.mem_univ _, rfl⟩)
      (fun ρ _ => by rw [hpush_lift])
  have hH_nz_supp (v : MSpace n N) (σ : Cfg (n + 1) N) (hσ : σ ∉ nzSet) :
      toEuclideanLin (Hring q η N).hamiltonian (splitNZ v) σ = 0 := by
    rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k]
    let xk := cyclicForwardSite k 1
    by_cases hb : extP q (σ xk) = 0
    · rw [pvbsLocalStep_of_right_zero q η hb]; simp [splitNZ, hσ]
    · by_cases ha : extP q (σ k) = 0
      · exact pvbsLocalStep_of_left_zero q η ha hb _ _
      · have hsw : σ ∘ Equiv.swap k xk ∉ nzSet := fun h => hσ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun x => by
            have := (Finset.mem_filter.mp h).2 (Equiv.swap k xk x)
            rwa [Function.comp_apply, Equiv.swap_apply_self] at this⟩)
        change pvbsLocalStep q η (σ k) (σ xk) (if σ ∈ nzSet then v σ else 0)
          (if σ ∘ Equiv.swap k xk ∈ nzSet then v _ else 0) = 0
        rw [ite_eq_right hσ, ite_eq_right hsw]; simp [pvbsLocalStep]
  have hH_pull (v : MSpace n N) (ρ : Cfg (m + 1) N) :
      toEuclideanLin (Hring q η N).hamiltonian (splitNZ v) (liftCfg ρ) =
        toEuclideanLin (Hring q' η' N).hamiltonian (pull v) ρ := by
    simp only [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη hN k,
      toEuclideanLin_pvbsMultiRingInteraction_term_apply q' hη' hN k]
    have hsw : liftCfg ρ ∘ Equiv.swap k (cyclicForwardSite k 1) =
        liftCfg (ρ ∘ Equiv.swap k (cyclicForwardSite k 1)) := rfl
    rw [hsw]; simp only [splitNZ, hliftCfg_mem, ↓reduceIte]; exact hlift_step _ _ _ _
  have hH_push (u : MSpace m N) :
      toEuclideanLin (Hring q η N).hamiltonian (push u) =
        push (toEuclideanLin (Hring q' η' N).hamiltonian u) := by
    ext σ; by_cases hσ : σ ∈ nzSet
    · obtain ⟨ρ, rfl⟩ := hliftCfg_surj σ hσ
      rw [hpush_lift, ← hpull_push u, hpush_pull, hH_pull, hpull_push]
    · rw [← hpull_push u, hpush_pull, hH_nz_supp _ σ hσ]; simp [push, hσ]
  have hH_quad (v : MSpace n N) :
      (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re =
        (⟪splitZ v, toEuclideanLin (Hring q η N).hamiltonian (splitZ v)⟫_ℂ).re +
        (⟪pull v, toEuclideanLin (Hring q' η' N).hamiltonian (pull v)⟫_ℂ).re := by
    have hv : v = splitZ v + splitNZ v := by
      ext σ; simp only [PiLp.add_apply, splitZ, splitNZ]; split_ifs <;> simp
    have hZNZ : ⟪splitZ v, toEuclideanLin (Hring q η N).hamiltonian (splitNZ v)⟫_ℂ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hσ : σ ∈ nzSet
      · simp [splitZ, hσ]
      · rw [hH_nz_supp v σ hσ, zero_mul]
    have hNZZ : ⟪splitNZ v, toEuclideanLin (Hring q η N).hamiltonian (splitZ v)⟫_ℂ = 0 := by
      rw [← (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_pvbsMultiRingInteraction_hamiltonian q η)).isSymmetric,
        ← inner_conj_symm, hZNZ, map_zero]
    have hNZeq : ⟪splitNZ v, toEuclideanLin (Hring q η N).hamiltonian (splitNZ v)⟫_ℂ =
        ⟪pull v, toEuclideanLin (Hring q' η' N).hamiltonian (pull v)⟫_ℂ := by
      rw [← hpush_pull v, hH_push, hinner_push, hpull_push]
    conv_lhs =>
      rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right, hZNZ, hNZZ, hNZeq,
        add_zero, zero_add]
    exact Complex.add_re _ _
  have hnorm_split (v : MSpace n N) : ‖v‖ ^ 2 = ‖splitZ v‖ ^ 2 + ‖pull v‖ ^ 2 := by
    have hv : v = splitZ v + splitNZ v := by
      ext σ; simp only [PiLp.add_apply, splitZ, splitNZ]; split_ifs <;> simp
    have horth : ⟪splitZ v, splitNZ v⟫_ℂ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_eq_zero fun σ _ => by
        by_cases hσ : σ ∈ nzSet <;> simp [splitZ, splitNZ, hσ]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
    rw [← hv, ← sq, ← sq, ← sq] at hpy
    have hnz : ‖splitNZ v‖ ^ 2 = ‖pull v‖ ^ 2 := Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow, Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (splitNZ v)).symm.trans ?_
      rw [← hpush_pull v, hinner_push, hpull_push, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      rfl
    linarith only [hpy, hnz]
  have hvNZ_of_Z0 (v : MSpace n N) (hZ0 : splitZ v = 0) : v = push (pull v) := by
    rw [hpush_pull]; ext σ
    have hσ := congrArg (fun w : MSpace n N => w σ) hZ0
    by_cases h : σ ∈ nzSet
    · simp [splitNZ, h]
    · simp only [splitZ, h, ↓reduceIte, PiLp.zero_apply] at hσ; simp [splitNZ, h, hσ]
  have hker_char (v : MSpace n N) : v ∈ ker (toEuclideanLin (Hring q η N).hamiltonian) ↔
      splitZ v = 0 ∧ pull v ∈ ker (toEuclideanLin (Hring q' η' N).hamiltonian) := by
    refine ⟨fun hv => ?_, fun ⟨hZ0, hpull⟩ => ?_⟩
    · have h0 : (⟪v, toEuclideanLin (Hring q η N).hamiltonian v⟫_ℂ).re = 0 := by
        rw [LinearMap.mem_ker.mp hv, inner_zero_right, Complex.zero_re]
      rw [hH_quad] at h0
      have hZge := re_inner_pvbsMultiRingInteraction_ge_norm_sq_of_zeroParam_support q hη hN
        (v := splitZ v) (fun σ hall => by simp [splitZ, nzSet, hall])
      have hNZnn : 0 ≤ (⟪pull v, toEuclideanLin (Hring q' η' N).hamiltonian (pull v)⟫_ℂ).re :=
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (posSemidef_pvbsMultiRingInteraction_hamiltonian q' η')).re_inner_nonneg_right (pull v)
      have hZ0 : splitZ v = 0 := norm_eq_zero.mp (by nlinarith only [norm_nonneg (splitZ v), hN,
        this, h0, hZge, hNZnn])
      exact ⟨hZ0, LinearMap.mem_ker.mpr (by
        ext ρ; rw [← hH_pull, ← hpush_pull, ← hvNZ_of_Z0 v hZ0, LinearMap.mem_ker.mp hv]; rfl)⟩
    · rw [hvNZ_of_Z0 v hZ0, LinearMap.mem_ker, hH_push, LinearMap.mem_ker.mp hpull]
      ext σ; simp [push]
  constructor
  · intro hker'
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr fun _ hw => by
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact vacuum_mem_ker_pvbsMultiRingInteraction q hη hN)
    obtain ⟨hZ0, hpull⟩ := (hker_char v).mp hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker' ▸ hpull)
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [hvNZ_of_Z0 v hZ0, ← hc]; ext σ; simp only [PiLp.smul_apply, smul_eq_mul, push]
    by_cases hσ : σ ∈ nzSet
    · rw [dite_eq_left hσ]
      have h0eq : (hliftCfg_surj σ hσ).choose = 0 ↔ σ = 0 :=
        ⟨fun h0 => by
            rw [← (hliftCfg_surj σ hσ).choose_spec, h0]; funext x; simp [liftCfg, lift],
         fun h0 => hliftCfg_inj (by
            rw [(hliftCfg_surj σ hσ).choose_spec, h0]; funext x; simp [liftCfg, lift])⟩
      by_cases hs0 : σ = 0
      · rw [h0eq.mpr hs0, hs0]; simp
      · simp [hs0, mt h0eq.mp hs0]
    · have hs0 : σ ≠ 0 := fun h => hσ (h ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun _ => by simp [pvbsMultiExtParam]⟩)
      simp [hσ, hs0]
  · intro γ' hgap'
    rw [ManyBody.isGapped_zero_iff_inner (posSemidef_pvbsMultiRingInteraction_hamiltonian q η)]
    refine ⟨groundSpace_pvbsMultiRingInteraction_ne_bot q hη hN, fun v hv => ?_⟩
    have hpull_orth : pull v ∈ (ker (toEuclideanLin (Hring q' η' N).hamiltonian))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu; rw [← hinner_push]
      refine (Submodule.mem_orthogonal (𝕜 := ℂ) _ _).mp hv (push u)
        ((hker_char (push u)).mpr ⟨?_, ?_⟩)
      · ext σ; by_cases hσ : σ ∈ nzSet <;> simp [splitZ, push, hσ]
      · rwa [hpull_push]
    have hZge := re_inner_pvbsMultiRingInteraction_ge_norm_sq_of_zeroParam_support q hη hN
      (v := splitZ v) (fun σ hall => by simp [splitZ, nzSet, hall])
    have hNZge := ((ManyBody.isGapped_zero_iff_inner
      (posSemidef_pvbsMultiRingInteraction_hamiltonian q' η')).mp hgap').2 (pull v) hpull_orth
    rw [hH_quad, hnorm_split]
    have := min_le_left (1 : ℝ) γ'
    have := min_le_right (1 : ℝ) γ'
    nlinarith [sq_nonneg ‖splitZ v‖, sq_nonneg ‖pull v‖]

/-! ### Section 3: Closing-bond weight relations and exact periodic vacuum uniqueness (`N > n`) -/

/-- Every entry of the extended exchange-phase matrix `pvbsMultiExtPhase η` has unit modulus. -/
theorem norm_pvbsMultiExtPhase_eq_one {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η)
    (a b : Fin (n + 1)) : ‖extE η a b‖ = 1 :=
  Fin.cases (by simp [pvbsMultiExtPhase])
    (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.norm_eq_one i) b) a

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

private theorem cyclicForwardSite_last {N : ℕ} (hN : 2 ≤ N) :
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
    (by rw [one_pow]; nlinarith only [hnorm_rel, hwt_pos]))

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
        (Set.range fun S : {S : Finset (Fin n) // S.card ≤ N} => ψOpen q η N S.1) := by
    rw [← ker_pvbsMultiOpenInteraction_eq_span hq0 hη N]
    exact Submodule.sub_mem _ hu (Submodule.sum_mem _ fun S _ =>
      Submodule.smul_mem _ _ (pvbsMultiOpenGroundState_mem_ker hq0 hη N S))
  refine sub_eq_zero.mp (inner_self_eq_zero.mp (Submodule.span_induction
    (p := fun y _ => ⟪y, u - ∑ S : Finset (Fin n), c S • ψOpen q η N S⟫_ℂ = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
    (fun _ _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hspan))
  rintro _ ⟨S, rfl⟩
  simp only [inner_sub_right, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single S.1 (fun T _ hTS => by
      rw [inner_pvbsMultiOpenGroundState_eq_zero q η N hTS.symm, mul_zero]) (by simp),
    inner_pvbsMultiOpenGroundState_self q hη]
  dsimp [c]
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hZpos S.1).ne'), sub_self]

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
      nlinarith only [norm_nonneg (c S • toEuclideanLin ((Hring q η N).term ⟨N - 1, by omega⟩)
        (ψOpen q η N S)), hN, this, hPnorm, hle]
    rw [norm_smul, mul_eq_zero] at h0
    exact norm_eq_zero.mp (h0.resolve_right (norm_ne_zero_iff.mpr
      (closingBond_psiOpen_ne_zero hq0 hq1 hη hN hnN (Finset.nonempty_iff_ne_empty.mpr hS))))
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
