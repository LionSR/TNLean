/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSingleSector

/-!
# Active-Volume Martingale C3 Bound for Multi-Species PVBS

This module assembles the sector-by-sector duplicate and single-occupancy bounds from
`PVBSMultiSpeciesSectorBounds` and `PVBSMultiSpeciesSingleSector` to establish the full
active-volume exponential martingale overlap bound for the general `n`-species PVBS model
(`norm_pvbsMulti_tail_comp_martingaleDifference_le`) and the existence of a uniform sub-threshold
Nachtergaele overlap length `l ≥ 1` (`exists_pvbsMulti_martingale_overlap`) for every nonzero
noncritical parameter vector `q : Fin n → ℂ` and admissible exchange phase `η`.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097.
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Theorem 3.1.
-/

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix Topology
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)

/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "ψOpen" => pvbsMultiOpenGroundState

variable {n : ℕ}

/-- Number of sites occupied by species `i` in a configuration `σ : Cfg (n + 1) N`. -/
def pvbsCfgSpeciesCount {N : ℕ} (σ : Cfg (n + 1) N) (i : Fin n) : ℕ :=
  (univ.filter fun x : Fin N => σ x = i.succ).card

/-- Species occupation count is additive under configuration concatenation `Fin.append`. -/
theorem pvbsCfgSpeciesCount_append {K L : ℕ} (u : Cfg (n + 1) K) (τ : Cfg (n + 1) L) (i : Fin n) :
    pvbsCfgSpeciesCount (Fin.append u τ) i =
      pvbsCfgSpeciesCount u i + pvbsCfgSpeciesCount τ i := by
  classical
  have hsum (N : ℕ) (ρ : Cfg (n + 1) N) :
      pvbsCfgSpeciesCount ρ i = ∑ x : Fin N, if ρ x = i.succ then 1 else 0 := by
    simp [pvbsCfgSpeciesCount, Finset.sum_boole]
  rw [hsum, hsum, hsum, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

/-- A duplicate-free configuration has species count `1` on `pvbsSpeciesSet σ` and `0` elsewhere. -/
theorem pvbsCfgSpeciesCount_of_noDup {L : ℕ} {σ : Cfg (n + 1) L} (hnd : NoDuplicateSpecies σ)
    (i : Fin n) : pvbsCfgSpeciesCount σ i = if i ∈ pvbsSpeciesSet σ then 1 else 0 := by
  classical
  unfold pvbsCfgSpeciesCount; split_ifs with hi
  · obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.card_eq_one.mpr ⟨x₀, ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => hnd x x₀ (hx ▸ Fin.succ_ne_zero i) (hx.trans hx₀.symm), fun h => h ▸ hx₀⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx => ?_)
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩)

/-- Species occupation count under appending a single site via `Fin.snoc`. -/
theorem pvbsCfgSpeciesCount_snoc {M : ℕ} (τ : Cfg (n + 1) M) (c : Fin (n + 1)) (i : Fin n) :
    pvbsCfgSpeciesCount (Fin.snoc τ c) i =
      pvbsCfgSpeciesCount τ i + if c = i.succ then 1 else 0 := by
  have h1 : Fin.snoc τ c = Fin.append τ (fun _ : Fin 1 => c) := by
    funext x; refine Fin.lastCases ?_ (fun j => ?_) x
    · have hl : Fin.last M = Fin.natAdd M (0 : Fin 1) := Fin.ext (by simp)
      rw [Fin.snoc_last, hl, Fin.append_right]
    · have hj : j.castSucc = Fin.castAdd 1 j := rfl
      rw [Fin.snoc_castSucc, hj, Fin.append_left]
  rw [h1, pvbsCfgSpeciesCount_append]; congr 1
  by_cases hci : c = i.succ <;> simp [pvbsCfgSpeciesCount, hci]

/-- Indicator of a species set: the species count of a duplicate-free configuration with
species set `S`. -/
private abbrev speciesInd (S : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ S then 1 else 0

/-- Species count of a configuration with species set `S` and one extra particle of species
`a`. -/
private abbrev speciesDupInd (S : Finset (Fin n)) (a i : Fin n) : ℕ :=
  (if i ∈ S then 1 else 0) + (if i = a then 1 else 0)

/-- Vectors supported on configurations with different species counts are orthogonal. -/
private theorem inner_eq_zero_of_speciesCount_ne {N : ℕ} {f g : MSpace n N}
    {pf pg : Fin n → ℕ} (hf : ∀ σ, f σ ≠ 0 → pvbsCfgSpeciesCount σ = pf)
    (hg : ∀ σ, g σ ≠ 0 → pvbsCfgSpeciesCount σ = pg) (hne : pf ≠ pg) : ⟪f, g⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases h1 : f σ = 0
  · simp [h1]
  · by_cases h2 : g σ = 0
    · simp [h2]
    · exact absurd ((hf σ h1).symm.trans (hg σ h2)) hne

private theorem speciesInd_injective {S₁ S₂ : Finset (Fin n)}
    (h : speciesInd S₁ = speciesInd S₂) : S₁ = S₂ := by
  ext i; have hi := congrFun h i
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [speciesInd, h1, h2] at hi ⊢

private theorem speciesInd_ne_speciesDupInd (S₁ S₂ : Finset (Fin n)) (a : Fin n) (ha : a ∈ S₂) :
    speciesInd S₁ ≠ speciesDupInd S₂ a := by
  intro h; have := congrFun h a; simp only [speciesInd, speciesDupInd, ha, ↓reduceIte] at this
  by_cases ha1 : a ∈ S₁ <;> simp [ha1] at this

private theorem speciesDupInd_injective {S₁ S₂ : Finset (Fin n)} {a₁ a₂ : Fin n} (h1 : a₁ ∈ S₁)
    (h2 : a₂ ∈ S₂) (h : speciesDupInd S₁ a₁ = speciesDupInd S₂ a₂) : S₁ = S₂ ∧ a₁ = a₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne; have := congrFun h a₁
    simp only [speciesDupInd, h1, ↓reduceIte, hne] at this; split_ifs at this; omega
  subst ha; refine ⟨?_, rfl⟩
  ext i; have hi := congrFun h i
  by_cases h1i : i ∈ S₁ <;> by_cases h2i : i ∈ S₂ <;> simp [speciesDupInd, h1i, h2i] at hi ⊢

/-- Species counts on the support of a ground state with one appended site. -/
private theorem speciesCount_of_snocVec_ne_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) {M : ℕ}
    (T : Finset (Fin n)) (c : Fin (n + 1)) (σ : Cfg (n + 1) (M + 1))
    (h : pvbsMultiSnocVec (ψOpen q η M T) c σ ≠ 0) :
    pvbsCfgSpeciesCount σ = fun i => speciesInd T i + if c = i.succ then 1 else 0 := by
  obtain ⟨⟨d, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (M + 1) => Fin (n + 1)).surjective σ
  simp only [Fin.snocEquiv_apply, pvbsMultiSnocVec_snoc] at h
  have hdc : d = c := by by_contra hne; exact h (ite_eq_right hne)
  subst hdc; rw [ite_eq_left rfl] at h
  have hτ : NoDuplicateSpecies τ ∧ pvbsSpeciesSet τ = T := by
    by_contra hnot; exact h (by dsimp only [pvbsMultiOpenGroundState]; exact ite_eq_right hnot)
  funext i; rw [Fin.snocEquiv_apply, pvbsCfgSpeciesCount_snoc,
    pvbsCfgSpeciesCount_of_noDup hτ.1, hτ.2]

/-- Species counts on the support of the concatenation of two ground states. -/
private theorem speciesCount_of_appendVec_ne_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {K L : ℕ} (A B : Finset (Fin n)) (σ : Cfg (n + 1) (K + L))
    (h : pvbsMultiAppendVec (ψOpen q η K A) (ψOpen q η L B) σ ≠ 0) :
    pvbsCfgSpeciesCount σ = fun i => speciesInd A i + speciesInd B i := by
  obtain ⟨⟨u, τ⟩, rfl⟩ := (Fin.appendEquiv K L).surjective σ
  have hApp : (Fin.appendEquiv K L) (u, τ) = Fin.append u τ := rfl
  rw [hApp, pvbsMultiAppendVec_append] at h
  have hu : NoDuplicateSpecies u ∧ pvbsSpeciesSet u = A := by
    by_contra hnot; apply h
    rw [show pvbsMultiOpenGroundState q η K A u = 0 from ite_eq_right hnot, zero_mul]
  have hτ : NoDuplicateSpecies τ ∧ pvbsSpeciesSet τ = B := by
    by_contra hnot; apply h
    rw [show pvbsMultiOpenGroundState q η L B τ = 0 from ite_eq_right hnot, mul_zero]
  funext i; rw [hApp, pvbsCfgSpeciesCount_append, pvbsCfgSpeciesCount_of_noDup hu.1,
    pvbsCfgSpeciesCount_of_noDup hτ.1, hu.2, hτ.2]

/-- A single-occupancy sector vector is supported on configurations with species set `S`. -/
private theorem speciesCount_of_singleSectorVec_ne_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {M : ℕ} (S : Finset (Fin n)) (c₀ : ℂ) (c : Fin n → ℂ) (σ : Cfg (n + 1) (M + 1))
    (h : pvbsMultiSingleSectorVec q η M S c₀ c σ ≠ 0) : pvbsCfgSpeciesCount σ = speciesInd S := by
  by_contra hne; apply h; dsimp [pvbsMultiSingleSectorVec]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have h0 : pvbsMultiSnocVec (ψOpen q η M S) 0 σ = 0 := by
    by_contra h'; apply hne; rw [speciesCount_of_snocVec_ne_zero q η S 0 σ h']
    funext i; simp [speciesInd, (Fin.succ_ne_zero i).symm]
  have h1 : ∀ a ∈ S, pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ σ = 0 := fun a ha => by
    by_contra h'; apply hne; rw [speciesCount_of_snocVec_ne_zero q η (S.erase a) a.succ σ h']
    funext i; simp only [speciesInd, Finset.mem_erase, Fin.succ_inj]
    by_cases hia : i = a <;> [subst hia; skip] <;> simp [*, Ne.symm]
  rw [h0, mul_zero, zero_add, Finset.sum_eq_zero fun a ha => by rw [h1 a ha, mul_zero]]

/-- Pythagorean decomposition of a sum of single-occupancy and duplicate sector vectors. -/
private theorem norm_sq_sum_add_sum_sum_eq {M : ℕ} {f : Finset (Fin n) → MSpace n M}
    {g : Finset (Fin n) → Fin n → MSpace n M}
    (hf : ∀ S σ, f S σ ≠ 0 → pvbsCfgSpeciesCount σ = speciesInd S)
    (hg : ∀ S, ∀ a ∈ S, ∀ σ, g S a σ ≠ 0 → pvbsCfgSpeciesCount σ = speciesDupInd S a) :
    ‖(∑ S : Finset (Fin n), f S) + ∑ S : Finset (Fin n), ∑ a ∈ S, g S a‖ ^ 2 =
      (∑ S : Finset (Fin n), ‖f S‖ ^ 2) + ∑ S : Finset (Fin n), ∑ a ∈ S, ‖g S a‖ ^ 2 := by
  have hcross : ⟪∑ S : Finset (Fin n), f S, ∑ S : Finset (Fin n), ∑ a ∈ S, g S a⟫_ℂ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun S _ => ?_
    rw [inner_sum]; refine Finset.sum_eq_zero fun T _ => ?_
    rw [inner_sum]; refine Finset.sum_eq_zero fun a ha => ?_
    exact inner_eq_zero_of_speciesCount_ne (hf S) (hg T a ha)
      (speciesInd_ne_speciesDupInd S T a ha)
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hcross
  rw [← sq, ← sq, ← sq] at hp; rw [hp]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact norm_sq_sum_of_inner_eq_zero fun S₁ _ S₂ _ hne =>
      inner_eq_zero_of_speciesCount_ne (hf S₁) (hf S₂) (fun h => hne (speciesInd_injective h))
  · rw [norm_sq_sum_of_inner_eq_zero (f := fun S => ∑ a ∈ S, g S a) fun S₁ _ S₂ _ hne => by
        rw [sum_inner]; refine Finset.sum_eq_zero fun a₁ ha₁ => ?_
        rw [inner_sum]; refine Finset.sum_eq_zero fun a₂ ha₂ => ?_
        exact inner_eq_zero_of_speciesCount_ne (hg S₁ a₁ ha₁) (hg S₂ a₂ ha₂)
          (fun h => hne (speciesDupInd_injective ha₁ ha₂ h).1)]
    exact Finset.sum_congr rfl fun S _ => norm_sq_sum_of_inner_eq_zero fun a₁ ha₁ a₂ ha₂ hne =>
      inner_eq_zero_of_speciesCount_ne (hg S a₁ ha₁) (hg S a₂ ha₂)
        (fun h => hne (speciesDupInd_injective ha₁ ha₂ h).2)

/-- Splitting a double sum over species and species sets by whether the species is in the set. -/
private theorem sum_sum_eq_sum_erase_add_sum {E : Type*} [AddCommMonoid E]
    (F : Fin n → Finset (Fin n) → E) :
    ∑ a : Fin n, ∑ T : Finset (Fin n), F a T =
      (∑ S : Finset (Fin n), ∑ a ∈ S, F a (S.erase a)) + ∑ S : Finset (Fin n), ∑ a ∈ S, F a S := by
  have hsplit (a : Fin n) : ∑ T : Finset (Fin n), F a T =
      (∑ S ∈ univ.filter (fun S : Finset (Fin n) => a ∈ S), F a (S.erase a)) +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => a ∈ S), F a S := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun T : Finset (Fin n) => a ∈ T), add_comm]
    refine congrArg (· + _) ?_
    refine Finset.sum_bij (fun T _ => insert a T)
      (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a T⟩)
      (fun T₁ h1 T₂ h2 heq => by
        have he := congrArg (·.erase a) heq
        rwa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
          Finset.erase_insert (Finset.mem_filter.mp h2).2] at he)
      (fun S hS => ⟨S.erase a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase a S⟩,
        Finset.insert_erase (Finset.mem_filter.mp hS).2⟩)
      (fun T hT => by rw [Finset.erase_insert (Finset.mem_filter.mp hT).2])
  have hswap (G : Fin n → Finset (Fin n) → E) :
      ∑ a : Fin n, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => a ∈ S), G a S =
        ∑ S : Finset (Fin n), ∑ a ∈ S, G a S := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib,
    hswap (fun a S => F a (S.erase a)), hswap]

/-- Expansion of a vector in the span of the open ground states in their orthogonal basis. -/
private theorem eq_sum_inner_div_smul_of_mem_span {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {M : ℕ} (hM : n ≤ M) {y : MSpace n M}
    (hy : y ∈ Submodule.span ℂ
      (Set.range fun S : {S : Finset (Fin n) // S.card ≤ M} => ψOpen q η M S.val)) :
    y = ∑ T : Finset (Fin n),
      (⟪ψOpen q η M T, y⟫_ℂ / (pvbsPartitionFn q M T : ℂ)) • ψOpen q η M T := by
  classical
  have hcard (T : Finset (Fin n)) : T.card ≤ M :=
    (by simpa using T.card_le_univ : T.card ≤ n).trans hM
  have hmem_diff : y - ∑ T : Finset (Fin n),
      (⟪ψOpen q η M T, y⟫_ℂ / (pvbsPartitionFn q M T : ℂ)) • ψOpen q η M T ∈
        Submodule.span ℂ (Set.range fun S : {S : Finset (Fin n) // S.card ≤ M} =>
          ψOpen q η M S.val) :=
    Submodule.sub_mem _ hy (Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨T, hcard T⟩, rfl⟩))
  have hzero_in : ∀ z ∈ Submodule.span ℂ
      (Set.range fun S : {S : Finset (Fin n) // S.card ≤ M} => ψOpen q η M S.val),
      ⟪z, y - ∑ T : Finset (Fin n),
        (⟪ψOpen q η M T, y⟫_ℂ / (pvbsPartitionFn q M T : ℂ)) • ψOpen q η M T⟫_ℂ = 0 :=
    fun z hz => by
      refine Submodule.span_induction (p := fun z _ => ⟪z, y - ∑ T : Finset (Fin n),
          (⟪ψOpen q η M T, y⟫_ℂ / (pvbsPartitionFn q M T : ℂ)) • ψOpen q η M T⟫_ℂ = 0) ?_
        (by simp) (fun _ _ _ _ h1 h2 => by simp [inner_add_left, h1, h2])
        (fun _ _ _ h1 => by simp [inner_smul_left, h1]) hz
      rintro _ ⟨T, rfl⟩
      simp only [inner_sub_right, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single T.val (fun B _ hBT => by
          rw [inner_pvbsMultiOpenGroundState_eq_zero q η M hBT.symm, mul_zero]) (by simp),
        inner_pvbsMultiOpenGroundState_self q hη,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pvbsPartitionFn_pos hq0 (hcard _)).ne'),
        sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero_in _ hmem_diff))

/-- **Active-volume exponential martingale C3 bound for the general `n`-species PVBS model.**
For any nonzero noncritical parameter vector `q : Fin n → ℂ`, any admissible exchange phase `η`,
and any even overlap length `l = 2 * k ≥ n` below the decoupling threshold, the suffix ground
projection composed with the martingale difference on `K + l + 1` sites has operator norm at most
`√(pvbsMultiC3Const q) * r^l`, uniformly in `K ≥ 1`. -/
theorem norm_pvbsMulti_tail_comp_martingaleDifference_le {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η)
    {K k : ℕ} (hkn : n ≤ 2 * k)
    (hthresh : ((2 : ℝ) ^ n * (pvbsGapDenomSum q * pvbsBoundaryScale q) +
        2 * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2)) *
        pvbsMultiDecayRate q ^ (2 * k) ≤ 1 / 2) :
    let l := 2 * k
    let U := pvbsMultiOpenLeftGroundSpace q η (K + l)
    let W := ker (toEuclideanLin (Hopen q η (K + l + 1)).hamiltonian)
    let V := pvbsMultiOpenTailGroundSpace q η K (l + 1)
    ‖V.starProjection.comp (U.starProjection - W.starProjection)‖ ≤
      Real.sqrt (pvbsMultiC3Const q) * pvbsMultiDecayRate q ^ l := by
  classical
  intro l U W V
  let M := K + l; let r := pvbsMultiDecayRate q; let Ctot := pvbsMultiC3Const q
  have hr0 : 0 ≤ r := pvbsMultiDecayRate_nonneg q
  have hCtot0 : 0 ≤ Ctot := pvbsMultiC3Const_nonneg q
  have hM_ge_n : n ≤ M := by omega
  have hWU : W ≤ U := fun v hv => by
    have hpsd : ∀ j, ((Hopen q η (M + 1)).term j).PosSemidef := fun j =>
      Matrix.nonneg_iff_posSemidef.mp <| Interaction.ofPlaceAlong_term_nonneg _
        (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) j
    dsimp only [U, W] at hv ⊢
    rw [pvbsMultiOpenLeftGroundSpace,
      Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff hpsd]
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hpsd] at hv
    exact fun j _ => hv j
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let v := (U.starProjection - W.starProjection) x
  have hvU : v ∈ U := Submodule.sub_mem U (Submodule.starProjection_apply_mem U x)
    (hWU (Submodule.starProjection_apply_mem W x))
  have hvW : v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    change ⟪y, U.starProjection.toLinearMap x - W.starProjection.toLinearMap x⟫_ℂ = 0
    rw [inner_sub_right, ← (Submodule.isSymmetricProjection_starProjection U).isSymmetric y x,
      ← (Submodule.isSymmetricProjection_starProjection W).isSymmetric y x]
    change ⟪U.starProjection y, x⟫_ℂ - ⟪W.starProjection y, x⟫_ℂ = 0
    rw [U.starProjection_eq_self_iff.mpr (hWU hy), W.starProjection_eq_self_iff.mpr hy, sub_self]
  have hv_le : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) v (W.starProjection x)
      (by rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hvW _
        (Submodule.starProjection_apply_mem W x), map_zero])
    rw [show v + W.starProjection x = U.starProjection x from sub_add_cancel _ _,
      ← sq, ← sq, ← sq] at hpy
    have hUx : ‖U.starProjection x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le U x
    nlinarith only [sq_nonneg ‖W.starProjection x‖, norm_nonneg (U.starProjection x),
      norm_nonneg x, hpy, hUx]
  -- Expand v in the orthogonal basis {pvbsMultiSnocVec (ψOpen M T) c} of U
  rw [mem_pvbsMultiOpenLeftGroundSpace_iff hη] at hvU
  let slice (c : Fin (n + 1)) : MSpace n M := WithLp.toLp 2 fun τ => v (Fin.snoc τ c)
  let coef (c : Fin (n + 1)) (T : Finset (Fin n)) : ℂ :=
    ⟪ψOpen q η M T, slice c⟫_ℂ / (pvbsPartitionFn q M T : ℂ)
  have hslice_eq (c : Fin (n + 1)) :
      slice c = ∑ T : Finset (Fin n), coef c T • ψOpen q η M T :=
    eq_sum_inner_div_smul_of_mem_span hq0 hη hM_ge_n
      (ker_pvbsMultiOpenInteraction_eq_span hq0 hη M ▸ hvU c)
  -- Regroup v into single-occupancy and duplicate sectors
  let vSingle (S : Finset (Fin n)) : MSpace n (M + 1) :=
    pvbsMultiSingleSectorVec q η M S (coef 0 S) (fun a => coef a.succ (S.erase a))
  let vDup (S : Finset (Fin n)) (a : Fin n) : MSpace n (M + 1) :=
    coef a.succ S • pvbsMultiSnocVec (ψOpen q η M S) a.succ
  have hv_decomp : v = (∑ S : Finset (Fin n), vSingle S) +
      ∑ S : Finset (Fin n), ∑ a ∈ S, vDup S a := by
    have hv_raw : v = (∑ T : Finset (Fin n), coef 0 T • pvbsMultiSnocVec (ψOpen q η M T) 0) +
        ∑ a : Fin n, ∑ T : Finset (Fin n),
          coef a.succ T • pvbsMultiSnocVec (ψOpen q η M T) a.succ := by
      ext σ; obtain ⟨⟨c, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (M + 1) => Fin (n + 1)).surjective σ
      simp only [Fin.snocEquiv_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, pvbsMultiSnocVec_snoc]
      refine Fin.cases ?_ (fun b => ?_) c
      · have hsc := congrArg (fun w : MSpace n M => w τ) (hslice_eq 0)
        simp only [slice, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsc
        simp only [↓reduceIte, (Fin.succ_ne_zero _).symm, mul_zero, Finset.sum_const_zero,
          add_zero]; exact hsc
      · have hsc := congrArg (fun w : MSpace n M => w τ) (hslice_eq b.succ)
        simp only [slice, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsc
        simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single b (fun a _ hab => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right (fun h => hab (Fin.succ_injective n h).symm), mul_zero]) (by simp)]
        simpa using hsc
    rw [hv_raw, sum_sum_eq_sum_erase_add_sum, ← add_assoc, ← Finset.sum_add_distrib]; rfl
  -- Support-sector specification for orthogonality of both v and P_V v
  have hSupp_vSingle (S : Finset (Fin n)) (σ : Cfg (n + 1) (M + 1)) (h : vSingle S σ ≠ 0) :
      pvbsCfgSpeciesCount σ = speciesInd S :=
    speciesCount_of_singleSectorVec_ne_zero q η S _ _ σ h
  have hSupp_vDup (S : Finset (Fin n)) (a : Fin n) (σ : Cfg (n + 1) (M + 1))
      (h : vDup S a σ ≠ 0) : pvbsCfgSpeciesCount σ = speciesDupInd S a := by
    have h' : pvbsMultiSnocVec (ψOpen q η M S) a.succ σ ≠ 0 := fun hz => h (by simp [vDup, hz])
    rw [speciesCount_of_snocVec_ne_zero q η S a.succ σ h']; funext i
    simp [speciesDupInd, speciesInd, Fin.succ_inj, eq_comm]
  have hSupp_PV_vSingle (S : Finset (Fin n)) (σ : Cfg (n + 1) (M + 1))
      (h : V.starProjection (vSingle S) σ ≠ 0) : pvbsCfgSpeciesCount σ = speciesInd S := by
    by_contra hne; apply h; dsimp only [vSingle, pvbsMultiSingleSectorVec, V, M, l]
    rw [map_add, map_smul, map_sum, starProjection_tailGroundSpace_snoc_zero hq0 hη hkn S]
    simp_rw [map_smul, starProjection_tailGroundSpace_snoc_succ hq0 hη hkn]
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    have h0 : ∀ B ∈ S.powerset,
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B) σ = 0 := fun B hB => by
      by_contra h'; apply hne
      rw [speciesCount_of_appendVec_ne_zero q η (K := K) (L := l + 1) _ _ σ h']; funext i
      have hBS := Finset.mem_powerset.mp hB
      simp only [speciesInd, Finset.mem_sdiff]; by_cases hiB : i ∈ B
      · simp [hiB, hBS hiB]
      · simp [hiB]
    have h1 : ∀ a ∈ S, ∀ B ∈ ((S.erase a).erase a).powerset,
        pvbsMultiAppendVec (ψOpen q η K ((S.erase a) \ B))
          (ψOpen q η (l + 1) (insert a B)) σ = 0 := fun a ha B hB => by
      by_contra h'; apply hne
      rw [speciesCount_of_appendVec_ne_zero q η (K := K) (L := l + 1) _ _ σ h']; funext i
      rw [Finset.erase_idem] at hB
      have hBS := Finset.mem_powerset.mp hB
      simp only [speciesInd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hia : i = a
      · subst hia; simp [ha]
      · by_cases hiB : i ∈ B
        · simp [hia, hiB, (Finset.mem_erase.mp (hBS hiB)).2]
        · simp [hia, hiB]
    rw [Finset.sum_eq_zero fun B hB => by rw [h0 B hB, mul_zero], mul_zero, zero_add,
      Finset.sum_eq_zero fun a ha => by
        rw [Finset.sum_eq_zero fun B hB => by rw [h1 a ha B hB, mul_zero], mul_zero]]
  have hSupp_PV_vDup (S : Finset (Fin n)) (a : Fin n) (haS : a ∈ S) (σ : Cfg (n + 1) (M + 1))
      (h : V.starProjection (vDup S a) σ ≠ 0) : pvbsCfgSpeciesCount σ = speciesDupInd S a := by
    by_contra hne; apply h; dsimp only [vDup, V, M, l]
    rw [map_smul, starProjection_tailGroundSpace_snoc_succ hq0 hη hkn S a]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun B hB => ?_, mul_zero]
    have h0 : pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) (insert a B)) σ = 0 := by
      by_contra h'; apply hne
      rw [speciesCount_of_appendVec_ne_zero q η (K := K) (L := l + 1) _ _ σ h']; funext i
      have hBS := Finset.mem_powerset.mp hB
      have haB : a ∉ B := (Finset.subset_erase.mp hBS).2
      simp only [speciesDupInd, speciesInd, Finset.mem_sdiff, Finset.mem_insert]
      by_cases hia : i = a
      · subst hia; simp [haS, haB]
      · by_cases hiB : i ∈ B
        · simp [hia, hiB, (Finset.mem_erase.mp (hBS hiB)).2]
        · simp [hia, hiB]
    rw [h0, mul_zero]
  -- Orthogonality of vSingle S to ψOpen (M + 1) S
  have horth_single (S : Finset (Fin n)) : ⟪ψOpen q η (M + 1) S, vSingle S⟫_ℂ = 0 := by
    have hψ : ⟪ψOpen q η (M + 1) S, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hvW _ (pvbsMultiOpenGroundState_mem_ker hq0 hη (M + 1) S)
    have hSuppψ (σ : Cfg (n + 1) (M + 1)) (h : ψOpen q η (M + 1) S σ ≠ 0) :
        pvbsCfgSpeciesCount σ = speciesInd S := by
      have h' : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S := by
        by_contra hnot; exact h (ite_eq_right hnot)
      funext i; rw [pvbsCfgSpeciesCount_of_noDup h'.1, h'.2]
    rw [hv_decomp, inner_add_right, inner_sum, inner_sum] at hψ
    rw [Finset.sum_eq_single S (fun T _ hTS => inner_eq_zero_of_speciesCount_ne hSuppψ
        (hSupp_vSingle T) (fun h => hTS (speciesInd_injective h).symm)) (by simp),
      Finset.sum_eq_zero fun T _ => by
        rw [inner_sum]; exact Finset.sum_eq_zero fun a ha =>
          inner_eq_zero_of_speciesCount_ne hSuppψ (hSupp_vDup T a)
            (speciesInd_ne_speciesDupInd S T a ha),
      add_zero] at hψ
    exact hψ
  have hnv : ‖v‖ ^ 2 = (∑ S : Finset (Fin n), ‖vSingle S‖ ^ 2) +
      ∑ S : Finset (Fin n), ∑ a ∈ S, ‖vDup S a‖ ^ 2 := by
    conv_lhs => rw [hv_decomp]
    exact norm_sq_sum_add_sum_sum_eq hSupp_vSingle fun S a _ => hSupp_vDup S a
  have hnPV : ‖V.starProjection v‖ ^ 2 =
      (∑ S : Finset (Fin n), ‖V.starProjection (vSingle S)‖ ^ 2) +
      ∑ S : Finset (Fin n), ∑ a ∈ S, ‖V.starProjection (vDup S a)‖ ^ 2 := by
    have hPV : V.starProjection v = (∑ S : Finset (Fin n), V.starProjection (vSingle S)) +
        ∑ S : Finset (Fin n), ∑ a ∈ S, V.starProjection (vDup S a) := by
      rw [hv_decomp, map_add, map_sum, map_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => map_sum _ _ _
    rw [hPV]
    exact norm_sq_sum_add_sum_sum_eq hSupp_PV_vSingle hSupp_PV_vDup
  have hsq : ‖V.starProjection v‖ ^ 2 ≤ (Real.sqrt Ctot * r ^ l * ‖x‖) ^ 2 := by
    rw [hnPV, mul_pow, mul_pow, Real.sq_sqrt hCtot0, ← pow_mul, mul_comm l 2]
    calc (∑ S : Finset (Fin n), ‖V.starProjection (vSingle S)‖ ^ 2) +
          ∑ S : Finset (Fin n), ∑ a ∈ S, ‖V.starProjection (vDup S a)‖ ^ 2
        ≤ (∑ S : Finset (Fin n), Ctot * r ^ (2 * l) * ‖vSingle S‖ ^ 2) +
          ∑ S : Finset (Fin n), ∑ a ∈ S, Ctot * r ^ (2 * l) * ‖vDup S a‖ ^ 2 :=
          add_le_add (Finset.sum_le_sum fun S _ =>
              norm_sq_starProjection_tailGroundSpace_single_le hq0 hq1 hη hkn hthresh S _ _
                (horth_single S))
            (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun a ha =>
              norm_sq_starProjection_tailGroundSpace_dup_le hq0 hq1 hη hkn ha _)
      _ = Ctot * r ^ (2 * l) * ‖v‖ ^ 2 := by
          rw [hnv, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ Ctot * r ^ (2 * l) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hv_le (by positivity)
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (by positivity)] at hle

/-- **Existence of a sub-threshold Nachtergaele overlap length for the general `n`-species PVBS
model.** Whenever `∀ i, q i ≠ 0 ∧ ‖q i‖ ≠ 1` and `IsPVBSExchangePhase η`, there exist `l ≥ 1` and
`0 ≤ ε < 1 / √(l + 1)` such that the active-volume C3 operator norm is at most `ε` for every prefix
length `K ≥ 1`. -/
theorem exists_pvbsMulti_martingale_overlap {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η) :
    ∃ l : ℕ, ∃ ε : ℝ, 1 ≤ l ∧ 0 ≤ ε ∧ ε < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) ∧
      ∀ {K : ℕ}, 1 ≤ K →
        ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection.comp
          ((pvbsMultiOpenLeftGroundSpace q η (K + l)).starProjection -
            (ker (toEuclideanLin (Hopen q η (K + l + 1)).hamiltonian)).starProjection)‖ ≤ ε := by
  let r := pvbsMultiDecayRate q
  let Ctot := pvbsMultiC3Const q
  let Cerr := (2 : ℝ) ^ n * (pvbsGapDenomSum q * pvbsBoundaryScale q) +
    2 * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2)
  have hr0 : 0 ≤ r := pvbsMultiDecayRate_nonneg q
  have hr1 : r < 1 := pvbsMultiDecayRate_lt_one hq1
  have hr20 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr21 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
  have hCtot0 : 0 ≤ Ctot := pvbsMultiC3Const_nonneg q
  have ht1 : Filter.Tendsto (fun k : ℕ => Cerr * (r ^ 2) ^ k) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr20 hr21).const_mul Cerr
  have ht2 : Filter.Tendsto (fun k : ℕ => Ctot * ((2 * k + 1 : ℕ) : ℝ) * (r ^ 4) ^ k)
      Filter.atTop (𝓝 0) := by
    have hr40 : 0 ≤ r ^ 4 := by positivity
    have hr41 : r ^ 4 < 1 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this]; nlinarith only [hr21]
    have hpoly : Filter.Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) * (r ^ 4) ^ k)
        Filter.atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc] using
        ((tendsto_self_mul_const_pow_of_lt_one hr40 hr41).const_mul (2 : ℝ)).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr40 hr41)
    simpa only [mul_zero, mul_assoc] using hpoly.const_mul Ctot
  have hev1 : ∀ᶠ k : ℕ in Filter.atTop, Cerr * (r ^ 2) ^ k < 1 / 2 :=
    ht1.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ k : ℕ in Filter.atTop, Ctot * ((2 * k + 1 : ℕ) : ℝ) * (r ^ 4) ^ k < 1 :=
    ht2.eventually (gt_mem_nhds zero_lt_one)
  have hev3 : ∀ᶠ k : ℕ in Filter.atTop, max 1 n ≤ k := Filter.eventually_ge_atTop (max 1 n)
  obtain ⟨k, ⟨h1, h2⟩, h3⟩ := ((hev1.and hev2).and hev3).exists
  have hk1 : 1 ≤ k := (le_max_left 1 n).trans h3
  have hkn : n ≤ 2 * k := ((le_max_right 1 n).trans h3).trans (by omega)
  have hthresh : Cerr * r ^ (2 * k) ≤ 1 / 2 := by rw [pow_mul]; exact h1.le
  refine ⟨2 * k, Real.sqrt Ctot * r ^ (2 * k), by omega, by positivity, ?_, fun {K} _ =>
    norm_pvbsMulti_tail_comp_martingaleDifference_le hq0 hq1 hη hkn hthresh⟩
  have hsqrt : 0 < Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [lt_div_iff₀ hsqrt]
  have hsq : (Real.sqrt Ctot * r ^ (2 * k) * Real.sqrt ((2 * k + 1 : ℕ) : ℝ)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hCtot0, Real.sq_sqrt (by positivity), one_pow]
    have hpow : (r ^ (2 * k)) ^ 2 = (r ^ 4) ^ k := by rw [← pow_mul, ← pow_mul]; ring_nf
    rw [hpow]; linarith only [h2]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

end MPSTensor
