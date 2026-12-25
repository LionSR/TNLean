/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSectorBounds
import TNLean.Algebra.InstanceShortcuts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSingleSector
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.FrustrationFree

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

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix Topology
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)

open scoped PVBS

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

/-- Labels `(S, t)` of the species-count sectors: `(S, none)` is the single-occupancy sector of `S`,
and `(S, some a)` with `a ∈ S` has a second particle of species `a`. -/
private abbrev sectors (n : ℕ) : Finset (Finset (Fin n) × Option (Fin n)) :=
  univ.filter fun x => ∀ a ∈ x.2, a ∈ x.1

/-- Species count of the sector `(S, t)`. -/
private abbrev sectorCount (x : Finset (Fin n) × Option (Fin n)) (i : Fin n) : ℕ :=
  speciesInd x.1 i + if x.2 = some i then 1 else 0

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

private theorem sectorCount_injOn : Set.InjOn (sectorCount (n := n)) ↑(sectors n) := by
  have key {x} (hx : x ∈ sectors n) (i : Fin n) :
      (i ∈ x.1 ↔ sectorCount x i ≠ 0) ∧ (x.2 = some i ↔ sectorCount x i = 2) := by
    have h := (Finset.mem_filter.mp hx).2 i
    by_cases h1 : i ∈ x.1 <;> by_cases h2 : x.2 = some i <;> simp_all [sectorCount, speciesInd]
  intro x hx y hy h
  refine Prod.ext (Finset.ext fun i => ?_) (Option.ext fun i => ?_)
  · rw [(key hx i).1, h, ← (key hy i).1]
  · exact (key hx i).2.trans (h ▸ (key hy i).2.symm)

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

/-- The projection onto the ground space of the last `L` sites preserves species counts: every term
of that Hamiltonian only exchanges the labels of two sites. -/
private theorem speciesCount_of_starProjection_tail_ne_zero (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {K L : ℕ} {p : Fin n → ℕ} {f : MSpace n (K + L)}
    (hf : ∀ σ, f σ ≠ 0 → pvbsCfgSpeciesCount σ = p) (σ : Cfg (n + 1) (K + L))
    (h : (pvbsMultiOpenTailGroundSpace q η K L).starProjection f σ ≠ 0) :
    pvbsCfgSpeciesCount σ = p := by
  classical
  by_contra hσ
  let V := pvbsMultiOpenTailGroundSpace q η K L
  have hy : V.starProjection f ∈ V := Submodule.starProjection_apply_mem _ _
  let g : MSpace n (K + L) := WithLp.toLp 2 fun τ =>
    if pvbsCfgSpeciesCount τ = p then 0 else V.starProjection f τ
  have hg : g ∈ V := by
    simp only [V, pvbsMultiOpenTailGroundSpace,
      Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff
        (posSemidef_pvbsMultiOpenInteraction_term q η _)] at hy ⊢
    intro k hk
    ext τ
    have hτ := congrArg (fun u : MSpace n (K + L) => u τ) (hy k hk)
    have hc (e : Equiv.Perm (Fin (K + L))) :
        pvbsCfgSpeciesCount (τ ∘ e) = pvbsCfgSpeciesCount τ :=
      funext fun i => Finset.card_equiv e fun x => by simp
    simp only [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ K + L), g,
      hc, PiLp.zero_apply] at hτ ⊢
    split_ifs with hp
    · simp [pvbsLocalStep]
    · exact hτ
  have h0 : ⟪g, g⟫_ℂ = 0 := by
    have h1 : ⟪g, g⟫_ℂ = ⟪g, V.starProjection f⟫_ℂ := by
      simp only [PiLp.inner_apply, g]
      exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [h1, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hg]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : f τ = 0
    · simp [hτ]
    · simp [g, hf τ hτ]
  have h2 := congrArg (fun u : MSpace n (K + L) => u σ) (inner_self_eq_zero.mp h0)
  exact h (by simpa [g, hσ] using h2)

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

/-- Pythagorean decomposition of a sum of vectors in different sectors. -/
private theorem norm_sq_sum_sectors {M : ℕ} {f : Finset (Fin n) × Option (Fin n) → MSpace n M}
    (hf : ∀ x ∈ sectors n, ∀ σ, f x σ ≠ 0 → pvbsCfgSpeciesCount σ = sectorCount x) :
    ‖∑ x ∈ sectors n, f x‖ ^ 2 = ∑ x ∈ sectors n, ‖f x‖ ^ 2 :=
  norm_sq_sum_of_inner_eq_zero fun x hx y hy hne =>
    inner_eq_zero_of_speciesCount_ne (hf x hx) (hf y hy) fun h => hne (sectorCount_injOn hx hy h)

/-- Splitting a double sum over species and species sets by whether the species is in the set. -/
private theorem sum_sum_eq_sum_erase_add_sum {E : Type*} [AddCommMonoid E]
    (F : Fin n → Finset (Fin n) → E) :
    ∑ a : Fin n, ∑ T : Finset (Fin n), F a T =
      (∑ S : Finset (Fin n), ∑ a ∈ S, F a (S.erase a)) + ∑ S : Finset (Fin n), ∑ a ∈ S, F a S := by
  have hsplit (a : Fin n) : ∑ T : Finset (Fin n), F a T =
      ∑ S : Finset (Fin n), if a ∈ S then F a (S.erase a) + F a S else 0 := by
    have h (f : Finset (Fin n) → E) : ∑ T, f T =
        ∑ T ∈ (Finset.univ.erase a).powerset, (f T + f (insert a T)) := by
      rw [← Finset.powerset_univ, Finset.sum_add_distrib,
        ← Finset.sum_powerset_insert (Finset.notMem_erase a _),
        Finset.insert_erase (Finset.mem_univ a)]
    rw [h, h]
    refine Finset.sum_congr rfl fun T hT => ?_
    have haT : a ∉ T := (Finset.subset_erase.mp (Finset.mem_powerset.mp hT)).2
    simp [haT]
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_add_distrib]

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
  have hWU : W ≤ U := fun v hv => by
    have hpsd := posSemidef_pvbsMultiOpenInteraction_term q η (M + 1)
    dsimp only [U, W] at hv ⊢
    rw [pvbsMultiOpenLeftGroundSpace,
      Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff hpsd]
    rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hpsd] at hv
    exact fun j _ => hv j
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let v := (U.starProjection - W.starProjection) x
  have hv : v = U.starProjection (Wᗮ.starProjection x) := by
    rw [Submodule.starProjection_orthogonal, _root_.sub_apply, map_sub,
      U.starProjection_eq_self_iff.mpr (hWU (Submodule.starProjection_apply_mem W x))]
    rfl
  have hvU : v ∈ U := hv ▸ Submodule.starProjection_apply_mem U _
  have hvW : v ∈ Wᗮ := (Submodule.mem_orthogonal _ _).mpr fun y hy => by
    rw [hv, ← Submodule.inner_starProjection_left_eq_right,
      U.starProjection_eq_self_iff.mpr (hWU hy)]
    exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ x) y hy
  have hv_le : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hv]
    gcongr
    exact (Submodule.norm_starProjection_apply_le _ _).trans
      (Submodule.norm_starProjection_apply_le _ _)
  -- Expand v in the spanning family `pvbsMultiSnocVec (ψOpen M T) c` of U
  rw [mem_pvbsMultiOpenLeftGroundSpace_iff hη] at hvU
  let slice (c : Fin (n + 1)) : MSpace n M := WithLp.toLp 2 fun τ => v (Fin.snoc τ c)
  have hcoef (c : Fin (n + 1)) :
      ∃ a : Finset (Fin n) → ℂ, ∑ T, a T • ψOpen q η M T = slice c :=
    exists_sum_smul_pvbsMultiOpenGroundState_eq hq0 hη (hvU c)
  choose coef hslice_eq using hcoef
  -- Regroup v into sectors
  obtain ⟨u, hu0, hu1⟩ : ∃ u : Finset (Fin n) × Option (Fin n) → MSpace n (M + 1),
      (∀ S, u (S, none) =
        pvbsMultiSingleSectorVec q η M S (coef 0 S) fun a => coef a.succ (S.erase a)) ∧
      ∀ S a, u (S, some a) = coef a.succ S • pvbsMultiSnocVec (ψOpen q η M S) a.succ :=
    ⟨fun | (S, none) => _ | (S, some a) => _, fun _ => rfl, fun _ _ => rfl⟩
  have hv_decomp : v = ∑ x ∈ sectors n, u x := by
    have hv_raw : v = (∑ T : Finset (Fin n), coef 0 T • pvbsMultiSnocVec (ψOpen q η M T) 0) +
        ∑ a : Fin n, ∑ T : Finset (Fin n),
          coef a.succ T • pvbsMultiSnocVec (ψOpen q η M T) a.succ := by
      ext σ; obtain ⟨⟨c, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (M + 1) => Fin (n + 1)).surjective σ
      simp only [Fin.snocEquiv_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, pvbsMultiSnocVec_snoc]
      refine Fin.cases ?_ (fun b => ?_) c
      · have hsc := congrArg (fun w : MSpace n M => w τ) (hslice_eq 0).symm
        simp only [slice, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsc
        simp only [↓reduceIte, (Fin.succ_ne_zero _).symm, mul_zero, Finset.sum_const_zero,
          add_zero]; exact hsc
      · have hsc := congrArg (fun w : MSpace n M => w τ) (hslice_eq b.succ).symm
        simp only [slice, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsc
        simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single b (fun a _ hab => Finset.sum_eq_zero fun _ _ => by
          rw [ite_eq_right (fun h => hab (Fin.succ_injective n h).symm), mul_zero]) (by simp)]
        simpa using hsc
    rw [hv_raw, sum_sum_eq_sum_erase_add_sum, ← add_assoc, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun S _ => by
      simp [Fintype.sum_option, hu0, hu1, pvbsMultiSingleSectorVec, Finset.sum_ite_mem]
  have hu (x) (hx : x ∈ sectors n) (σ) (h : u x σ ≠ 0) :
      pvbsCfgSpeciesCount σ = sectorCount x := by
    obtain ⟨S, _ | a⟩ := x
    · rw [speciesCount_of_singleSectorVec_ne_zero q η S _ _ σ (hu0 S ▸ h)]; funext i
      simp [sectorCount]
    · have h' : pvbsMultiSnocVec (ψOpen q η M S) a.succ σ ≠ 0 := fun hz => h (by simp [hu1, hz])
      rw [speciesCount_of_snocVec_ne_zero q η S a.succ σ h']; funext i
      simp [sectorCount, Fin.succ_inj]
  -- The single-occupancy part in `S` is orthogonal to `ψOpen (M + 1) S`
  have horth_single (S : Finset (Fin n)) : ⟪ψOpen q η (M + 1) S, u (S, none)⟫_ℂ = 0 := by
    have hψ : ⟪ψOpen q η (M + 1) S, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hvW _ (pvbsMultiOpenGroundState_mem_ker hq0 hη (M + 1) S)
    have hS : (S, none) ∈ sectors n := by simp
    have hSuppψ (σ : Cfg (n + 1) (M + 1)) (h : ψOpen q η (M + 1) S σ ≠ 0) :
        pvbsCfgSpeciesCount σ = sectorCount (S, none) := by
      have h' : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S := by
        by_contra hnot; exact h (ite_eq_right hnot)
      funext i; rw [pvbsCfgSpeciesCount_of_noDup h'.1, h'.2]; simp [sectorCount]
    rwa [hv_decomp, inner_sum, Finset.sum_eq_single_of_mem _ hS fun x hx hne =>
      inner_eq_zero_of_speciesCount_ne hSuppψ (hu x hx)
        fun h => hne (sectorCount_injOn hS hx h).symm] at hψ
  have hsq : ‖V.starProjection v‖ ^ 2 ≤ (Real.sqrt Ctot * r ^ l * ‖x‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hCtot0, ← pow_mul, mul_comm l 2]
    calc ‖V.starProjection v‖ ^ 2 = ∑ x ∈ sectors n, ‖V.starProjection (u x)‖ ^ 2 := by
          rw [hv_decomp, map_sum]
          exact norm_sq_sum_sectors fun x hx =>
            speciesCount_of_starProjection_tail_ne_zero q hη (hu x hx)
      _ ≤ ∑ x ∈ sectors n, Ctot * r ^ (2 * l) * ‖u x‖ ^ 2 := Finset.sum_le_sum fun x hx => by
          obtain ⟨S, _ | a⟩ := x
          · have h := horth_single S
            rw [hu0] at h ⊢
            exact norm_sq_starProjection_tailGroundSpace_single_le hq0 hq1 hη hkn hthresh S _ _ h
          · rw [hu1]
            exact norm_sq_starProjection_tailGroundSpace_dup_le hq0 hq1 hη hkn
              ((Finset.mem_filter.mp hx).2 a rfl) _
      _ = Ctot * r ^ (2 * l) * ‖v‖ ^ 2 := by
          rw [← Finset.mul_sum, ← norm_sq_sum_sectors hu, ← hv_decomp]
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
