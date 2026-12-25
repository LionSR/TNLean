/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.Analysis.Parameter.PolynomialFilterParameters
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.Spectral.Gap.PositiveGapUniqueness
import QICLean.Spectral.LowEnergy.Coordinates

/-!
# The three energy normalizations in the AKLV geometry

The three reference sums are the original left exterior, the middle bulk after
removing its three boundary bonds on each side, and the original right exterior.
Their supports are pairwise disjoint. Their actual lowest energies and a common
unit ground vector are constructed, giving ground energy at most six for the
centered full Hamiltonian. The window has at least one interaction. When it
has fewer than six, the middle reference sum is empty and the boundary bonds
coincide in part; at most six of them remain, and at most `s` when `s ≤ 2`.

Source: AKLV, arXiv:1301.1162v1, Section 6.1, the normalization before equation (5).
For windows of at least three interactions, the two operators subsequently clipped
are the enlarged exterior sums containing one further boundary bond, not the
reference sums used to choose the minima. The reference arrangement clips the two
reference sums themselves; its exterior supports are disjoint for every window, so
it also covers windows of one or two interactions.

**Local fix (middle energy shift):** The source range `4,...,s-3` contains `s-6`
terms, whereas its printed individual subtraction uses `s-7`. This module subtracts
the actual middle lowest energy once from the aggregate sum. A redistribution among
its individual terms would use `s-6`. The correction and remaining robustness
argument are recorded in `docs/paper-gaps/aklv13_two_block_robustness.tex`.
-/

@[expose] public section

section Normalization

open ManyBody (interval mem_interval)

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Endpoints of the three disjoint regions used to choose the original energies.
AKLV, arXiv:1301.1162v1, Section 6.1, the normalization before equation (5).
The middle interaction labels are `4,...,s-3` in the source's one-based convention. -/
def aklvNormalizationEndpoints (L a s : ℕ) : Fin 3 → ℕ × ℕ :=
  ![(0, a + 1), (a + 3, a + s - 2), (a + s, L)]

/-- The three actual original reference Hamiltonians whose lowest energies are
subtracted in AKLV, arXiv:1301.1162v1, Section 6.1, before equation (5). -/
def aklvNormalizationHamiltonians {L q : ℕ} (a s : ℕ)
    (Φ : ManyBody.BondInteraction L q) :
    Fin 3 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  let p := aklvNormalizationEndpoints L a s
  fun j ↦ ∑ i ∈ Finset.univ.filter
    (fun i : Fin (L - 1) ↦ (p j).1 ≤ i.val ∧ i.val + 1 < (p j).2), Φ.term i

private theorem aklv_normalization_bond_data {L q a s : ℕ}
    (hs : 1 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q) :
    let p := aklvNormalizationEndpoints L a s
    let R := fun j ↦ interval L (p j).1 (p j).2
    let A := aklvNormalizationHamiltonians a s Φ
    let J := Finset.univ.filter (fun i : Fin (L - 1) ↦
      a ≤ i.val ∧ i.val < a + s ∧
        i.val ∈ ({a, a + 1, a + 2, a + s - 3, a + s - 2, a + s - 1} : Finset ℕ))
    Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
      (∀ j, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (A j) (R j)) ∧
      J.card ≤ 6 ∧ Φ.hamiltonian = (∑ j, A j) + Φ.partialHamiltonian J := by
  intro p R A J
  have hR : Pairwise fun i j ↦ Disjoint (R i) (R j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    change v ∈ interval L (p i).1 (p i).2 at hvi
    change v ∈ interval L (p j).1 (p j).2 at hvj
    rw [mem_interval] at hvi hvj
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (dsimp [p, aklvNormalizationEndpoints] at hvi hvj; omega)
  have hA (j : Fin 3) :
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (A j) (R j) := by
    exact ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds L q (p j).1 (p j).2 Φ
  have hJ : J.card ≤ 6 := by
    have hc := Finset.card_le_card_of_injOn Fin.val
      (s := J) (t := {a, a + 1, a + 2, a + s - 3, a + s - 2, a + s - 1})
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2.2.2)
      (by intro i _ j _ hij; exact Fin.ext hij)
    exact hc.trans Finset.card_le_six
  refine ⟨hR, hA, hJ, ?_⟩
  rw [Fin.sum_univ_three]
  change Φ.hamiltonian =
    (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      0 ≤ i.val ∧ i.val + 1 < a + 1), Φ.term i) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      a + 3 ≤ i.val ∧ i.val + 1 < a + s - 2), Φ.term i) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      a + s ≤ i.val ∧ i.val + 1 < L), Φ.term i) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      a ≤ i.val ∧ i.val < a + s ∧
        i.val ∈ ({a, a + 1, a + 2, a + s - 3, a + s - 2, a + s - 1} : Finset ℕ)), Φ.term i
  simp only [Finset.sum_filter, Finset.mem_insert, Finset.mem_singleton,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  split_ifs <;> first | (simp only [add_zero, zero_add]; done) | (exfalso; omega)

open Classical in
/-- The original three disjoint bulk minima and a normalized ground vector of the
centered full Hamiltonian are constructed from the physical interactions. The
relative ground energy lies in `[0,6]`, as in AKLV, arXiv:1301.1162v1, Section 6.1,
before equation (5). No regional minimum, common vector, or energy budget is supplied. -/
theorem exists_aklv_energy_normalization {L q a s : ℕ} (hq : 0 < q)
    (hs : 1 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let A := aklvNormalizationHamiltonians a s Φ
    ∃ (e : Fin 3 → ℝ) (x z : (Fin L → Fin q) → ℂ) (E0 : ℝ),
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      (∀ j, 0 ≤ e j) ∧
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E0 : ℂ) • z ∧
      (H - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 6 := by
  intro A
  let p := aklvNormalizationEndpoints L a s
  let R := fun j ↦ interval L (p j).1 (p j).2
  let I := fun j ↦ Finset.univ.filter
    (fun i : Fin (L - 1) ↦ (p j).1 ≤ i.val ∧ i.val + 1 < (p j).2)
  let J := Finset.univ.filter (fun i : Fin (L - 1) ↦
    a ≤ i.val ∧ i.val < a + s ∧
      i.val ∈ ({a, a + 1, a + 2, a + s - 3, a + s - 2, a + s - 1} : Finset ℕ))
  let Y := Φ.partialHamiltonian J
  obtain ⟨hR, hAs, hJ, hH⟩ := aklv_normalization_bond_data hs ha Φ
  have hA (j : Fin 3) : (A j).PosSemidef ∧
      A j ≤ ((I j).card : ℝ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :=
    Matrix.sum_posSemidef_and_le_card_of_positive_unit_terms (I j) Φ.term
      (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)
  have hY : Y.PosSemidef ∧
      Y ≤ (J.card : ℝ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :=
    Matrix.sum_posSemidef_and_le_card_of_positive_unit_terms J Φ.term
      (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e, x, hxunit, hx, he, hclip⟩ :=
    ManyBody.exists_disjoint_regional_clipping_structure (X := fun _ ↦ Fin q) R A
      (fun j ↦ (I j).card) hR hAs (fun j ↦ (hA j).1)
      (fun j ↦ (hA j).2) Y J.card hY.1 hY.2
  obtain ⟨_, _, _, _, _, _, E0, z, hzunit, hz, hElow, hE0, hE6⟩ :=
    hclip 0 le_rfl ∅
  have hcenter :
      (∑ j, (A j - (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ))) + Y =
        Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 := by
    rw [hH, Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_smul]
    abel
  refine ⟨e, x, z, E0, hxunit, hx, he, ?_, hzunit, ?_, ?_, hE0,
    hE6.trans (by exact_mod_cast hJ)⟩
  · exact fun j ↦ (hA j).1.nonneg_of_normalized_eigenvector (e j) x (hx j) hxunit
  · simpa only [Finset.notMem_empty, ite_false, hcenter] using hz
  · simpa only [Finset.notMem_empty, ite_false, hcenter] using hElow

/-- The two actual enlarged exterior sums are exactly the original exterior
reference sums plus their adjacent boundary bonds. Their centered supports are
`[0,a+2)` and `[a+s-1,L)`. AKLV, arXiv:1301.1162v1, Section 6.1, the definition
of `H^(t)` after equation (5). -/
theorem aklv_two_block_exterior_data {L q a s : ℕ}
    (hs : 3 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q) :
    let A := aklvNormalizationHamiltonians a s Φ
    let C := ManyBody.BondInteraction.threeRegionHamiltonians (a + 2) (a + s - 1) Φ
    C 0 = A 0 + Φ.term ⟨a, by omega⟩ ∧
      C 2 = Φ.term ⟨a + s - 1, by omega⟩ + A 2 ∧
      ∀ eL eR : ℝ,
        ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
          (C 0 - (eL : ℂ) • 1) (interval L 0 (a + 2)) ∧
        ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
          (C 2 - (eR : ℂ) • 1) (interval L (a + s - 1) L) := by
  intro A C
  let il : Fin (L - 1) := ⟨a, by omega⟩
  let ir : Fin (L - 1) := ⟨a + s - 1, by omega⟩
  have hlset : Finset.univ.filter (fun i : Fin (L - 1) ↦
      0 ≤ i.val ∧ i.val + 1 < a + 2) =
      insert il (Finset.univ.filter (fun i : Fin (L - 1) ↦
        0 ≤ i.val ∧ i.val + 1 < a + 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    dsimp only [il]
    omega
  have hrset : Finset.univ.filter (fun i : Fin (L - 1) ↦
      a + s - 1 ≤ i.val ∧ i.val + 1 < L) =
      insert ir (Finset.univ.filter (fun i : Fin (L - 1) ↦
        a + s ≤ i.val ∧ i.val + 1 < L)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    dsimp only [ir]
    omega
  have hl : C 0 = A 0 + Φ.term il := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      0 ≤ i.val ∧ i.val + 1 < a + 2), Φ.term i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        0 ≤ i.val ∧ i.val + 1 < a + 1), Φ.term i) + Φ.term il
    rw [hlset, Finset.sum_insert (by simp [il])]
    exact add_comm _ _
  have hr : C 2 = Φ.term ir + A 2 := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      a + s - 1 ≤ i.val ∧ i.val + 1 < L), Φ.term i) = Φ.term ir +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        a + s ≤ i.val ∧ i.val + 1 < L), Φ.term i)
    refine (congrArg (fun S ↦ ∑ i ∈ S, Φ.term i) hrset).trans (Finset.sum_insert fun h ↦ ?_)
    have hle := (Finset.mem_filter.mp h).2.1
    dsimp only [ir] at hle
    omega
  have hsupport (j : Fin 3) : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (C j) (interval L ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.castSucc)
        ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.succ)) := by
    exact ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds L q _ _ Φ
  have hcenter (j : Fin 3) (e : ℝ) :
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (C j - (e : ℂ) • 1)
        (interval L ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.castSucc)
          ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.succ)) := by
    change _ ∈ ManyBody.supportedOperators _ _
    exact sub_mem
      (hsupport j)
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
  exact ⟨hl, hr, fun eL eR ↦ ⟨hcenter 0 eL, hcenter 2 eR⟩⟩

/-- Lower bounds for the three reference sums remain lower bounds for the enlarged
regions, by positivity of the added bonds. AKLV, arXiv:1301.1162v1, Section 6.1,
normalization at lines 901–925 and the two exterior truncations after equation (5). -/
theorem aklv_normalization_le_two_block_regions {L q a s : ℕ}
    (hs : 3 ≤ s)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (e : Fin 3 → ℝ)
    (he : ∀ j, (aklvNormalizationHamiltonians a s Φ j -
      (e j : ℂ) • 1).PosSemidef) :
    ∀ j, (e j : ℂ) • 1 ≤ ManyBody.BondInteraction.threeRegionHamiltonians
      (a + 2) (a + s - 1) Φ j := by
  intro j
  apply (Matrix.le_iff.mpr (he j)).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    clear he
    fin_cases j <;> dsimp [aklvNormalizationEndpoints] at hi' ⊢ <;> omega
  · intro i _ _
    exact h0 i

/-- The three reference sums are themselves the regional sums for the cuts `a+1`
and `a+s`, except that the empty or nonempty middle reference sum lies inside the
whole window. Their lower bounds are therefore lower bounds for this reference
arrangement, for every window width. AKLV, arXiv:1301.1162v1, Section 6.1,
normalization at lines 901–925. -/
theorem aklv_normalization_le_reference_regions {L q a s : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (e : Fin 3 → ℝ)
    (he : ∀ j, (aklvNormalizationHamiltonians a s Φ j -
      (e j : ℂ) • 1).PosSemidef) :
    ∀ j, (e j : ℂ) • 1 ≤ ManyBody.BondInteraction.threeRegionHamiltonians (a + 1) (a + s) Φ j := by
  intro j
  apply (Matrix.le_iff.mpr (he j)).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    clear he
    fin_cases j <;> dsimp [aklvNormalizationEndpoints] at hi' ⊢ <;> omega
  · intro i _ _
    exact h0 i

open Classical in
/-- The actual source normalization and an exponential residual for any two cuts
`l ≤ r` whose regional sums dominate the genuine reference minima. AKLV,
arXiv:1301.1162v1, Section 6.1, normalization and the two exterior truncations
after equation (5). -/
theorem exists_aklv_normalized_cut_residual {L q a s l r : ℕ} (hq : 0 < q)
    (hs : 1 ≤ s) (ha : a + s + 1 ≤ L) (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hcut : ∀ e : Fin 3 → ℝ, (∀ j, (aklvNormalizationHamiltonians a s Φ j -
      (e j : ℂ) • 1).PosSemidef) → ∀ j, (e j : ℂ) • 1 ≤
        ManyBody.BondInteraction.threeRegionHamiltonians l r Φ j) :
    let A := aklvNormalizationHamiltonians a s Φ
    ∃ (e : Fin 3 → ℝ) (x z : (Fin L → Fin q) → ℂ) (E0 : ℝ),
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      (∀ j, 0 ≤ e j) ∧
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E0 : ℂ) • z ∧
      (H - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 6 ∧
      ∀ η t : ℝ, 0 ≤ η → η + 11 ≤ t →
        let B := ManyBody.BondInteraction.twoBlockTruncatedHamiltonian l r Φ e t
        ∃ hB : ∀ T, (B T).IsHermitian,
          B ∅ = H ∧ ∀ T : Finset (Fin 2),
            let G := Submodule.spectralSpanLE
              (hB T).eigenvectorBasis (hB T).eigenvalues (E0 + η)
            ‖((Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
              (H - B Finset.univ)).domRestrict G)‖ ≤
                (64 * Real.exp (3 / 4)) * Real.exp (-(t - η) / 8) := by
  intro A
  obtain ⟨e, x, z, E0, hx, hxe, he, he0, hz, hzE, hE, hE0, hE6⟩ :=
    exists_aklv_energy_normalization hq hs ha Φ h0 h1
  refine ⟨e, x, z, E0, hx, hxe, he, he0, hz, hzE, hE, hE0, hE6, ?_⟩
  intro η t hη ht B
  obtain ⟨hB, hcenter, hres⟩ :=
    ManyBody.BondInteraction.norm_twoBlockTruncatedHamiltonian_low_le hlr hrL
    Φ h0 h1 e (E0 + η) t (by linarith only [hE0, hη]) (by linarith only [hE6, ht]) (hcut e he)
  refine ⟨hB, hcenter, ?_⟩
  intro T G
  have hresT := hres T
  rw [hcenter] at hresT
  have hresT' : ‖((Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 - B Finset.univ)).domRestrict G)‖ ≤
      64 * Real.exp (-(t - (E0 + η)) / 8) := by
    convert hresT using 0
  refine hresT'.trans ?_
  calc
    64 * Real.exp (-(t - (E0 + η)) / 8) ≤
        64 * Real.exp (3 / 4 + (-(t - η) / 8)) := by
      gcongr
      linarith only [hE6]
    _ = (64 * Real.exp (3 / 4)) * Real.exp (-(t - η) / 8) := by
      rw [Real.exp_add]
      ring

open Classical in
/-- The actual source normalization gives a common cutoff for every partial
outer clipping and an exponential two-block residual relative to the original
ground energy. The minima and original ground vector are derived from the raw
nearest-neighbour interactions. AKLV, arXiv:1301.1162v1, Section 6.1, normalization
and the two exterior truncations after equation (5). No spectral-gap conclusion
is asserted here. -/
theorem exists_aklv_normalized_two_block_residual {L q a s : ℕ} (hq : 0 < q)
    (hs : 3 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let A := aklvNormalizationHamiltonians a s Φ
    ∃ (e : Fin 3 → ℝ) (x z : (Fin L → Fin q) → ℂ) (E0 : ℝ),
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      (∀ j, 0 ≤ e j) ∧
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E0 : ℂ) • z ∧
      (H - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 6 ∧
      ∀ η t : ℝ, 0 ≤ η → η + 11 ≤ t →
        let B := ManyBody.BondInteraction.twoBlockTruncatedHamiltonian (a + 2) (a + s - 1) Φ e t
        ∃ hB : ∀ T, (B T).IsHermitian,
          B ∅ = H ∧ ∀ T : Finset (Fin 2),
            let G := Submodule.spectralSpanLE
              (hB T).eigenvectorBasis (hB T).eigenvalues (E0 + η)
            ‖((Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
              (H - B Finset.univ)).domRestrict G)‖ ≤
                (64 * Real.exp (3 / 4)) * Real.exp (-(t - η) / 8) :=
  exists_aklv_normalized_cut_residual hq (by omega) ha (by omega) (by omega) Φ h0 h1
    (fun e he ↦ aklv_normalization_le_two_block_regions hs Φ h0 e he)

open Classical in
/-- The same normalization and exponential residual for the reference arrangement,
which clips the left and right reference sums themselves at the cuts `a+1` and
`a+s` and retains all `s` window interactions. Its two exterior supports are
disjoint for every window of at least one interaction, including windows of one or
two interactions, where the enlarged exteriors overlap. AKLV, arXiv:1301.1162v1,
Section 6.1, normalization and the two exterior truncations after equation (5). -/
theorem exists_aklv_normalized_reference_residual {L q a s : ℕ} (hq : 0 < q)
    (hs : 1 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let A := aklvNormalizationHamiltonians a s Φ
    ∃ (e : Fin 3 → ℝ) (x z : (Fin L → Fin q) → ℂ) (E0 : ℝ),
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      (∀ j, 0 ≤ e j) ∧
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E0 : ℂ) • z ∧
      (H - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 6 ∧
      ∀ η t : ℝ, 0 ≤ η → η + 11 ≤ t →
        let B := ManyBody.BondInteraction.twoBlockTruncatedHamiltonian (a + 1) (a + s) Φ e t
        ∃ hB : ∀ T, (B T).IsHermitian,
          B ∅ = H ∧ ∀ T : Finset (Fin 2),
            let G := Submodule.spectralSpanLE
              (hB T).eigenvectorBasis (hB T).eigenvalues (E0 + η)
            ‖((Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
              (H - B Finset.univ)).domRestrict G)‖ ≤
                (64 * Real.exp (3 / 4)) * Real.exp (-(t - η) / 8) :=
  exists_aklv_normalized_cut_residual hq hs ha (by omega) (by omega) Φ h0 h1
    (fun e he ↦ aklv_normalization_le_reference_regions Φ h0 e he)

end TNLean.MPS.AreaLaw

end Normalization

section FavorableParameters

/-!
## Favorable scalar parameters for the AKLV filter

One universal constant chooses the window scale and square degree. The actual
AKLV polynomial rank budget and squared Chebyshev shrinking coefficient then
satisfy a favorable tradeoff, with an explicit cubic logarithmic rank bound.
The proof specializes the already established joint scalar parameter theorem;
it does not reconstruct its logarithmic absorption or ceiling estimates.

Source: AKLV, arXiv:1301.1162v1, Section 6.1, the parameter choice following
Theorem `thm:Ht` and the proof of Lemma `l:5`, lines 1016--1048.
This is a scalar auxiliary. It asserts no physical filter, available chain
window, approximation sequence, or entropy conclusion.
-/

namespace Real

/-- A uniform scalar choice makes the square-degree AKLV rank budget and
squared shrinking coefficient favorable. The logarithms of the inverse gap
remain explicit in `u`. This supports AKLV, arXiv:1301.1162v1, Section 6.1,
lines 1016--1048; applying it to a physical filter is a separate step. -/
theorem exists_aklv_favorable_scalar_parameters :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (q : ℕ) (g : ℝ), 2 ≤ q → 0 < g → g ≤ 1 →
      let u := 1 + log (q : ℝ) + log (1 / g)
      let s : ℕ := ⌈A * u ^ 2 / g⌉₊
      let ell := s ^ 2
      let t0 := 1024 + 16 * log (1 / g)
      let R := 2 * t0 + (s : ℝ)
      let D := (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1))
      let Daux := (q * s ^ 2) ^ (22 * s)
      let delta := 4 * exp (-(4 * (ell : ℝ) * sqrt ((9 * g / 10) / R)))
      A * u ^ 2 / g ≤ (s : ℝ) ∧ (s : ℝ) ≤ (A + 1) * u ^ 2 / g ∧
      21 ≤ s ∧ log (1 / g) ≤ (s : ℝ) ∧
      ell / s = s ∧ Nat.sqrt ell = s ∧
      0 < R ∧ R ≤ 2081 * (s : ℝ) ∧
      D ≤ Daux ^ 9 ∧ 0 < delta ∧
      (D : ℝ) * delta ≤ 1 / 100000 ∧ (D : ℝ) * delta < 1 / 256 ∧
      log (D : ℝ) ≤ 198 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3 := by
  obtain ⟨A, hA, hA21, _hAM, _hAlog, hall⟩ :=
    exists_dg_scalar_parameters (2081 / 2) 0 (by norm_num)
  refine ⟨A, hA, hA21, ?_⟩
  intro q g hq hg hg1 u s ell t0 R D Daux delta
  obtain ⟨hsLower, hsUpper, hsA, _hcount, hlogDaux, htrade, _htail⟩ := hall q g hq hg hg1
  have hs21R : (21 : ℝ) ≤ (s : ℝ) := hA21.trans hsA
  have hs21 : 21 ≤ s := by exact_mod_cast hs21R
  have hspos : 0 < s := by omega
  have hb : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hu : 1 + log (1 / g) ≤ u := by dsimp only [u]; linarith only [hlogq]
  have hsb : log (1 / g) ≤ (s : ℝ) := by
    calc
      log (1 / g) ≤ u ^ 2 := by linarith only [hu, hb, sq_nonneg (u - 1)]
      _ ≤ A * u ^ 2 / g := (le_div_iff₀ hg).mpr
        (by linarith only [mul_le_mul_of_nonneg_right (hg1.trans hA) (sq_nonneg u), hA, hg1])
      _ ≤ (s : ℝ) := hsLower
  have hR : 0 < R := by dsimp only [R, t0]; linarith only [hA21, hsA, hb]
  have hRup : R ≤ 2081 * (s : ℝ) := by dsimp only [R, t0]; linarith only [hA21, hsA, hsb]
  have hsquare : 1 ≤ s ^ 2 := one_le_pow₀ (by omega : 1 ≤ s)
  have hbaseAux : 2 ≤ q * s ^ 2 := by
    linarith only [Nat.mul_le_mul_left q hsquare, hq, hsquare]
  have hbase : q * (s ^ 2 + 1) ≤ (q * s ^ 2) ^ 2 := by
    calc
      _ ≤ 2 * (q * s ^ 2) := by linarith only [Nat.mul_le_mul_left q hsquare, hsquare]
      _ ≤ (q * s ^ 2) ^ 2 := by
        linarith only [Nat.mul_le_mul_left (q * s ^ 2) hbaseAux, hbaseAux]
  have hD : D ≤ Daux ^ 9 := by
    calc
      D ≤ ((q * s ^ 2) ^ 2) ^ (32 * (2 * s + 1)) := Nat.pow_le_pow_left hbase _
      _ = (q * s ^ 2) ^ (64 * (2 * s + 1)) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (q * s ^ 2) ^ (198 * s) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = Daux ^ 9 := by dsimp only [Daux]; rw [← pow_mul]; congr 1; omega
  have hDaux1 : 1 ≤ Daux := one_le_pow₀ (by omega : 1 ≤ q * s ^ 2)
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (Nat.pow_pos (by nlinarith only [hq, hsquare] : 0 < q * (s ^ 2 + 1)))
  have hDauxR : 1 ≤ (Daux : ℝ) := by exact_mod_cast hDaux1
  have hDpow : (D : ℝ) ≤ (Daux : ℝ) ^ 12 := by
    calc
      (D : ℝ) ≤ (Daux : ℝ) ^ 9 := by exact_mod_cast hD
      _ ≤ (Daux : ℝ) ^ 12 := pow_le_pow_right₀ hDauxR (by norm_num)
  let deltaAux := 4 * exp (-(4 * (s : ℝ) ^ 2 * sqrt ((4 * g / 5) / R)))
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hdeltaLe : delta ≤ deltaAux := by
    dsimp only [delta, deltaAux, ell]
    push_cast
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    apply neg_le_neg_iff.mpr
    apply mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith only [hg]) hR.le
  have htradeAux : (Daux : ℝ) ^ 12 * deltaAux ≤ 1 / 100000 := by
    apply htrade R hR
    linarith only [hRup]
  have hfinal : (D : ℝ) * delta ≤ 1 / 100000 :=
    (mul_le_mul hDpow hdeltaLe hdelta.le (by positivity)).trans htradeAux
  have hlogD : log (D : ℝ) ≤ 9 * log (Daux : ℝ) := by
    calc
      log (D : ℝ) ≤ log ((Daux : ℝ) ^ 9) := log_le_log hDpos (by exact_mod_cast hD)
      _ = 9 * log (Daux : ℝ) := by rw [log_pow]; norm_num
  refine ⟨hsLower, hsUpper, hs21, hsb, ?_, ?_, hR, hRup, hD, hdelta,
    hfinal, hfinal.trans_lt (by norm_num), ?_⟩
  · dsimp only [ell]
    rw [pow_two, Nat.mul_div_cancel s hspos]
  · exact Nat.sqrt_eq' s
  · calc
      log (D : ℝ) ≤ 9 * log (Daux : ℝ) := hlogD
      _ ≤ 9 * (22 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3) :=
        mul_le_mul_of_nonneg_left hlogDaux (by norm_num)
      _ = _ := by ring

end Real

end FavorableParameters

section ClippedHamiltonian

/-!
## The norm and spatial decomposition of the actual AKLV truncation

Only the two enlarged exterior sums are clipped. The remaining `s-2` original
interactions form a shorter window with the same central cut. Subtracting the
three regional energies gives a positive operator of norm at most `2*t+s`.
The decomposition used for the rank estimate is obtained from these actual
operators; neither a spectral ceiling nor a spatial decomposition is supplied.

Source: AKLV, arXiv:1301.1162v1, Section 6.1, equation (5) and the subsequent
definition of the two exterior truncations; Section 4, Lemma 4.2.

**Scope restriction (window width):** The window contains at least three
interactions, so that the two clipped exterior sums have disjoint supports. The support convention
and the aggregate middle energy shift
are those recorded in `docs/paper-gaps/aklv13_two_block_robustness.tex`.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

private theorem two_block_outer_selector :
    (Finset.univ : Finset (Fin 2)).image
      (fun j ↦ (⟨2 * j.val, by omega⟩ : Fin 3)) = {0, 2} := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

open Classical in
private theorem aklv_clipped_hamiltonian_formula {L q a s : ℕ}
    (hs : 3 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (e : Fin 3 → ℝ) (t : ℝ) :
    let C := ManyBody.BondInteraction.threeRegionHamiltonians (a + 2) (a + s - 1) Φ
    let F := fun j : Fin 3 ↦ cfc (fun x : ℝ ↦ min x (e j + t)) (C j)
    let H := fun j : Fin (s - 2) ↦ Φ.term ⟨a + 1 + j.val, by omega⟩
    ManyBody.BondInteraction.twoBlockTruncatedHamiltonian (a + 2) (a + s - 1) Φ e t Finset.univ =
      (F 0 - (((∑ j, e j) : ℝ) : ℂ) • 1) + (∑ j, H j) + F 2 := by
  intro C F H
  have hmiddle : (∑ j, H j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        a + 1 ≤ i.val ∧ i.val < a + s - 1), Φ.term i := by
    refine Finset.sum_bij (fun j _ ↦ (⟨a + 1 + j.val, by omega⟩ : Fin (L - 1)))
      ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i _ j _ hij
      apply Fin.ext
      have hval := congrArg Fin.val hij
      change a + 1 + i.val = a + 1 + j.val at hval
      omega
    · intro j hj
      have hp := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val - (a + 1), by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change a + 1 + (j.val - (a + 1)) = j.val
      omega
    · intro j _
      rfl
  have hretained : C 1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        i.val + 1 ∈ ({a + 2, a + s - 1} : Finset ℕ)), Φ.term i) = ∑ j, H j := by
    rw [hmiddle]
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        a + 2 ≤ i.val ∧ i.val + 1 < a + s - 1), Φ.term i) + _ = _
    simp only [Finset.sum_filter, Finset.mem_insert, Finset.mem_singleton,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> first | (simp only [add_zero, zero_add]; done) | (exfalso; omega)
  change (∑ j, ((if j ∈ (Finset.univ : Finset (Fin 2)).image
      (fun j ↦ (⟨2 * j.val, by omega⟩ : Fin 3)) then F j else C j) -
      (e j : ℂ) • 1)) + _ = _
  rw [two_block_outer_selector, Fin.sum_univ_three]
  simp only [show (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) by decide,
    show (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) by decide,
    show (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) by decide, ite_true, ite_false]
  rw [show (∑ j, H j) = C 1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        i.val + 1 ∈ ({a + 2, a + s - 1} : Finset ℕ)), Φ.term i) from hretained.symm,
    Fin.sum_univ_three]
  push_cast
  rw [add_smul, add_smul]
  abel


open Classical in
/-- The actual two clipped exteriors and the retained original bonds give a
shorter window of width `s-2`. Its central cut is the original central cut.
AKLV, arXiv:1301.1162v1, Section 6.1, equation (5), and Lemma 4.2. -/
theorem aklv_clipped_hamiltonian_decomposition {L q a s : ℕ}
    (hs : 3 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (e : Fin 3 → ℝ) (t : ℝ) :
    let B :=
      ManyBody.BondInteraction.twoBlockTruncatedHamiltonian (a + 2) (a + s - 1) Φ e t Finset.univ
    let H := fun j : Fin (s - 2) ↦ Φ.term ⟨a + 1 + j.val, by omega⟩
    ∃ HL HR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      ManyBody.IsSupportedOn HL (interval L 0 (a + 2)) ∧
      ManyBody.IsSupportedOn HR (interval L (a + s - 1) L) ∧
      (∀ j, ManyBody.IsSupportedOn (H j)
        (interval L (a + 1 + j.val) (a + 1 + j.val + 2))) ∧
      B = HL + (∑ j, H j) + HR ∧
      a + 1 + (s - 2) / 2 = a + s / 2 := by
  intro B H
  let C := ManyBody.BondInteraction.threeRegionHamiltonians (a + 2) (a + s - 1) Φ
  let F (j : Fin 3) := cfc (fun x : ℝ ↦ min x (e j + t)) (C j)
  let HL := F 0 - (((∑ j, e j) : ℝ) : ℂ) • 1
  let HR := F 2
  have hC (j : Fin 3) : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (C j)
      (interval L ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.castSucc)
        ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.succ)) :=
    ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds L q _ _ Φ
  have hF (j : Fin 3) : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (F j)
      (interval L ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.castSucc)
        ((![0, a + 2, a + s - 1, L] : Fin 4 → ℕ) j.succ)) := by
    exact (ManyBody.cfc_mem_supportedOperators _
        (hC j))
  have hleft : ManyBody.IsSupportedOn HL (interval L 0 (a + 2)) := by
    change _ ∈ ManyBody.supportedOperators _ _
    exact sub_mem
      (hF 0)
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
  refine ⟨HL, HR, hleft, hF 2, fun j ↦ Φ.mem ⟨a + 1 + j.val, by omega⟩, ?_, by omega⟩
  exact aklv_clipped_hamiltonian_formula hs ha Φ e t

open Classical in
/-- The actual clipped Hamiltonian is positive and has norm at most `2*t+s`.
The energies are the regional lower bounds used in the source normalization;
only the nonnegativity of the middle minimum is needed for the upper bound.
AKLV, arXiv:1301.1162v1, Section 6.1, the definition of `H^(t)`. -/
theorem aklv_clipped_hamiltonian_posSemidef_norm_le {L q a s : ℕ}
    (hs : 3 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (e : Fin 3 → ℝ)
    (he : ∀ j, (aklvNormalizationHamiltonians a s Φ j - (e j : ℂ) • 1).PosSemidef)
    (he1 : 0 ≤ e 1) {t : ℝ} (ht : 0 ≤ t) :
    let B :=
      ManyBody.BondInteraction.twoBlockTruncatedHamiltonian (a + 2) (a + s - 1) Φ e t Finset.univ
    B.PosSemidef ∧ ‖B‖ ≤ 2 * t + s := by
  intro B
  let C := ManyBody.BondInteraction.threeRegionHamiltonians (a + 2) (a + s - 1) Φ
  let F (j : Fin 3) := cfc (fun x : ℝ ↦ min x (e j + t)) (C j)
  let H := fun j : Fin (s - 2) ↦ Φ.term ⟨a + 1 + j.val, by omega⟩
  let J := Finset.univ.filter (fun i : Fin (L - 1) ↦
    i.val + 1 ∈ ({a + 2, a + s - 1} : Finset ℕ))
  have hC (j : Fin 3) : (C j).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ ↦ h0 i)
  have heC := aklv_normalization_le_two_block_regions hs Φ h0 e he
  have hcenter := (Matrix.centered_partially_clipped_sum_posSemidef_and_mulVec_eq_zero
    C e t ({0, 2} : Finset (Fin 3)) (fun j ↦ (hC j).isHermitian) heC
    0 (fun j ↦ by simp) ht).1
  have hB0 : B.PosSemidef := by
    change ((∑ j, ((if j ∈ (Finset.univ : Finset (Fin 2)).image
      (fun j ↦ (⟨2 * j.val, by omega⟩ : Fin 3)) then F j else C j) -
      (e j : ℂ) • 1)) + ∑ i ∈ J, Φ.term i).PosSemidef
    rw [two_block_outer_selector]
    exact hcenter.add (Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun i _ ↦ h0 i))
  have hFcap (j : Fin 3) : F j ≤ (e j + t) •
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) := by
    simpa only [Matrix.energyTruncation, Complex.coe_smul] using
      (hC j).isHermitian.energyTruncation_le_smul_one (e j + t)
  have hHcap : (∑ j, H j) ≤ ((s - 2 : ℕ) : ℝ) •
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Matrix.sum_posSemidef_and_le_card_of_positive_unit_terms Finset.univ H
        (fun j _ ↦ h0 ⟨a + 1 + j.val, by omega⟩)
        (fun j _ ↦ h1 ⟨a + 1 + j.val, by omega⟩)).2
  have hBcap : B ≤ (2 * t + s) •
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) := by
    dsimp only [B]
    rw [aklv_clipped_hamiltonian_formula hs ha Φ e t]
    calc
      _ ≤ ((e 0 + t) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) -
          (((∑ j, e j) : ℝ) : ℂ) • 1) +
          ((s - 2 : ℕ) : ℝ) • 1 + (e 2 + t) • 1 :=
        add_le_add (add_le_add (sub_le_sub_right (hFcap 0) _) hHcap) (hFcap 2)
      _ = (2 * t + ((s - 2 : ℕ) : ℝ) - e 1) • 1 := by
        rw [Fin.sum_univ_three, Complex.coe_smul]
        module
      _ ≤ (2 * t + s) • 1 := by
        apply smul_le_smul_of_nonneg_right _ zero_le_one
        have hcast : ((s - 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 2
        linarith only [he1, hcast]
  exact ⟨hB0, (CStarAlgebra.norm_le_iff_le_algebraMap B (by positivity) hB0.nonneg).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hBcap)⟩

end TNLean.MPS.AreaLaw

end ClippedHamiltonian

section DimensionAndGap

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- Two distinct spectral values force a nontrivial local dimension, and
positive-contraction endpoint perturbations bound the actual unique-ground
gap by one. The conclusion is independent of a fitting physical window. -/
theorem aklv_chain_dimension_and_gap_bounds {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (mu g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (hground : Φ.hamiltonian *ᵥ WithLp.ofLp Ω = (mu : ℂ) • WithLp.ofLp Ω)
    (hgap : (Φ.hamiltonian - (mu : ℂ) • 1 - (g : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (hg : 0 < g) (hexcited : mu + g ∈ spectrum ℝ Φ.hamiltonian) :
    0 < L ∧ 2 ≤ q ∧ g ≤ 1 := by
  classical
  have hH : Φ.hamiltonian.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
  have hmu := Matrix.mem_spectrum_real_of_mulVec_eq_smul
    (by intro hz; simp only [hz, norm_zero, zero_ne_one] at hΩ) hground
  have hq : 2 ≤ q := hH.two_le_local_dimension_of_two_spectral_values
    hmu hexcited (by linarith)
  have hL : 0 < L := by
    by_contra hnot
    have hL0 : L = 0 := by omega
    have hcfg : Subsingleton (Fin L → Fin q) := by subst L; infer_instance
    let := hcfg
    obtain ⟨i, hi⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hmu
    obtain ⟨j, hj⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hexcited
    have heq : mu = mu + g := hi.symm.trans
      ((congrArg hH.eigenvalues (Subsingleton.elim i j)).trans hj)
    linarith
  obtain ⟨-, -, hgap, hspan⟩ := (ManyBody.isGapped_and_groundSpace_eq_span_iff hg Ω).mp
    ⟨hΩ, by rw [← (WithLp.ofLp_injective 2).eq_iff, Matrix.ofLp_toEuclideanCLM,
      WithLp.ofLp_smul]; exact hground, hgap⟩
  exact ⟨hL, hq,
    ManyBody.BondInteraction.gap_le_one_of_nonneg_of_le_one hL hq Φ h0 h1 hΩ hgap hspan⟩

end TNLean.MPS.AreaLaw

end DimensionAndGap
