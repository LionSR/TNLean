/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation
public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
public import QICLean.Spectral.Filter.EnergyTruncation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.ConsecutiveRegionalTruncation
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.Analysis.Projection.ProjectedPositiveEnergy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Spectral.LowEnergy.ExponentialWeightRestriction
import QICLean.Spectral.LowEnergy.RelativeLowEnergyCloseness
import QICLean.Spectral.LowEnergy.WeightedLowRestriction

/-!
# Actual residuals for one regional hard truncation

Original positive-contraction nearest-neighbour bonds determine three disjoint
regional sums and their genuine minimum energies. Only the middle regional sum
is clipped. Both actual restricted errors, on the original and clipped closed
low-energy spaces, are derived from those bonds at `t ≥ η + 7`.

Source: ALVV, arXiv:1602.08828v2, Definition 4.3 and Proposition 4.4(1),
`local_alg_arxiv_v2.tex`, lines 873–921.

**Local fix (cutoff):** The proof uses the explicit sufficient cutoff `t ≥ η + 7`;
the printed truncated-side claim under merely `t > η` is false, see
`TNLean/MPS/Examples/HardTruncationCutoff.lean` and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_hard_truncation_windows.pdf.

## Regional excitation energy on the full original ground space

For an interval of a nearest-neighbour chain, the regional Hamiltonian,
centered at its actual minimum, has energy at most two on every unit
vector of the full original ground space. Only the two crossing bonds
contribute to this budget. Its norm is bounded by the chain length.
Projection into a candidate with loss at most `1 / (100 * (L + 1))`
keeps the regional energy below three and supplies a nonzero candidate
vector with this Rayleigh bound.

This is an auxiliary for ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1631–1632, and the energy-estimation argument in the proof of
`t:alg1`, lines 1805–1806. No gap or simple-ground-space assumption is used.

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.exists_single_region_hard_truncation_spectral_comparison`: physical hard
  truncation: ordered energies and relative low-energy spaces.
-/

@[expose] public section

section HardTruncationResidualSection

section HardTruncationResidual

section

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody.BondInteraction (five_region_original_bond_data)

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- Adding a scalar to a matrix adds that scalar to its Euclidean action. The index type is
arbitrary, so that shifts of Hamiltonians on spin configurations need no comparison of algebraic
structures. Supporting the energy shifts of ALVV, arXiv:1602.08828v2, lines 873–921. -/
theorem toEuclideanCLM_add_smul_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (c : ℂ) (v : EuclideanSpace ℂ n) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (A + c • 1) v =
      toEuclideanCLM (n := n) (𝕜 := ℂ) A v + c • v :=
  congrArg (WithLp.toLp 2) (by rw [add_mulVec, smul_mulVec, one_mulVec] :
    (A + c • 1) *ᵥ v.ofLp = A *ᵥ v.ofLp + c • v.ofLp)

end TNLean.MPS.AreaLaw

namespace TNLean.MPS.AreaLaw.ALVV

open Classical in
/-- Actual single-middle-region hard truncation from the original chain, with both
restricted errors at the same original-ground-energy cutoff. Regional minima and
the original and clipped ground vectors are constructed. The sufficient cutoff
is `t ≥ η+7`; no clipped gap, perturbation bound or decomposition is assumed.

Source: ALVV, arXiv:1602.08828v2, Definition 4.3 and Proposition 4.4(1),
lines 873–921, with an explicit sufficient cutoff. Empty regions and coincident
or endpoint cuts are included. -/
theorem exists_single_region_hard_truncation_residuals {L q l r : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    ∃ (e : Fin 3 → ℝ) (x z : (Fin L → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, ManyBody.BondInteraction.threeRegionHamiltonians l r Φ j *ᵥ x =
        (e j : ℂ) • x) ∧
      (∀ j, (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ j - (e j : ℂ) • 1).PosSemidef) ∧
        (∀ j, 0 ≤ e j) ∧
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
      (H - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ 2 ∧
      ∀ η t : ℝ, 0 < η → η + 7 ≤ t →
        let F :=
          energyTruncation (ManyBody.BondInteraction.threeRegionHamiltonians
            l r Φ 1) (e 1 + t) + ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 0 +
            ManyBody.BondInteraction.threeRegionHamiltonians
              l r Φ 2 + (∑ i ∈ Finset.univ.filter
            (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({l, r} : Finset ℕ)), Φ.term i) -
          (((∑ j, e j) : ℝ) : ℂ) • 1
        ∃ (hH : H.IsHermitian) (hF : F.IsHermitian)
          (E' : ℝ) (z' : (Fin L → Fin q) → ℂ),
          F ≤ H ∧ star z' ⬝ᵥ z' = 1 ∧ F *ᵥ z' = (E' : ℂ) • z' ∧
          (F - (E' : ℂ) • 1).PosSemidef ∧ 0 ≤ E' ∧ E' ≤ 2 ∧
          ‖((toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE
              ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
                finrank_euclideanSpace) hH.eigenvalues₀ (E + η))‖ ≤
              32 * Real.exp (-(t - η) / 8) ∧
          ‖((toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE
              ((isSymmetric_toEuclideanLin_iff.mpr hF).eigenvectorBasis
                finrank_euclideanSpace) hF.eigenvalues₀ (E + η))‖ ≤
              32 * Real.exp (-(t - η) / 8) := by
  let A := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ
  let J := Finset.univ.filter (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({l, r} : Finset ℕ))
  let Y := ∑ i ∈ J, Φ.term i
  have hk : Monotone (![0, l, r, L] : Fin 4 → ℕ) := by
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    fin_cases i <;> simp [hlr, hrL]
  obtain ⟨e, x, hx, hxe, he, hsum, hground, hres⟩ :=
    exists_consecutive_regional_truncation_residual hq _ hk J 2
      (Fin.card_filter_two_cut_crossing_le L l r) Φ h0 h1
  let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
  let B (t : ℝ) (T : Finset (Fin 3)) :=
    (∑ j, ((if j ∈ T then energyTruncation (A j) (e j + t) else A j) - (e j : ℂ) • 1)) + Y
  have hcenter (t : ℝ) : B t ∅ = H :=
    (hsum t).trans (congrArg (· - _) (Eq.symm <|
      ManyBody.BondInteraction.hamiltonian_eq_sum_threeRegionHamiltonians_add_crossings hlr Φ))
  obtain ⟨hHpos, -, E, z, hz, hHz, hE, hE0, hE2⟩ :
      (B 0 ∅).PosSemidef ∧ _ ∧ ∃ (E : ℝ) (z : (Fin L → Fin q) → ℂ), star z ⬝ᵥ z = 1 ∧
        B 0 ∅ *ᵥ z = (E : ℂ) • z ∧ (B 0 ∅ - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ (2 : ℕ) :=
    hground 0 le_rfl ∅
  rw [hcenter] at hHpos hHz hE
  refine ⟨e, x, z, E, hx, hxe, he, fun j ↦ (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef
    |>.nonneg_of_normalized_eigenvector (e j) x (hxe j) hx, hz, hHz, hE, hE0, hE2, ?_⟩
  intro η t hη ht F
  have hmiddle : B t {1} = F := by
    simp only [B, F, Fin.sum_univ_three, Finset.mem_singleton, Fin.reduceEq, ite_true, ite_false]
    push_cast
    rw [add_smul, add_smul]
    abel
  have hFH : F ≤ H := by
    rw [← hcenter t, ← hmiddle]
    refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ sub_le_sub_right ?_ _) Y
    rw [ite_eq_right (Finset.notMem_empty j)]
    split_ifs
    · exact (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef.isHermitian.energyTruncation_le _
    · exact le_rfl
  obtain ⟨hFpos, -, E', z', hz', hFz', hE', hE'0, hE'2⟩ :
      (B t {1}).PosSemidef ∧ _ ∧ ∃ (E : ℝ) (z : (Fin L → Fin q) → ℂ), star z ⬝ᵥ z = 1 ∧
        B t {1} *ᵥ z = (E : ℂ) • z ∧ (B t {1} - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧
        E ≤ (2 : ℕ) := hground t (by linarith) {1}
  rw [hmiddle] at hFpos hFz' hE'
  have hbound (M : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hM : M.IsHermitian)
      (T : Finset (Fin 3)) (hBM : B t T = M) :
      ‖((toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) H -
          (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) F).domRestrict
        (Submodule.spectralSpanLE ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
          finrank_euclideanSpace) hM.eigenvalues₀ (E + η))‖ ≤ 32 * Real.exp (-(t - η) / 8) := by
    have h : ‖(toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (B t ∅ - B t {1})).domRestrict
        (Submodule.spectralSpanLE hM.eigenvectorBasis hM.eigenvalues (E + η))‖ ≤ _ :=
      hres {1} T E η t hE2 hη.le (by push_cast; linarith) hM.eigenvectorBasis hM.eigenvalues
        fun v ↦ (congrArg (fun M ↦ toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) M _) hBM).trans
          (hM.toEuclideanCLM_eigenvectorBasis v)
    rw [hcenter, hmiddle, map_sub, hM.spectralSpanLE_eigenvectorBasis_eq] at h
    refine h.trans ?_
    have hexp : Real.exp ((3 * (2 : ℕ) - 7) / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [Finset.card_singleton]
    push_cast at hexp ⊢
    nlinarith only [hexp, Real.exp_pos (-(t - η) / 8)]
  exact ⟨hHpos.isHermitian, hFpos.isHermitian, E', z', hFH, hz', hFz', hE', hE'0, hE'2,
    hbound H _ ∅ (hcenter t), hbound F _ {1} hmiddle⟩

end TNLean.MPS.AreaLaw.ALVV
end

end

section

open ManyBody (interval)

open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- The actual regional minimum gives a positive regional excitation
operator whose energy on the original full ground space is at most two.
Its norm is at most the chain length. A sufficiently close candidate
contains a nonzero vector with regional excitation energy at most three,
and the same bound holds on the entire projected ground space.
All regional and ground-space data
are constructed from the original bonds. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632. -/
theorem exists_regional_ground_energy_bound {L q l r : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let H := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    let A := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
    ∃ (e : ℝ) (x : (Fin L → Fin q) → ℂ),
      star x ⬝ᵥ x = 1 ∧ A *ᵥ x = (e : ℂ) • x ∧
      let C := A - (e : ℂ) • 1
      C.PosSemidef ∧ ‖C‖ ≤ (L : ℝ) ∧
        (∀ g ∈ G, (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) C g) g).re ≤
          2 * ‖g‖ ^ 2) ∧
        ∀ (δ : ℝ) (U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))),
          0 ≤ δ → δ ≤ 1 / (100 * ((L : ℝ) + 1)) → Submodule.IsCloseTo δ U G →
          (∀ v ∈ G.map U.starProjection.toLinearMap,
            (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) C v) v).re ≤
              3 * ‖v‖ ^ 2) ∧
          ∃ v ∈ U, v ≠ 0 ∧
            (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) C v) v).re ≤
              3 * ‖v‖ ^ 2 := by
  intro config H hH G A
  let : Nonempty (Fin L → Fin q) := config
  with_reducible_and_instances
    obtain ⟨e, x, z, E, hx, hxe, he, he0, hz, hHz, hE, hE0, hE2, _htruncation⟩ :=
      ALVV.exists_single_region_hard_truncation_residuals hq hlr hrL Φ h0 h1
  clear _htruncation
  refine ⟨e 1, x, hx, hxe 1, ?_⟩
  intro C
  have hC : C.PosSemidef := he 1
  let I := Finset.univ.filter (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r)
  have hAeq : A = ∑ i ∈ I, Φ.term i := rfl
  have hcard : I.card ≤ L := by
    calc
      I.card ≤ Fintype.card (Fin (L - 1)) := Finset.card_le_univ I
      _ = L - 1 := Fintype.card_fin _
      _ ≤ L := Nat.sub_le _ _
  have hcapA : A ≤ (L : ℝ) • 1 := by
    calc
      A = ∑ i ∈ I, Φ.term i := hAeq
      _ ≤ (I.card : ℝ) • 1 :=
        (sum_posSemidef_and_le_card_of_positive_unit_terms I Φ.term
          (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)).2
      _ ≤ (L : ℝ) • 1 := smul_le_smul_of_nonneg_right (by exact_mod_cast hcard) zero_le_one
  have hcapC : C ≤ (L : ℝ) • 1 := by
    refine (sub_le_self A ?_).trans hcapA
    rw [Complex.coe_smul]
    exact smul_nonneg (he0 1) zero_le_one
  have hnorm : ‖C‖ ≤ (L : ℝ) :=
    (CStarAlgebra.norm_le_iff_le_algebraMap C (by positivity) hC.nonneg).mpr
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hcapC)
  let S := ∑ j, e j
  have hmin : minEigenvalue hH = E + S :=
    hH.minEigenvalue_eq_add_of_centered_ground S E z hz hHz hE
  let Y := ∑ i ∈ Finset.univ.filter
    (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({l, r} : Finset ℕ)), Φ.term i
  have hrest :
      ((ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 0 - (e 0 : ℂ) • 1) +
        (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 2 - (e 2 : ℂ) • 1) +
        Y).PosSemidef :=
    ((he 0).add (he 2)).add (posSemidef_sum _ (fun i _ ↦ (h0 i).posSemidef))
  have hsplit : H - (S : ℂ) • 1 - C =
      (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 0 - (e 0 : ℂ) • 1) +
        (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 2 - (e 2 : ℂ) • 1) + Y := by
    dsimp only [H, S, C, A, Y]
    rw [ManyBody.BondInteraction.hamiltonian_eq_sum_threeRegionHamiltonians_add_crossings hlr Φ]
    simp only [Fin.sum_univ_three, Complex.ofReal_add, add_smul]
    abel
  have hpos : (H - (S : ℂ) • 1 - C).PosSemidef := by rw [hsplit]; exact hrest
  have hbase : ∀ g ∈ G,
      (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) C g) g).re ≤
        2 * ‖g‖ ^ 2 := by
    intro g hg
    have hraw := Submodule.re_inner_apply_le_of_mem_spectralSpanLE
      hH.eigenvectorBasis hH.eigenvalues
      (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) H).toLinearMap
      (fun j ↦ hH.toEuclideanCLM_eigenvectorBasis j) (minEigenvalue hH) hg
    have hquadratic := hpos.isPositive_toEuclideanCLM.re_inner_nonneg_left g
    simp only [map_sub, map_smul, map_one, _root_.sub_apply,
      _root_.smul_apply, one_apply_eq_self, inner_sub_left,
      inner_smul_left, RCLike.re_to_complex, Complex.conj_ofReal,
      Complex.re_ofReal_mul] at hquadratic
    have hself : (inner ℂ g g).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
    rw [hself] at hquadratic
    have hrawLeft : (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) H g) g).re ≤
        minEigenvalue hH * ‖g‖ ^ 2 := by
      calc
        _ = (inner ℂ g (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) H g)).re :=
          inner_re_symm (𝕜 := ℂ) _ _
        _ ≤ _ := hraw
    rw [hmin] at hrawLeft
    linarith only [mul_le_mul_of_nonneg_right hE2 (sq_nonneg ‖g‖), hE2, hquadratic, hrawLeft]
  refine ⟨hC, hnorm, hbase, ?_⟩
  intro δ U hδ0 hsmall hclose
  with_reducible_and_instances
    have hfinal : ∀ v ∈ G.map U.starProjection.toLinearMap,
        (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) C v) v).re ≤
          3 * ‖v‖ ^ 2 :=
      hclose.map_starProjection_energy_le_three hδ0
        (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) C) hC.isPositive_toEuclideanCLM
        hbase hnorm hsmall
  refine ⟨hfinal, ?_⟩
  have hδ1 : δ < 1 :=
    (Real.projected_positive_energy_le_three (by positivity : (0 : ℝ) ≤ L) hδ0 hsmall).1
  obtain ⟨g0, hg0, hg0norm⟩ : ∃ g0 ∈ G, ‖g0‖ = 1 := by
    obtain ⟨j, hj⟩ := minEigenvalue_achieved hH
    exact ⟨hH.eigenvectorBasis j, Submodule.subset_span ⟨j, hj.le, rfl⟩,
      hH.eigenvectorBasis.norm_eq_one j⟩
  have hvnz : U.starProjection g0 ≠ 0 :=
    hclose.starProjection_ne_zero hδ1 hg0 (norm_ne_zero_iff.mp (hg0norm.trans_ne one_ne_zero))
  exact ⟨U.starProjection g0, U.starProjection_apply_mem g0, hvnz,
    hfinal _ (Submodule.mem_map_of_mem hg0)⟩

end TNLean.MPS.AreaLaw

end

end HardTruncationResidual

section HardTruncation

/-!
## Physical hard truncation: ordered energies and relative low-energy spaces

Original positive-contraction nearest-neighbour bonds determine the middle
regional clipping and both physical restricted errors. These errors give ordered
eigenvalue comparison, actual ground-energy displacement, and closeness in both
directions relative to each operator's own actual ground energy. The matrices
use the same derived sum of regional minima as a scalar shift.

Source: ALVV, arXiv:1602.08828v2, Definition 4.3, Proposition 4.4 and Lemma 4.5,
`local_alg_arxiv_v2.tex`, lines 873–968.

**Local fix (cutoff and window count):** The physical cutoff is the explicit
sufficient `t ≥ η + 7`, rather than the printed unrestricted `t > η`. The
relative enlargement includes the actual ceiling window count and ground shift.
See https://sirui-lu.com/QICLean/paper-gaps/alvv16_hard_truncation_windows.pdf.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.MPS.AreaLaw.ALVV

open Classical in
/-- Actual single-region hard truncation with both physical residuals, ordered
energy comparison and two relative-ground-energy spectral-space comparisons.

Source: ALVV, arXiv:1602.08828v2, Definition 4.3, Proposition 4.4 and Lemma 4.5,
lines 873–968, with the explicit sufficient cutoff and ceiling window count
recorded in the module's companion-note reference. No residual, regional
minimum, eigenbasis or spectral gap is an input. The displayed spectral spaces
belong to the actual operators with their common derived scalar shift. -/
theorem exists_single_region_hard_truncation_spectral_comparison {L q l r : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let A := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ
    let J := Finset.univ.filter (fun i : Fin (L - 1) ↦ i.val + 1 ∈ ({l, r} : Finset ℕ))
    let Y := ∑ i ∈ J, Φ.term i
    ∃ (e : Fin 3 → ℝ) (x z : (Fin L → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ (∀ j, 0 ≤ e j) ∧
      let H := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      star z ⬝ᵥ z = 1 ∧ H *ᵥ z = (E : ℂ) • z ∧
      (H - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ 2 ∧
      ∀ η t : ℝ, 0 < η → η + 7 ≤ t →
        let F := energyTruncation (A 1) (e 1 + t) + A 0 + A 2 + Y -
          (((∑ j, e j) : ℝ) : ℂ) • 1
        ∃ (hH : H.IsHermitian) (hF : F.IsHermitian)
          (E' : ℝ) (z' : (Fin L → Fin q) → ℂ),
          F ≤ H ∧ star z' ⬝ᵥ z' = 1 ∧ F *ᵥ z' = (E' : ℂ) • z' ∧
          (F - (E' : ℂ) • 1).PosSemidef ∧ 0 ≤ E' ∧ E' ≤ 2 ∧
          let ξ := 32 * Real.exp (-(t - η) / 8)
          let bH := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
            finrank_euclideanSpace
          let bF := (isSymmetric_toEuclideanLin_iff.mpr hF).eigenvectorBasis
            finrank_euclideanSpace
          ‖((toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η))‖ ≤
              ξ ∧
          ‖((toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) H -
              (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)) F).domRestrict
            (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E + η))‖ ≤
              ξ ∧
          (∀ i : Fin (Fintype.card (Fin L → Fin q)), hF.eigenvalues₀ i ≤ E + η →
            hF.eigenvalues₀ i ≤ hH.eigenvalues₀ i ∧
              hH.eigenvalues₀ i ≤ hF.eigenvalues₀ i + ξ) ∧
          E' ≤ E ∧ E ≤ E' + ξ ∧
          ∀ δ : ℝ, 0 < δ →
            let η' := η + ξ + 2 * ξ * Real.sqrt ((⌈η / (2 * ξ)⌉₊ : ℝ) / δ)
            Submodule.IsCloseTo δ
              (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η'))
              (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η)) ∧
            Submodule.IsCloseTo δ
              (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E + η'))
              (Submodule.spectralSpanLE bF hF.eigenvalues₀ (E' + η)) := by
  intro A J Y
  classical
  let : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  with_reducible_and_instances
    obtain ⟨e, x, z, E, hx, hxe, he, he0, hz, hHz, hElow, hE0, hE2, hclip⟩ :=
      exists_single_region_hard_truncation_residuals hq hlr hrL Φ h0 h1
  refine ⟨e, x, z, E, hx, hxe, he, he0, hz, hHz, hElow, hE0, hE2, ?_⟩
  intro η t hη ht F
  with_reducible_and_instances
    obtain ⟨hH, hF, E', z', hFH, hz', hFz', hE'low, hE'0, hE'2, hresH, hresF⟩ :=
      hclip η t hη ht
  let ξ := 32 * Real.exp (-(t - η) / 8)
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  let jmin : Fin (Fintype.card (Fin L → Fin q)) :=
    ⟨Fintype.card (Fin L → Fin q) - 1, Nat.sub_lt Fintype.card_pos (by decide)⟩
  have hminH : minEigenvalue hH = E := by
    simpa using hH.minEigenvalue_eq_add_of_centered_ground 0 E z hz
      (by simpa using hHz) (by simpa using hElow)
  have hminF : minEigenvalue hF = E' := by
    simpa using hF.minEigenvalue_eq_add_of_centered_ground 0 E' z' hz'
      (by simpa using hFz') (by simpa using hE'low)
  have hlastH : hH.eigenvalues₀ jmin = E := hH.eigenvalues₀_last_eq_minEigenvalue.trans hminH
  have hlastF : hF.eigenvalues₀ jmin = E' := hF.eigenvalues₀_last_eq_minEigenvalue.trans hminF
  have hcompare (δ : ℝ) (hδ : 0 < δ) :=
    hH.groundEnergy_compare_and_isCloseTo_spectralSpanLE_of_norm_domRestrict_le
      hF hFH η ξ δ hη hξ hδ
  have hresult (δ : ℝ) (hδ : 0 < δ) := by
    have h := hcompare δ hδ
    dsimp only at h
    rw [hlastH, hlastF] at h
    exact h hresH (by convert hresF using 0)
  with_reducible_and_instances
    obtain ⟨hgroundLower, hgroundUpper, _hcloseH, _hcloseF⟩ := hresult 1 zero_lt_one
  refine ⟨hH, hF, E', z', hFH, hz', hFz', hE'low, hE'0, hE'2,
    hresH, (by convert hresF using 0), ?_, hgroundLower, hgroundUpper, ?_⟩
  · intro i hi
    exact ⟨hF.eigenvalues₀_mono hH hFH i,
      hH.eigenvalues₀_le_add_of_norm_domRestrict_low_le hF (E + η) ξ
        (by convert hresF using 0) i hi⟩
  · intro δ hδ
    exact ⟨(hresult δ hδ).2.2.1, (hresult δ hδ).2.2.2⟩

end TNLean.MPS.AreaLaw.ALVV

end

end HardTruncation

end HardTruncationResidualSection

section RegionalBarrierResidual

/-!
## A regional hard tail with an arbitrary commuting interior

The interior matrix may include nonlocal functions of other regional Hamiltonians.
Only the selected raw nearest-neighbour bonds and the actual raw crossing terms enter
the local conjugation estimate. The high-projection floor is kept distinct from its
energy threshold. This conditional auxiliary supports ALVV, arXiv:1602.08828v2,
`lem:exp-approx` and `t:aisefficient`, lines 1195–1255 and 1373–1392.
The physical construction must derive the interior commutation and the projection floor;
no physical reverse comparison is concluded from independently supplied data here.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- A high-projection floor can differ from its energy threshold in the existing weighted
restriction argument. The boundary forcing is still derived from the original bonds.
Auxiliary to ALVV, arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
theorem norm_hard_residual_low_of_barrier
    {L q : ℕ} (I J : Finset (Fin (L - 1)))
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i ∈ I ∪ J, 0 ≤ Φ.term i) (h1 : ∀ i ∈ I ∪ J, Φ.term i ≤ 1)
    (B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (c b0 energy s cut : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 8) (hcut : c ≤ cut)
    (hBA : Commute B (Φ.partialHamiltonian I))
    (hproj : b0 • spectralProjectionGE (Φ.partialHamiltonian I) c ≤ B)
    (basis : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (a : (Fin L → Fin q) → ℝ)
    (hEigen : ∀ v, toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (B + Φ.partialHamiltonian J) (basis v) = (a v : ℂ) • basis v)
    (hgap : 2 * (J.card : ℝ) < b0 - energy) :
    let A := Φ.partialHamiltonian I
    let S := Submodule.spectralSpanLE basis a energy
    ‖(toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (A - energyTruncation A cut)).domRestrict S‖ ≤
      (Real.exp (-s * (cut - c) - 1) / s) *
        ((2 * (J.card : ℝ)) / (b0 - energy - 2 * (J.card : ℝ))) := by
  intro A S
  have hproj' : b0 • spectralProjectionGE A ((c - b0) + b0) ≤ B := by
    simpa only [sub_add_cancel] using hproj
  with_reducible_and_instances
    obtain ⟨Z, hZ, hZn⟩ := ManyBody.BondInteraction.exists_weighted_low_restriction
      I J Φ h0 h1 B (c - b0) b0 energy s hs0 hs1 hBA hproj' basis a hEigen hgap
  have hA : A.IsHermitian :=
    (isSelfAdjoint_sum I fun i hi ↦
      IsSelfAdjoint.of_nonneg (h0 i (Finset.mem_union_left J hi))).isHermitian
  have hcut' : (c - b0) + b0 ≤ cut := by simpa only [sub_add_cancel] using hcut
  have htail := hA.norm_excess_domRestrict_le_actual_weighted_map
    s cut ((c - b0) + b0) hs0 hcut' Z hZ
  have hfinal := htail.trans (mul_le_mul_of_nonneg_left hZn (by positivity))
  simpa only [sub_add_cancel, energyTruncation] using hfinal


/-- The exponential of a regional sum `A` of bond terms on a low-energy space of `B + Y`, where
`Y` is the sum of the bonds in `J` and `B` commutes with `A` and is at least `u` on the spectral
space of `A` above `c + u`, with `u = energy + 2 |J| + 1`. Auxiliary to ALVV, arXiv:1602.08828v2,
`lem:exp-approx`, lines 1195–1255. -/
theorem norm_regional_exp_low_of_barrier
    {L q : ℕ} (I J : Finset (Fin (L - 1)))
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (c energy eps : ℝ)
    (hBA : Commute B (Φ.partialHamiltonian I))
    (hproj : (energy + 2 * (J.card : ℝ) + 1) • spectralProjectionGE (Φ.partialHamiltonian I)
      (c + (energy + 2 * (J.card : ℝ) + 1)) ≤ B)
    (basis : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (a : (Fin L → Fin q) → ℝ)
    (hEigen : ∀ v, toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (B + Φ.partialHamiltonian J) (basis v) = (a v : ℂ) • basis v) :
    ‖(toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) (NormedSpace.exp ((1 / 8 : ℝ) •
      (Φ.partialHamiltonian I - eps • 1)))).domRestrict
        (Submodule.spectralSpanLE basis a energy)‖ ≤
      (1 + 2 * J.card) * Real.exp ((c + energy + 2 * J.card + 1 - eps) / 8) := by
  obtain ⟨Z, hZ, hZn⟩ := ManyBody.BondInteraction.exists_weighted_low_restriction
    I J Φ (fun i _ ↦ h0 i) (fun i _ ↦ h1 i) B c _ energy (1 / 8) (by norm_num) le_rfl hBA hproj
    basis a hEigen (by linarith)
  have hA : (Φ.partialHamiltonian I).IsHermitian :=
    (isSelfAdjoint_sum I fun i _ ↦ IsSelfAdjoint.of_nonneg (h0 i)).isHermitian
  have h := norm_shifted_exp_domRestrict_le _ c _ eps (1 / 8) _ _
    (norm_exp_domRestrict_le_of_high_restriction _ hA c _ (1 / 8) (2 * J.card) (by norm_num) _ Z hZ
      (hZn.trans_eq (by rw [show energy + 2 * (J.card : ℝ) + 1 - energy - 2 * J.card = 1 by ring,
        div_one])))
  exact h.trans_eq (by rw [mul_comm]; ring_nf)

/-- An actual soft residual above a lower energy is controlled on a low spectral space
of an arbitrary commuting interior plus the original local boundary: the bond case of
`Matrix.norm_soft_truncation_excess_low_le_of_conjugation_le`, with the conjugation bound
`2 |J|` of the boundary bonds. Auxiliary to ALVV,
arXiv:1602.08828v2, `lem:exp-approx`, lines 1195–1255. -/
theorem norm_soft_residual_low_of_barrier
    {L q : ℕ} (I J : Finset (Fin (L - 1)))
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i ∈ I ∪ J, 0 ≤ Φ.term i) (h1 : ∀ i ∈ I ∪ J, Φ.term i ≤ 1)
    (B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (p c b0 energy s t T : ℝ) (m : ℕ)
    (hp : (p : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ Φ.partialHamiltonian I)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 8) (ht : 0 < t) (hm : 1 ≤ m) (hT : 0 ≤ T)
    (hcut : c ≤ p + T) (hBA : Commute B (Φ.partialHamiltonian I))
    (hproj : b0 • spectralProjectionGE (Φ.partialHamiltonian I) c ≤ B)
    (basis : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (a : (Fin L → Fin q) → ℝ)
    (hEigen : ∀ v, toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (B + Φ.partialHamiltonian J) (basis v) = (a v : ℂ) • basis v)
    (hgap : 2 * (J.card : ℝ) < b0 - energy) :
    let A := Φ.partialHamiltonian I
    let S := Submodule.spectralSpanLE basis a energy
    ‖(toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (A - (p : ℂ) • 1 - cfc (Real.softTruncation t m) (A - (p : ℂ) • 1))).domRestrict S‖ ≤
      (Real.exp (-s * ((p + T) - c) - 1) / s) *
        ((2 * (J.card : ℝ)) / (b0 - energy - 2 * (J.card : ℝ))) +
          (t / (m : ℝ)) * (T / t) ^ m := by
  intro A S
  have hA : A.IsHermitian :=
    (isSelfAdjoint_sum I fun i hi ↦
      IsSelfAdjoint.of_nonneg (h0 i (Finset.mem_union_left J hi))).isHermitian
  have hconj := ManyBody.BondInteraction.norm_exp_conjugation_boundary_sum_le I J Φ h0 h1
    ((c : ℝ) : ℂ) s hs0.le hs1
  simp only [Complex.coe_smul] at hconj
  exact norm_soft_truncation_excess_low_le_of_conjugation_le A B _ hA p c b0 energy s t T _ m
    hp hs0 ht hm hT hcut hBA hproj basis a hEigen hconj hgap

end TNLean.MPS.AreaLaw

end RegionalBarrierResidual

section RegionalExponentialMoment

/-!
## Regional exponential moments on the original low-energy space

The actual interval split has at most two crossing bonds. Its attained
regional minima center the original Hamiltonian at a ground energy at most
two. The original nearest-neighbour imaginary-time estimate then controls
the exponential of the regional Hamiltonian on every original low-energy
window. No spectral gap or ground-space dimension is assumed.

This is a corrected auxiliary comparison for ALVV, arXiv:1602.08828v2,
`def:soft-trunc` and `lem:exp-approx`, lines 1175–1255. It retains the
regional operator in the exponential and does not compare higher powers of
noncommuting ordered operators. The full soft-truncation spectral comparison
is separate.

This auxiliary bound controls the regional exponential on the original spectral space, in
place of the first uniform energy estimate of ALVV `lem:exp-approx`, which is false as printed
(`docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`).
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody.BondInteraction (five_region_original_bond_data
  pairwise_commute_sum_internal_consecutive_regions)

namespace TNLean.MPS.AreaLaw

/-- The original interval Hamiltonian has a dimension-independent exponential
moment on every original low-energy window. Regional minima and the centered
ground energy are attained and constructed before the approximate regional
energy, window width and all vectors. Empty and boundary intervals are included.
Auxiliary to ALVV, arXiv:1602.08828v2, `def:soft-trunc` and `lem:exp-approx`,
lines 1175–1255; the full soft spectral comparison is not asserted. -/
theorem exists_interval_regional_exponential_moment
    (L q p r : ℕ) (hq : 0 < q) (hpr : p ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, p, r, r, r, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let Hc := Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1
      ∃ hHc : Hc.IsHermitian,
        star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        star z ⬝ᵥ z = 1 ∧ Hc *ᵥ z = (E0 : ℂ) • z ∧
        (Hc - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 2 ∧
        ∀ (eps eta : ℝ), e 1 - 10 ≤ eps → eps ≤ e 1 → 0 ≤ eta →
          let G := Submodule.spectralSpanLE hHc.eigenvectorBasis hHc.eigenvalues (E0 + eta)
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
            (NormedSpace.exp ((1 / 8 : ℝ) •
              (A 1 - eps • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ))))).domRestrict G‖ ≤
            5 * Real.exp ((17 + eta) / 8) := by
  intro k A
  let J : Finset (Fin (L - 1)) := Finset.univ.filter
    (fun i ↦ i.val + 1 ∈ ({p, r, r, r} : Finset ℕ))
  let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
  obtain ⟨hk, -, -, -, -, -, -, hH⟩ :=
    five_region_original_bond_data L q p r r r hpr le_rfl le_rfl hrL Φ h0 h1
  have hJ : J.card ≤ 2 := by simpa [J] using Fin.card_filter_two_cut_crossing_le L p r
  obtain ⟨e, x, hxunit, hx, he, hsum, hground, -⟩ :=
    exists_consecutive_regional_truncation_residual hq k hk J 2 hJ Φ h0 h1
  let X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ j, (A j - (e j : ℂ) • 1)
  have hcenter : X + Y = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 := by
    rw [hH]
    simpa only [Finset.notMem_empty, ite_false] using hsum 0
  obtain ⟨hpos, -, E0, z, hzunit, hz, hElow, hE0, hE2⟩ := hground 0 le_rfl ∅
  simp only [Finset.notMem_empty, ite_false] at hpos hz hElow
  change (X + Y).PosSemidef at hpos
  change (X + Y) *ᵥ z = _ at hz
  change (X + Y - _).PosSemidef at hElow
  rw [hcenter] at hpos hz hElow
  refine ⟨e, E0, x, z, hpos.isHermitian, hxunit, hx, he, hzunit, hz, hElow, hE0, hE2, ?_⟩
  intro eps eta hepslo _hepshi heta G
  have hE2' : E0 ≤ 2 := hE2
  have hJ' : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
  have hA (j : Fin 5) : (A j).IsHermitian :=
    (posSemidef_sum _ fun i _ ↦ (h0 i).posSemidef).isHermitian
  have hcomm : Commute X (A 1) := by
    simpa only [Finset.notMem_empty, ite_false] using commute_centered_partially_clipped_sum
      A e 0 ∅ (pairwise_commute_sum_internal_consecutive_regions k hk Φ) 1
  have horder : (E0 + eta + 2 * (J.card : ℝ) + 1) •
      spectralProjectionGE (A 1) (e 1 + (E0 + eta + 2 * (J.card : ℝ) + 1)) ≤ X := by
    simpa only [Finset.notMem_empty, ite_false] using
      spectralProjectionGE_le_centered_partially_clipped_sum A e _ _ ∅ hA
        (fun j ↦ le_iff.mpr (he j)) (by positivity) le_rfl 1
  refine (norm_regional_exp_low_of_barrier (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k 1 ≤ i.val ∧ i.val + 1 < k 2)) J Φ h0 h1 X (e 1) (E0 + eta) eps
    hcomm horder
    hpos.isHermitian.eigenvectorBasis hpos.isHermitian.eigenvalues
    (fun v ↦ (congrArg (fun M ↦ toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) M _) hcenter).trans
      (hpos.isHermitian.toEuclideanCLM_eigenvectorBasis v))).trans
    (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by norm_num))

end TNLean.MPS.AreaLaw

end RegionalExponentialMoment
