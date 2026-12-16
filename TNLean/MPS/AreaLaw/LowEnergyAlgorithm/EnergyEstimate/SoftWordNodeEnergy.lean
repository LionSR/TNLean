/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftParentEnergy
import QICLean.ManyBody.Subspace.Sampling.CanonicalHalfSamplingParent
import QICLean.Analysis.Projection.RegionalEnergyCalibration
import QICLean.Analysis.Subspace.ViableSubspace
import QICLean.Spectral.Eigenvalue.CompressionEnergyBounds
import QICLean.Analysis.Order.QuadraticScalarShift
import QICLean.ManyBody.Entropy.Cut.RegionalViability
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation

/-!
# One-sided energy updates on the same word family

Two child estimates of width 49/16 determine a parent estimate of width
57/8. Exact collar minima then determine an admissible middle center. The
actual compressed minimum of the specified family's one-word child image,
minus three, again has width 49/16. The spaces and operator family remain
fixed throughout the choice of energy estimates.

This is a corrected auxiliary to ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, line 1631, and its energy argument at line 1807.
**Local fix (one-sided energy update):** The raw compressed eigenvalue is
biased downward by three, and the middle center is obtained using attained
collar minima. The family certificate comes from the hard-clipped
construction, not an identification with literal soft Generate. See
`docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.
No efficient computation of these choices is asserted.

## A middle soft center from actual child energy estimates

The attained parent and middle minima are retained from the regional soft
construction. Actual collar minima are chosen before the child estimates.
The two child errors of width 49/16 yield a parent-sum error of width 57/8;
subtracting the collar minima and two gives a middle estimate of width ten.
This construction is independent of the family, target and terminal image.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, line 1631,
and the energy-estimation argument at line 1807.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_regional_central_energy_estimate`: a one-sided center for the middle of
  a parent interval.
-/

section SoftTerminalEnergyEstimate

/-!
## Soft energy of the actual terminal untrimmed image

The native matrix compressed here is the uncentered regional soft replacement.
The norm and original-ground energy estimates concern its positive shift by its
actual minimum. The candidate is the full family image of the actual terminal
matrix; no projection assumption on that matrix is needed.

**Scope restriction (explicit numerical energy budgets):** This auxiliary
retains the target comparison and the exact terminal loss as hypotheses.
The physical improving-family calibration and the complete parent's successful
event must supply these certificates. It neither estimates energy on the final
trimmed space nor replaces the centered soft operator by the original regional
Hamiltonian. See `docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, line 1631,
and the energy-estimation argument at lines 1793–1807.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- Original interactions construct the actual soft minimum and native matrix
before every terminal candidate. The least eigenvalue of the compression to
the same untrimmed family image lies within three of this soft minimum.
The residual then gives a one-sided original-parent estimate. No trial vector,
regional energy estimate or successful compressed energy is assumed.
Auxiliary to ALVV, arXiv:1602.08828v2, line 1631 and lines 1793–1807. -/
theorem exists_native_soft_terminal_compressed_energy_estimate
    {L q l u v r ell : ℕ} {ι : Type*} [Fintype ι]
    (hq : 0 < q) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (hleft : u - l ≤ 2 * ell) (hright : r - v ≤ 2 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let H := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    let J := interval L l r
    let beta := fun _ : Fin L ↦ Fin q
    let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
    let coords := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
    let P := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r))
    let M := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v))
    let sigma0 : Fin L → Fin q := fun _ ↦ ⟨0, hq⟩
    let y0 := ((ManyBody.cutEquiv (fun _ ↦ Fin q) J) sigma0).2
    let native := fun x : J → Fin q ↦
      (ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (x, y0)
    ∃ (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ),
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧
      (P - (eP : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧
      (M - (eM : ℂ) • 1).PosSemidef ∧
      ∀ (p t Tcut tau Delta : ℝ) (m : ℕ), eM - 10 ≤ p → p ≤ eM →
        48 ≤ t → 2 ≤ m → 48 ≤ Tcut →
        let budget := t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 14
        let rho := 32 * Real.exp (-(Tcut - 48) / 8) + (t / (m : ℝ)) * (Tcut / t) ^ m
        let loss := Delta / (91 / 100 : ℝ) ^ 2
        0 ≤ tau → 0 ≤ Delta → rho ≤ 1 / 16 →
        tau ≤ 1 / (1024 * (budget + 1)) → loss ≤ 1 / (100 * (budget + 1)) →
        let R := P - M + (p : ℂ) • 1 +
          cfc (Real.softTruncation t m) (M - (p : ℂ) • 1)
        let Rnat := R.submatrix native native
        Rnat.IsHermitian ∧ ∃ (eSoft : ℝ) (w : (Fin L → Fin q) → ℂ),
          R = ManyBody.place (X := fun _ ↦ Fin q) J Rnat ∧
          star w ⬝ᵥ w = 1 ∧ R *ᵥ w = (eSoft : ℂ) • w ∧
          (Rnat - (eSoft : ℂ) • 1).PosSemidef ∧
          ‖R - (eSoft : ℂ) • 1‖ ≤ budget ∧
          eSoft ≤ eP ∧ eP - eSoft ≤ rho ∧
          ∀ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))),
            Module.finrank ℂ T = Module.finrank ℂ G → Submodule.IsCloseTo tau G T →
            ∀ {d : ℕ} (e : Fin d ≃ (J → Fin q))
              (A : ι → EuclideanSpace ℂ (J → Fin q) →L[ℂ]
                EuclideanSpace ℂ (J → Fin q))
              (Q : Matrix (Fin d) (Fin d) ℂ),
              let Y := (toEuclideanLin (Matrix.familySupportProj
                (fun i ↦ Entropy.nativeFamilyMatrix e A i * Q))).range
              Submodule.IsViable loss Y (T.map coords.toLinearEquiv.toLinearMap) →
              ∃ (n : ℕ) (b : OrthonormalBasis (Fin (n + 1)) ℂ Y)
                (energy : Fin (n + 1) → ℝ),
                Module.finrank ℂ Y = n + 1 ∧
                (∀ j, Y.orthogonalCompression
                  (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Rnat).toLinearMap
                    (b j) = (energy j : ℂ) • b j) ∧
                Antitone energy ∧ eSoft ≤ energy (Fin.last n) ∧
                energy (Fin.last n) ≤ eSoft + 3 ∧
                eP - 3 - rho ≤ energy (Fin.last n) - 3 ∧
                eP - 49 / 16 ≤ energy (Fin.last n) - 3 ∧
                energy (Fin.last n) - 3 ≤ eP := by
  classical
  intro config H hH G J beta split U Phi coords P M sigma0 y0 native
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, hsoft⟩ :=
    exists_native_soft_parent_energy_bound hq hlu huv hvr hrL hleft hright Φ h0 h1
  refine ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, ?_⟩
  intro p t Tcut tau Delta m hpl hpu ht hm hTcut budget rho loss
    htau0 hDelta hrho htau hloss R Rnat
  have hPpos : P.PosSemidef := (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef
  have hMpos : M.PosSemidef := (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef
  have hscalar : IsSelfAdjoint ((p : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) :=
    IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (by simp [IsSelfAdjoint])
  have hRself : IsSelfAdjoint R :=
    (((hPpos.isHermitian.isSelfAdjoint.sub hMpos.isHermitian.isSelfAdjoint).add hscalar).add
      IsSelfAdjoint.cfc)
  have hRnat : Rnat.IsHermitian := hRself.isHermitian.submatrix native
  obtain ⟨eSoft, K, w, hK, _hKnorm, hR, hw, hRw, hC, hCnorm, hresidual⟩ :=
    hsoft p t m hpl hpu (by linarith only [ht]) hm
  obtain ⟨hSoftLE, hShift, hGenergy⟩ := hresidual Tcut ht hTcut
  have hCeq : R - (eSoft : ℂ) • 1 =
      ManyBody.place (X := fun _ ↦ Fin q) J K := sub_eq_iff_eq_add.mpr hR
  have hGenergyC : ∀ g ∈ G,
      RCLike.re (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        (R - (eSoft : ℂ) • 1) g) g) ≤ (2 + rho) * ‖g‖ ^ 2 := by
    intro g hg
    rw [hCeq]
    exact hGenergy g (by convert hg using 0)
  have hRnative : R = ManyBody.place (X := fun _ ↦ Fin q) J
      (K + (eSoft : ℂ) • 1) := by
    rw [ManyBody.place_add, ManyBody.place_smul, ManyBody.place_one]
    exact hR
  have hNative : Rnat = K + (eSoft : ℂ) • 1 := by
    ext x y
    change ManyBody.cutOperator J R (x, y0) (y, y0) = _
    rw [hRnative, ManyBody.cutOperator_place]
    simp
  have hRawLift : R = ManyBody.place (X := fun _ ↦ Fin q) J Rnat := by
    rw [hNative]
    exact hRnative
  have hRawLower : (Rnat - (eSoft : ℂ) • 1).PosSemidef := by
    rw [hNative, add_sub_cancel_right]
    exact hK
  refine ⟨hRnat, eSoft, w, hRawLift, hw, hRw, hRawLower, hCnorm, hSoftLE, hShift, ?_⟩
  intro T hdimT hGT d e A Q Y hY
  have htpos : 0 < t := by linarith only [ht]
  have hTpos : 0 < Tcut := by linarith only [hTcut]
  have hrho0 : 0 ≤ rho := by dsimp only [rho]; positivity
  have hloss0 : 0 ≤ loss := div_nonneg hDelta (sq_nonneg _)
  let U := (Y.tensorProd
    (⊤ : Submodule ℂ (EuclideanSpace ℂ ({v // v ∉ J} → Fin q)))).comap
      coords.toLinearEquiv.toLinearMap
  have hmapU : U.map coords.toLinearEquiv.toLinearMap = Y.tensorProd
      (⊤ : Submodule ℂ (EuclideanSpace ℂ ({v // v ∉ J} → Fin q))) :=
    Submodule.map_comap_eq_of_surjective coords.surjective _
  have hUT : Submodule.IsCloseTo loss U T := by
    apply (Submodule.isCloseTo_map_iff coords).mp
    rw [hmapU]
    exact hY
  have hproject := hGT.map_starProjection_energy_le_three_of_close_target hUT
    (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) (R - (eSoft : ℂ) • 1))
    hC.isPositive_toEuclideanCLM hGenergyC hCnorm hrho0 hrho
    htau0 htau hloss0 hloss
  have hGne : G ≠ ⊥ := by
    obtain ⟨j, hj⟩ := minEigenvalue_achieved hH
    apply hH.spectralSpanLE_ne_bot_of_mem_spectrum _ le_rfl
    rw [← hj]
    exact hH.eigenvalues_mem_spectrum_real j
  have hTne : T ≠ ⊥ := by
    apply Submodule.one_le_finrank_iff.mp
    rw [hdimT]
    exact Submodule.one_le_finrank_iff.mpr hGne
  obtain ⟨t, htT, htne⟩ := T.ne_bot_iff.mp hTne
  have hloss1 : loss < 1 :=
    (Real.projected_nine_quarters_energy_le_three
      ((norm_nonneg _).trans hCnorm) hloss0 hloss).1
  let z := U.starProjection t
  have hzne : z ≠ 0 := hUT.starProjection_ne_zero hloss1 htT htne
  have hzU : z ∈ U := U.starProjection_apply_mem t
  have hzenergy := hproject z (Submodule.mem_map_of_mem htT)
  have hRawEnergy : (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) R z) z).re ≤
      (eSoft + 3) * ‖z‖ ^ 2 := by
    change (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (R - (eSoft : ℂ) • 1) z) z).re ≤ 3 * ‖z‖ ^ 2 at hzenergy
    rw [Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one R eSoft z] at hzenergy
    nlinarith only [hzenergy]
  have hConj : coords.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) R ∘L
        coords.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Rnat)
        (1 : EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) := by
    rw [hRawLift]
    exact Entropy.localLift_middleFirst_conjugation J Rnat
  have hTA : coords (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) R z) =
      TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Rnat)
        (1 : EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (coords z) := by
    have hh := congrArg (fun f ↦ f (coords z)) hConj
    change coords (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      R (coords.symm (coords z))) = _ at hh
    rw [coords.symm_apply_apply] at hh
    exact hh
  have hTensorEnergy : (inner ℂ
      (TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Rnat)
        (1 : EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (coords z)) (coords z)).re ≤
      (eSoft + 3) * ‖coords z‖ ^ 2 := by
    rw [← hTA, coords.inner_map_map, coords.norm_map]
    exact hRawEnergy
  have hTensorNe : coords z ≠ 0 := by
    intro hz
    exact hzne (coords.injective (hz.trans coords.map_zero.symm))
  obtain ⟨n, hn, hlower, hupper⟩ := hRnat.exists_compression_min_between_of_tensor_energy
    Y eSoft (eSoft + 3) hRawLower hzU hTensorNe hTensorEnergy
  let hSym := Y.orthogonalCompression_isSymmetric
    (isSymmetric_toEuclideanLin_iff.mpr hRnat)
  change hSym.eigenvalues hn (Fin.last n) ≤ eSoft + 3 at hupper
  change eSoft ≤ hSym.eigenvalues hn (Fin.last n) at hlower
  refine ⟨n, hSym.eigenvectorBasis hn, hSym.eigenvalues hn, hn,
    hSym.apply_eigenvectorBasis hn, hSym.eigenvalues_antitone hn,
    hlower, hupper, ?_, ?_, ?_⟩
  · linarith only [hlower, hShift]
  · linarith only [hlower, hShift, hrho]
  · linarith only [hupper, hSoftLE]

end TNLean.MPS.AreaLaw.ALVV

end SoftTerminalEnergyEstimate

section RegionalEnergyMergePhysical

/-!
## Joining the actual internal Hamiltonians of adjacent intervals

The internal Hamiltonian on the union is the sum of the two child internal
Hamiltonians and at most one original bond. The attained minima therefore
satisfy the one-unit boundary bound, including empty children and endpoints.
This is auxiliary to ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines
1627–1632, and the energy-estimation argument at lines 1805–1807.
-/

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- Attained minima for the actual adjacent interval Hamiltonians have boundary
error at most one. Lower child estimates of error at most three consequently
add to a lower parent estimate of error at most seven. All operators come from
the original positive nearest-neighbour contractions. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1627–1632. -/
theorem exists_adjacent_interval_energy_merge {L q l m r : ℕ}
    (hq : 0 < q) (hlm : l ≤ m) (hmr : m ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let A := ManyBody.BondInteraction.threeRegionHamiltonians l m Φ 1
    let B := ManyBody.BondInteraction.threeRegionHamiltonians m r Φ 1
    let P := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
    ∃ (eA eB eP : ℝ) (x z : (Fin L → Fin q) → ℂ),
      star x ⬝ᵥ x = 1 ∧ A *ᵥ x = (eA : ℂ) • x ∧ B *ᵥ x = (eB : ℂ) • x ∧
      (A - (eA : ℂ) • 1).PosSemidef ∧ (B - (eB : ℂ) • 1).PosSemidef ∧
      star z ⬝ᵥ z = 1 ∧ P *ᵥ z = (eP : ℂ) • z ∧
      (P - (eP : ℂ) • 1).PosSemidef ∧
      eA + eB ≤ eP ∧ eP ≤ eA + eB + 1 ∧
      ∀ pA pB : ℝ, eA - 3 ≤ pA → pA ≤ eA → eB - 3 ≤ pB → pB ≤ eB →
        eP - 7 ≤ pA + pB ∧ pA + pB ≤ eP := by
  intro A B P
  classical
  obtain ⟨_hk, hR, hregion, hbound, _⟩ :=
    ManyBody.BondInteraction.five_region_original_bond_data L q l m m r hlm le_rfl hmr hrL Φ h0 h1
  let J := Finset.univ.filter (fun i : Fin (L - 1) ↦
    l ≤ i.val ∧ i.val + 1 < r ∧ i.val + 1 = m)
  let Y := ∑ i ∈ J, Φ.term i
  have hcard : J.card ≤ 1 := by
    have hc := Finset.card_le_card_of_injOn (fun i : Fin (L - 1) ↦ i.val + 1)
      (s := J) (t := {m}) (fun _ hi ↦ by simpa using (Finset.mem_filter.mp hi).2.2.2)
      (by intro i _ j _ hij; apply Fin.ext; change i.val + 1 = j.val + 1 at hij; omega)
    simpa using hc
  obtain ⟨hY, hYc⟩ := sum_posSemidef_and_le_card_of_positive_unit_terms J Φ.term
    (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)
  have hY1 : Y ≤ 1 := by
    calc
      Y ≤ (J.card : ℝ) • 1 := hYc
      _ ≤ (1 : ℝ) • 1 := smul_le_smul_of_nonneg_right (by exact_mod_cast hcard) zero_le_one
      _ = 1 := one_smul ℝ _
  have hsplit : P = A + B + Y := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      l ≤ i.val ∧ i.val + 1 < r), Φ.term i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        l ≤ i.val ∧ i.val + 1 < m), Φ.term i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        m ≤ i.val ∧ i.val + 1 < r), Φ.term i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        l ≤ i.val ∧ i.val + 1 < r ∧ i.val + 1 = m), Φ.term i
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp_all <;> omega
  rw [hsplit]
  exact ManyBody.exists_disjoint_regional_energy_merge hq (interval L l m) (interval L m r)
    (hR (show (1 : Fin 5) ≠ 3 by decide)) A B Y (hregion 1) (hregion 3)
    (hbound 1).1 (hbound 3).1 hY hY1

end TNLean.MPS.AreaLaw

end RegionalEnergyMergePhysical

section SoftWordNodeEnergySection

section RegionalCentralEnergyEstimate

/-!
## A one-sided center for the middle of a parent interval

The actual minima on the left collar, middle and right collar sum to within
at most two of the parent minimum. A one-sided parent estimate of width eight
therefore supplies a one-sided middle estimate of width ten after subtracting
the two collar minima and two. All minima and normalized attaining vectors
are constructed from the original nearest-neighbour interactions.

This is a corrected auxiliary to ALVV, arXiv:1602.08828v2,
`def:soft-trunc`, lines 1178–1185, and `eq:defjgapped`, lines 1380–1384.
**Local fix (one-sided middle center):** The source efficient-generation
input allows absolute parent error ten, whereas soft truncation requires a
one-sided estimate for the smaller middle. This theorem instead derives the
middle center from a one-sided parent estimate of width eight. See
https://sirui-lu.com/TNLean/paper-gaps/alvv16_soft_regional_energy_centering.pdf.
No efficient computation of the collar minima or generation algorithm is claimed.
-/

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

open Matrix

/-- Original supported positive-contraction interactions determine attained
minima on three consecutive subintervals and their parent. Their sum is at
most two below the parent minimum. Subtracting the two collar minima and two
from every lower parent estimate of error at most eight yields an actual
lower middle estimate of error at most ten. Empty intervals and endpoints
are included. Auxiliary to ALVV, arXiv:1602.08828v2, `def:soft-trunc`,
lines 1178–1185, and `eq:defjgapped`, lines 1380–1384. -/
theorem exists_regional_central_energy_estimate {L q l u v r : ℕ}
    (hq : 0 < q) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let A := ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1
    let M := ManyBody.BondInteraction.threeRegionHamiltonians u v Φ 1
    let B := ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1
    let P := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
    ∃ (eA eM eB eP : ℝ) (xA xM xB xP : (Fin L → Fin q) → ℂ),
      star xA ⬝ᵥ xA = 1 ∧ A *ᵥ xA = (eA : ℂ) • xA ∧
      (A - (eA : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧
      (M - (eM : ℂ) • 1).PosSemidef ∧
      star xB ⬝ᵥ xB = 1 ∧ B *ᵥ xB = (eB : ℂ) • xB ∧
      (B - (eB : ℂ) • 1).PosSemidef ∧
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧
      (P - (eP : ℂ) • 1).PosSemidef ∧
      eA + eM + eB ≤ eP ∧ eP ≤ eA + eM + eB + 2 ∧
      ∀ pP : ℝ, eP - 8 ≤ pP → pP ≤ eP →
        let pM := pP - eA - eB - 2
        eM - 10 ≤ pM ∧ pM ≤ eM := by
  intro A M B P
  obtain ⟨eA, eRest, eP, x, z, hx, hAx, hRestx, hA, hRest,
    hz, hPz, hP, hlower, hupper, _⟩ :=
    exists_adjacent_interval_energy_merge hq hlu (huv.trans hvr) hrL Φ h0 h1
  obtain ⟨eM, eB, eRest', y, w, hy, hMy, hBy, hM, hB,
    hw, hRestw, hRest', hlower', hupper', _⟩ :=
    exists_adjacent_interval_energy_merge hq huv hvr hrL Φ h0 h1
  have heRest : eRest' = eRest := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians u r Φ 1) eRest' eRest w x
    hRestw hw hRestx hx hRest' hRest
  refine ⟨eA, eM, eB, eP, x, y, y, z, hx, hAx, hA, hy, hMy, hM,
    hy, hBy, hB, hz, hPz, hP, ?_, ?_, ?_⟩
  · linarith only [hlower, hlower', heRest]
  · linarith only [hupper, hupper', heRest]
  · intro pP hpLower hpUpper pM
    constructor <;> dsimp only [pM] <;>
      linarith only [hlower, hlower', hupper, hupper', heRest, hpLower, hpUpper]

end TNLean.MPS.AreaLaw

end RegionalCentralEnergyEstimate

section SoftWordNodeEnergy

section

open ManyBody (interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- A lower energy estimate with an explicit error width for the actual
original regional Hamiltonian. The minimum is certified by an attained unit
eigenvector and a positive spectral shift. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, line 1631. -/
def IsRegionalLowerEnergyEstimate {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (l r : ℕ) (width p : ℝ) : Prop :=
  let A := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
  ∃ (e : ℝ) (x : (Fin L → Fin q) → ℂ),
    star x ⬝ᵥ x = 1 ∧ A *ᵥ x = (e : ℂ) • x ∧
    (A - (e : ℂ) • 1).PosSemidef ∧ e - width ≤ p ∧ p ≤ e

/-- The energy update is the actual last eigenvalue of the raw soft matrix
compressed to the specified family's literal one-word child image, minus
three. The raw native matrix is a fixed-complement principal slice, before
its minimum is known. Auxiliary to ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, line 1631; the downward bias is a corrected one-sided update. -/
def IsSoftWordEnergyUpdate {L q N l k u v r : ℕ} (hq : 0 < q)
    (hlk : l ≤ k) (hkr : k ≤ r)
    (Φ : ManyBody.BondInteraction L q)
    (F : Fin N → EuclideanSpace ℂ (interval L l r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L l r → Fin q))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L l k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)))
    (center p : ℝ) : Prop :=
  let J := interval L l r
  let P := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
  let M := ManyBody.BondInteraction.threeRegionHamiltonians u v Φ 1
  let R := P - M + (center : ℂ) • 1 +
    cfc (Real.softTruncation 768 12) (M - (center : ℂ) • 1)
  let sigma0 : Fin L → Fin q := fun _ ↦ ⟨0, hq⟩
  let y0 := ((ManyBody.cutEquiv (fun _ ↦ Fin q) J) sigma0).2
  let native := fun x : J → Fin q ↦
    (ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (x, y0)
  let Kraw := R.submatrix native native
  let W : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)) :=
    adjacentIntervalMerge L q l k r hlk hkr S1 S2
  let V : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)) := ⨆ word : Fin 1 → Fin N,
    W.map ((List.ofFn (fun j ↦ F (word j))).prod : _ →ₗ[ℂ] _)
  Kraw.IsHermitian ∧ ∃ (n : ℕ) (b : OrthonormalBasis (Fin (n + 1)) ℂ V)
    (energy : Fin (n + 1) → ℝ),
    Module.finrank ℂ V = n + 1 ∧
    (∀ j, V.orthogonalCompression
      (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Kraw).toLinearMap
        (b j) = (energy j : ℂ) • b j) ∧
    Antitone energy ∧ p = energy (Fin.last n) - 3

/-- A node update uses actual attained collar minima to convert the sum of
its child estimates into the soft middle center. Every returned parent
estimate is the raw compressed minimum on the same word image, biased by
three. Corrected auxiliary to ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, line 1631. -/
def HasSoftWordNodeEnergyUpdate {L q N l k u v r : ℕ} (hq : 0 < q)
    (hlk : l ≤ k) (hkr : k ≤ r)
    (Φ : ManyBody.BondInteraction L q)
    (F : Fin N → EuclideanSpace ℂ (interval L l r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L l r → Fin q))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L l k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))) : Prop :=
∃ (eLeft eRight : ℝ) (xLeft xRight : (Fin L → Fin q) → ℂ),
        star xLeft ⬝ᵥ xLeft = 1 ∧
        ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1 *ᵥ xLeft = (eLeft : ℂ) • xLeft ∧
        (ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1 - (eLeft : ℂ) • 1).PosSemidef ∧
        star xRight ⬝ᵥ xRight = 1 ∧
        ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1 *ᵥ xRight = (eRight : ℂ) • xRight ∧
        (ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1 - (eRight : ℂ) • 1).PosSemidef ∧
        ∀ p1 p2 : ℝ,
          IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
          IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
          IsRegionalLowerEnergyEstimate Φ u v 10
            (p1 + p2 - eLeft - eRight - 2) ∧
          ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
            IsSoftWordEnergyUpdate (u := u) (v := v) hq hlk hkr Φ F S1 S2
              (p1 + p2 - eLeft - eRight - 2) p

/-- Fixed spaces and their own word-family certificate yield a one-sided
node energy update under explicit target and one-word viability precision bounds.
Corrected auxiliary to ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, line 1631,
and the energy estimate at line 1807. -/
theorem exists_soft_word_node_energy_update_of_precision
    {L q l u v r ell D N : ℕ} {tau loss : ℝ}
    (hq : 0 < q) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (hleft : u - l ≤ 2 * ell) (hright : r - v ≤ 2 * ell)
    (hell : 21 ≤ ell) (hD : 2 ≤ D) (hcount : 50 * ell ^ 2 ≤ D)
    (htau0 : 0 < tau) (htau : tau ≤ 1 / (1024 * ((D : ℝ) + 1)))
    (hloss0 : 0 < loss) (hloss : loss ≤ 1 / (100 * ((D : ℝ) + 1)))
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (F : Fin N → EuclideanSpace ℂ (interval L l r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L l r → Fin q)) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let H := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    let J := interval L l r
    let coords := Entropy.regionTensorCoordinates q J
    Module.finrank ℂ T = Module.finrank ℂ G → Submodule.IsCloseTo tau G T →
    (∀ S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)),
      Submodule.IsViable (1 / 4 : ℝ) S (T.map coords.toLinearEquiv.toLinearMap) →
      let grow : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)) := ⨆ w : Fin 1 → Fin N,
        S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
        Submodule.IsViable loss grow (T.map coords.toLinearEquiv.toLinearMap)) →
    ∀ (k : ℕ) (hlk : l ≤ k) (hkr : k ≤ r)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L l k → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))),
      Submodule.IsViable (3 / 200 : ℝ) S1
        (G.map (Entropy.regionTensorCoordinates q
          (interval L l k)).toLinearEquiv.toLinearMap) →
      Submodule.IsViable (3 / 200 : ℝ) S2
        (G.map (Entropy.regionTensorCoordinates q
          (interval L k r)).toLinearEquiv.toLinearMap) →
      HasSoftWordNodeEnergyUpdate (u := u) (v := v) hq hlk hkr Φ F S1 S2 := by
  classical
  intro config H hH G J coords hdimT hGT hword k hlk hkr S1 S2 hS1 hS2
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hrho0, hrho, eP, eM, xP, xM, hxP, hPxP, hPmin,
    hxM, hMxM, hMmin, hsoft⟩ :=
    exists_native_soft_word_compressed_energy_estimate_of_precision hq hlu huv hvr hrL
      hleft hright hell hD hcount htau0 htau hloss0 hloss Φ h0 h1 T F
      (by with_reducible exact hdimT) (by with_reducible exact hGT) (by with_reducible exact hword)
  obtain ⟨eLeft, eMiddle, eRight, eParent, xLeft, xMiddle, xRight, xParent,
    hxLeft, hLeft, hLeftMin, hxMiddle, hMiddle, hMiddleMin,
    hxRight, hRight, hRightMin, hxParent, hParent, hParentMin,
    _hThreeLower, _hThreeUpper, hcenter⟩ :=
    exists_regional_central_energy_estimate hq hlu huv hvr hrL Φ h0 h1
  have heP : eP = eParent := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1) eP eParent xP xParent
    hPxP hxP hParent hxParent hPmin hParentMin
  have heM : eM = eMiddle := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians u v Φ 1) eM eMiddle xM xMiddle
    hMxM hxM hMiddle hxMiddle hMmin hMiddleMin
  obtain ⟨eA, eB, eMerge, x, z, hx, hAx, hBx, hAmin, hBmin,
    hz, hMerge, hMergeMin, hMergeLower, hMergeUpper, _⟩ :=
    exists_adjacent_interval_energy_merge hq hlk hkr hrL Φ h0 h1
  have heMerge : eMerge = eParent := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1) eMerge eParent z xParent
    hMerge hz hParent hxParent hMergeMin hParentMin
  refine ⟨eLeft, eRight, xLeft, xRight, hxLeft, hLeft, hLeftMin,
    hxRight, hRight, hRightMin, ?_⟩
  intro p1 p2 hp1 hp2
  obtain ⟨e1, y1, hy1, hAy1, hA1min, hp1l, hp1u⟩ := hp1
  obtain ⟨e2, y2, hy2, hBy2, hB2min, hp2l, hp2u⟩ := hp2
  have he1 : e1 = eA := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians l k Φ 1) e1 eA y1 x hAy1 hy1
      hAx hx hA1min hAmin
  have he2 : e2 = eB := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians k r Φ 1) e2 eB y2 x hBy2 hy2
      hBx hx hB2min hBmin
  have hsumLower : eParent - 8 ≤ p1 + p2 := by
    linarith only [hMergeUpper, heMerge, he1, he2, hp1l, hp2l]
  have hsumUpper : p1 + p2 ≤ eParent := by
    linarith only [hMergeLower, heMerge, he1, he2, hp1u, hp2u]
  obtain ⟨hcenterLower, hcenterUpper⟩ := hcenter (p1 + p2) hsumLower hsumUpper
  rw [← heM] at hcenterLower hcenterUpper
  obtain ⟨hKraw, eSoft, w, _hLift, _hw, _hRw, _hKlower, _heSoft, _hshift, hcompressed⟩ :=
    hsoft (p1 + p2 - eLeft - eRight - 2) hcenterLower hcenterUpper
  obtain ⟨_hdim, n, b, energy, hdim, heigen, hanti, _hlower, _hupper,
    hplower, hpupper⟩ := hcompressed k hlk hkr S1 S2 hS1 hS2
  refine ⟨⟨eM, xM, hxM, hMxM, hMmin, hcenterLower, hcenterUpper⟩,
    energy (Fin.last n) - 3, ?_, ?_⟩
  · refine ⟨eP, xP, hxP, hPxP, hPmin, ?_, hpupper⟩
    linarith only [hplower, hrho]
  · exact ⟨hKraw, n, b, energy, hdim, heigen, hanti, rfl⟩

end TNLean.MPS.AreaLaw.ALVV

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-- The same attained parent and middle minima admit actual collar minima
whose child-dependent middle center is one-sided and has error at most ten.
The exact parent-sum width is 57/8. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, line 1631 and line 1807. -/
theorem exists_regional_middle_center_of_child_estimates {L q l u v r : ℕ}
    (hq : 0 < q) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ)
    (hxP : star xP ⬝ᵥ xP = 1)
    (hPxP : ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 *ᵥ xP = (eP : ℂ) • xP)
    (hPmin : (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 - (eP : ℂ) • 1).PosSemidef)
    (hxM : star xM ⬝ᵥ xM = 1)
    (hMxM : ManyBody.BondInteraction.threeRegionHamiltonians u v Φ 1 *ᵥ xM = (eM : ℂ) • xM)
    (hMmin : (ManyBody.BondInteraction.threeRegionHamiltonians u v Φ 1 - (eM : ℂ) • 1).PosSemidef) :
    ∃ (eLeft eRight : ℝ) (xLeft xRight : (Fin L → Fin q) → ℂ),
      star xLeft ⬝ᵥ xLeft = 1 ∧
      ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1 *ᵥ xLeft = (eLeft : ℂ) • xLeft ∧
      (ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1 - (eLeft : ℂ) • 1).PosSemidef ∧
      star xRight ⬝ᵥ xRight = 1 ∧
      ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1 *ᵥ xRight = (eRight : ℂ) • xRight ∧
      (ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1 - (eRight : ℂ) • 1).PosSemidef ∧
      ∀ (k : ℕ), l ≤ k → k ≤ r → ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        let center := p1 + p2 - eLeft - eRight - 2
        eM - 10 ≤ center ∧ center ≤ eM ∧
          IsRegionalLowerEnergyEstimate Φ u v 10 center ∧
          IsRegionalLowerEnergyEstimate Φ l r (57 / 8) (p1 + p2) := by
  classical
  obtain ⟨eLeft, eMiddle, eRight, eParent, xLeft, xMiddle, xRight, xParent,
    hxLeft, hLeft, hLeftMin, hxMiddle, hMiddle, hMiddleMin,
    hxRight, hRight, hRightMin, hxParent, hParent, hParentMin,
    _hThreeLower, _hThreeUpper, hcenter⟩ :=
    exists_regional_central_energy_estimate hq hlu huv hvr hrL Φ h0 h1
  have heP : eP = eParent := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1) eP eParent xP xParent
    hPxP hxP hParent hxParent hPmin hParentMin
  have heM : eM = eMiddle := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians u v Φ 1) eM eMiddle xM xMiddle
    hMxM hxM hMiddle hxMiddle hMmin hMiddleMin
  refine ⟨eLeft, eRight, xLeft, xRight, hxLeft, hLeft, hLeftMin,
    hxRight, hRight, hRightMin, ?_⟩
  intro k hlk hkr p1 p2 hp1 hp2 center
  obtain ⟨eA, eB, eMerge, x, z, hx, hAx, hBx, hAmin, hBmin,
    hz, hMerge, hMergeMin, hMergeLower, hMergeUpper, _⟩ :=
    exists_adjacent_interval_energy_merge hq hlk hkr hrL Φ h0 h1
  have heMerge : eMerge = eParent := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1) eMerge eParent z xParent
    hMerge hz hParent hxParent hMergeMin hParentMin
  obtain ⟨e1, y1, hy1, hAy1, hA1min, hp1l, hp1u⟩ := hp1
  obtain ⟨e2, y2, hy2, hBy2, hB2min, hp2l, hp2u⟩ := hp2
  have he1 : e1 = eA := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians l k Φ 1) e1 eA y1 x hAy1 hy1
      hAx hx hA1min hAmin
  have he2 : e2 = eB := groundEnergy_eq_of_normalized_eigenvectors
    (ManyBody.BondInteraction.threeRegionHamiltonians k r Φ 1) e2 eB y2 x hBy2 hy2
      hBx hx hB2min hBmin
  have hsumLower : eParent - 57 / 8 ≤ p1 + p2 := by
    linarith only [hMergeUpper, heMerge, he1, he2, hp1l, hp2l]
  have hsumUpper : p1 + p2 ≤ eParent := by
    linarith only [hMergeLower, heMerge, he1, he2, hp1u, hp2u]
  obtain ⟨hcenterLower, hcenterUpper⟩ := hcenter (p1 + p2)
    (by linarith only [hsumLower]) hsumUpper
  rw [← heM] at hcenterLower hcenterUpper
  refine ⟨hcenterLower, hcenterUpper,
    ⟨eM, xM, hxM, hMxM, hMmin, hcenterLower, hcenterUpper⟩,
    eP, xP, hxP, hPxP, hPmin, ?_, ?_⟩
  · linarith only [hsumLower, heP]
  · linarith only [hsumUpper, heP]

end TNLean.MPS.AreaLaw.ALVV

end

end SoftWordNodeEnergy

end SoftWordNodeEnergySection
