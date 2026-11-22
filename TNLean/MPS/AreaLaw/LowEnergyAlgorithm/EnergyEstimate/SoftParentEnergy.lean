/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftParentStructure
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.HardTruncationResidual
import QICLean.ManyBody.Sites.Twirl
import QICLean.Analysis.Order.QuadraticScalarShift
import QICLean.ManyBody.Entropy.Cut.PositiveLocalLift
import QICLean.ManyBody.Subspace.Sampling.CanonicalHalfSamplingParent
import QICLean.Analysis.Projection.RegionalEnergyCalibration
import QICLean.Analysis.Subspace.ViableSubspace
import QICLean.Spectral.Eigenvalue.CompressionEnergyInterval
import QICLean.ManyBody.Entropy.Cut.RegionalOperatorCoordinates
import QICLean.Analysis.Parameter.SoftTerminalEnergyParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.AdjacentIntervalMerge
import QICLean.Analysis.Parameter.SoftRegionalEnergyParameters

/-!
# Regional coordinates and energy of the central soft replacement

The actual central replacement and its unmodified collars give a
positive centered native operator with an explicit norm bound. Its
actual attained minimum is compared with the original parent minimum
by the proved reverse residual. The resulting energy estimate concerns
the entire original ground space. The generated soft spectral target
and its separate untrimmed energy candidate remain subsequent steps.
These are corrected auxiliaries to ALVV, arXiv:1602.08828v2,
Figure `fig:generate`, lines 1348–1392, and Figure `fig:algo1`, line 1631.

**Scope restriction (regional energy auxiliary):** The center is one-sided,
the norm bound is for the centered operator, and the energy bound concerns
the original ground space. Transfer to the generated soft spectral target
and the recursive energy estimate remain separate. See
`docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.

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

## Calibrated energy of the same terminal untrimmed image

The calibrated comparison and filter losses discharge all norm-dependent
energy budgets on the actual regional soft operator. Its true minimum and
native compression remain those of the explicit-budget construction.

**Scope restriction (given target and terminal certificates):** The
comparison and exact image viability must come from the same physical
family and successful complete parent. This theorem does not select a
second family or assert energy of the final trimmed space. See
`docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.
Supporting ALVV, arXiv:1602.08828v2, the energy estimate at line 1807.

## Raw regional energy on the same untrimmed word candidate

A specified target and its own certified word family determine the energy
candidate. The raw native matrix is a fixed-complement principal slice of
the literal soft replacement, before its true minimum is chosen. Its actual
compressed minimum gives a one-sided original-parent estimate. No target-energy
bound, projected vector or compressed eigenvalue is supplied.

This is a corrected conditional auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, line 1631, and its energy proof at line 1807. The
certificate comes from the calibrated hard-clipped construction; that family
is not identified with literal soft Generate.

**Scope restriction (given family certificate):** The target, its own word
family and the calibrated count conditions are inputs supplied by the proved
physical factory. No regional energy or spectral minimum is assumed. The
substitution into the actual tree and its recursive energy assignment remain
separate. See `docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.
-/

section

open ManyBody (interval mem_interval)

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- Original bonds construct a native positive centered soft
operator, its true attained energy and a norm bound independent of the
parent volume apart from the explicit collar lengths. The native matrix
is chosen before every auxiliary tail cutoff. The energy comparison is
on the original full ground space; no soft-target energy or generation
algorithm is assumed or concluded. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:generate`, lines 1348–1392,
and Figure `fig:algo1`, line 1631. -/
theorem exists_native_soft_parent_energy_bound {L q l u v r ell : ℕ}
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
    let P := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r))
    let M := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v))
    ∃ (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ),
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧
      (P - (eP : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧
      (M - (eM : ℂ) • 1).PosSemidef ∧
      ∀ (p t : ℝ) (m : ℕ), eM - 10 ≤ p → p ≤ eM → 0 < t → 2 ≤ m →
        let R := P - M + (p : ℂ) • 1 + cfc (Real.softTruncation t m) (M - (p : ℂ) • 1)
        let budget := t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 14
        ∃ (eSoft : ℝ) (K : Matrix (J → Fin q) (J → Fin q) ℂ)
          (w : (Fin L → Fin q) → ℂ),
          K.PosSemidef ∧ ‖K‖ ≤ budget ∧
          R = ManyBody.place (X := fun _ ↦ Fin q) J K + (eSoft : ℂ) • 1 ∧
          star w ⬝ᵥ w = 1 ∧ R *ᵥ w = (eSoft : ℂ) • w ∧
          (R - (eSoft : ℂ) • 1).PosSemidef ∧ ‖R - (eSoft : ℂ) • 1‖ ≤ budget ∧
          ∀ T : ℝ, 48 ≤ t → 48 ≤ T →
            let rho := 32 * Real.exp (-(T - 48) / 8) + (t / (m : ℝ)) * (T / t) ^ m
            eSoft ≤ eP ∧ eP - eSoft ≤ rho ∧
              ∀ g ∈ G,
                (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
                  (ManyBody.place (X := fun _ ↦ Fin q) J K) g) g).re ≤
                    (2 + rho) * ‖g‖ ^ 2 := by
  classical
  intro config H hH G J P M
  let : Nonempty (Fin L → Fin q) := config
  let Ψ := Φ.restrict fun i ↦ l ≤ i.val ∧ i.val + 1 < r
  let k : Fin 6 → ℕ := ![0, l, u, v, r, L]
  let I := fun j : Fin 5 ↦ Finset.univ.filter
    (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
  let A := fun j : Fin 5 ↦ Ψ.partialHamiltonian (I j)
  obtain ⟨e, x, z, E, hx, hxe, he, _he0, hz, hHz, hE, _hE0, _hE4, hfamily⟩ :=
    exists_soft_parent_structure hq hlu huv hvr hrL hleft hright Φ h0 h1
  have hAM : A 2 = M := ManyBody.Interaction.partialHamiltonian_restrict_of_forall
    (s := Finset.univ.filter fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v)
    fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
  let s := ∑ j, e j
  let eP := E + s
  have hPz : P *ᵥ z = (eP : ℂ) • z := by
    have hh := hHz
    change (P - (s : ℂ) • 1) *ᵥ z = (E : ℂ) • z at hh
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hh
    dsimp only [eP]
    rw [Complex.ofReal_add, add_smul]
    exact sub_eq_iff_eq_add.mp hh
  have hPmin : (P - (eP : ℂ) • 1).PosSemidef := by
    convert hE using 1
    dsimp only [eP]
    rw [Complex.ofReal_add, add_smul]
    abel
  obtain ⟨e0, x0, hx0, hPx0, hP0, _hPnorm, hGenergy, _hprojection⟩ :=
    exists_regional_ground_energy_bound hq (hlu.trans (huv.trans hvr)) hrL Φ h0 h1
  have heP : e0 = eP := groundEnergy_eq_of_normalized_eigenvectors P e0 eP x0 z
    hPx0 hx0 hPz hz hP0 hPmin
  have hMxe : M *ᵥ x = (e 2 : ℂ) • x := by rw [← hAM]; exact hxe 2
  have hMmin : (M - (e 2 : ℂ) • 1).PosSemidef := by rw [← hAM]; exact he 2
  refine ⟨eP, e 2, z, x, hz, hPz, hPmin, hx, hMxe, hMmin, ?_⟩
  intro p t m hpl hpu ht hm R budget
  obtain ⟨mu, w, _hB, _hBplus, hBC, hw, hBw, hBlow, _hmu10, hmuE, hnorm, hshift⟩ :=
    hfamily p t m hpl hpu ht hm
  let B := P - M + (p : ℂ) • 1 + cfc (Real.softTruncation t m) (M - (p : ℂ) • 1) -
    (s : ℂ) • 1
  let Bmid := P - A 2 + (p : ℂ) • 1 +
    cfc (Real.softTruncation t m) (A 2 - (p : ℂ) • 1) - (s : ℂ) • 1
  have hBform : Bmid = B := by dsimp only [Bmid, B]; rw [hAM]
  change (Bmid - (mu : ℂ) • 1).PosSemidef at hBlow
  rw [hBform] at hBlow
  change ‖Bmid - (mu : ℂ) • 1‖ ≤ budget at hnorm
  rw [hBform] at hnorm
  change Bmid *ᵥ w = (mu : ℂ) • w at hBw
  rw [hBform] at hBw
  change Bmid ≤ P - (s : ℂ) • 1 at hBC
  rw [hBform] at hBC
  let eSoft := mu + s
  let Csoft := B - (mu : ℂ) • 1
  have hCraw : Csoft = R - (eSoft : ℂ) • 1 := by
    dsimp only [Csoft, B, R, eSoft]
    rw [Complex.ofReal_add, add_smul]
    abel
  have hPs : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) P J :=
    isSupportedOn_sum_internal_bonds L q l r Φ
  have hMs : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) M J := by
    apply (isSupportedOn_sum_internal_bonds L q u v Φ).mono
    intro i hi
    simp only [J, mem_interval] at hi ⊢
    omega
  let V := ManyBody.supportedOperators (fun _ ↦ Fin q) J
  have hPV : P ∈ V := hPs
  have hMV : M ∈ V := hMs
  have hIV : (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ∈ V :=
    (one_mem (ManyBody.supportedOperators _ J))
  have hXV : M - (p : ℂ) • 1 ∈ V := sub_mem hMV (SMulMemClass.smul_mem _ hIV)
  have hFV : cfc (Real.softTruncation t m) (M - (p : ℂ) • 1) ∈ V :=
    ManyBody.cfc_mem_supportedOperators _ hXV
  have hCV : Csoft ∈ V :=
    sub_mem (sub_mem (add_mem (add_mem (sub_mem hPV hMV)
      (SMulMemClass.smul_mem _ hIV)) hFV) (SMulMemClass.smul_mem _ hIV))
          (SMulMemClass.smul_mem _ hIV)
  obtain ⟨K, hK, hKnorm, hLift⟩ :=
    ManyBody.IsSupportedOn.exists_posSemidef_localLift_norm_le hCV hBlow budget hnorm
  have hRnative : R = ManyBody.place (X := fun _ ↦ Fin q) J K + (eSoft : ℂ) • 1 := by
    rw [← hLift, hCraw]
    abel
  have hRw : R *ᵥ w = (eSoft : ℂ) • w := by
    change (R - (s : ℂ) • 1) *ᵥ w = (mu : ℂ) • w at hBw
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hBw
    dsimp only [eSoft]
    rw [Complex.ofReal_add, add_smul]
    exact sub_eq_iff_eq_add.mp hBw
  refine ⟨eSoft, K, w, hK, hKnorm, hRnative, hw, hRw, ?_, ?_, ?_⟩
  · exact hCraw ▸ hBlow
  · exact hCraw ▸ hnorm
  · intro T ht48 hT48 rho
    obtain ⟨_hmuLower, hmuUpper⟩ := hshift T ht48 hT48
    have hrho : E - mu ≤ rho := hmuUpper
    have hSoftle : eSoft ≤ eP := by
      dsimp only [eSoft, eP]
      exact _root_.add_le_add hmuE (le_refl s)
    have hDiff : eP - eSoft = E - mu := by dsimp only [eP, eSoft]; ring
    refine ⟨hSoftle, ?_, ?_⟩
    · rw [hDiff]
      exact hrho
    · intro g hg
      have horder : Csoft ≤ (P - (eP : ℂ) • 1) + ((E - mu : ℝ) : ℂ) • 1 := by
        calc
          Csoft ≤ (P - (s : ℂ) • 1) - (mu : ℂ) • 1 := sub_le_sub_right hBC _
          _ = _ := by
            dsimp only [eP]
            rw [Complex.ofReal_add, Complex.ofReal_sub, add_smul, sub_smul]
            abel
      have hform := (le_iff.mp horder).isPositive_toEuclideanCLM.re_inner_nonneg_left g
      simp only [map_sub, map_add, map_smul, map_one, _root_.sub_apply, _root_.add_apply,
        _root_.smul_apply, one_apply_eq_self, inner_sub_left, inner_add_left,
        inner_smul_left, RCLike.re_to_complex, Complex.conj_ofReal,
        Complex.re_ofReal_mul] at hform
      have hself : (inner ℂ g g).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
      rw [hself] at hform
      have horiginal : (inner ℂ (toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
          (P - (eP : ℂ) • 1) g) g).re ≤ 2 * ‖g‖ ^ 2 := by
        rw [← heP]
        exact hGenergy g hg
      rw [Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one P eP g] at horiginal
      rw [← hLift]
      nlinarith only [hform, horiginal,
        mul_le_mul_of_nonneg_right hrho (sq_nonneg ‖g‖)]

end TNLean.MPS.AreaLaw.ALVV

end

section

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
    exact hGenergy g hg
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

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- The same calibrated scales and exact terminal loss give a compressed
minimum within three of the actual soft minimum and a one-sided original
parent estimate of width 49/16. The norm-dependent energy budgets are derived,
not supplied. Auxiliary to ALVV, arXiv:1602.08828v2, line 1807. -/
theorem exists_calibrated_native_soft_terminal_compressed_energy_estimate
    {L q l u v r ell : ℕ} {ι : Type*} [Fintype ι]
    (hq : 0 < q) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (hleft : u - l ≤ 2 * ell) (hright : r - v ≤ 2 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (g : ℝ) (hg : 0 < g) (t Tcut : ℝ) (m D : ℕ)
    (hm : 2 ≤ m) (hD : 2 ≤ D)
    (ht : 156 + 2 * g ≤ t) (hTcut : 156 + 2 * g ≤ Tcut)
    (Delta : ℝ) (hDelta0 : 0 ≤ Delta) :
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
    let P := ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r), Φ.term i
    let M := ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v), Φ.term i
    let sigma0 : Fin L → Fin q := fun _ ↦ ⟨0, hq⟩
    let y0 := ((ManyBody.cutEquiv (fun _ ↦ Fin q) J) sigma0).2
    let native := fun x : J → Fin q ↦
      (ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (x, y0)
    let budget := t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 14
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let tau := 1 / ((D : ℝ) ^ 24 * Msoft ^ 10)
    let rho := 32 * Real.exp (-(Tcut - 48) / 8) + (t / (m : ℝ)) * (Tcut / t) ^ m
    let loss := Delta / (91 / 100 : ℝ) ^ 2
    Delta ≤ 1 / ((D : ℝ) ^ 12 * Msoft ^ 10) →
    3 * (32 * Real.exp (-(Tcut - 156 - 2 * g) / 8) +
      (t / (m : ℝ)) * (Tcut / t) ^ m) ≤ tau * g / 1000000 →
    ∃ (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ),
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧
      (P - (eP : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧
      (M - (eM : ℂ) • 1).PosSemidef ∧
      ∀ p : ℝ, eM - 10 ≤ p → p ≤ eM →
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
            Module.finrank ℂ T = Module.finrank ℂ G → Submodule.IsCloseTo (3 * tau / 200) G T →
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
    budget Msoft tau rho loss hDelta htail
  have ht0 : 0 ≤ t := by linarith only [ht, hg]
  obtain ⟨hA0, hAM, h3t, hM⟩ := Real.soft_terminal_regional_norm_bounds
    (ell := (ell : ℝ)) ht0 (Nat.cast_nonneg ell) (by omega : 1 ≤ m)
  have hDreal : (2 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨htauM, htauSmall, hlossSmall⟩ := Real.soft_terminal_energy_precision_bounds
    hDreal hM hA0 hAM hDelta0 hDelta
  have htau0 : 0 ≤ tau := by dsimp only [tau]; positivity
  have hgM : g ≤ Msoft := by linarith only [h3t, ht, hg]
  have hrho := Real.soft_terminal_regional_residual_le hg.le hgM htau0
    (htauM.trans (by norm_num)) htail
  obtain ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, hterminal⟩ :=
    exists_native_soft_terminal_compressed_energy_estimate (ι := ι)
      hq hlu huv hvr hrL hleft hright Φ h0 h1
  refine ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, ?_⟩
  intro p hpl hpu
  exact hterminal p t Tcut (3 * tau / 200) Delta m hpl hpu
    (by linarith only [ht, hg]) hm (by linarith only [hTcut, hg])
    (by positivity) hDelta0 hrho htauSmall hlossSmall

end TNLean.MPS.AreaLaw.ALVV

end

section

open ManyBody (interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- The actual raw compressed minimum on the specified family's one-word
child image yields a one-sided parent estimate. The soft operator and its
minimum are constructed from the original bonds. The target/family certificate,
count bounds and one-sided estimated middle center are explicit inputs. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, line 1631, and line 1807. -/
theorem exists_native_soft_word_compressed_energy_estimate
    {L q l u v r ell D s N : ℕ}
    (hq : 0 < q) (hlu : l ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hrL : r ≤ L)
    (hleft : u - l ≤ 2 * ell) (hright : r - v ≤ 2 * ell)
    (hell : 21 ≤ ell) (hD : 2 ≤ D) (hcount : 50 * ell ^ 2 ≤ D) (hsample : 1 ≤ s)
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
    let a := 3 / (32 * (D : ℝ) ^ 12 * (s : ℝ) ^ 5)
    let tau := a ^ 2 / 1048576
    let Delta := 1 / (200000 * (D : ℝ) ^ 12)
    let loss := Delta / (1 - (1 / 4 : ℝ)) ^ 2
    let rho := 32 * Real.exp (-(((384 : ℝ) - 48) / 8)) +
      (768 / (12 : ℝ)) * (384 / (768 : ℝ)) ^ 12
    Module.finrank ℂ T = Module.finrank ℂ G → Submodule.IsCloseTo tau G T →
    (∀ S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)),
      Submodule.IsViable (1 / 4 : ℝ) S (T.map coords.toLinearEquiv.toLinearMap) →
      let grow : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)) := ⨆ w : Fin 1 → Fin N,
        S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
        Submodule.IsViable loss grow (T.map coords.toLinearEquiv.toLinearMap)) →
    let P := ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ l ≤ i.val ∧ i.val + 1 < r), Φ.term i
    let M := ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ u ≤ i.val ∧ i.val + 1 < v), Φ.term i
    let sigma0 : Fin L → Fin q := fun _ ↦ ⟨0, hq⟩
    let y0 := ((ManyBody.cutEquiv (fun _ ↦ Fin q) J) sigma0).2
    let native := fun x : J → Fin q ↦
      (ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (x, y0)
    0 ≤ rho ∧ rho < 1 / 16 ∧
    ∃ (eP eM : ℝ) (xP xM : (Fin L → Fin q) → ℂ),
      star xP ⬝ᵥ xP = 1 ∧ P *ᵥ xP = (eP : ℂ) • xP ∧
      (P - (eP : ℂ) • 1).PosSemidef ∧
      star xM ⬝ᵥ xM = 1 ∧ M *ᵥ xM = (eM : ℂ) • xM ∧
      (M - (eM : ℂ) • 1).PosSemidef ∧
      ∀ p : ℝ, eM - 10 ≤ p → p ≤ eM →
        let R := P - M + (p : ℂ) • 1 +
          cfc (Real.softTruncation 768 12) (M - (p : ℂ) • 1)
        let Kraw := R.submatrix native native
        Kraw.IsHermitian ∧ ∃ (eSoft : ℝ) (w : (Fin L → Fin q) → ℂ),
          R = ManyBody.place (X := fun _ ↦ Fin q) J Kraw ∧
          star w ⬝ᵥ w = 1 ∧ R *ᵥ w = (eSoft : ℂ) • w ∧
          (Kraw - (eSoft : ℂ) • 1).PosSemidef ∧
          eSoft ≤ eP ∧ eP - eSoft ≤ rho ∧
          ∀ (k : ℕ) (hlk : l ≤ k) (hkr : k ≤ r)
            (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L l k → Fin q)))
            (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))),
            Submodule.IsViable (3 / 200 : ℝ) S1
              (G.map (Entropy.regionTensorCoordinates q
                (interval L l k)).toLinearEquiv.toLinearMap) →
            Submodule.IsViable (3 / 200 : ℝ) S2
              (G.map (Entropy.regionTensorCoordinates q
                (interval L k r)).toLinearEquiv.toLinearMap) →
            let W : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)) :=
              adjacentIntervalMerge L q l k r hlk hkr S1 S2
            let V : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)) := ⨆ word : Fin 1 → Fin N,
              W.map ((List.ofFn (fun j ↦ F (word j))).prod : _ →ₗ[ℂ] _)
            Module.finrank ℂ V ≤ D ^ 2 * Module.finrank ℂ W ∧
              ∃ (n : ℕ) (b : OrthonormalBasis (Fin (n + 1)) ℂ V)
                (energy : Fin (n + 1) → ℝ),
                Module.finrank ℂ V = n + 1 ∧
                (∀ j, V.orthogonalCompression
                  (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Kraw).toLinearMap
                    (b j) = (energy j : ℂ) • b j) ∧
                Antitone energy ∧ eSoft ≤ energy (Fin.last n) ∧
                energy (Fin.last n) ≤ eSoft + 3 ∧
                eP - 3 - rho ≤ energy (Fin.last n) - 3 ∧
                energy (Fin.last n) - 3 ≤ eP := by
  classical
  intro config H hH G J coords a tau Delta loss rho hdimT hGT hword
    P M sigma0 y0 native
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨htau0, htau, hloss0, hloss⟩ :=
    Real.soft_regional_filter_precision_bounds D s hD hsample
  have hnorm := Real.soft_regional_fixed_norm_bound ell D hell hcount
  obtain ⟨hrho0, hrho⟩ := Real.soft_regional_fixed_residual_lt
  have htauSmall : tau ≤ 1 / 100 := by
    apply htau.trans
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100)
    have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith only [hDR]
  obtain ⟨eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, hsoft⟩ :=
    exists_native_soft_parent_energy_bound hq hlu huv hvr hrL hleft hright Φ h0 h1
  refine ⟨hrho0, hrho, eP, eM, xP, xM, hxP, hPxP, hPmin, hxM, hMxM, hMmin, ?_⟩
  intro p hpl hpu R Kraw
  have hPpos : P.PosSemidef := (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef
  have hMpos : M.PosSemidef := (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef
  have hscalar : IsSelfAdjoint ((p : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) :=
    IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (by simp [IsSelfAdjoint])
  have hRself : IsSelfAdjoint R :=
    (((hPpos.isHermitian.isSelfAdjoint.sub hMpos.isHermitian.isSelfAdjoint).add hscalar).add
      IsSelfAdjoint.cfc)
  have hKraw : Kraw.IsHermitian := hRself.isHermitian.submatrix native
  obtain ⟨eSoft, K, w, hK, _hKnorm, hR, hw, hRw, hC, hCnorm, hresidual⟩ :=
    hsoft p 768 12 hpl hpu (by norm_num) (by norm_num)
  obtain ⟨hSoftLE, hShift, hGenergy⟩ := hresidual 384 (by norm_num) (by norm_num)
  norm_num only at hShift hGenergy hCnorm
  have hrhoEq : 32 * Real.exp (-42) + (1 : ℝ) / 64 = rho := by norm_num [rho]
  rw [hrhoEq] at hShift hGenergy
  have hNormD : ‖R - (eSoft : ℂ) • 1‖ ≤ (D : ℝ) := by
    have hbudget : 768 * (1 + Real.log (12 : ℝ)) + 4 * (ell : ℝ) + 14 ≤ D := by
      linarith only [hnorm.2]
    exact hCnorm.trans hbudget
  have hCeq : R - (eSoft : ℂ) • 1 =
      ManyBody.place (X := fun _ ↦ Fin q) J K := sub_eq_iff_eq_add.mpr hR
  have hGenergyC : ∀ g ∈ G,
      RCLike.re (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
        (R - (eSoft : ℂ) • 1) g) g) ≤ (2 + rho) * ‖g‖ ^ 2 := by
    intro g hg
    rw [hCeq]
    exact hGenergy g hg
  have hRnative : R = ManyBody.place (X := fun _ ↦ Fin q) J
      (K + (eSoft : ℂ) • 1) := by
    rw [ManyBody.place_add, ManyBody.place_smul, ManyBody.place_one]
    exact hR
  have hNative : Kraw = K + (eSoft : ℂ) • 1 := by
    ext x y
    change ManyBody.cutOperator J R (x, y0) (y, y0) = _
    rw [hRnative, ManyBody.cutOperator_place]
    simp
  have hRawLift : R = ManyBody.place (X := fun _ ↦ Fin q) J Kraw := by
    rw [hNative]
    exact hRnative
  have hRawLower : (Kraw - (eSoft : ℂ) • 1).PosSemidef := by
    rw [hNative, add_sub_cancel_right]
    exact hK
  refine ⟨hKraw, eSoft, w, hRawLift, hw, hRw, hRawLower, hSoftLE, hShift, ?_⟩
  intro k hlk hkr S1 S2 hS1 hS2 W V
  have hmerged := isViable_adjacentIntervalMerge hlk hkr G S1 S2 hS1 hS2
  have hGTmap : Submodule.IsCloseTo tau
      (G.map coords.toLinearEquiv.toLinearMap) (T.map coords.toLinearEquiv.toLinearMap) :=
    (Submodule.isCloseTo_map_iff coords).mpr hGT
  have hWT : Submodule.IsViable (1 / 4 : ℝ) W (T.map coords.toLinearEquiv.toLinearMap) := by
    apply Submodule.IsCloseTo.of_le (Submodule.IsCloseTo.trans hmerged hGTmap (by norm_num))
    linarith only [htauSmall]
  obtain ⟨hdimV, hV⟩ := hword W hWT
  refine ⟨hdimV, ?_⟩
  let U := (V.tensorProd
    (⊤ : Submodule ℂ (EuclideanSpace ℂ ({v // v ∉ J} → Fin q)))).comap
      coords.toLinearEquiv.toLinearMap
  have hmapU : U.map coords.toLinearEquiv.toLinearMap = V.tensorProd
      (⊤ : Submodule ℂ (EuclideanSpace ℂ ({v // v ∉ J} → Fin q))) :=
    Submodule.map_comap_eq_of_surjective coords.surjective _
  have hUT : Submodule.IsCloseTo loss U T := by
    apply (Submodule.isCloseTo_map_iff coords).mp
    rw [hmapU]
    exact hV
  have hproject := hGT.map_starProjection_energy_le_three_of_close_target hUT
    (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) (R - (eSoft : ℂ) • 1))
    hC.isPositive_toEuclideanCLM hGenergyC hNormD hrho0 hrho.le
    htau0.le htau hloss0.le hloss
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
      (by positivity : (0 : ℝ) ≤ D) hloss0.le hloss).1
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
  have hConj := Entropy.regionTensorCoordinates_conjugation_localLift q J Kraw
  have hTA : coords (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) R z) =
      TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Kraw)
        (1 : EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (coords z) := by
    have hh := congrArg (fun f ↦ f (coords z)) hConj
    change coords (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J Kraw) (coords.symm (coords z))) = _ at hh
    rw [coords.symm_apply_apply, ← hRawLift] at hh
    exact hh
  have hTensorEnergy : (inner ℂ
      (TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) Kraw)
        (1 : EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (coords z)) (coords z)).re ≤
      (eSoft + 3) * ‖coords z‖ ^ 2 := by
    rw [← hTA, coords.inner_map_map, coords.norm_map]
    exact hRawEnergy
  have hTensorNe : coords z ≠ 0 := by
    intro hz
    exact hzne (coords.injective (hz.trans coords.map_zero.symm))
  obtain ⟨n, hn, hlower, hupper⟩ := hKraw.exists_compression_min_between_of_tensor_energy
    V eSoft (eSoft + 3) hRawLower hzU hTensorNe hTensorEnergy
  let hSym := V.orthogonalCompression_isSymmetric
    (isSymmetric_toEuclideanLin_iff.mpr hKraw)
  change hSym.eigenvalues hn (Fin.last n) ≤ eSoft + 3 at hupper
  change eSoft ≤ hSym.eigenvalues hn (Fin.last n) at hlower
  refine ⟨n, hSym.eigenvectorBasis hn, hSym.eigenvalues hn, hn,
    hSym.apply_eigenvectorBasis hn, hSym.eigenvalues_antitone hn,
    hlower, hupper, ?_, ?_⟩
  · linarith only [hlower, hShift]
  · linarith only [hupper, hSoftLE]

end TNLean.MPS.AreaLaw.ALVV

end
