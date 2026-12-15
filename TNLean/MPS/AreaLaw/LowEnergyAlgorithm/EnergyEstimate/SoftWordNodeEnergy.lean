/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftParentEnergy
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.RegionalEnergyMergePhysical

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
