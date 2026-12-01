/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.PhysicalLowEnergyCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ChebyshevNestedViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.PhysicalBufferedTargets
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.LowEnergyFilterParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import QICLean.Analysis.Parameter.PolynomialFilterParameters

/-!
# Improving families between buffered physical low-energy spaces

One actual three-bulk truncation supplies low-energy targets at distinct cutoffs.
Its common polynomial family contains the constructed Chebyshev filter,
which improves viability from the upper target to the lower one. The same
truncated Hamiltonian is used in the physical spectral comparisons and in
its tensor decomposition. This supports ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041.

The spectral buffers and five-region geometry are explicit. No low-density
bootstrap, efficient central tensor representation or merge-tree conclusion
is asserted. The false soft-cluster estimate is not used.

**Scope restriction (buffers and geometry):** The physical existence result
uses `3*w < eta` and the stated interior five-region geometry. The source
hypothesis at line 1027 gives `eta₁ ≥ 6*w` after the substitution
`w = mu/(3*log n)` for integers `n ≥ 2`. The substitution, finite short
chains and boundary regions are treated in `LowEnergyIntervalFamily`;
see `docs/paper-gaps/alvv16_low_energy_family_buffers.tex`.

**Local fix (closed cutoffs and filter sign):** The spectral estimates use
closed cutoffs; positivity of the unsquared Chebyshev filter is not claimed.
See the companion notes
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_physical_low_energy_interval_family`,
  `TNLean.MPS.AreaLaw.exists_physical_original_low_energy_interval_family`: low-energy improving
  families on prescribed intervals.
* `TNLean.MPS.AreaLaw.exists_five_region_low_energy_family_on_larger_region`: low-energy improving
  families on a region containing the five-region core.
-/

section PhysicalLowEnergyFamily

open ManyBody (interval)

open Matrix

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator
  ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- One physically constructed three-bulk truncation has buffered nested
low-energy targets and one common operator family containing the actual
Chebyshev filter. Regional minima, ground data, spectral bases, polynomial,
tensor factors and both one-sided spectral comparisons are derived from
the original supported positive contractions. They precede every viable
subspace. ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.
This five-region statement retains its buffers and explicit filter error;
it is not the low-density bootstrap or the unrestricted source theorem. -/
theorem exists_five_region_physical_low_energy_filter_family
    (L q a b ell : ℕ) (eta w epsilon : ℝ)
    (hbuffer : 3 * w < eta) (hw : 0 < w) (hepsilon : 0 < epsilon)
    (hq : 2 ≤ q) (hell : 1 ≤ ell)
    (hab : a + 2 * ell ≤ b) (hbL : b + 2 * ell ≤ L - 1)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let Cross : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ Cross, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let B : ℝ → (Fin 5 → ℝ) → Finset (Fin 5) →
        Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun t e T ↦
      (∑ j, ((if j ∈ T then
        cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
          (e j : ℂ) • 1)) + Y
    ∃ (t : ℝ) (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ)
      (hO : (B t e ∅).IsHermitian) (hC : (B t e K).IsHermitian),
      t = 21 + eta + 8 * Real.log
        ((288 * Real.exp (11 / 8)) / min 1 (epsilon * w ^ 2 / (2 * (6 + eta)))) ∧
      21 ≤ t ∧ 19 + eta ≤ t ∧
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B t e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B t e ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B t e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
      let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - 2 * w)
      let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - w)
      let J := interval L (a + ell) (b + ell + 1)
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let D := (q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))
      let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
        Real.sqrt (w / (3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
      lower ≤ higher ∧
      Submodule.IsCloseTo epsilon
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
      Submodule.IsCloseTo epsilon lower
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
      ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ), N ≤ D ^ 2 ∧
        ∃ p : Polynomial ℝ, p.natDegree = ell ^ 2 ∧ p.eval (E0 + eta - 2 * w) = 1 ∧
          ∃ M : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
            Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                  (Polynomial.aeval (B t e K) (p.map (algebraMap ℝ ℂ))) ∘L
                Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
              ∑ j, TensorProduct.mapL
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j))
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := {v // v ∉ J} → Fin q) (M j)) ∧
            ∀ (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (delta : ℝ),
              Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) delta S
                (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
              let grow := ⨆ j : Fin N, S.map
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j)).toLinearMap
              Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
                  (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  intro k A Cross Y K B
  refine (exists_five_region_physical_buffered_targets L q a b ell eta w epsilon
    hbuffer hw hepsilon hq hell hab hbL Φ h0 h1).elim fun t h1 ↦
    ⟨t, h1.elim fun e h2 ↦ ⟨e, h2.elim fun E0 h3 ↦ ⟨E0, h3.elim fun x h4 ↦
      ⟨x, h4.elim fun z h5 ↦ ⟨z, h5.elim fun hO h6 ↦ ⟨hO, h6.elim fun hC h7 ↦
        ⟨hC, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2.1,
          h7.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.1,
          h7.2.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.2.1,
          h7.2.2.2.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩⟩⟩⟩⟩⟩⟩
  have ht : 21 ≤ t := h7.2.1
  have hcut : 19 + eta ≤ t := h7.2.2.1
  have hE04 : E0 ≤ 4 := h7.2.2.2.2.2.2.2.2.2.2.2.1
  have hnorm : ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) := h7.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htargets := h7.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro lower higher J beta tau U Phi Tm D Delta
  have heigen (j : Fin L → Fin q) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
          (B t e K) (hC.eigenvectorBasis j) =
        (hC.eigenvalues j : ℂ) • hC.eigenvectorBasis j :=
    hC.toEuclideanCLM_eigenvectorBasis j
  refine ⟨htargets.1, htargets.2.1, htargets.2.2, ?_⟩
  have hdegree : 1 ≤ ell ^ 2 := by
    rw [pow_two]
    simpa only [Nat.one_mul] using Nat.mul_le_mul hell hell
  have hfam :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q a b ell (ell ^ 2) hell hq hdegree hab hbL Φ e t J
  refine hfam.elim fun N hN1 ↦ ⟨N, hN1.elim fun W hW ↦ ⟨W, ?_, ?_⟩⟩
  · simpa only [J, D, Finset.sdiff_self, Finset.card_empty, Nat.mul_zero, Nat.zero_add,
      pow_zero, mul_one] using hW.1
  · have hcheb :=
      exists_chebyshev_nested_viability_of_polynomial_family
        (B t e K) hC hC.eigenvectorBasis hC.eigenvalues heigen W Tm
        (fun Q hQ ↦ (hW.2 Q hQ).imp fun M hM ↦ by
          -- The two tensor coordinates agree after reducible unfolding only.
          have hconj := hM.2
          with_reducible exact hconj)
        (E0 + eta - 2 * w) (E0 + eta - w) (3 * t + 4 * (ell : ℝ))
        (by linarith only [hw])
        (by linarith only [hE04, hcut, ht, (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell), hw, hbuffer])
        hnorm
    refine hcheb.elim fun p hp ↦ ⟨p, hp.1, hp.2.1, hp.2.2.elim fun M hM ↦ ⟨M, hM.1, ?_⟩⟩
    simpa only [Delta,
      show (E0 + eta - w) - (E0 + eta - 2 * w) = w by ring] using hM.2

end TNLean.MPS.AreaLaw

end PhysicalLowEnergyFamily

section LowEnergyRegionalFamily

/-!
## Low-energy improving families on a region containing the five-region core

The actual clipped polynomial family on a five-region core extends to a
larger prescribed region. At most `2 * ell` additional sites are absorbed
in the count `(q * ell ^ 2) ^ (22 * ell)`. The same clipped Hamiltonian
supplies both physical spectral comparisons and the improving family,
chosen before every viable subspace. This supports ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.

**Scope restriction (five-region buffers):** The core geometry and the
strict spectral buffer `3 * w < eta` are explicit. This is an auxiliary
regional result, not the low-density bootstrap or the unrestricted source
theorem. See `docs/paper-gaps/alvv16_low_energy_family_buffers.tex`.

**Local fix (closed cutoffs and filter sign):** All spectral cutoffs are
closed, and the filter estimates concern the absolute value of the
Chebyshev polynomial. See
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator
  ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- One physically constructed three-bulk truncation has buffered nested
low-energy targets and one common operator family containing the actual
Chebyshev filter. Regional minima, ground data, spectral bases, polynomial,
tensor factors and both one-sided spectral comparisons are derived from
the original supported positive contractions. They precede every viable
subspace. ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.
This five-region statement retains its buffers and explicit filter error;
it is not the low-density bootstrap or the unrestricted source theorem. -/
theorem exists_five_region_low_energy_family_on_larger_region
    (L q a b ell : ℕ) (Jtarget : Finset (Fin L)) (eta w epsilon : ℝ)
    (hbuffer : 3 * w < eta) (hw : 0 < w) (hepsilon : 0 < epsilon)
    (hq : 2 ≤ q) (hell : 1 ≤ ell)
    (hab : a + 2 * ell ≤ b) (hbL : b + 2 * ell ≤ L - 1)
    (hsub : interval L (a + ell) (b + ell + 1) ⊆ Jtarget)
    (hcollar : (Jtarget \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let Cross : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ Cross, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let B : ℝ → (Fin 5 → ℝ) → Finset (Fin 5) →
        Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun t e T ↦
      (∑ j, ((if j ∈ T then
        cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
          (e j : ℂ) • 1)) + Y
    ∃ (t : ℝ) (e : Fin 5 → ℝ) (E0 : ℝ) (z : (Fin L → Fin q) → ℂ)
      (hO : (B t e ∅).IsHermitian) (hC : (B t e K).IsHermitian),
      t = 21 + eta + 8 * Real.log
        ((288 * Real.exp (11 / 8)) / min 1 (epsilon * w ^ 2 / (2 * (6 + eta)))) ∧
      21 ≤ t ∧ 19 + eta ≤ t ∧
      B t e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B t e ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B t e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
      let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - 2 * w)
      let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - w)
      let J := Jtarget
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let D := (q * ell ^ 2) ^ (22 * ell)
      let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
        Real.sqrt (w / (3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
      lower ≤ higher ∧
      Submodule.IsCloseTo epsilon
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
      Submodule.IsCloseTo epsilon lower
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
      ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ), N ≤ D ^ 2 ∧
        ∀ (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (delta : ℝ),
          Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) delta S
            (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ j : Fin N, S.map
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j)).toLinearMap
          Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
              (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  intro k A Cross Y K B
  refine (exists_five_region_physical_low_energy_filter_family L q a b ell eta w epsilon
    hbuffer hw hepsilon hq hell hab hbL Φ h0 h1).elim fun t h1 ↦
    ⟨t, h1.elim fun e h2 ↦ ⟨e, h2.elim fun E0 h3 ↦ ⟨E0, h3.elim fun _x h4 ↦
      h4.elim fun z h5 ↦ ⟨z, h5.elim fun hO h6 ↦ ⟨hO, h6.elim fun hC h7 ↦
        ⟨hC, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.1,
          h7.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.2.1,
          h7.2.2.2.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩⟩⟩⟩⟩⟩
  have ht : 21 ≤ t := h7.2.1
  have hcut : 19 + eta ≤ t := h7.2.2.1
  have hE04 : E0 ≤ 4 := h7.2.2.2.2.2.2.2.2.2.2.2.1
  have hnorm : ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) := h7.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htargets := h7.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro lower higher J beta tau U Phi Tm D Delta
  refine ⟨htargets.1, htargets.2.1, htargets.2.2.1, ?_⟩
  have hdegree : 1 ≤ ell ^ 2 := one_le_pow₀ hell
  have hfam :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q a b ell (ell ^ 2) hell hq hdegree hab hbL Φ e t J
  refine hfam.elim fun N hN1 ↦ ⟨N, hN1.elim fun W hW ↦ ⟨W, ?_, ?_⟩⟩
  · let J0 := interval L (a + ell) (b + ell + 1)
    let D0 := (q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))
    have hNraw : N ≤ D0 ^ 2 * q ^ (2 * (J0 \ J).card + 2 * (J \ J0).card) := hW.1
    have hdiff : J0 \ J = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    have hN' : N ≤ D0 ^ 2 * q ^ (2 * (J \ J0).card) := by
      simpa only [hdiff, Finset.card_empty, Nat.mul_zero, Nat.zero_add] using hNraw
    exact hN'.trans (Nat.collar_card_le_square_at_square_degree
      q ell (J \ J0).card (D0 ^ 2) hq hell hcollar le_rfl)
  · have hcheb :=
      exists_chebyshev_nested_viability_of_polynomial_family
        (B t e K) hC hC.eigenvectorBasis hC.eigenvalues
        (fun j ↦ hC.toEuclideanCLM_eigenvectorBasis j) W Tm
        (fun Q hQ ↦ (hW.2 Q hQ).imp fun M hM ↦ hM.2)
        (E0 + eta - 2 * w) (E0 + eta - w) (3 * t + 4 * (ell : ℝ))
        (by linarith only [hw])
        (by linarith only [hE04, hcut, ht, (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell),
          hw, hbuffer]) hnorm
    exact hcheb.elim fun _p hp ↦ hp.2.2.elim fun _M hM ↦ by
      simpa only [Delta,
        show (E0 + eta - w) - (E0 + eta - 2 * w) = w by ring] using hM.2

end TNLean.MPS.AreaLaw

end LowEnergyRegionalFamily

section LowEnergyIntervalFamily

/-!
## Low-energy improving families on prescribed intervals

Inward effective cuts and the actual regional polynomial family treat long
intervals, including intervals at either endpoint. Configuration matrix
units treat short intervals. The family is chosen before all viable
subspaces; the improving-target tradeoff and original-window comparison
losses remain separate. These results support ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041.

The finite-length statement uses `L ≥ 2` and local dimension `q ≥ 2`.
The low-density bootstrap, sampled-tree construction and efficient central
tensor representation are separate.

**Scope restriction (finite chain and local dimension):** The source-scale
substitution is stated for `L ≥ 2` and `q ≥ 2`, at a fixed positive upper
bandwidth. The explicit capped count and both original-window comparison
losses are retained; see `docs/paper-gaps/alvv16_low_energy_family_buffers.tex`.

**Local fix (closed cutoffs and filter sign):** All spectral cutoffs are
closed. The long-interval branch uses absolute-value Chebyshev estimates,
without asserting positivity of the unsquared polynomial. See
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
-/

open ManyBody (card_interval_le interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator
  ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- The existing configuration matrix units improve between any nested target
pair on a short region, with a strict positive tradeoff. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041. -/
private theorem exists_strict_short_low_energy_pair_family
    (L q ell : ℕ) (J : Finset (Fin L)) (hq : 2 ≤ q) (hell : 1 ≤ ell)
    (hJ : J.card ≤ 4 * ell)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] :
    let E := EuclideanSpace ℂ (J → Fin q)
    let D := (q * ell ^ 2) ^ (22 * ell)
    ∃ (A : Fin (D ^ 2) → E →L[ℂ] E) (Delta : ℝ),
      0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
      ∀ (Thi Tlo : Submodule ℂ (E ⊗[ℂ] F)), Tlo ≤ Thi →
      ∀ (S : Submodule ℂ E) (delta : ℝ),
      Submodule.IsViable delta S Thi → delta < 1 →
      let grow := ⨆ j, S.map (A j).toLinearMap
      Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta / (1 - delta) ^ 2) grow Tlo := by
  classical
  intro E D
  obtain ⟨A, hA⟩ := exists_short_actual_region_spanning_family (F := F)
    L q ell J hq hell hJ
  have hD : 0 < (D : ℝ) := by
    have hnat : 0 < D := by dsimp only [D]; positivity
    exact_mod_cast hnat
  let Delta := 1 / (200000 * (D : ℝ) ^ 12)
  have hDelta : 0 < Delta := by dsimp only [Delta]; positivity
  have hbudget : (D : ℝ) ^ 12 * Delta < 1 / 100000 := by
    have heq : (D : ℝ) ^ 12 * Delta = 1 / 200000 := by
      dsimp only [Delta]
      field_simp
    rw [heq]
    norm_num
  refine ⟨A, Delta, hDelta, hbudget, ?_⟩
  intro Thi Tlo hsub S delta hS hdelta grow
  constructor
  · refine (Submodule.finrank_iSup_le_sum _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (D ^ 2), Module.finrank ℂ S :=
        Finset.sum_le_sum fun j _ ↦ Submodule.finrank_map_le (A j).toLinearMap S
      _ = D ^ 2 * Module.finrank ℂ S := by simp
  · by_cases hThi : Thi = ⊥
    · have hTlo : Tlo = ⊥ := le_bot_iff.mp (hsub.trans_eq hThi)
      rw [hTlo, Submodule.IsViable, Submodule.isCloseTo_iff]
      rintro t rfl
      simp
    · obtain ⟨htop, _hzero⟩ := hA delta S Thi hS hdelta hThi
      change Submodule.IsViable (Delta / (1 - delta) ^ 2)
        (⨆ j, S.map (A j).toLinearMap) Tlo
      rw [htop]
      exact Submodule.isViable_top _ (div_nonneg hDelta.le (sq_nonneg _)) Tlo


/-- An actual low-energy improving family exists on every prescribed chain
interval. One constant at fixed density bandwidth precedes the chain,
coefficient, local dimension and Hamiltonian. The cap is absorbed in the
explicit source-scale count, and the strict tradeoff concerns the improving
target pair with comparison error `1/400` (which in particular implies the
source's `1/200` closeness). ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041. The length convention is `L ≥ 2`; efficient central tensor
representations, the low-density bootstrap and sampled tree are separate. -/
theorem exists_physical_low_energy_interval_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ Aconst : ℝ, 1 ≤ Aconst ∧ 21 ≤ Aconst ∧
      ∀ (L q : ℕ) (mu eta : ℝ), 2 ≤ L → 2 ≤ q → 0 < mu →
      2 * mu / Real.log (L : ℝ) ≤ eta → eta ≤ etaLD →
      let w := mu / (3 * Real.log (L : ℝ))
      let g := min w 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈Aconst * u ^ 2 / g⌉₊
      let D := (q * ell ^ 2) ^ (22 * ell)
      let Kcount := 22 * (Aconst + 1) * (6 + 2 * Real.log (Aconst + 1))
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤ 3 * Kcount * max 1 (etaLD / 6) *
        (Real.log (L : ℝ) / mu) *
        (1 + Real.log (q : ℝ) + max (Real.log (3 * Real.log (L : ℝ) / mu)) 0) ^ 3 ∧
      ∀ (p r : ℕ), p ≤ r → r ≤ L →
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      ∀ (Φ : ManyBody.BondInteraction L q)
        (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let H := Φ.hamiltonian
      ∃ (s E0 : ℝ) (C : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
        (hC : C.IsHermitian) (z : (Fin L → Fin q) → ℂ),
        C = H - (s : ℂ) • 1 ∧ star z ⬝ᵥ z = 1 ∧ C *ᵥ z = (E0 : ℂ) • z ∧
        (C - (E0 : ℂ) • 1).PosSemidef ∧
        let Gup := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta)
        let Glo := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta - 3 * w)
        ∃ (Tlo Thi : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ)
          (F : Fin (D ^ 2) → EuclideanSpace ℂ (J → Fin q) →L[ℂ]
            EuclideanSpace ℂ (J → Fin q)),
          Tlo ≤ Thi ∧ Submodule.IsCloseTo (1 / 400) Gup Thi ∧
          Submodule.IsCloseTo (1 / 400) Tlo Glo ∧
          0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
          ∀ (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (delta : ℝ),
            Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) delta S
              (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
            let grow := ⨆ j, S.map (F j).toLinearMap
            Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
              Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
                (Delta / (1 - delta) ^ 2) grow (Tlo.map Tm.toLinearEquiv.toLinearMap)
 := by
  obtain ⟨Aconst, hA, hA21, hcounts, hscalar⟩ :=
    Real.exists_low_energy_joint_scalar_parameters etaLD hLD
  refine ⟨Aconst, hA, hA21, ?_⟩
  intro L q mu eta hL hq hmu hetaLower hetaUpper w g u ell D Kcount
  have hlogL : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hw : 0 < w := div_pos hmu (by positivity)
  have hband : 6 * w ≤ eta := by
    have heq : 6 * w = 2 * mu / Real.log (L : ℝ) := by
      dsimp only [w]
      field_simp
      ring
    exact heq.trans_le hetaLower
  have hbuffer : 3 * w < eta := by linarith only [hband, hw]
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  obtain ⟨hell, hlogD⟩ := hcounts q g hq hg hg1
  change 21 ≤ ell at hell
  have hK : 0 ≤ Kcount := by
    have hlogA : 0 ≤ Real.log (Aconst + 1) := Real.log_nonneg (by linarith only [hA])
    dsimp only [Kcount]
    positivity
  refine ⟨hell, Real.low_energy_count_le_source_scale L q mu etaLD Kcount (D : ℝ)
    hL (by omega) hmu hK (hband.trans hetaUpper) hlogD, ?_⟩
  intro p r hpr hrL J beta tau U Phi Tm Φ h0 h1 H
  have hell1 : 1 ≤ ell := by omega
  classical
  by_cases hshort : r - p ≤ 4 * ell
  · let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    have hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    obtain ⟨E0, z, hz, hzunit, hE0low⟩ := exists_unit_eigenvector_minEigenvalue hH
    refine ⟨0, E0, H, hH, z, by simp, hzunit, hz, hE0low, ?_⟩
    intro Gup Glo
    obtain ⟨F, Delta, hDelta, hbudget, hpair⟩ :=
      exists_strict_short_low_energy_pair_family
        (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) L q ell J hq hell1
          ((card_interval_le (L := L) p r).trans hshort)
    have hsub : Glo ≤ Gup := Submodule.span_mono
      (Set.image_mono (fun j hj ↦ hj.trans
        (show E0 + eta - 3 * w ≤ E0 + eta by linarith only [hw])))
    have hrefl (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) :
        Submodule.IsCloseTo (1 / 400 : ℝ) T T := by
      apply Submodule.isCloseTo_iff.mpr
      intro v hv
      rw [T.starProjection_eq_self_iff.mpr hv]
      nlinarith only [sq_nonneg ‖v‖]
    refine ⟨Glo, Gup, Delta, F, hsub, hrefl Gup, hrefl Glo, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    exact hpair _ _ (Submodule.map_mono hsub) S delta hS hdelta
  · let a := max p ell - ell
    let b := min r (L - ell) - ell - 1
    have hcuts := inward_effective_cuts L ell p r hell1 hpr hrL (Nat.lt_of_not_ge hshort)
    have hab : a + 2 * ell ≤ b := hcuts.2.2.1
    have hbL : b + 2 * ell ≤ L - 1 := hcuts.2.2.2.1
    have hsub : interval L (a + ell) (b + ell + 1) ⊆ J :=
      hcuts.2.2.2.2.2.2.2.2.2.2.2.1
    have hcollar : (J \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell :=
      hcuts.2.2.2.2.2.2.2.2.2.2.2.2
    refine (exists_five_region_low_energy_family_on_larger_region L q a b ell J
      eta w (1 / 400) hbuffer hw (by norm_num) hq hell1 hab hbL hsub hcollar Φ h0 h1).elim
      fun t h1 ↦ h1.elim fun e h2 ↦ h2.elim fun E0 h3 ↦ h3.elim fun z h4 ↦
        h4.elim fun hO h5 ↦ h5.elim fun hC h6 ↦ ?_
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let Areg : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let Cross : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := ∑ i ∈ Cross, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let B : Finset (Fin 5) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun T ↦
      (∑ j, ((if j ∈ T then cfc (fun r : ℝ ↦ min r (e j + t)) (Areg j)
        else Areg j) - (e j : ℂ) • 1)) + Y
    change (B ∅).IsHermitian at hO
    change (B K).IsHermitian at hC
    refine ⟨∑ j, e j, E0, B ∅, hO, z, h6.2.2.2.1, h6.2.2.2.2.1,
      h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, ?_⟩
    intro Gup Glo
    have hfamily := h6.2.2.2.2.2.2.2.2.2.2
    let Tlo := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta - 2 * w)
    let Thi := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta - w)
    let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
      Real.sqrt (w / (3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
    have hsc := hscalar q eta w E0 t hq hw hbuffer hetaUpper
      h6.1 h6.2.2.1 h6.2.2.2.2.2.2.2.1 h6.2.2.2.2.2.2.2.2.1
    refine hfamily.2.2.2.elim fun N hN1 ↦ hN1.elim fun W hW ↦ ?_
    let CW := fun i : Fin N ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := J → Fin q) (W i)
    refine (Submodule.exists_clm_family_extension_of_card_le
      (by simpa only [Fintype.card_fin] using hW.1) CW).elim fun _f hf ↦
      hf.elim fun F hF ↦ ⟨Tlo, Thi, Delta, F, hfamily.1, hfamily.2.1, hfamily.2.2.1,
        hsc.2.2.2.1, hsc.2.2.2.2.2, ?_⟩
    intro S delta hS hdelta grow
    have himp := hW.2 S delta hS hdelta
    rw [show grow = ⨆ i : Fin N, S.map (CW i).toLinearMap from hF.2.2 S]
    exact ⟨himp.1.trans (Nat.mul_le_mul_right (Module.finrank ℂ S) hW.1), himp.2⟩

/-- The same prescribed-interval family also improves viability between
the original spectral windows. Both physical comparison losses use error
`1/400`, so the composed original-window viability error is strictly below
`1/100` whenever `delta ≤ 1/4`. ALVV, arXiv:1602.08828v2, Theorem
`t:aisgapless`, lines 1027–1041, and Lemma `l:close`, lines 484–489. The
improving-target tradeoff is not identified with the final original-window
viability error. -/
theorem exists_physical_original_low_energy_interval_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ Aconst : ℝ, 1 ≤ Aconst ∧ 21 ≤ Aconst ∧
      ∀ (L q : ℕ) (mu eta : ℝ), 2 ≤ L → 2 ≤ q → 0 < mu →
      2 * mu / Real.log (L : ℝ) ≤ eta → eta ≤ etaLD →
      let w := mu / (3 * Real.log (L : ℝ))
      let g := min w 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈Aconst * u ^ 2 / g⌉₊
      let D := (q * ell ^ 2) ^ (22 * ell)
      let Kcount := 22 * (Aconst + 1) * (6 + 2 * Real.log (Aconst + 1))
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤ 3 * Kcount * max 1 (etaLD / 6) *
        (Real.log (L : ℝ) / mu) *
        (1 + Real.log (q : ℝ) + max (Real.log (3 * Real.log (L : ℝ) / mu)) 0) ^ 3 ∧
      ∀ (p r : ℕ), p ≤ r → r ≤ L →
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      ∀ (Φ : ManyBody.BondInteraction L q)
        (_h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1),
      let H := Φ.hamiltonian
      ∃ (s E0 : ℝ) (C : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
        (hC : C.IsHermitian) (z : (Fin L → Fin q) → ℂ),
        C = H - (s : ℂ) • 1 ∧ star z ⬝ᵥ z = 1 ∧ C *ᵥ z = (E0 : ℂ) • z ∧
        (C - (E0 : ℂ) • 1).PosSemidef ∧
        let Gup := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta)
        let Glo := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta - 3 * w)
        ∃ (Tlo Thi : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ)
          (F : Fin (D ^ 2) → EuclideanSpace ℂ (J → Fin q) →L[ℂ]
            EuclideanSpace ℂ (J → Fin q)),
          Tlo ≤ Thi ∧ Submodule.IsCloseTo (1 / 400) Gup Thi ∧
          Submodule.IsCloseTo (1 / 400) Tlo Glo ∧
          0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
          (∀ (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (delta : ℝ),
            Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) delta S
              (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
            let grow := ⨆ j, S.map (F j).toLinearMap
            Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
              Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
                (Delta / (1 - delta) ^ 2) grow (Tlo.map Tm.toLinearEquiv.toLinearMap)) ∧
          ∀ (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (delta : ℝ),
            0 ≤ delta → 2 * (delta + 1 / 400) < 1 →
            Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) delta S
              (Gup.map Tm.toLinearEquiv.toLinearMap) →
            let grow := ⨆ j, S.map (F j).toLinearMap
            Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
              Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
                (2 * (Delta / (1 - 2 * (delta + 1 / 400)) ^ 2 + 1 / 400)) grow
                (Glo.map Tm.toLinearEquiv.toLinearMap) ∧
              (delta ≤ 1 / 4 →
                2 * (Delta / (1 - 2 * (delta + 1 / 400)) ^ 2 + 1 / 400) < 1 / 100 ∧
                Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (1 / 100) grow
                  (Glo.map Tm.toLinearEquiv.toLinearMap))
 := by
  refine (exists_physical_low_energy_interval_family etaLD hLD).elim fun Aconst hA0 ↦
    ⟨Aconst, hA0.1, hA0.2.1, ?_⟩
  intro L q mu eta hL hq hmu hetaLower hetaUpper w g u ell D Kcount
  have hall := hA0.2.2 L q mu eta hL hq hmu hetaLower hetaUpper
  refine ⟨hall.1, hall.2.1, ?_⟩
  intro p r hpr hrL J beta tau U Phi Tm Φ h0 h1 H
  refine (hall.2.2 p r hpr hrL Φ h0 h1).elim fun s hs ↦
    ⟨s, hs.elim fun E0 hE0 ↦ ⟨E0, hE0.elim fun C hC0 ↦ ⟨C, hC0.elim fun hC hC1 ↦
      ⟨hC, hC1.elim fun z hz ↦ ⟨z, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, ?_⟩⟩⟩⟩⟩
  intro Gup Glo
  refine hz.2.2.2.2.elim fun Tlo h1 ↦ ⟨Tlo, h1.elim fun Thi h2 ↦
    ⟨Thi, h2.elim fun Delta h3 ↦ ⟨Delta, h3.elim fun F hF ↦
      ⟨F, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2, ?_⟩⟩⟩⟩
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have hbase : 1 ≤ q * ell ^ 2 := by
      have hell1 : 1 ≤ ell := le_trans (by decide : 1 ≤ 21) hall.1
      have hsq : 1 ≤ ell ^ 2 := one_le_pow₀ hell1
      nlinarith only [Nat.mul_le_mul_left q hsq, hq]
    exact_mod_cast Nat.one_le_pow _ _ hbase
  have hDeltaLt : Delta < 1 / 100000 :=
    (by nlinarith only [one_le_pow₀ hD1 (n := 12), hF.2.2.2.1] :
      Delta ≤ (D : ℝ) ^ 12 * Delta).trans_lt hF.2.2.2.2.1
  intro S delta hdelta hstartBudget hS grow
  have hstart : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
      (2 * (delta + 1 / 400)) S (Thi.map Tm.toLinearEquiv.toLinearMap) :=
    Submodule.IsCloseTo.trans hS ((Submodule.isCloseTo_map_iff Tm).mpr hF.2.1) hdelta
  have hraw := hF.2.2.2.2.2 S (2 * (delta + 1 / 400)) hstart hstartBudget
  have hviable : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q))
      (2 * (Delta / (1 - 2 * (delta + 1 / 400)) ^ 2 + 1 / 400)) grow
      (Glo.map Tm.toLinearEquiv.toLinearMap) :=
    Submodule.IsCloseTo.trans hraw.2 ((Submodule.isCloseTo_map_iff Tm).mpr hF.2.2.1)
      (div_nonneg hF.2.2.2.1.le (sq_nonneg _))
  refine ⟨hraw.1, hviable, fun hdelta4 ↦ ?_⟩
  have herr := Real.low_energy_original_window_error_lt hDeltaLt hdelta4
  exact ⟨herr, hviable.of_le herr.le⟩

end TNLean.MPS.AreaLaw

end LowEnergyIntervalFamily
