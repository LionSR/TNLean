/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.DyadicRegionalLowDensityWordFamily
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates

/-!
# Regional improving families at a fixed low-density bandwidth

A constant depending only on the fixed bandwidth determines one window
scale and one polynomial degree. The same physical clipping, polynomial
family and count envelope satisfy both original-window comparisons and
the count-suppression inequality. The numerical count base may exceed the
local dimension; the physical Hamiltonian and local spaces are unchanged.

This is the buffered five-region construction supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.
Assumption (LD), lines 281–284, declares the bandwidth fixed. Dependence
on that fixed bandwidth is retained explicitly in the chosen constant.
This is not the subsequent low-density minimal-dimension argument.

**Scope restriction (interior windows):** The stated five-region geometry
is retained. The buffer `3*w ≤ eta` matches the nonnegativity of the lower
cutoff `eta - 3*w`. Boundary and short intervals remain separate;
see `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_fixed_bandwidth_five_region_canonical_low_energy_family`: one original
  spectral normalization for changing truncation scales.
* `TNLean.MPS.AreaLaw.exists_fixed_bandwidth_five_region_low_energy_family`: physical improving
  families at a fixed low-density bandwidth.
-/

open ManyBody (interval)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

section RegionalLowDensityFamily

open Matrix

private theorem cast_dyadic_zero {m : ℕ} {P : ℕ → ℝ → Prop}
    (h : P (m * 2 ^ 0) ((1 / 200 : ℝ) / 2 ^ (4 * 0))) : P m (1 / 200) := by
  simpa only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, pow_zero, div_one] using h

private theorem replace_tail10_insert2 {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ Q₁ Q₂ R₁ R₂ : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₁)
    (k : P₄ → P₅ → P₆ → P₇ → R₁ → Q₁ ∧ Q₂ ∧ R₂) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ Q₁ ∧ Q₂ ∧ P₁₀ ∧ R₂ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, r1⟩ := h
  let ⟨q1, q2, r2⟩ := k h4 h5 h6 h7 r1
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, q1, q2, h10, r2⟩

private theorem map_mid2_tail4 {P₁ P₂ P₃ P₄ R Q₂ Q₃ : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ R) (f₂ : P₂ → Q₂) (f₃ : P₃ → Q₃) :
    P₁ ∧ Q₂ ∧ Q₃ ∧ P₄ ∧ R :=
  let ⟨h1, h2, h3, h4, hr⟩ := h
  ⟨h1, f₂ h2, f₃ h3, h4, hr⟩

/-- The actual fixed-bandwidth physical filter family on any prescribed
region whose symmetric difference with the native retained interval contains
at most `2*ell` sites. The scalar bounds are chosen before geometry and the
Hamiltonian. The same global clipped polynomial supplies the regional
operators, and its exact collar cost fits the same count envelope used in
the suppression bound. ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041, and Proposition 5.7, lines 1311–1333. -/
theorem exists_fixed_bandwidth_five_region_regional_low_energy_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧
      ∀ (L q m a b : ℕ) (w : ℝ), 2 ≤ q → q ≤ m → 0 < w →
      let g := min w 1
      let u := 1 + Real.log (m : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (m * ell ^ 2) ^ (22 * ell)
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 ∧
      ∀ (_hab : a + 2 * ell ≤ b) (_hbL : b + 2 * ell ≤ L - 1),
      ∀ Jtarget : Finset (Fin L),
      (interval L (a + ell) (b + ell + 1) \ Jtarget).card +
        (Jtarget \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell →
      ∀ (Φ : ManyBody.BondInteraction L q),
      (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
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
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ)
      (hO : (B (ell : ℝ) e ∅).IsHermitian) (hC : (B (ell : ℝ) e K).IsHermitian),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B (ell : ℝ) e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B (ell : ℝ) e ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B (ell : ℝ) e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B (ell : ℝ) e K‖ ≤ 7 * (ell : ℝ) ∧
      let J := Jtarget
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      ∃ (N : ℕ) (W : Fin N → Matrix (ManyBody.RegionConfig beta J)
          (ManyBody.RegionConfig beta J) ℂ), N ≤ D ^ 2 ∧
        ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
      let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - 2 * w)
      let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - w)
      let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
        Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
      lower ≤ higher ∧
      Submodule.IsCloseTo (1 / 200)
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
      Submodule.IsCloseTo (1 / 200) lower
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
      (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∃ p : Polynomial ℝ, p.natDegree = ell ^ 2 ∧ p.eval (E0 + eta - 2 * w) = 1 ∧
          ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
              (ManyBody.ComplConfig beta J) ℂ,
            Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                  (Polynomial.aeval (B (ell : ℝ) e K) (p.map (algebraMap ℝ ℂ))) ∘L
                Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
              ∑ j, TensorProduct.mapL
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W j))
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.ComplConfig beta J) (M j)) ∧
            ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J))) (delta : ℝ),
              Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
              let grow := ⨆ j : Fin N, S.map
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (n := ManyBody.RegionConfig beta J) (W j)).toLinearMap
              Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                  (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  refine (exists_fixed_bandwidth_regional_dyadic_low_energy_family etaLD hLD).elim
    fun C hCs ↦ ⟨C, hCs.1, hCs.2.1, ?_⟩
  intro L q m a b w hq hqm hw
  exact cast_dyadic_zero
    (P := fun mi nu ↦
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 ∧
      ∀ (_hab : a + 2 * ell ≤ b) (_hbL : b + 2 * ell ≤ L - 1),
      ∀ Jtarget : Finset (Fin L),
      (interval L (a + ell) (b + ell + 1) \ Jtarget).card +
        (Jtarget \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell →
      ∀ (Φ : ManyBody.BondInteraction L q),
      (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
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
      ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ)
        (hO : (B (ell : ℝ) e ∅).IsHermitian) (hC : (B (ell : ℝ) e K).IsHermitian),
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        B (ell : ℝ) e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
        star z ⬝ᵥ z = 1 ∧ B (ell : ℝ) e ∅ *ᵥ z = (E0 : ℂ) • z ∧
        (B (ell : ℝ) e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
        ‖B (ell : ℝ) e K‖ ≤ 7 * (ell : ℝ) ∧
        let J := Jtarget
        let beta := fun _ : Fin L ↦ Fin q
        let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
        let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
        let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
          (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
        let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
          (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
          (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
        ∃ (N : ℕ) (W : Fin N → Matrix (ManyBody.RegionConfig beta J)
            (ManyBody.RegionConfig beta J) ℂ), N ≤ D ^ 2 ∧
          ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
        let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
          (E0 + eta - 2 * w)
        let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
          (E0 + eta - w)
        let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
          Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
        lower ≤ higher ∧
        Submodule.IsCloseTo nu
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
        Submodule.IsCloseTo nu lower
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
        (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
          ∃ p : Polynomial ℝ, p.natDegree = ell ^ 2 ∧ p.eval (E0 + eta - 2 * w) = 1 ∧
            ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
                (ManyBody.ComplConfig beta J) ℂ,
              Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                    (Polynomial.aeval (B (ell : ℝ) e K) (p.map (algebraMap ℝ ℂ))) ∘L
                  Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
                ∑ j, TensorProduct.mapL
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W j))
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.ComplConfig beta J) (M j)) ∧
              ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J))) (delta : ℝ),
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                  (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                let grow := ⨆ j : Fin N, S.map
                  (Matrix.toEuclideanCLM (𝕜 := ℂ)
                    (n := ManyBody.RegionConfig beta J) (W j)).toLinearMap
                Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                  Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                    (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap))
    (hCs.2.2 L q m a b 0 w hq hqm hw)

end RegionalLowDensityFamily

section FixedBandwidthLowEnergyFamily

/-!
## Physical improving families at a fixed low-density bandwidth

A constant depending only on the fixed bandwidth determines one window
scale and one polynomial degree. The same physical clipping, polynomial
family and count envelope satisfy both original-window comparisons and
the count-suppression inequality. The numerical count base may exceed the
local dimension; the physical Hamiltonian and local spaces are unchanged.

This is the buffered five-region construction supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.
Assumption (LD), lines 281–284, declares the bandwidth fixed. Dependence
on that fixed bandwidth is retained explicitly in the chosen constant.
This is not the subsequent low-density minimal-dimension argument.

**Scope restriction (interior windows):** The stated five-region geometry
is retained. The buffer `3*w ≤ eta` matches the nonnegativity of the lower
cutoff `eta - 3*w`. Boundary and short intervals remain separate;
see `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open Matrix

/-- A common family for the actual clipped physical Hamiltonian at every
buffered cutoff within a fixed bandwidth. All regional energies, ground
data, polynomial decompositions, spectral ceilings and target comparisons
are derived from the original supported positive contractions. The constant
precedes every chain, local dimension, width and Hamiltonian; the family
precedes every buffered cutoff and viable subspace. There is no global
spectral-gap hypothesis. ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041, with the fixed bandwidth of Assumption (LD), lines 281–284. -/
theorem exists_fixed_bandwidth_five_region_low_energy_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧
      ∀ (L q m a b : ℕ) (w : ℝ), 2 ≤ q → q ≤ m → 0 < w →
      let g := min w 1
      let u := 1 + Real.log (m : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (m * ell ^ 2) ^ (22 * ell)
      a + 2 * ell ≤ b → b + 2 * ell ≤ L - 1 →
      ∀ (Φ : ManyBody.BondInteraction L q),
      (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 ∧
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
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ)
      (hO : (B (ell : ℝ) e ∅).IsHermitian) (hC : (B (ell : ℝ) e K).IsHermitian),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B (ell : ℝ) e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B (ell : ℝ) e ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B (ell : ℝ) e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B (ell : ℝ) e K‖ ≤ 7 * (ell : ℝ) ∧
      let J := interval L (a + ell) (b + ell + 1)
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      ∃ (N : ℕ) (W : Fin N → Matrix (ManyBody.RegionConfig beta J)
          (ManyBody.RegionConfig beta J) ℂ), N ≤ D ^ 2 ∧
        ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
      let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - 2 * w)
      let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - w)
      let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
        Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
      lower ≤ higher ∧
      Submodule.IsCloseTo (1 / 200)
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
      Submodule.IsCloseTo (1 / 200) lower
        (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
      (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∃ p : Polynomial ℝ, p.natDegree = ell ^ 2 ∧ p.eval (E0 + eta - 2 * w) = 1 ∧
          ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
              (ManyBody.ComplConfig beta J) ℂ,
            Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                  (Polynomial.aeval (B (ell : ℝ) e K) (p.map (algebraMap ℝ ℂ))) ∘L
                Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
              ∑ j, TensorProduct.mapL
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W j))
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.ComplConfig beta J) (M j)) ∧
            ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J))) (delta : ℝ),
              Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
              let grow := ⨆ j : Fin N, S.map
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (n := ManyBody.RegionConfig beta J) (W j)).toLinearMap
              Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                  (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  refine (exists_fixed_bandwidth_five_region_regional_low_energy_family etaLD hLD).elim
    fun C hCs ↦ ⟨C, hCs.1, hCs.2.1, ?_⟩
  intro L q m a b w hq hqm hw g u ell D hab hbL Φ h0 h1
  have hreg := hCs.2.2 L q m a b w hq hqm hw
  have hcollar :
      (interval L (a + ell) (b + ell + 1) \ interval L (a + ell) (b + ell + 1)).card +
        (interval L (a + ell) (b + ell + 1) \ interval L (a + ell) (b + ell + 1)).card ≤
          2 * ell := by simp
  exact ⟨hreg.1, hreg.2.1, hreg.2.2 hab hbL
    (interval L (a + ell) (b + ell + 1)) hcollar Φ h0 h1⟩

end FixedBandwidthLowEnergyFamily

section CanonicalLowDensityFamily

/-!
## One original spectral normalization for changing truncation scales

The regional ground-energy shifts in the physical filter construction may
change with the window length. Every original target is identified here
with the canonical low-energy space of the raw Hamiltonian, based at its
actual minimum eigenvalue. Thus the original spectral targets do not depend
on the selected regional shifts or clipping scale. The same physical family,
actual polynomial and tensor decomposition are retained.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines
1027–1041, and Proposition `prop:albootstrap-ld`, lines 1112–1128.
The minimum is derived from the constructed normalized ground vector and
positive-semidefinite lower bound. No gap or simple-spectrum assumption is
made.

**Scope restriction (interior windows):** The fixed-bandwidth and interior
five-region scope is unchanged. The buffer `3*w ≤ eta` is explicit;
see `docs/paper-gaps/alvv16_low_energy_family_scope.tex`. Extension to a
fixed arbitrary physical interval as the scale grows remains separate.
-/

open Matrix

/-- The actual physical low-energy family in one canonical raw-Hamiltonian
normalization. The constant precedes the physical data; the middle family
precedes every cutoff and viable subspace. All original spectral targets
use the raw Hamiltonian's canonical eigenbasis and minimum, independently
of the regional shifts and clipping scale. The literal polynomial and tensor
decomposition from the fixed-bandwidth construction are retained.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041, and
Proposition `prop:albootstrap-ld`, lines 1112–1128. -/
theorem exists_fixed_bandwidth_five_region_canonical_low_energy_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧
      ∀ (L q m a b : ℕ) (w : ℝ) (hq : 2 ≤ q), q ≤ m → 0 < w →
      let g := min w 1
      let u := 1 + Real.log (m : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (m * ell ^ 2) ^ (22 * ell)
      a + 2 * ell ≤ b → b + 2 * ell ≤ L - 1 →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      21 ≤ ell ∧
      Real.log (D : ℝ) ≤ 22 * (C + 1) * (6 + 2 * Real.log (C + 1)) / g * u ^ 3 ∧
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
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ)
      (hO : (B (ell : ℝ) e ∅).IsHermitian) (hC : (B (ell : ℝ) e K).IsHermitian),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B (ell : ℝ) e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B (ell : ℝ) e ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B (ell : ℝ) e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      minEigenvalue hRaw = E0 + ∑ j, e j ∧
      (∀ c : ℝ,
        Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + c) =
          Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + c)) ∧
      ‖B (ell : ℝ) e K‖ ≤ 7 * (ell : ℝ) ∧
      let J := interval L (a + ell) (b + ell + 1)
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      ∃ (N : ℕ) (W : Fin N → Matrix (ManyBody.RegionConfig beta J)
          (ManyBody.RegionConfig beta J) ℂ), N ≤ D ^ 2 ∧
        ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
      let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - 2 * w)
      let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
        (E0 + eta - w)
      let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
        Real.sqrt (w / (7 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
      lower ≤ higher ∧
      Submodule.IsCloseTo (1 / 200)
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + eta)) higher ∧
      Submodule.IsCloseTo (1 / 200) lower
        (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
          (minEigenvalue hRaw + eta - 3 * w)) ∧
      (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∃ p : Polynomial ℝ, p.natDegree = ell ^ 2 ∧ p.eval (E0 + eta - 2 * w) = 1 ∧
          ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
              (ManyBody.ComplConfig beta J) ℂ,
            Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                  (Polynomial.aeval (B (ell : ℝ) e K) (p.map (algebraMap ℝ ℂ))) ∘L
                Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
              ∑ j, TensorProduct.mapL
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W j))
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.ComplConfig beta J) (M j)) ∧
            ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J))) (delta : ℝ),
              Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
              let grow := ⨆ j : Fin N, S.map
                (Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (n := ManyBody.RegionConfig beta J) (W j)).toLinearMap
              Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                  (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  refine (exists_fixed_bandwidth_five_region_low_energy_family etaLD hLD).elim
    fun C hCs ↦ ⟨C, hCs.1, hCs.2.1, ?_⟩
  intro L q m a b w hq hqm hw
  dsimp only
  intro hab hbL Φ h0 h1
  let : Nonempty (Fin L → Fin q) :=
    ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
  have hRaw : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hfm := hCs.2.2 L q m a b w hq hqm hw hab hbL Φ h0 h1
  refine ⟨hfm.1, hfm.2.1, ?_⟩
  exact hfm.2.2.elim fun e hd ↦ hd.elim fun E0 hd ↦ hd.elim fun x hd ↦
    hd.elim fun z hd ↦ hd.elim fun hO hd ↦ hd.elim fun hClip hd ↦
      ⟨e, E0, x, z, hO, hClip,
        replace_tail10_insert2 hd fun hcenter hzunit hz hE0low htargets ↦
          let hmin := hRaw.spectralSpanLE_centered_ground_of_eq hO (∑ j, e j) E0 z
            hcenter hzunit hz hE0low
          ⟨hmin.1, hmin.2, htargets.elim fun N ht ↦ ht.elim fun W ht ↦
            ⟨N, W, ht.1, fun eta hbuffer hetaLD ↦
              let lower := Submodule.spectralSpanLE hClip.eigenvectorBasis hClip.eigenvalues
                (E0 + eta - 2 * w)
              let higher := Submodule.spectralSpanLE hClip.eigenvectorBasis hClip.eigenvalues
                (E0 + eta - w)
              let hidentityLower :=
                (congrArg (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues)
                  (add_sub_assoc E0 eta (3 * w))).trans
                  ((hmin.2 (eta - 3 * w)).trans
                    (congrArg (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues)
                      (add_sub_assoc (minEigenvalue hRaw) eta (3 * w)).symm))
              map_mid2_tail4 (ht.2 eta hbuffer hetaLD)
                (fun hup ↦ Eq.mp (congrArg (fun T ↦ Submodule.IsCloseTo (1 / 200) T higher)
                  (hmin.2 eta)) hup)
                (fun hlo ↦ Eq.mp (congrArg (Submodule.IsCloseTo (1 / 200) lower)
                  hidentityLower) hlo)⟩⟩⟩

end CanonicalLowDensityFamily

end TNLean.MPS.AreaLaw
