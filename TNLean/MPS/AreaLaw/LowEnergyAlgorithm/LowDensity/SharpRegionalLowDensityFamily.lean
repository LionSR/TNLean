/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.IndependentLowDensityBufferedTargets
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpApproximationParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ActualClippedPolynomialFamily
import TNLean.MPS.AreaLaw.Spectral.PolynomialFilterParameters
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityLogDimension
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
import QICLean.Probability.Sampling.ViableSubspaceMinimum
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpRankCount

/-!
# Sharp regional polynomial families under numerical budgets

Under explicit numerical budgets for the clipping threshold, window and degree, one
actual clipped Hamiltonian has a polynomial of the chosen degree with a common
regional tensor decomposition and a recorded gap between its two cutoffs. These
are the constructions behind `TNLean.MPS.AreaLaw.SharpRegionalLowDensityFamily`.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.

**Scope restriction (interior geometry):** The five-region fit and collar bound are
explicit. Boundary and short regions require the subsequent interval argument; see
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Actual sharp low-energy polynomial families on retained regions

An independently chosen real clipping threshold and integer window determine
one actual clipped Hamiltonian. Its polynomial of the exact chosen degree
has a common regional tensor decomposition, whose collar cost fits the
same natural count. An all-cutoff equality identifies the original centered bands with the raw
Hamiltonian's canonical bands before the regional family is returned. Both
comparisons and Chebyshev suppression use the same physical construction.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041, and the sharp low-density approximation conclusion of
Theorem `thm:al-ld`, lines 1096–1105. The fixed bandwidth is explicit;
there is no spectral gap or supplied operator family, rank or residual.

**Scope restriction (interior geometry):** The five-region fit and collar
bound are explicit. Boundary and short regions require the subsequent
interval argument; see `docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Normalized original-band approximations at independent scales

One actual constant-viable regional space is chosen before the requested
accuracy. The independently chosen sharp polynomial family refines that same
space. Two explicit spectral comparisons transfer only the input and output
viability formulas, retaining the actual clipped polynomial construction.
The short-interval alternative uses the original vector and its exact cut
rank. No gap or invariance of an original low-energy band is assumed.

This supports ALVV, arXiv:1602.08828v2, the fixed-cut approximation in
Theorem `thm:al-ld`, lines 1096–1105. The sharper logarithmic rank estimate
and global sequential MPS construction are separate consequences.

**Scope restriction (physical intervals and fixed bandwidth):** The theorem
retains `q ≥ 2` and one coefficient for each fixed bandwidth. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.

## Sharp logarithmic rank for an original low-energy band

The same initial viable space is refined by the actual polynomial family at
independent truncation and window scales. Its actual dimension contributes
exactly one logarithm of the original full-band dimension. The remaining
accuracy dependence has power three quarters of the logarithmic accuracy,
as in ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105.

**Scope restriction (physical intervals and fixed bandwidth):** The theorem
retains `q ≥ 2` and a coefficient for each fixed positive bandwidth. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`. The capped width is
explicit; comparison with the source variable uses its stated range
`0 < v ≤ etaLD`. No original-band gap or invariance is assumed.
-/

section

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct

namespace TNLean.MPS.AreaLaw

open Matrix


/-- Normalize the difference of the two cutoffs before specializing the
operator to its physical clipping formula. This is the nested Chebyshev
composition of ALVV, arXiv:1602.08828v2, lines 1037–1041. -/
theorem exists_nested_polynomial_with_recorded_gap
    {σ m e : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N degree : ℕ} (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ j, TensorProduct.mapL (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W j))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M j)))
    (eta0 eta1 upper gap : ℝ) (hgap : eta1 - eta0 = gap)
    (hsep : eta0 < eta1) (hend : eta1 ≤ upper) (hnorm : ‖B‖ ≤ upper) :
    let lower := Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues eta0
    let higher := Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues eta1
    let Delta := (2 * Real.exp (-2 * (degree : ℝ) * Real.sqrt
      (gap / (upper - eta0)))) ^ 2
    ∃ p : Polynomial ℝ, p.natDegree = degree ∧ p.eval eta0 = 1 ∧
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)
              (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ j, TensorProduct.mapL (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W j))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M j)) ∧
        ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
          Submodule.IsViable (F := EuclideanSpace ℂ e) delta S
            (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
          let grow := ⨆ j : Fin N, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W j)).toLinearMap
          Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EuclideanSpace ℂ e) (Delta / (1 - delta) ^ 2)
              grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  intro lower higher Delta
  have hresult := Matrix.exists_chebyshev_nested_viability_of_polynomial_family
    (degree := degree) B hB hB.eigenvectorBasis hB.eigenvalues
    hB.toEuclideanCLM_eigenvectorBasis W Tm hdecomp eta0 eta1 upper hsep hend hnorm
  rw [hgap] at hresult
  exact hresult

/-- The actual regional polynomial construction under explicit numerical
comparison and filter budgets. This auxiliary constructs every physical and
spectral object from the supported interactions; it assumes no operator family.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041. -/
theorem exists_sharp_regional_family_of_scalar_budgets
    (ell : ℕ) (t etaLD w epsilon g : ℝ)
    (hell : 1 ≤ ell) (hw : 0 < w) (hepsilon : 0 < epsilon) (hgw : g ≤ w)
    (ht0 : 0 ≤ t) (ht : 19 + etaLD ≤ t)
    (hxi1 : (288 * Real.exp (11 / 8)) * Real.exp (-(t - etaLD) / 8) ≤ 1)
    (hsmall : 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
      Real.exp (-(t - etaLD) / 8)) ≤ (epsilon / 100) * w ^ 2)
    (hfilter : ∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
      (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt (g / R))) ^ 2 ≤ epsilon / 8) :
      ∀ (L q m a b : ℕ) (_hq : 2 ≤ q), q ≤ m →
      let D := (m * ell ^ 2) ^ (22 * ell)
      let nu := epsilon / 100
      ∀ (_hab : a + 2 * ell ≤ b) (_hbL : b + 2 * ell ≤ L - 1),
      ∀ Jtarget : Finset (Fin L),
      (interval L (a + ell) (b + ell + 1) \ Jtarget).card +
        (Jtarget \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ _h0 : ∀ i, 0 ≤ Φ.term i, (∀ i, Φ.term i ≤ 1) →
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
        (hO : (B t e ∅).IsHermitian) (hC : (B t e K).IsHermitian),
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        B t e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
        star z ⬝ᵥ z = 1 ∧ B t e ∅ *ᵥ z = (E0 : ℂ) • z ∧
        (B t e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
        ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
        let J := Jtarget
        let beta := fun _ : Fin L ↦ Fin q
        let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
        let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
        let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
          (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
        let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
          (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
          (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
        ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ), N ≤ D ^ 2 ∧
          ∀ eta : ℝ, 6 * w ≤ eta → eta ≤ etaLD →
        let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
          (E0 + eta - 2 * w)
        let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
          (E0 + eta - w)
        let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
          Real.sqrt (w / (3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
        lower ≤ higher ∧
        Submodule.IsCloseTo nu
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
        Submodule.IsCloseTo nu lower
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
        Delta ≤ epsilon / 8 ∧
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
  intro L q m a b hq hqm D nu hab hbL Jtarget hcollar Φ h0 h1 k A Cross Y K B
  obtain ⟨e, E0, x, z, hO, hC, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0, hE04, hnorm, htargets⟩ :=
    exists_five_region_independent_low_energy_targets_of_residual_budget_at_error
      L q a b ell t etaLD w nu ht0 hw (by dsimp only [nu]; positivity)
      ht hxi1 hsmall hq hell hab hbL Φ h0 h1
  change (B t e ∅).IsHermitian at hO
  change (B t e K).IsHermitian at hC
  change ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) at hnorm
  refine ⟨e, E0, x, z, hO, hC, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0, hE04, hnorm, ?_⟩
  intro J beta tau U Phi Tm
  have hdegree : 1 ≤ ell ^ 2 := hell.trans (Nat.le_self_pow (by decide) ell)
  have :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q a b ell (ell ^ 2) hell hq hdegree hab hbL Φ e t J
  obtain ⟨N, W, hNraw, hdecomp⟩ := this
  have hN : N ≤ D ^ 2 := by
    apply hNraw.trans
    simpa only [Nat.mul_add] using
      collar_card_le_square_of_larger_count_base q m ell
        ((interval L (a + ell) (b + ell + 1) \ Jtarget).card +
          (Jtarget \ interval L (a + ell) (b + ell + 1)).card)
        (((q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))) ^ 2)
        hq hqm hell hcollar le_rfl
  refine ⟨N, W, hN, ?_⟩
  intro eta hbuffer hetaLD lower higher Delta
  have := htargets eta hbuffer hetaLD
  obtain ⟨hnest, hupperClose, hlowerClose⟩ := this
  have hupper : E0 + eta - w ≤ 3 * t + 4 * (ell : ℝ) := by
    linarith only [hE04, ht, hetaLD, hw, ht0,
      (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell)]
  have hR : 0 < (3 * t + 4 * (ell : ℝ)) - (E0 + eta - 2 * w) := by
    linarith only [hupper, hw]
  have hRup : (3 * t + 4 * (ell : ℝ)) - (E0 + eta - 2 * w) ≤
      3 * t + 4 * (ell : ℝ) := by linarith only [hE0, hbuffer, hw]
  have hpolynomial := exists_nested_polynomial_with_recorded_gap
    (degree := ell ^ 2) (B t e K) hC W Tm
    (fun Q hQ ↦ (hdecomp Q hQ).imp fun M hM ↦ by
      -- The two tensor coordinates agree after reducible unfolding only.
      have hconj := hM.2
      with_reducible exact hconj)
    (E0 + eta - 2 * w) (E0 + eta - w) (3 * t + 4 * (ell : ℝ)) w
    (by ring) (by linarith only [hw]) hupper hnorm
  refine ⟨hnest, hupperClose, hlowerClose, ?_, hpolynomial⟩
  apply le_trans ?_ (hfilter _ hR hRup)
  have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgw hR.le)
  dsimp only [Delta]
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sq_nonneg (ell : ℝ)) (sub_nonneg.mpr hsqrt)]

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct

namespace TNLean.MPS.AreaLaw

open Matrix

/-- The same actual clipped polynomial gives a retained-region improving
family at the independent sharp scales. The threshold and window precede
the chain and physical terms; the regional family precedes every buffered
cutoff and source subspace. The canonical original-band identity is retained
for every cutoff, alongside the unchanged actual polynomial witnesses.
ALVV, arXiv:1602.08828v2, Theorems `t:aisgapless` and `thm:al-ld`,
lines 1027–1041 and 1096–1105. -/
theorem exists_fixed_bandwidth_sharp_regional_low_energy_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 21 ≤ C ∧
      ∀ w epsilon : ℝ, 0 < w → 0 < epsilon → epsilon ≤ 1 →
      let g := min w 1
      let u := 16 + Real.log (1 / g) + Real.log (1 / epsilon)
      let t := C * u
      ∃ ell : ℕ, 1 ≤ ell ∧
        (ell : ℝ) ≤ 8 / g +
          (7 * C) ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) ∧
      ∀ (L q m a b : ℕ) (hq : 2 ≤ q), q ≤ m →
      let D := (m * ell ^ 2) ^ (22 * ell)
      let nu := epsilon / 100
      ∀ (_hab : a + 2 * ell ≤ b) (_hbL : b + 2 * ell ≤ L - 1),
      ∀ Jtarget : Finset (Fin L),
      (interval L (a + ell) (b + ell + 1) \ Jtarget).card +
        (Jtarget \ interval L (a + ell) (b + ell + 1)).card ≤ 2 * ell →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ h0 : ∀ i, 0 ≤ Φ.term i, (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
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
        (hO : (B t e ∅).IsHermitian) (hC : (B t e K).IsHermitian),
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
        B t e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
        star z ⬝ᵥ z = 1 ∧ B t e ∅ *ᵥ z = (E0 : ℂ) • z ∧
        (B t e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
        ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
        minEigenvalue hRaw = E0 + ∑ j, e j ∧
        (∀ c : ℝ, Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + c) =
          Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
            (minEigenvalue hRaw + c)) ∧
        let J := Jtarget
        let beta := fun _ : Fin L ↦ Fin q
        let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
        let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
        let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
          (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
        let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
          (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
          (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
        ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ), N ≤ D ^ 2 ∧
          ∀ eta : ℝ, 6 * w ≤ eta → eta ≤ etaLD →
        let lower := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
          (E0 + eta - 2 * w)
        let higher := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
          (E0 + eta - w)
        let Delta := (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
          Real.sqrt (w / (3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w))))) ^ 2
        lower ≤ higher ∧
        Submodule.IsCloseTo nu
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) higher ∧
        Submodule.IsCloseTo nu lower
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta - 3 * w)) ∧
        Delta ≤ epsilon / 8 ∧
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
  have := Real.exists_sharp_low_density_scalar_parameters etaLD hLD
  refine this.elim fun C hspec ↦ hspec.elim fun hC hspec ↦ ?_
  have hscalar := hspec
  refine ⟨C, hC, ?_⟩
  intro w epsilon hw hepsilon hepsilon1 g u t
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgw : g ≤ w := min_le_left _ _
  have :=
    hscalar g epsilon hg hg1 hepsilon hepsilon1
  refine this.elim fun ell hspec ↦ hspec.elim fun hell hspec ↦ hspec.elim fun hbound hspec ↦
    hspec.elim fun ht hspec ↦ hspec.elim fun hxi1 hspec ↦ hspec.elim fun hsmallg hspec ↦ ?_
  have hfilter := hspec
  have hsmall : 2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
      Real.exp (-(t - etaLD) / 8)) ≤ (epsilon / 100) * w ^ 2 :=
    hsmallg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hgw 2)
      (by positivity))
  have ht0 : 0 ≤ t := by linarith only [ht, hLD]
  refine ⟨ell, hell, hbound, ?_⟩
  intro L q m a b hq hqm D nu hab hbL Jtarget hcollar Φ h0 h1 config H hRaw
    k A Cross Y K B
  let : Nonempty (Fin L → Fin q) := config
  have hspec :=
    exists_sharp_regional_family_of_scalar_budgets ell t etaLD w epsilon g
      hell hw hepsilon hgw ht0 ht hxi1 hsmall hfilter
      L q m a b hq hqm hab hbL Jtarget hcollar Φ h0 h1
  refine hspec.elim fun e hspec ↦ hspec.elim fun E0 hspec ↦ hspec.elim fun x hspec ↦
    hspec.elim fun z hspec ↦ hspec.elim fun hO hspec ↦ hspec.elim fun hC hspec ↦
    hspec.elim fun hxunit hspec ↦ hspec.elim fun hx hspec ↦ hspec.elim fun hlo hspec ↦
    hspec.elim fun hcenter hspec ↦ hspec.elim fun hzunit hspec ↦ hspec.elim fun hz hspec ↦
    hspec.elim fun hE0low hspec ↦ hspec.elim fun hE0 hspec ↦ hspec.elim fun hE04 hspec ↦
    hspec.elim fun hnorm hspec ↦ ?_
  have hfamilies := hspec
  have :=
    hRaw.spectralSpanLE_centered_ground_of_eq hO (∑ j, e j) E0 z
      hcenter hzunit hz hE0low
  refine this.elim fun hminimum hspec ↦ ?_
  have hidentity := hspec
  exact ⟨e, E0, x, z, hO, hC, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0, hE04, hnorm, hminimum, hidentity, hfamilies⟩

end TNLean.MPS.AreaLaw

end

section

open ManyBody (card_interval_le interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- One viable outer-band space, selected before accuracy, gives normalized
fixed-cut approximations to every original inner-band unit vector. The rank
uses its actual dimension and the actual sharp polynomial count. ALVV,
arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_fixed_bandwidth_normalized_low_energy_approximation_of_independent_scales
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ Kb C : ℝ, 0 < Kb ∧ 21 ≤ C ∧
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 2 ≤ q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ h0 : ∀ i, 0 ≤ Φ.term i, (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let G := fun c : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + c)
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)
      let b := min v (etaLD / 2)
      let g := min (b / 6) 1
      ∃ W0 : Submodule ℂ EM,
        (Module.finrank ℂ W0 : ℝ) ≤ (Module.finrank ℂ (G etaLD) : ℝ) *
          Real.exp (Kb / (b / 2) *
            (1 + Real.log (q : ℝ) + Real.log (1 + 1 / (b / 2))) ^ 3) ∧
        Submodule.IsViable (F := EE) (3 / 200) W0
          ((G (etaLD - b / 2)).map Tm.toLinearEquiv.toLinearMap) ∧
        ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
        let u := 16 + Real.log (1 / g) + Real.log (1 / delta)
        ∃ ell : ℕ, 1 ≤ ell ∧
          (ell : ℝ) ≤ 8 / g +
            (7 * C) ^ (1 / 4 : ℝ) * (1 / g) ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) ∧
        let D1 := (q * ell ^ 2) ^ (22 * ell)
        let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({x // x ∉ J} → Fin q)).symm
        ∀ ψ : EuclideanSpace ℂ (Fin L → Fin q), ψ ∈ G (etaLD - v) → ‖ψ‖ = 1 →
        ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
          1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
          Matrix.schmidtRank (WithLp.ofLp (e φ)) ≤ Module.finrank ℂ W0 * D1 ^ 2 := by
  classical
  obtain ⟨Kb, hKb, hinitial⟩ :=
    exists_fixed_bandwidth_interval_low_energy_viable_subspace_log_bound etaLD hLD
  obtain ⟨C, hC, hsharp⟩ := exists_fixed_bandwidth_sharp_regional_low_energy_family etaLD hLD
  refine ⟨Kb, C, hKb, hC, ?_⟩
  intro L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw
    J beta tau U Phi Tm G EM EE b g
  let : Nonempty (Fin L → Fin q) := config
  have hb : 0 < b := lt_min hv (by positivity)
  have hbcap : b ≤ etaLD / 2 := min_le_right _ _
  have hbv : b ≤ v := min_le_left _ _
  have hw : 0 < b / 6 := by positivity
  obtain ⟨W0, hWdim, hW0⟩ :=
    hinitial L q p r (b / 2) hq hpr hrL (by positivity) Φ h0 h1
  refine ⟨W0, hWdim, hW0, ?_⟩
  intro delta hdelta hdelta1 u
  obtain ⟨ell, hell, hbound, hregional⟩ := hsharp (b / 6) delta hw hdelta hdelta1
  refine ⟨ell, hell, hbound, ?_⟩
  intro D1 eCoord ψ hψG hψ
  have hG {c d : ℝ} (hcd : c ≤ d) : G c ≤ G d :=
    Submodule.spectralSpanLE_mono_cutoff hRaw.eigenvectorBasis hRaw.eigenvalues
      (by linarith only [hcd])
  have hψupper : ψ ∈ G (etaLD - b / 2) := hG (by linarith only [hbv, hb]) hψG
  have htargetne : (G (etaLD - b / 2)).map Tm.toLinearEquiv.toLinearMap ≠ ⊥ := by
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨Tm ψ, ⟨ψ, hψupper, rfl⟩, ?_⟩
    intro hz
    have hn : ‖Tm ψ‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map] using hψ
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hWone : 1 ≤ Module.finrank ℂ W0 := Submodule.one_le_finrank_iff.mpr
    (Submodule.isViable_ne_bot_of_target_ne_bot hW0 (by norm_num) htargetne)
  by_cases hshort : r - p ≤ 4 * ell
  · have hJ : J.card ≤ 4 * ell := (card_interval_le (L := L) p r).trans hshort
    have hellsq : 1 ≤ ell ^ 2 := hell.trans (Nat.le_self_pow (by decide) ell)
    have hbase : q ≤ q * ell ^ 2 := by
      simpa only [mul_one] using Nat.mul_le_mul_left q hellsq
    have hcount : Fintype.card (J → Fin q) ≤ D1 ^ 2 := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      calc
        q ^ J.card ≤ q ^ (4 * ell) := Nat.pow_le_pow_right (by omega) hJ
        _ ≤ (q * ell ^ 2) ^ (4 * ell) := Nat.pow_le_pow_left hbase _
        _ ≤ (q * ell ^ 2) ^ ((22 * ell) * 2) :=
          Nat.pow_le_pow_right ((by omega : 0 < q).trans_le hbase) (by omega)
        _ = D1 ^ 2 := pow_mul _ _ _
    have hbudget : D1 ^ 2 ≤ Module.finrank ℂ W0 * D1 ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (D1 ^ 2) hWone
    refine ⟨ψ, hψ, ?_, (Matrix.schmidtRank_le_left _).trans (hcount.trans hbudget)⟩
    have hinner : ‖⟪ψ, ψ⟫_ℂ‖ = 1 := by norm_num [inner_self_eq_norm_sq_to_K, hψ]
    rw [hinner]
    linarith only [hdelta]
  · let a := max p ell - ell
    let c := min r (L - ell) - ell - 1
    obtain ⟨_ha, _hc, hac, hcL, _hpp, _hpq, _hqq, _hlen,
      _hleft, _hright, _htotal, hsub, hcollar⟩ :=
      inward_effective_cuts L ell p r hell hpr hrL (Nat.lt_of_not_ge hshort)
    have hcost : (interval L (a + ell) (c + ell + 1) \ J).card +
        (J \ interval L (a + ell) (c + ell + 1)).card ≤ 2 * ell := by
      have hsub' : interval L (a + ell) (c + ell + 1) ⊆ J := hsub
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub', Finset.card_empty, zero_add]
      exact hcollar
    obtain ⟨energies, E0, _x, _z, hO, hC, _hxunit, _hx, _hlo, _hcenter,
      _hzunit, _hz, _hE0low, _hE0, _hE04, _hnorm, _hminimum, hidentity, hfamilies⟩ :=
      hregional L q q a c hq le_rfl hac hcL J hcost Φ h0 h1
    obtain ⟨N, W, hN, hfilters⟩ := hfamilies
    let eta1 := etaLD - b / 2
    have hbuffer : 6 * (b / 6) ≤ eta1 := by dsimp only [eta1]; linarith only [hbcap, hb]
    obtain ⟨_hnest, hupper, hlower, hDelta, _poly, _hdegree, _hp0,
      _M, _hM, himprove⟩ := hfilters eta1 hbuffer (by dsimp only [eta1]; linarith only [hb])
    let Tlo := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
      (E0 + eta1 - 2 * (b / 6))
    let Thi := Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues
      (E0 + eta1 - b / 6)
    have hupperRaw : Submodule.IsCloseTo (delta / 100) (G eta1) Thi :=
      Eq.mp (congrArg (fun T ↦ Submodule.IsCloseTo (delta / 100) T Thi)
        (hidentity eta1)) hupper
    have hleft : E0 + (etaLD - b) = E0 + eta1 - 3 * (b / 6) := by
      dsimp only [eta1]
      ring
    have hsource : Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues
        (E0 + eta1 - 3 * (b / 6)) = G (etaLD - b) :=
      (congrArg (fun c ↦ Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues c)
        hleft.symm).trans (hidentity (etaLD - b))
    have hlowerRaw : Submodule.IsCloseTo (delta / 100) Tlo (G (etaLD - b)) :=
      Eq.mp (congrArg (fun T ↦ Submodule.IsCloseTo (delta / 100) Tlo T) hsource) hlower
    let A : Fin N → EM →L[ℂ] EM := fun j ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W j)
    let V : Submodule ℂ EM := ⨆ j : Fin N, W0.map (A j).toLinearMap
    obtain ⟨hdim, hVinner⟩ := Submodule.viable_enlargement_of_close_nested_targets
      Tm (G eta1) (G (etaLD - b)) (G (etaLD - v)) Tlo Thi W0 A delta _
      hdelta hdelta1 (hG (by linarith only [hbv])) hW0 hupperRaw hlowerRaw hDelta himprove
    have hcomp : eCoord.trans (Submodule.euclideanTensorEquiv
        (J → Fin q) ({x // x ∉ J} → Fin q)) = Tm := by
      dsimp only [eCoord]
      rw [← LinearIsometryEquiv.trans_assoc, LinearIsometryEquiv.symm_trans_self,
        LinearIsometryEquiv.trans_refl]
    have hVcoord : Submodule.IsViable (F := EE) (delta / 2) V
        ((G (etaLD - v)).map (eCoord.trans (Submodule.euclideanTensorEquiv
          (J → Fin q) ({x // x ∉ J} → Fin q))).toLinearEquiv.toLinearMap) := by
      rw [hcomp]
      exact hVinner
    obtain ⟨φ, hφ, _hφV, hoverlap, hrank⟩ :=
      hVcoord.exists_unit_schmidtRank_le_of_equiv eCoord
        (by linarith only [hdelta1]) hψG hψ
    refine ⟨φ, hφ, ?_, hrank.trans ?_⟩
    · have hx0 : 0 ≤ ‖⟪φ, ψ⟫_ℂ‖ := norm_nonneg _
      rcases le_total 1 ‖⟪φ, ψ⟫_ℂ‖ with h1 | h1
      · linarith only [h1, hdelta]
      · have hsq : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 ≤ ‖⟪φ, ψ⟫_ℂ‖ := by
          rw [sq]
          exact mul_le_of_le_one_left hx0 h1
        linarith only [hsq, hoverlap, hdelta]
    · calc
        Module.finrank ℂ V ≤ N * Module.finrank ℂ W0 := hdim
        _ ≤ D1 ^ 2 * Module.finrank ℂ W0 := Nat.mul_le_mul_right _ hN
        _ = Module.finrank ℂ W0 * D1 ^ 2 := Nat.mul_comm _ _

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- A normalized fixed-cut approximation has the sharp logarithmic rank bound,
with coefficient one on the logarithm of the original low-energy dimension.
ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_fixed_bandwidth_interval_low_energy_normalized_approximation
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 2 ≤ q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q),
      ∀ h0 : ∀ i, 0 ≤ Φ.term i, (∀ i, Φ.term i ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) :=
        ⟨fun _ ↦ ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let G := fun c : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + c)
      let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({x // x ∉ J} → Fin q)).symm
      let b := min v (etaLD / 2)
      let g := min (b / 6) 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∀ ψ : EuclideanSpace ℂ (Fin L → Fin q), ψ ∈ G (etaLD - v) → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ (G etaLD) : ℝ) +
          K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  classical
  obtain ⟨Kb, C, hKb, hC, hactual⟩ :=
    exists_fixed_bandwidth_normalized_low_energy_approximation_of_independent_scales etaLD hLD
  let beta : ℝ := (7 * C) ^ (1 / 4 : ℝ)
  let kappa : ℝ := 44 * (1 + Real.log (11 + beta))
  let K : ℝ := 8 * Kb + 2 * kappa * (11 + beta)
  have hbeta : 0 ≤ beta := Real.rpow_nonneg (by linarith only [hC]) _
  have hlogbeta : 0 ≤ Real.log (11 + beta) := Real.log_nonneg (by linarith only [hbeta])
  have hkappa : 0 < kappa := by dsimp only [kappa]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw
    J betaCoord tau U Phi Tm G e b g u
  let : Nonempty (Fin L → Fin q) := config
  have hb : 0 < b := lt_min hv (by positivity)
  have hg : 0 < g := lt_min (by dsimp only [b]; positivity) (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgb : g ≤ b / 2 := (min_le_left _ _).trans (by linarith only [hb])
  have hinv : 1 ≤ 1 / g := (one_le_div hg).2 hg1
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg hinv
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hcost : Kb / (b / 2) *
      (1 + Real.log (q : ℝ) + Real.log (1 + 1 / (b / 2))) ^ 3 ≤
      8 * Kb / g * u ^ 3 := by
    have hinvb : 1 / (b / 2) ≤ 1 / g := one_div_le_one_div_of_le hg hgb
    have hlogb : Real.log (1 + 1 / (b / 2)) ≤ 1 + Real.log (1 / g) := by
      calc
        _ ≤ Real.log (2 * (1 / g)) :=
          Real.log_le_log (by positivity) (by linarith only [hinv, hinvb])
        _ = Real.log 2 + Real.log (1 / g) :=
          Real.log_mul (by norm_num) (by positivity)
        _ ≤ 1 + Real.log (1 / g) := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hbase : 1 + Real.log (q : ℝ) + Real.log (1 + 1 / (b / 2)) ≤ 2 * u := by
      dsimp only [u]
      linarith only [hlogb, hlogq, hlogg]
    have hbase0 : 0 ≤ 1 + Real.log (q : ℝ) + Real.log (1 + 1 / (b / 2)) := by
      have hn := Real.log_nonneg (show 1 ≤ 1 + 1 / (b / 2) by
        linarith only [one_div_pos.mpr (show 0 < b / 2 by positivity)])
      linarith only [hlogq, hn]
    calc
      _ ≤ Kb / g * (2 * u) ^ 3 := mul_le_mul
        (div_le_div_of_nonneg_left hKb.le hg hgb)
        (pow_le_pow_left₀ hbase0 hbase 3) (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨W0, hWdim, _hW0, happ⟩ := hactual L q p r v hq hpr hrL hv Φ h0 h1
  intro delta hdelta hdelta1 a ψ hψG hψ
  obtain ⟨ell, hell, hwindow, hvec⟩ := happ delta hdelta hdelta1
  let D1 : ℕ := (q * ell ^ 2) ^ (22 * ell)
  obtain ⟨φ, hφ, hoverlap, hrank⟩ := hvec ψ hψG hψ
  have ha : 1 ≤ a := by
    have hl := Real.log_nonneg ((one_le_div hdelta).2 hdelta1)
    dsimp only [a]
    linarith only [hlogg, hl]
  let X := u ^ 3 / g
  let Y := (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u
  let P := 1 + Real.log a
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hP : 1 ≤ P := by dsimp only [P]; linarith only [Real.log_nonneg ha]
  have hXgrow : X ≤ (X + Y) * P := by
    nlinarith only [hY, mul_nonneg (add_nonneg hX hY) (sub_nonneg.mpr hP)]
  have hwindow' : (ell : ℝ) ≤
      10 / g + beta * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) := by
    change (ell : ℝ) ≤ 8 / g + beta * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) at hwindow
    have hdiv : 8 / g ≤ 10 / g :=
      div_le_div_of_nonneg_right (by norm_num) hg.le
    linarith only [hwindow, hdiv]
  have hcount : Real.log (D1 : ℝ) ≤ kappa *
      (10 / g + beta * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) * u * P :=
    Real.sharp_polynomial_family_log_count q ell g a beta
      (by omega) hell hg hg1 ha hbeta hwindow'
  have hucube : u ≤ u ^ 3 := by
    have hsq : 1 ≤ u ^ 2 := one_le_pow₀ hu
    nlinarith only [mul_le_mul_of_nonneg_left hsq hu0]
  have hpoly : (10 / g + beta * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ)) * u ≤
      (11 + beta) * (X + Y) := by
    have hux : u / g ≤ X := div_le_div_of_nonneg_right hucube hg.le
    calc
      _ = 10 * (u / g) + beta * Y := by dsimp only [Y]; ring
      _ ≤ 10 * X + beta * Y := by linarith only [hux]
      _ ≤ (11 + beta) * (X + Y) := by
        nlinarith only [hX, hY, mul_nonneg hbeta hX]
  have hcountgrow : 2 * Real.log (D1 : ℝ) ≤
      2 * kappa * (11 + beta) * (X + Y) * P := by
    have hscale := mul_le_mul_of_nonneg_left hpoly hkappa.le
    have hscaleP := mul_le_mul_of_nonneg_right hscale (zero_le_one.trans hP)
    nlinarith only [hcount, hscaleP]
  refine ⟨φ, hφ, hoverlap, ?_⟩
  change Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
    Real.log (Module.finrank ℂ (G etaLD) : ℝ) + K * (X + Y) * P
  by_cases hzero : Matrix.schmidtRank (WithLp.ofLp (e φ)) = 0
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (by positivity)
  · have hWpos : (0 : ℝ) < (Module.finrank ℂ W0 : ℝ) := by
      have hm : 0 < Module.finrank ℂ W0 * D1 ^ 2 :=
        (Nat.pos_of_ne_zero hzero).trans_le hrank
      exact_mod_cast Nat.pos_of_mul_pos_right hm
    have hrpos : (0 : ℝ) < (Module.finrank ℂ (G etaLD) : ℝ) :=
      pos_of_mul_pos_left (hWpos.trans_le hWdim) (Real.exp_pos _).le
    have hlogW : Real.log (Module.finrank ℂ W0 : ℝ) ≤
        Real.log (Module.finrank ℂ (G etaLD) : ℝ) + 8 * Kb * X := by
      have hl := Real.log_le_log hWpos hWdim
      rw [Real.log_mul hrpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
      have hc : Kb / (b / 2) *
          (1 + Real.log (q : ℝ) + Real.log (1 + 1 / (b / 2))) ^ 3 ≤ 8 * Kb * X := by
        calc
          _ ≤ 8 * Kb / g * u ^ 3 := hcost
          _ = _ := by dsimp only [X]; ring
      linarith only [hl, hc]
    have hbudget : Real.log ((Module.finrank ℂ W0 * D1 ^ 2 : ℕ) : ℝ) ≤
        Real.log (Module.finrank ℂ (G etaLD) : ℝ) + K * (X + Y) * P := by
      have hDpos : (0 : ℝ) < (D1 : ℝ) := by dsimp only [D1]; positivity
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hWpos.ne' (pow_pos hDpos 2).ne', Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      have hbasegrow := mul_le_mul_of_nonneg_left hXgrow (by positivity : 0 ≤ 8 * Kb)
      dsimp only [K]
      nlinarith only [hlogW, hcountgrow, hbasegrow]
    exact (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hzero)
      (by exact_mod_cast hrank)).trans hbudget

end TNLean.MPS.AreaLaw

end
