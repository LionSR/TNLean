/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.IndependentLowDensityBufferedTargets
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpApproximationParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import QICLean.Analysis.Parameter.PolynomialFilterParameters
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates

/-!
# Actual sharp low-energy polynomial families on retained regions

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

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_nested_polynomial_with_recorded_gap`,
  `TNLean.MPS.AreaLaw.exists_sharp_regional_family_of_scalar_budgets`: sharp regional polynomial
  families under numerical budgets.
-/

open ManyBody (interval)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct

namespace TNLean.MPS.AreaLaw

section SharpRegionalScalarBudgets

/-!
## Sharp regional polynomial families under numerical budgets

Under explicit numerical budgets for the clipping threshold, window and degree, one
actual clipped Hamiltonian has a polynomial of the chosen degree with a common
regional tensor decomposition and a recorded gap between its two cutoffs. These
are the constructions behind `TNLean.MPS.AreaLaw.SharpRegionalLowDensityFamily`.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.

**Scope restriction (interior geometry):** The five-region fit and collar bound are
explicit. Boundary and short regions require the subsequent interval argument; see
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open Matrix

private theorem replace_tail10 {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ R₁ R₂ : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₁)
    (hr : P₈ → P₉ → P₁₀ → R₁ → R₂) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₂ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, r1⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr h8 h9 h10 r1⟩

private theorem insert_two_before_tail10 {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ Q₁ Q₂ R : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R)
    (hq : P₄ → P₅ → P₆ → P₇ → Q₁ ∧ Q₂) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ Q₁ ∧ Q₂ ∧ R :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, r⟩ := h
  let ⟨q1, q2⟩ := hq h4 h5 h6 h7
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, q1, q2, r⟩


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
  subst hgap
  exact Matrix.exists_chebyshev_nested_viability_of_polynomial_family
    (degree := degree) B hB hB.eigenvectorBasis hB.eigenvalues
    hB.toEuclideanCLM_eigenvectorBasis W Tm hdecomp eta0 eta1 upper hsep hend hnorm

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
        ∃ (N : ℕ) (W : Fin N → Matrix (ManyBody.RegionConfig beta J)
            (ManyBody.RegionConfig beta J) ℂ), N ≤ D ^ 2 ∧
          ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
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
            ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
                (ManyBody.ComplConfig beta J) ℂ,
              Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                    (Polynomial.aeval (B t e K) (p.map (algebraMap ℝ ℂ))) ∘L
                  Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
                ∑ j, TensorProduct.mapL
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W j))
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.ComplConfig beta J) (M j)) ∧
              ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J))) (delta : ℝ),
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                  (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                let grow := ⨆ j : Fin N, S.map
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J)
                    (W j)).toLinearMap
                Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                  Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                    (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  intro L q m a b hq hqm D nu hab hbL Jtarget hcollar Φ h0 h1 k A Cross Y K B
  have htargetData :=
    exists_five_region_independent_low_energy_targets_of_residual_budget_at_error
      L q a b ell t etaLD w nu ht0 hw (by dsimp only [nu]; positivity)
      ht hxi1 hsmall hq hell hab hbL Φ h0 h1
  refine htargetData.elim fun e hd ↦ hd.elim fun E0 hd ↦ hd.elim fun x hd ↦
    hd.elim fun z hd ↦ hd.elim fun hO hd ↦ hd.elim fun hC hd ↦
      ⟨e, E0, x, z, hO, hC, replace_tail10 hd fun hE0 hE04 hnorm htargets ↦ ?_⟩
  intro J beta tau U Phi Tm
  have hdegree : 1 ≤ ell ^ 2 := hell.trans (Nat.le_self_pow (by decide) ell)
  have hfam :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q a b ell (ell ^ 2) hell hq hdegree hab hbL Φ e t J
  refine hfam.elim fun N hd ↦ hd.elim fun W hd ↦ ?_
  have hNraw := hd.1
  have hdecomp := hd.2
  have hN : N ≤ D ^ 2 := by
    apply hNraw.trans
    simpa only [Nat.mul_add] using
      Nat.collar_card_le_square_of_larger_count_base q m ell
        ((interval L (a + ell) (b + ell + 1) \ Jtarget).card +
          (Jtarget \ interval L (a + ell) (b + ell + 1)).card)
        (((q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))) ^ 2)
        hq hqm hell hcollar le_rfl
  refine ⟨N, W, hN, ?_⟩
  intro eta hbuffer hetaLD lower higher Delta
  have htargetsEta := htargets eta hbuffer hetaLD
  have hnest := htargetsEta.1
  have hupperClose := htargetsEta.2.1
  have hlowerClose := htargetsEta.2.2
  have hupper : E0 + eta - w ≤ 3 * t + 4 * (ell : ℝ) := by
    linarith only [hE04, ht, hetaLD, hw, ht0,
      (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell)]
  have hR : 0 < (3 * t + 4 * (ell : ℝ)) - (E0 + eta - 2 * w) := by
    linarith only [hupper, hw]
  have hRup : (3 * t + 4 * (ell : ℝ)) - (E0 + eta - 2 * w) ≤
      3 * t + 4 * (ell : ℝ) := by linarith only [hE0, hbuffer, hw]
  have hpolynomial := exists_nested_polynomial_with_recorded_gap
    (m := ManyBody.RegionConfig beta J) (e := ManyBody.ComplConfig beta J)
    (degree := ell ^ 2) (B t e K) hC W Tm
    (fun Q hQ ↦ (hdecomp Q hQ).imp fun M hM ↦
      Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
        (Z := Fin L → Fin q)
        (X := ManyBody.ComplConfig beta J)
        (Y := ManyBody.RegionConfig beta J) (ι := Fin N)
        tau M W (Polynomial.aeval (B t e K) Q) hM.1)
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

end SharpRegionalScalarBudgets

section SharpRegionalLowDensityFamily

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
        ∃ (N : ℕ) (W : Fin N → Matrix (ManyBody.RegionConfig beta J)
            (ManyBody.RegionConfig beta J) ℂ), N ≤ D ^ 2 ∧
          ∀ eta : ℝ, 3 * w ≤ eta → eta ≤ etaLD →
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
            ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
                (ManyBody.ComplConfig beta J) ℂ,
              Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
                  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                    (Polynomial.aeval (B t e K) (p.map (algebraMap ℝ ℂ))) ∘L
                  Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
                ∑ j, TensorProduct.mapL
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W j))
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.ComplConfig beta J) (M j)) ∧
              ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J))) (delta : ℝ),
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                  (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
                let grow := ⨆ j : Fin N, S.map
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J)
                    (W j)).toLinearMap
                Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
                  Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                    (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) := by
  have htop := Real.exists_sharp_low_density_scalar_parameters etaLD hLD
  refine htop.elim fun C hspec ↦ ⟨C, hspec.1, ?_⟩
  intro w epsilon hw hepsilon hepsilon1 g u t
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgw : g ≤ w := min_le_left _ _
  have hsc := hspec.2 g epsilon hg hg1 hepsilon hepsilon1
  refine hsc.elim fun ell hs ↦ ?_
  have hell := hs.1
  have hbound := hs.2.1
  have ht := hs.2.2.1
  have hxi1 := hs.2.2.2.1
  have hsmallg := hs.2.2.2.2.1
  have hfilter := hs.2.2.2.2.2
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
  exact hspec.elim fun e hd ↦ hd.elim fun E0 hd ↦ hd.elim fun x hd ↦
    hd.elim fun z hd ↦ hd.elim fun hO hd ↦ hd.elim fun hC hd ↦
      ⟨e, E0, x, z, hO, hC, insert_two_before_tail10 hd fun hcenter hzunit hz hE0low ↦
        hRaw.spectralSpanLE_centered_ground_of_eq hO (∑ j, e j) E0 z
          hcenter hzunit hz hE0low⟩

end SharpRegionalLowDensityFamily

end TNLean.MPS.AreaLaw
