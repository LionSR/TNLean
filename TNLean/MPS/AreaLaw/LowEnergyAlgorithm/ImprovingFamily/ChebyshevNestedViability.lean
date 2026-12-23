/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.LowEnergy.ShiftedLowEnergyCoordinates
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Analysis.TensorProduct.OperatorPower
import QICLean.Analysis.Parameter.PolynomialFilterParameters
import QICLean.Analysis.Parameter.LowDensityCountParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.PhysicalLowEnergyCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.IndependentLowDensityBufferedTargets

/-!
# A Chebyshev filter between nested spectral spaces

A common polynomial family that contains a Hamiltonian's Chebyshev filter gives,
on every viable subspace, one actual improving step (and repeated-word improving
steps) from an upper spectral space to a nested lower one, as well as the
budget-parameterized sharp regional polynomial family on retained regions.
This is the filtering step of ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041, with the repeated filter of Theorem
`t:alg1`, lines 1777–1817, used by Theorem `t:alg2`, lines 1869–1878.

**Local fix (closed cutoffs and filter sign):** The spectral estimates use
closed cutoffs; positivity of the unsquared Chebyshev filter is not claimed.
See the companion notes
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.

**Scope restriction (interior geometry):** The five-region fit and collar bound
in `exists_sharp_regional_family_of_scalar_budgets` are explicit; boundary and
short regions require the subsequent interval argument. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`.
-/

open ManyBody (interval)

open Matrix

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator
  ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- The low spectral span of a symmetric operator does not depend on how the operator is
written. -/
theorem spectralSpanLE_eigenvectorBasis_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T T' : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) (h : T = T') {n : ℕ}
    (hn : Module.finrank ℂ E = n) (c : ℝ) :
    Submodule.spectralSpanLE (hT.eigenvectorBasis hn) (hT.eigenvalues hn) c =
      Submodule.spectralSpanLE (hT'.eigenvectorBasis hn) (hT'.eigenvalues hn) c := by
  subst h
  rfl

/-- A polynomial of a matrix operator commutes with conjugation by a linear isometric
equivalence. The target space is arbitrary, so the proof never unfolds tensor coordinates. -/
theorem aeval_toEuclideanCLM_conj {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (B : Matrix σ σ ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ] F) (Q : Polynomial ℂ) :
    Polynomial.aeval (Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
        Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap) Q =
      Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
        Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [← Matrix.aeval_toEuclideanCLM]
  exact Polynomial.aeval_algHom_apply
    Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom _ Q

/-- A common polynomial family gives one actual Chebyshev filter and its
finite tensor decomposition before any viable subspace is chosen. It
improves viability from the upper closed spectral span to the lower one,
without assuming a gap between them. The polynomial family is an explicit
input to this auxiliary; the physical theorem constructs it separately.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1037–1041. -/
theorem exists_chebyshev_nested_viability_of_polynomial_family
    {σ ι m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N degree : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hend : eta1 ≤ upper)
    (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let lower := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE v lam eta1).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ p : Polynomial ℝ, p.natDegree = degree ∧ p.eval eta0 = 1 ∧
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)
              (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL (A r)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)) ∧
        ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
          Submodule.IsViable (F := EuclideanSpace ℂ e) delta S higher → delta < 1 →
          let grow := ⨆ r : Fin N, S.map (A r).toLinearMap
          Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EuclideanSpace ℂ e)
              (Delta / (1 - delta) ^ 2) grow lower := by
  intro A lower higher Delta
  -- Coincident endpoints obtain only the canonical coordinates, without a gap.
  with_reducible_and_instances
    obtain ⟨hK, _htrivial, hupper, hmap⟩ :=
      Matrix.exists_canonical_isometric_spectral_data B hB v lam hv eta0 eta0 upper rfl hnorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  have hhigher : higher = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta1}) :=
    (hmap eta1).trans (spectralSpanLE_eigenvectorBasis_congr hK hHm rfl rfl eta1)
  have hlower : lower = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta0}) :=
    (hmap eta0).trans (spectralSpanLE_eigenvectorBasis_congr hK hHm rfl rfl eta0)
  obtain ⟨p, hdegree, hp0, hp⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev Hm hHm rfl degree hsep hend hupper
  with_reducible_and_instances
    obtain ⟨M, hM⟩ := hdecomp (p.map (algebraMap ℝ ℂ))
      (Polynomial.natDegree_map_le.trans hdegree.le)
  have hfilter := (aeval_toEuclideanCLM_conj B Tm (p.map (algebraMap ℝ ℂ))).trans hM
  refine ⟨p, hdegree, hp0, M, hM, fun S delta hS hdelta ↦ ?_⟩
  rw [hhigher] at hS
  simpa only [hlower, Fintype.card_fin] using
    (Submodule.IsViable.spectralProjector_between_cutoffs
      (𝕜 := ℂ) (M := EuclideanSpace ℂ m) (R := EuclideanSpace ℂ e) hp hsep.le A
      (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r))
      hfilter hS hdelta (sq_nonneg _))

private theorem exists_chebyshev_nested_word_viability_aux
    {σ ι M R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    {N degree : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (A : Fin N → M →L[ℂ] M)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ] (M ⊗[ℂ] R))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ Bops : Fin N → R →L[ℂ] R,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL (A r) (Bops r))
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hend : eta1 ≤ upper)
    (hnorm : ‖B‖ ≤ upper) :
    let lower := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE v lam eta1).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ p : Polynomial ℝ, p.natDegree = degree ∧ p.eval eta0 = 1 ∧
      ∀ (a : ℕ) (S : Submodule ℂ M) (delta : ℝ),
        Submodule.IsViable (F := R) delta S higher → delta < 1 →
        let grow := ⨆ w : Fin a → Fin N,
          S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ N ^ a * Module.finrank ℂ S ∧
          Submodule.IsViable (F := R) (Delta ^ a / (1 - delta) ^ 2) grow lower := by
  intro lower higher Delta
  have hdata :=
    Matrix.exists_canonical_isometric_spectral_data B hB v lam hv eta0 eta0 upper rfl hnorm Tm
  let Hm : (M ⊗[ℂ] R) →L[ℂ] (M ⊗[ℂ] R) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (M ⊗[ℂ] R) →ₗ[ℂ] (M ⊗[ℂ] R)).IsSymmetric := hdata.1
  have hupper := hdata.2.2.1
  have hmap := hdata.2.2.2
  have hhigher : higher = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta1}) :=
    (hmap eta1).trans (spectralSpanLE_eigenvectorBasis_congr hdata.1 hHm rfl rfl eta1)
  have hlower : lower = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta0}) :=
    (hmap eta0).trans (spectralSpanLE_eigenvectorBasis_congr hdata.1 hHm rfl rfl eta0)
  refine (Submodule.exists_isSpectralProjector_chebyshev Hm hHm rfl degree hsep hend hupper).elim
    fun p hpSpec ↦ ?_
  have hdegree := hpSpec.1
  have hp0 := hpSpec.2.1
  have hp := hpSpec.2.2
  refine (hdecomp (p.map (algebraMap ℝ ℂ))
    (Polynomial.natDegree_map_le.trans hdegree.le)).elim fun Bops hBops ↦ ?_
  have hfilter : Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ)) =
      ∑ r, TensorProduct.mapL (A r) (Bops r) :=
    (aeval_toEuclideanCLM_conj B Tm _).trans hBops
  refine ⟨p, hdegree, hp0, fun a S delta hS hdelta ↦ ?_⟩
  have hS' : Submodule.IsViable (F := R) delta S
      (Submodule.span ℂ (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta1})) :=
    hhigher ▸ hS
  have hpower : (Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ))) ^ a =
      ∑ w : Fin a → Fin N, TensorProduct.mapL (List.ofFn (fun j ↦ A (w j))).prod
        (List.ofFn (fun j ↦ Bops (w j))).prod :=
    (congrArg (· ^ a) hfilter).trans (TensorProduct.pow_sum_mapL_eq_sum_words A Bops a)
  with_reducible_and_instances
    have hspec :=
      Submodule.IsViable.spectralProjector_between_cutoffs
        (𝕜 := ℂ) (M := M) (R := R) (hp.pow a) hsep.le
        (fun w : Fin a → Fin N ↦ (List.ofFn (fun j ↦ A (w j))).prod)
        (fun w : Fin a → Fin N ↦ (List.ofFn (fun j ↦ Bops (w j))).prod)
        hpower hS' hdelta (pow_nonneg (sq_nonneg _) a)
  refine ⟨?_, hlower.symm ▸ hspec.2⟩
  simpa only [Fintype.card_fun, Fintype.card_fin] using hspec.1

/-- A common polynomial family gives one actual Chebyshev filter and its
finite tensor decomposition before any viable subspace is chosen. Every
word of length `a` in the family improves viability from the upper closed
spectral span to the lower one with the suppression raised to the power `a`,
without assuming a gap between the two cutoffs. This is the repeated
application of one filter in the merge step of ALVV, arXiv:1602.08828v2,
Theorem `t:alg1`, lines 1777–1817, to the nested targets of Theorem
`t:aisgapless`, lines 1037–1041, as used in Theorem `t:alg2`,
lines 1869–1878. The polynomial family is an explicit input here. -/
theorem exists_chebyshev_nested_word_viability_of_polynomial_family
    {σ ι m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N degree : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hend : eta1 ≤ upper)
    (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let lower := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE v lam eta1).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ p : Polynomial ℝ, p.natDegree = degree ∧ p.eval eta0 = 1 ∧
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)
              (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL (A r)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)) ∧
        ∀ (a : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
          Submodule.IsViable (F := EuclideanSpace ℂ e) delta S higher → delta < 1 →
          let grow := ⨆ w : Fin a → Fin N,
            S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ N ^ a * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EuclideanSpace ℂ e)
              (Delta ^ a / (1 - delta) ^ 2) grow lower := by
  intro A lower higher Delta
  with_reducible_and_instances
    refine (exists_chebyshev_nested_word_viability_aux B hB v lam hv A Tm
      (fun Q hQ ↦ (hdecomp Q hQ).elim fun M hM ↦
        ⟨fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r), hM⟩)
      eta0 eta1 upper hsep hend hnorm).elim fun p hp ↦ ?_
  refine (hdecomp (p.map (algebraMap ℝ ℂ))
    (Polynomial.natDegree_map_le.trans hp.1.le)).elim fun M hM ↦ ?_
  exact ⟨p, hp.1, hp.2.1, M, hM, hp.2.2⟩

private theorem replace_tail10 {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ R₁ R₂ : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₁)
    (hr : P₈ → P₉ → P₁₀ → R₁ → R₂) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₂ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, r1⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr h8 h9 h10 r1⟩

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
  refine ⟨by convert hnest using 0, by convert hupperClose using 0,
    by convert hlowerClose using 0, ?_, hpolynomial⟩
  apply le_trans ?_ (hfilter _ hR hRup)
  have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgw hR.le)
  dsimp only [Delta]
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sq_nonneg (ell : ℝ)) (sub_nonneg.mpr hsqrt)]

namespace ALVV

section WordPowerViability

open scoped Kronecker

/-- Multi-round (`∀ pow : ℕ`) ordered-word viability improvement between nested spectral windows
`Tlo ≤ Thi` from a common degree-`k` Kronecker polynomial decomposition of a Hermitian matrix `B`.
Combines `Submodule.exists_isSpectralProjector_chebyshev`,
`TensorProduct.pow_sum_mapL_eq_sum_words`, and
`Submodule.IsViable.spectralProjector_between_cutoffs`. ALVV, arXiv:1602.08828v2, Theorems
`t:aisgapless` (lines 1037–1041) and `t:alg1` (lines 1777–1817). -/
theorem soft_low_density_chebyshev_word_power_viability
    {σ e m : Type*} [Fintype σ] [DecidableEq σ] [Fintype e]
    [Fintype m] [DecidableEq m] {n k : ℕ}
    (split : σ ≃ e × m) (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (W : Fin n → Matrix m m ℂ)
    (hpoly : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin n → Matrix e e ℂ,
        Polynomial.aeval B Q = (∑ i, M i ⊗ₖ W i).submatrix split split)
    (c0 c1 upper : ℝ) (hsep : c0 < c1) (hend : c1 ≤ upper) (hNorm : ‖B‖ ≤ upper) :
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun e ℂ).tensorProduct
      (EuclideanSpace.basisFun m ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ e) (EuclideanSpace ℂ m))
    let A : Fin n → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m :=
      fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let lower := (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c0).map
      Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues c1).map
      Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((c1 - c0) / (upper - c0)))) ^ 2
    ∀ (pow : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
      Submodule.IsViable (F := EuclideanSpace ℂ e) delta S higher → delta < 1 →
      let grow := ⨆ w : Fin pow → Fin n,
        S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ n ^ pow * Module.finrank ℂ S ∧
        Submodule.IsViable (F := EuclideanSpace ℂ e)
          (Delta ^ pow / (1 - delta) ^ 2) grow lower := by
  classical
  intro U Phi Tm A lower higher Delta
  obtain ⟨hK, _, hupper, hmap⟩ :=
    Matrix.exists_canonical_isometric_spectral_data B hB hB.eigenvectorBasis hB.eigenvalues
      hB.toEuclideanCLM_eigenvectorBasis c0 c0 upper rfl hNorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  obtain ⟨p, hdeg, _, hp⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev Hm hHm rfl k hsep hend hupper
  obtain ⟨M, hMmat⟩ := hpoly (p.map (algebraMap ℝ ℂ)) (Polynomial.natDegree_map_le.trans hdeg.le)
  have hM := Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
    split M W (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) hMmat
  let Bops : Fin n → EuclideanSpace ℂ e →L[ℂ] EuclideanSpace ℂ e :=
    fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)
  have hfilter : Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ)) =
      ∑ r, TensorProduct.mapL (A r) (Bops r) :=
    (aeval_toEuclideanCLM_conj B Tm _).trans hM
  have hHmK : (Tm.toLinearEquiv : _ →ₗ[ℂ] _) ∘ₗ B.toEuclideanLin ∘ₗ
      (Tm.symm.toLinearEquiv : _ →ₗ[ℂ] _) =
      (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
        (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)) :=
    LinearMap.ext fun _ ↦ rfl
  have hhigher : higher = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ c1}) :=
    (hmap c1).trans (spectralSpanLE_eigenvectorBasis_congr hK hHm hHmK rfl c1)
  have hlower : lower = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ c0}) :=
    (hmap c0).trans (spectralSpanLE_eigenvectorBasis_congr hK hHm hHmK rfl c0)
  intro pow S delta hS hdelta grow
  with_reducible_and_instances
    have hpower : (Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ))) ^ pow =
        ∑ w : Fin pow → Fin n, TensorProduct.mapL (List.ofFn (fun j ↦ A (w j))).prod
          (List.ofFn (fun j ↦ Bops (w j))).prod :=
      (congrArg (· ^ pow) hfilter).trans (TensorProduct.pow_sum_mapL_eq_sum_words A Bops pow)
  with_reducible_and_instances
    have hspec := Submodule.IsViable.spectralProjector_between_cutoffs
      (𝕜 := ℂ) (M := EuclideanSpace ℂ m) (R := EuclideanSpace ℂ e) (hp.pow pow) hsep.le
      (fun w : Fin pow → Fin n ↦ (List.ofFn (fun j ↦ A (w j))).prod)
      (fun w : Fin pow → Fin n ↦ (List.ofFn (fun j ↦ Bops (w j))).prod)
      hpower (hhigher ▸ hS) hdelta (pow_nonneg (sq_nonneg _) pow)
  exact ⟨by simpa only [Fintype.card_fun, Fintype.card_fin] using hspec.1,
    hlower.symm ▸ hspec.2⟩

end WordPowerViability

end ALVV

end TNLean.MPS.AreaLaw
