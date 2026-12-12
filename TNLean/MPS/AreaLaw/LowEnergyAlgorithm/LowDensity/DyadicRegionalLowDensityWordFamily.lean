/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.IndependentLowDensityBufferedTargets
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LowDensityFilterParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Analysis.Parameter.LowDensityCountParameters
import QICLean.Analysis.FunctionalCalculus.ViableSubspaceSpectralProjector
import QICLean.Analysis.TensorProduct.OperatorPower
import QICLean.Algebra.Module.FinSpanOfFinrank

/-!
# Word families of the regional low-density filter

Every word of length `a` in the regional low-density family improves the
upper low-energy target to the lower one with suppression `Delta ^ a`. This is
the word clause of the general regional construction.

This supports ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041, with the repeated filter of Theorem `t:alg1`,
lines 1777–1817, used by Theorem `t:alg2`, lines 1869–1878.

**Scope restriction (interior windows):** The stated five-region geometry
is retained. The buffer `3 * w ≤ eta` matches the nonnegativity of the lower
cutoff `eta - 3 * w`. Boundary and short intervals remain separate; see
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`. Applies to
`exists_fixed_bandwidth_regional_dyadic_low_energy_family_of_clause`,
`exists_fixed_bandwidth_regional_dyadic_low_energy_word_family`,
`exists_fixed_bandwidth_regional_dyadic_low_energy_family`.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_fixed_bandwidth_regional_dyadic_low_energy_family_of_clause`: regional
  low-energy families with geometrically decreasing comparison loss.
* `TNLean.MPS.AreaLaw.exists_fixed_bandwidth_regional_dyadic_low_energy_family`: single-step
  regional low-energy families with decreasing comparison loss.
-/

section

/-!
## Words of one Chebyshev filter between two nested spectral spaces

The nested Chebyshev filter improves viability for the upper closed spectral
space into viability for the lower one. Its power is again a filter of the
same kind, with the squared suppression raised to the same power and the
low eigenvalues still at least one; the power decomposes into ordered words
of the regional operators. Every word of length `a` therefore improves the
upper target to the lower one with suppression `Delta ^ a`.

This is the repeated application of one filter in each merge, ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1817, for the nested
targets of Theorem `t:aisgapless`, lines 1037–1041, as used by Theorem
`t:alg2`, lines 1869–1878. The polynomial-family decomposition is an
explicit hypothesis, as in the single-filter statement.
-/

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- The low spectral span of a symmetric operator does not depend on how the operator is
written. -/
private theorem spectralSpanLE_eigenvectorBasis_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T T' : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) (h : T = T') {n : ℕ}
    (hn : Module.finrank ℂ E = n) (c : ℝ) :
    Submodule.spectralSpanLE (hT.eigenvectorBasis hn) (hT.eigenvalues hn) c =
      Submodule.spectralSpanLE (hT'.eigenvectorBasis hn) (hT'.eigenvalues hn) c := by
  subst h
  rfl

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
    ((Polynomial.aeval_algHom_apply
      Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B) (p.map (algebraMap ℝ ℂ))).trans
      (congrArg Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom
        (Polynomial.aeval_algHom_apply
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)).toAlgEquiv.toAlgHom B
          (p.map (algebraMap ℝ ℂ))))).trans hBops
  refine ⟨p, hdegree, hp0, fun a S delta hS hdelta ↦ ?_⟩
  have hS' : Submodule.IsViable (F := R) delta S
      (Submodule.span ℂ (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta1})) :=
    hhigher ▸ hS
  have hpower : (Polynomial.aeval Hm (p.map (algebraMap ℝ ℂ))) ^ a =
      ∑ w : Fin a → Fin N, TensorProduct.mapL (List.ofFn (fun j ↦ A (w j))).prod
        (List.ofFn (fun j ↦ Bops (w j))).prod :=
    (congrArg (· ^ a) hfilter).trans (TensorProduct.pow_sum_mapL_eq_sum_words A Bops a)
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
  refine (exists_chebyshev_nested_word_viability_aux B hB v lam hv A Tm
    (fun Q hQ ↦ (hdecomp Q hQ).elim fun M hM ↦
      ⟨fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r), hM⟩)
    eta0 eta1 upper hsep hend hnorm).elim fun p hp ↦ ?_
  refine (hdecomp (p.map (algebraMap ℝ ℂ))
    (Polynomial.natDegree_map_le.trans hp.1.le)).elim fun M hM ↦ ?_
  exact ⟨p, hp.1, hp.2.1, M, hM, hp.2.2⟩

end TNLean.MPS.AreaLaw

end

open ManyBody (interval)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct

namespace TNLean.MPS.AreaLaw

section DyadicRegionalLowDensityFamily

/-!
## Regional low-energy families with geometrically decreasing comparison loss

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
-/

open Matrix

private theorem replace_tail10 {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ R₁ R₂ : Prop}
    (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₁)
    (hr : P₈ → P₉ → P₁₀ → R₁ → R₂) :
    P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆ ∧ P₇ ∧ P₈ ∧ P₉ ∧ P₁₀ ∧ R₂ :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, r1⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr h8 h9 h10 r1⟩

/-- The residual at the dyadic count base `m * 2 ^ i` is smaller by the factor `2 ^ (4 * i)`
than the residual at the base `m`. Scalar step of the dyadic family below. -/
private theorem dyadic_residual_small (C etaLD w : ℝ) (m i : ℕ) (hC : 100 ≤ C)
    (hLD : 0 < etaLD) (hm : 2 ≤ m) (hw : 0 < w) :
    let g := min w 1
    let ell0 : ℕ := ⌈C * (1 + Real.log (m : ℝ) + Real.log (1 / g)) ^ 2 / g⌉₊
    let ell : ℕ := ⌈C * (1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g)) ^ 2 / g⌉₊
    2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) * Real.exp (-((ell0 : ℝ) - etaLD) / 8)) ≤
        (1 / 200) * w ^ 2 →
      2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8)) ≤
        (1 / 200 : ℝ) / 2 ^ (4 * i) * w ^ 2 := by
  intro g ell0 ell hsmall0
  let u0 := 1 + Real.log (m : ℝ) + Real.log (1 / g)
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hmR])
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
  have hu0 : 1 ≤ u0 := by dsimp only [u0]; linarith only [hlogm, hlogg]
  have hlogmi : Real.log ((m * 2 ^ i : ℕ) : ℝ) = Real.log (m : ℝ) + (i : ℝ) * Real.log 2 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul hm0.ne' (pow_ne_zero i (by norm_num : (2 : ℝ) ≠ 0)), Real.log_pow]
  have hushift : 1 + Real.log ((m * 2 ^ i : ℕ) : ℝ) + Real.log (1 / g) =
      u0 + (i : ℝ) * Real.log 2 := by
    dsimp only [u0]
    rw [hlogmi]
    ring
  have hexp : Real.exp (-((ell : ℝ) - etaLD) / 8) ≤
      Real.exp (-((ell0 : ℝ) - etaLD) / 8) / (2 : ℝ) ^ (4 * i) := by
    simpa only [ell, ell0, hushift] using
      Real.low_density_dyadic_residual_le hC hu0 hg hg1 i etaLD
  let xi0 := (288 * Real.exp (11 / 8)) * Real.exp (-((ell0 : ℝ) - etaLD) / 8)
  let xi := (288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8)
  have hxidecay : xi ≤ xi0 / (2 : ℝ) ^ (4 * i) := by
    calc
      xi ≤ (288 * Real.exp (11 / 8)) *
          (Real.exp (-((ell0 : ℝ) - etaLD) / 8) / (2 : ℝ) ^ (4 * i)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = xi0 / (2 : ℝ) ^ (4 * i) := by dsimp only [xi0]; ring
  calc
    _ ≤ 2 * (6 + etaLD) * (xi0 / (2 : ℝ) ^ (4 * i)) :=
      mul_le_mul_of_nonneg_left hxidecay (by linarith only [hLD])
    _ = (2 * (6 + etaLD) * xi0) / (2 : ℝ) ^ (4 * i) := by ring
    _ ≤ ((1 / 200 : ℝ) * w ^ 2) / (2 : ℝ) ^ (4 * i) :=
      div_le_div_of_nonneg_right hsmall0 (by positivity)
    _ = (1 / 200 : ℝ) / 2 ^ (4 * i) * w ^ 2 := by ring

/-- The squared Chebyshev suppression of the dyadic family at width `w` and range `R` meets the
count budget. Scalar step of the dyadic family below. -/
private theorem dyadic_suppression_le {D ell : ℕ} {w R : ℝ} (hw : 0 < w) (hR : 0 < R)
    (hRup : R ≤ 7 * (ell : ℝ))
    (htrade : ∀ R : ℝ, 0 < R → R ≤ 7 * (ell : ℝ) →
      (D : ℝ) ^ 12 * (4 * Real.exp (-(4 * (ell : ℝ) ^ 2 *
        Real.sqrt ((4 * min w 1 / 5) / R)))) ≤ 1 / 100000) :
    (D : ℝ) ^ 12 * (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt (w / R))) ^ 2 ≤
      1 / 100000 := by
  have hgs : 4 * min w 1 / 5 ≤ w := by
    have hg : 0 < min w 1 := lt_min hw zero_lt_one
    have hgw : min w 1 ≤ w := min_le_left _ _
    linarith only [hg, hgw]
  have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hgs hR.le)
  have hDelta : (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt (w / R))) ^ 2 ≤
      4 * Real.exp (-4 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * min w 1 / 5) / R)) := by
    have heq : (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * Real.sqrt (w / R))) ^ 2 =
        4 * Real.exp (-4 * (ell : ℝ) ^ 2 * Real.sqrt (w / R)) := by
      rw [Nat.cast_pow]
      rw [mul_pow, ← Real.exp_natCast_mul]
      norm_num only [Nat.cast_ofNat]
      congr 2
      ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith only [mul_nonneg (sq_nonneg (ell : ℝ)) (sub_nonneg.mpr hsqrt)]
  apply (mul_le_mul_of_nonneg_left hDelta (by positivity)).trans
  simpa only [neg_mul] using htrade _ hR hRup

/-- The actual fixed-bandwidth physical filter family on any prescribed
region whose symmetric difference with the native retained interval contains
at most `2*ell` sites. The scalar bounds are chosen before geometry and the
Hamiltonian. The numerical base grows by powers of two before the family is constructed.
The actual residual gives comparison loss `1 / (200 * 2^(4*i))`.
The same global clipped polynomial supplies the regional operators, and
its exact collar cost fits the same count envelope used in the suppression
bound. Every word of length `a` in the family improves the upper target to
the lower one with the suppression raised to the power `a`, as in the
repeated filter of Theorem `t:alg1`, lines 1777–1817, used by Theorem
`t:alg2`, lines 1869–1878. Any consequence `Q` of this word improvement is
recorded in its place, so that its instances need not repeat the
construction. ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041, and Proposition 5.7, lines 1311–1333. -/
theorem exists_fixed_bandwidth_regional_dyadic_low_energy_family_of_clause
    (etaLD : ℝ) (hLD : 0 < etaLD)
    (Q : ∀ (L q : ℕ) (J : Finset (Fin L)) (N : ℕ),
      (Fin N → Matrix (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J)
        (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) ℂ) →
      Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) ⊗[ℂ]
        EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J)) →
      Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) ⊗[ℂ]
        EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J)) →
      ℝ → Prop)
    (hQ : ∀ (L q : ℕ) (J : Finset (Fin L)) (N : ℕ)
      (W : Fin N → Matrix (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J)
        (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) ℂ)
      (hi lo : Submodule ℂ
        (EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) ⊗[ℂ]
          EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J)))
      (Delta : ℝ),
      (∀ (a : ℕ)
        (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J)))
        (delta : ℝ),
        Submodule.IsViable
          (F := EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J))
          delta S hi → delta < 1 →
        let grow := ⨆ v : Fin a → Fin N, S.map ((List.ofFn (fun j ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (n := ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) (W (v j)))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ N ^ a * Module.finrank ℂ S ∧
          Submodule.IsViable
            (F := EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J))
            (Delta ^ a / (1 - delta) ^ 2) grow lo) →
      Q L q J N W hi lo Delta) :
    ∃ C : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧
      ∀ (L q m a b i : ℕ) (w : ℝ), 2 ≤ q → q ≤ m → 0 < w →
      let mi := m * 2 ^ i
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let nu := (1 / 200 : ℝ) / 2 ^ (4 * i)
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
            Q L q J N W (higher.map Tm.toLinearEquiv.toLinearMap)
              (lower.map Tm.toLinearEquiv.toLinearMap) Delta := by
  have htop := Real.exists_fixed_bandwidth_low_density_filter_parameters etaLD hLD
  refine htop.elim fun C hCs ↦ ⟨C, hCs.1, hCs.2.1, ?_⟩
  have hC := hCs.1
  have hparams := hCs.2.2
  intro L q m a b i w hq hqm hw mi g u ell D nu
  have hmmi : m ≤ mi := Nat.le_mul_of_pos_right m (pow_pos (by decide) i)
  have hqmi : q ≤ mi := hqm.trans hmmi
  have hparamsMi := hparams mi w (hq.trans hqmi) hw
  have hell := hparamsMi.1
  have hcut := hparamsMi.2.1
  have hlogD := hparamsMi.2.2.1
  have hresBudget := hparamsMi.2.2.2.1
  have htrade := hparamsMi.2.2.2.2
  have hell1 : 1 ≤ ell := (by decide : 1 ≤ 21).trans hell
  have haccuracy :
      (288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - etaLD) / 8) ≤ 1 ∧
      2 * (6 + etaLD) * ((288 * Real.exp (11 / 8)) *
        Real.exp (-((ell : ℝ) - etaLD) / 8)) ≤ nu * w ^ 2 :=
    ⟨(hresBudget etaLD hLD.le le_rfl).1, dyadic_residual_small C etaLD w m i hC hLD
      (hq.trans hqm) hw ((hparams m w (hq.trans hqm) hw).2.2.2.1 etaLD hLD.le le_rfl).2⟩
  refine ⟨hell, hlogD, ?_⟩
  intro hab hbL Jtarget hcollar Φ h0 h1 k A Cross Y K B
  have htargetData :=
    exists_five_region_low_energy_targets_of_residual_budget_at_error
      L q a b ell etaLD w nu hw (by dsimp only [nu]; positivity)
      hcut haccuracy.1 haccuracy.2 hq hell1 hab hbL Φ h0 h1
  refine htargetData.elim fun e hd ↦ hd.elim fun E0 hd ↦ hd.elim fun x hd ↦
    hd.elim fun z hd ↦ hd.elim fun hO hd ↦ hd.elim fun hC hd ↦
      ⟨e, E0, x, z, hO, hC, replace_tail10 hd fun hE0 hE04 hnorm htargets ↦ ?_⟩
  intro J beta tau U Phi Tm
  have hdegree : 1 ≤ ell ^ 2 := by
    rw [pow_two]
    simpa only [Nat.one_mul] using Nat.mul_le_mul hell1 hell1
  have hfam :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q a b ell (ell ^ 2) hell1 hq hdegree hab hbL Φ e (ell : ℝ) J
  refine hfam.elim fun N hd ↦ hd.elim fun W hd ↦ ?_
  have hNraw := hd.1
  have hdecomp := hd.2
  have hN : N ≤ D ^ 2 := by
    apply hNraw.trans
    simpa only [Nat.mul_add] using
      Nat.collar_card_le_square_of_larger_count_base q mi ell
        ((interval L (a + ell) (b + ell + 1) \ Jtarget).card +
          (Jtarget \ interval L (a + ell) (b + ell + 1)).card)
        (((q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))) ^ 2)
        hq hqmi hell1 hcollar le_rfl
  refine ⟨N, W, hN, ?_⟩
  intro eta hbuffer hetaLD lower higher Delta
  have htargetsEta := htargets eta hbuffer hetaLD
  have hnest := htargetsEta.1
  have hupperClose := htargetsEta.2.1
  have hlowerClose := htargetsEta.2.2
  have hupper : E0 + eta - w ≤ 7 * (ell : ℝ) := by
    linarith only [hE04, hcut, hetaLD, hw, (Nat.cast_nonneg ell : (0 : ℝ) ≤ ell)]
  have hR : 0 < 7 * (ell : ℝ) - (E0 + eta - 2 * w) := by
    linarith only [hupper, hw]
  have hRup : 7 * (ell : ℝ) - (E0 + eta - 2 * w) ≤ 7 * (ell : ℝ) := by
    linarith only [hE0, hbuffer, hw]
  have heigen (j : Fin L → Fin q) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
          (B (ell : ℝ) e K) (hC.eigenvectorBasis j) =
        (hC.eigenvalues j : ℂ) • hC.eigenvectorBasis j :=
    hC.toEuclideanCLM_eigenvectorBasis j
  have hword :=
    exists_chebyshev_nested_word_viability_of_polynomial_family
      (m := ManyBody.RegionConfig beta J) (e := ManyBody.ComplConfig beta J)
      (B (ell : ℝ) e K) hC hC.eigenvectorBasis hC.eigenvalues heigen W Tm
      (fun Q hQ ↦ (hdecomp Q hQ).imp fun M hM ↦
        Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
          (Z := Fin L → Fin q)
          (X := ManyBody.ComplConfig beta J)
          (Y := ManyBody.RegionConfig beta J) (ι := Fin N)
          tau M W (Polynomial.aeval (B (ell : ℝ) e K) Q) hM.1)
      (E0 + eta - 2 * w) (E0 + eta - w) (7 * (ell : ℝ))
      (by linarith only [hw]) hupper hnorm
  refine hword.elim fun p hd ↦ ?_
  have hpdegree := hd.1
  have hp0 := hd.2.1
  refine hd.2.2.elim fun M hd ↦ ?_
  have hM := hd.1
  have himprove := hd.2
  refine ⟨by convert hnest using 0, by convert hupperClose using 0,
    by convert hlowerClose using 0, ?_, p, hpdegree, hp0, M, hM, ?_⟩
  · exact dyadic_suppression_le (D := D) (ell := ell) hw hR hRup htrade
  · refine hQ L q J N W _ _ Delta ?_
    simpa only [Delta,
      show (E0 + eta - w) - (E0 + eta - 2 * w) = w by ring] using himprove

end DyadicRegionalLowDensityFamily

section DyadicRegionalLowDensityWordFamily

open Matrix

/-- The actual fixed-bandwidth physical filter family on any prescribed
region whose symmetric difference with the native retained interval contains
at most `2*ell` sites. The scalar bounds are chosen before geometry and the
Hamiltonian. The numerical base grows by powers of two before the family is constructed.
The actual residual gives comparison loss `1 / (200 * 2^(4*i))`.
The same global clipped polynomial supplies the regional operators, and
its exact collar cost fits the same count envelope used in the suppression
bound. Every word of length `a` in the family improves the upper target to
the lower one with the suppression raised to the power `a`, as in the
repeated filter of Theorem `t:alg1`, lines 1777–1817, used by Theorem
`t:alg2`, lines 1869–1878. ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041, and Proposition 5.7, lines 1311–1333. -/
theorem exists_fixed_bandwidth_regional_dyadic_low_energy_word_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧
      ∀ (L q m a b i : ℕ) (w : ℝ), 2 ≤ q → q ≤ m → 0 < w →
      let mi := m * 2 ^ i
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let nu := (1 / 200 : ℝ) / 2 ^ (4 * i)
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
            ∀ (a : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
              (delta : ℝ),
              Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J)) delta S
                (higher.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
              let grow := ⨆ v : Fin a → Fin N, S.map ((List.ofFn (fun j ↦
                Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (n := ManyBody.RegionConfig beta J) (W (v j)))).prod : _ →ₗ[ℂ] _)
              Module.finrank ℂ grow ≤ N ^ a * Module.finrank ℂ S ∧
                Submodule.IsViable (F := EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
                  (Delta ^ a / (1 - delta) ^ 2) grow
                  (lower.map Tm.toLinearEquiv.toLinearMap) :=
  exists_fixed_bandwidth_regional_dyadic_low_energy_family_of_clause etaLD hLD _
    (fun _ _ _ _ _ _ _ _ h ↦ h)

end DyadicRegionalLowDensityWordFamily

section DyadicRegionalLowDensitySingleStep

/-!
## Single-step regional low-energy families with decreasing comparison loss

The single application of the regional low-density filter family is the
word of length one in the word-family theorem. This restates that case with
the operators themselves in place of their words of length one.

This is the buffered five-region construction supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.
-/

open Matrix

/-- The actual fixed-bandwidth physical filter family on any prescribed
region whose symmetric difference with the native retained interval contains
at most `2*ell` sites. The scalar bounds are chosen before geometry and the
Hamiltonian. The numerical base grows by powers of two before the family is constructed.
The actual residual gives comparison loss `1 / (200 * 2^(4*i))`.
The same global clipped polynomial supplies the regional operators, and
its exact collar cost fits the same count envelope used in the suppression
bound. ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041, and Proposition 5.7, lines 1311–1333. -/
theorem exists_fixed_bandwidth_regional_dyadic_low_energy_family
    (etaLD : ℝ) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 100 ≤ C ∧ 19 + etaLD ≤ C ∧
      ∀ (L q m a b i : ℕ) (w : ℝ), 2 ≤ q → q ≤ m → 0 < w →
      let mi := m * 2 ^ i
      let g := min w 1
      let u := 1 + Real.log (mi : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈C * u ^ 2 / g⌉₊
      let D := (mi * ell ^ 2) ^ (22 * ell)
      let nu := (1 / 200 : ℝ) / 2 ^ (4 * i)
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
                  (Delta / (1 - delta) ^ 2) grow (lower.map Tm.toLinearEquiv.toLinearMap) :=
  exists_fixed_bandwidth_regional_dyadic_low_energy_family_of_clause etaLD hLD
    (fun L q J N W hi lo Delta ↦
      ∀ (S : Submodule ℂ (EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J)))
        (delta : ℝ),
        Submodule.IsViable
          (F := EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J))
          delta S hi → delta < 1 →
        let grow := ⨆ j : Fin N, S.map
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (n := ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) (W j)).toLinearMap
        Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
          Submodule.IsViable
            (F := EuclideanSpace ℂ (ManyBody.ComplConfig (fun _ : Fin L ↦ Fin q) J))
            (Delta / (1 - delta) ^ 2) grow lo)
    fun L q J N W hi lo Delta hwords S delta hS hdelta ↦ by
      have hw := hwords 1 S delta hS hdelta
      have hdim := hw.1
      have hviable := hw.2
      rw [Submodule.iSup_map_ofFn_prod_fin_one
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
          (n := ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) J) (W j)) S] at hdim hviable
      exact ⟨by simpa only [pow_one] using hdim, by simpa only [pow_one] using hviable⟩

end DyadicRegionalLowDensitySingleStep

end TNLean.MPS.AreaLaw
