/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.SimpleMPO.StackedLayers
import TNLean.MPS.CanonicalForm.SimpleMPO.HorizontalBNT
import QICLean.Channel.Irreducible.Growth.KernelDescent
import TNLean.MPS.Operator.PairAlphabet

/-!
# The cyclic projector of a nontrivial periodic vector

This file constructs, from a nontrivial $p$-periodic vector of the vertically
viewed tensor of a matrix product operator, the orthogonal projector demanded
by the periodic-sector step in the proof of Proposition 4.13 of
arXiv:1606.00608, lines 1888--1893.  A nontrivial $p$-periodic vector is an
eigenvector of the transfer map of an irreducible corner of the vertically
viewed tensor with peripheral eigenvalue $e^{2\pi iq/p}\ne 1$
(arXiv:1606.00608, lines 225--230).  The cyclic decomposition of the
peripheral spectrum (Wolf 2012, Theorem 6.6, formalized in
`TNLean/Channel/Peripheral/CyclicDecomposition`) attaches to it a cyclic
family of orthogonal projections permuted by one application of the transfer
map; the projector $Q$ is the complement of the orthogonal projection onto
the subspace carried by one cyclic sector.

Two of the three properties demanded of $Q$ by the cyclic-projector
hypothesis `PeriodicVectorYieldsCyclicProjector` are proved here
unconditionally:

* the **word invariance**: $Q$ is one-sided invariant for every full-period
  word of the vertically viewed tensor, because a full cyclic period returns
  each sector to itself; and
* the **single-letter displacement**: $Q\widetilde M\ne Q\widetilde MQ$,
  because one vertical layer moves each cyclic sector to the next one, and
  distinct sectors are orthogonal.

The source also states that $Q$ fails to commute with the density operator
$H^{(N)}$ at every length (arXiv:1606.00608, line 1889).  The proof needs only
one noncommuting length.  BNT-refined horizontal form supplies such
a length: otherwise the representative-grouped Lemma L would turn simultaneous
commutation into the forbidden letter-level invariance.  At that same length,
full-period word invariance gives commutation with $[H^{(N)}]^p$, and
positivity removes the power.  This proves the periodic-sector step under
BNT-refined horizontal form, which is stronger than the literal
CPSV canonical-form hypothesis; see
`docs/paper-gaps/cpgsv17_periodic_sector_projector.tex`.

## Main results

* `spectralUnitalGauge_schwarz_setup`: the rescaled unital gauge of
  an irreducible corner satisfies the hypotheses of Wolf Theorem 6.6.
* `MPOTensor.exists_displaced_invariant_projector_of_periodic_vector`: a
  nontrivial periodic vector of the vertically viewed tensor supplies an
  orthogonal projector, invariant for every full-period word and displaced by
  the single letters.
* `MPOTensor.hasNoPeriodicVectors_verticalTensor_of_exists_not_commute_of_displaced`:
  one noncommuting length for every displaced idempotent excludes periodic vectors.
* `MPOTensor.hasNoPeriodicVectors_verticalTensor_of_horizontalCF`: an MPDO in
  BNT-refined horizontal form has no nontrivial periodic vectors in
  the vertical direction.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Proposition 4.13, lines 1888--1893; lines 225--230 for periodic vectors
* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.6]

**Local fix (noncommuting length):** the all-length inequality printed at source line 1889 is
replaced by the existential consequence of the BNT-refined Lemma L, which is sufficient at lines
1890--1893; see `docs/paper-gaps/cpgsv17_periodic_sector_projector.tex`. Applies to
`hasNoPeriodicVectors_verticalTensor_of_exists_not_commute_of_displaced`,
`hasNoPeriodicVectors_verticalTensor_of_horizontalCF`.
-/

open scoped Matrix ComplexOrder MatrixOrder BigOperators Fin.NatCast

namespace MPSTensor

variable {d D : ℕ}

/-! ### The unital gauge of a corner satisfies the Wolf Theorem 6.6 hypotheses -/

/-- **Unital Schwarz data for an irreducible corner.**  The rescaled unital
gauge $K^v=r^{-1/2}\rho^{-1/2}B^v\rho^{1/2}$ of an irreducible tensor $B$
with a positive definite transfer eigenvector $\rho$ of positive eigenvalue
$r$ (arXiv:1606.00608, lines 220--225: each corner map is rescaled to
spectral radius one) is a unital Kraus family, is again an irreducible
tensor with an irreducible transfer map, and its adjoint map has a positive
definite fixed point.  These are the hypotheses of the cyclic decomposition
of the peripheral spectrum, Wolf 2012, Theorem 6.6. -/
theorem spectralUnitalGauge_schwarz_setup [NeZero D]
    (B : MPSTensor d D) (hIrr : Kraus.IsIrreducibleFamily B)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (rad : ℝ) (hρ : ρ.PosDef) (hrad : 0 < rad)
    (hfix : Kraus.mapLM (ι := Fin d) (n := Fin D) B ρ = (rad : ℂ) • ρ) :
    Kraus.IsUnital (ι := Fin d) (n := Fin D) (Kraus.spectralUnitalGauge B rad ρ) ∧
    Kraus.IsIrreducibleFamily (Kraus.spectralUnitalGauge B rad ρ) ∧
    IsIrreducibleMap
      (Kraus.mapLM (ι := Fin d) (n := Fin D) (Kraus.spectralUnitalGauge B rad ρ)) ∧
    ∃ σ : Matrix (Fin D) (Fin D) ℂ, σ.PosDef ∧
      Kraus.adjointMap (Kraus.spectralUnitalGauge B rad ρ) σ = σ := by
  classical
  have hUnital : Kraus.IsUnital (ι := Fin d) (n := Fin D)
      (Kraus.spectralUnitalGauge B rad ρ) :=
    Kraus.spectralUnitalGauge_isUnital_of_map_eigenvector B ρ rad hρ hrad hfix
  have hcne : (↑((Real.sqrt rad)⁻¹) : ℂ) ≠ 0 := by
    have hs : Real.sqrt rad ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
    exact_mod_cast inv_ne_zero hs
  have hSunit : IsUnit (CFC.sqrt ρ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.PosDef.isUnit_det_cfc_sqrt hρ)
  have hIrrK : Kraus.IsIrreducibleFamily (Kraus.spectralUnitalGauge B rad ρ) := by
    have h := isIrreducibleFamily_smul_conj B hIrr hSunit hcne
    exact h
  have hIrrMap : IsIrreducibleMap (Kraus.mapLM (ι := Fin d) (n := Fin D)
      (Kraus.spectralUnitalGauge B rad ρ)) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily _ hIrrK
  refine ⟨hUnital, hIrrK, hIrrMap, ?_⟩
  -- The adjoint of a unital family is trace-preserving; its transfer map is a
  -- channel and has a positive semidefinite fixed point, which irreducibility
  -- upgrades to a positive definite one.
  set K : MPSTensor d D := Kraus.spectralUnitalGauge B rad ρ with hK
  have hTPadj : ∑ v : Fin d, ((K v)ᴴ)ᴴ * (K v)ᴴ = 1 := by
    simpa [Kraus.IsUnital, Matrix.conjTranspose_conjTranspose] using hUnital
  have hCh : IsChannel (Kraus.mapLM (ι := Fin d) (n := Fin D) (fun v => (K v)ᴴ)) :=
    Kraus.isChannel_mapLM (fun v => (K v)ᴴ) hTPadj
  obtain ⟨σ, hσ_psd, hσ_ne, hσ_fix⟩ :=
    IsPositiveMap.exists_posSemidef_fixedPoint
      (E := Kraus.mapLM (ι := Fin d) (n := Fin D) (fun v => (K v)ᴴ))
      hCh.pos hCh.tp (NeZero.pos D)
  have hIrrAdj :
      IsIrreducibleMap (Kraus.mapLM (ι := Fin d) (n := Fin D) (fun v => (K v)ᴴ)) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose K
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K hIrrK)
  have hσ_pd : σ.PosDef :=
    posDef_of_posSemidef_eigenvector_irreducible
      (Kraus.mapLM (ι := Fin d) (n := Fin D) (fun v => (K v)ᴴ))
      hCh.pos hIrrAdj σ 1 hσ_psd hσ_ne (by simpa using hσ_fix)
  refine ⟨σ, hσ_pd, ?_⟩
  simpa [Kraus.adjointMap, Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using hσ_fix

/-- **Eigenvalue transport to the unital gauge.**  An eigenvalue $\mu$ of
the transfer map of $B$ becomes the eigenvalue $\mu/r$ of the transfer map
of the rescaled unital gauge $K^v=r^{-1/2}\rho^{-1/2}B^v\rho^{1/2}$: the
gauge conjugates the transfer map by a congruence and divides it by $r$.
In particular the peripheral eigenvalues $e^{2\pi iq/p}$ of
arXiv:1606.00608, lines 225--230, arise from the transfer eigenvalues of
modulus $r$. -/
theorem hasEigenvalue_transferMap_spectralUnitalGauge
    (B : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ) (rad : ℝ)
    (hρ : ρ.PosDef) (hrad : 0 < rad) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Kraus.mapLM (ι := Fin d) (n := Fin D) B) μ) :
    Module.End.HasEigenvalue
      (Kraus.mapLM (ι := Fin d) (n := Fin D) (Kraus.spectralUnitalGauge B rad ρ))
      (μ / rad) := by
  classical
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  have hXeq : Kraus.mapLM (ι := Fin d) (n := Fin D) B X = μ • X :=
    Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hX).1
  have hXne : X ≠ 0 := (Module.End.hasEigenvector_iff.mp hX).2
  set S : Matrix (Fin D) (Fin D) ℂ := CFC.sqrt ρ with hS
  have hSdet : IsUnit S.det := Matrix.PosDef.isUnit_det_cfc_sqrt hρ
  have hSH : Sᴴ = S := Matrix.conjTranspose_cfc_sqrt ρ
  have hSinvH : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSH]
  set c : ℂ := (↑((Real.sqrt rad)⁻¹) : ℂ) with hc
  have hcstar : star c = c := by rw [hc, RCLike.star_def, Complex.conj_ofReal]
  have hcc : c * c = (↑rad : ℂ)⁻¹ := by
    rw [hc, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hrad.le,
      Complex.ofReal_inv]
  set X' : Matrix (Fin D) (Fin D) ℂ := S⁻¹ * X * S⁻¹ with hX'
  have hX'ne : X' ≠ 0 := by
    intro h0
    apply hXne
    calc X = S * (S⁻¹ * X) := (Matrix.mul_nonsing_inv_cancel_left S X hSdet).symm
      _ = S * (S⁻¹ * (X * (S⁻¹ * S))) := by
          rw [Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one]
      _ = S * (X' * S) := by rw [hX']; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.mul_zero]
  have hmap : Kraus.mapLM (ι := Fin d) (n := Fin D) (Kraus.spectralUnitalGauge B rad ρ) X'
      = (μ / ↑rad) • X' := by
    have hterm : ∀ v : Fin d,
        Kraus.spectralUnitalGauge B rad ρ v * X' * (Kraus.spectralUnitalGauge B rad ρ v)ᴴ
          = (c * c) • (S⁻¹ * (B v * X * (B v)ᴴ) * S⁻¹) := by
      intro v
      have hKv : Kraus.spectralUnitalGauge B rad ρ v = c • (S⁻¹ * B v * S) := rfl
      have hKvH : (Kraus.spectralUnitalGauge B rad ρ v)ᴴ = c • (S * (B v)ᴴ * S⁻¹) := by
        rw [hKv, Matrix.conjTranspose_smul, hcstar, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, hSH, hSinvH, Matrix.mul_assoc]
      rw [hKvH, hKv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine congrArg ((c * c) • ·) ?_
      rw [hX']
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hSdet,
        Matrix.nonsing_inv_mul_cancel_left _ _ hSdet]
    rw [Kraus.transferMap_apply]
    calc ∑ v : Fin d,
          Kraus.spectralUnitalGauge B rad ρ v * X' * (Kraus.spectralUnitalGauge B rad ρ v)ᴴ
        = ∑ v : Fin d, (c * c) • (S⁻¹ * (B v * X * (B v)ᴴ) * S⁻¹) :=
          Finset.sum_congr rfl fun v _ => hterm v
      _ = (c * c) • (S⁻¹ * (∑ v : Fin d, B v * X * (B v)ᴴ) * S⁻¹) := by
          rw [← Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
      _ = (c * c) • (S⁻¹ * (μ • X) * S⁻¹) := by
          rw [show ∑ v : Fin d, B v * X * (B v)ᴴ
              = Kraus.mapLM (ι := Fin d) (n := Fin D) B X from
            (Kraus.transferMap_apply (ι := Fin d) (n := Fin D) B X).symm, hXeq]
      _ = (μ / ↑rad) • X' := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hcc, hX',
            div_eq_mul_inv, mul_comm]
  exact hasEigenvalue_of_eigenvector_eq _ _ X' hmap hX'ne

end MPSTensor

namespace MPOTensor

variable {d D : ℕ}

open MPSTensor in
/-- Words of the vertically viewed tensor act on `V √ρ` through words of the spectral unital gauge
of the corner `B`, up to the factor `√r` per letter. -/
private lemma evalWord_verticalTensor_mul_sqrt {d D n : ℕ} (M : MPOTensor d D)
    (V : Matrix (Fin d) (Fin n) ℂ) (B : MPOTensor D n) (ρ : Matrix (Fin n) (Fin n) ℂ)
    (rad : ℝ) (hρ : ρ.PosDef) (hrad : 0 < rad)
    (hint : ∀ v : Fin D × Fin D, verticalTensor M v * V = V * B v)
    (w : List (Fin D × Fin D)) :
    Kraus.evalWord (verticalTensor M) w * (V * CFC.sqrt ρ) =
      ((↑((Real.sqrt rad)⁻¹) : ℂ)⁻¹ ^ w.length) •
        (V * CFC.sqrt ρ * Kraus.evalWord (Kraus.spectralUnitalGauge B rad ρ) w) := by
  set K : MPOTensor D n := Kraus.spectralUnitalGauge B rad ρ with hK
  set S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ρ with hS
  have hSdet : IsUnit S.det := Matrix.PosDef.isUnit_det_cfc_sqrt hρ
  set c : ℂ := (↑((Real.sqrt rad)⁻¹) : ℂ) with hc
  have hcne : c ≠ 0 := by
    have hs : Real.sqrt rad ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
    rw [hc]
    exact_mod_cast inv_ne_zero hs
  have hword_int : ∀ w : List (Fin D × Fin D),
      Kraus.evalWord (verticalTensor M) w * V = V * Kraus.evalWord B w := by
    intro w
    induction w with
    | nil => simp
    | cons v w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, hint v, Matrix.mul_assoc]
  have hletterB : ∀ v : Fin D × Fin D, B v * S = c⁻¹ • (S * K v) := by
    intro v
    have hKv : K v = c • (S⁻¹ * B v * S) := rfl
    rw [hKv, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hcne, one_smul,
      show S * (S⁻¹ * B v * S) = B v * S from by
        rw [Matrix.mul_assoc S⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hSdet]]
  have hkeyB : ∀ w : List (Fin D × Fin D),
      Kraus.evalWord B w * S = (c⁻¹ ^ w.length) • (S * Kraus.evalWord K w) := by
    intro w
    induction w with
    | nil => simp
    | cons v w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons]
      calc B v * Kraus.evalWord B w * S
          = B v * (Kraus.evalWord B w * S) := by rw [Matrix.mul_assoc]
        _ = B v * ((c⁻¹ ^ w.length) • (S * Kraus.evalWord K w)) := by rw [ih]
        _ = (c⁻¹ ^ w.length) • (B v * S * Kraus.evalWord K w) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = (c⁻¹ ^ w.length) • ((c⁻¹ • (S * K v)) * Kraus.evalWord K w) := by
            rw [hletterB v]
        _ = (c⁻¹ ^ (v :: w).length) • (S * (K v * Kraus.evalWord K w)) := by
            rw [Matrix.smul_mul, smul_smul, List.length_cons, pow_succ,
              mul_comm (c⁻¹ ^ w.length) c⁻¹, Matrix.mul_assoc]
  calc Kraus.evalWord (verticalTensor M) w * (V * S)
      = Kraus.evalWord (verticalTensor M) w * V * S := by
        rw [Matrix.mul_assoc]
    _ = V * Kraus.evalWord B w * S := by rw [hword_int w]
    _ = V * (Kraus.evalWord B w * S) := by rw [Matrix.mul_assoc]
    _ = V * ((c⁻¹ ^ w.length) • (S * Kraus.evalWord K w)) := by rw [hkeyB w]
    _ = (c⁻¹ ^ w.length) • (V * S * Kraus.evalWord K w) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc]

/-- A letter `T` that leaves the support of `Y = (V S) P₀` invariant and maps `Y` to a nonzero
multiple of `(V S) P₁ L`, with `P₁` an idempotent orthogonal to `P₀` and `V S` left-cancellable,
satisfies `P₁ L = 0`. -/
private lemma displaced_sector_mul_eq_zero {d n : ℕ}
    (T : Matrix (Fin d) (Fin d) ℂ) (VS : Matrix (Fin d) (Fin n) ℂ)
    (P₀ P₁ L : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0)
    (hVS : ∀ {Z Z' : Matrix (Fin n) (Fin n) ℂ}, VS * Z = VS * Z' → Z = Z')
    (hP₁ : IsIdempotentElem P₁) (horth : P₁ * P₀ = 0)
    (hletter : (1 - (Matrix.posSemidef_self_mul_conjTranspose (VS * P₀)).supportProj) * T *
        (Matrix.posSemidef_self_mul_conjTranspose (VS * P₀)).supportProj = 0)
    (hsingle : T * (VS * P₀) = c • (VS * (P₁ * L))) :
    P₁ * L = 0 := by
  set Y : Matrix (Fin d) (Fin n) ℂ := VS * P₀ with hY
  set π : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.posSemidef_self_mul_conjTranspose Y).supportProj with hπ
  -- `π` fixes `Y` and absorbs the letter action.
  have hπY : π * Y = Y := Matrix.supportProj_mul_conjTranspose_mul_self Y
  have hAπ : T * π = π * (T * π) := sub_eq_zero.mp (by
    calc T * π - π * (T * π) = (1 - π) * T * π := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := hletter)
  have hfix : π * (T * Y) = T * Y := by
    calc π * (T * Y) = π * (T * (π * Y)) := by rw [hπY]
      _ = π * (T * π) * Y := by simp only [Matrix.mul_assoc]
      _ = T * π * Y := by rw [← hAπ]
      _ = T * Y := by rw [Matrix.mul_assoc, hπY]
  -- Express the fixed equation through the support factorization.
  obtain ⟨W, hW⟩ := (Matrix.posSemidef_self_mul_conjTranspose Y).exists_supportProj_eq_mul
  have hππ : π = Y * (Yᴴ * W) := by rw [hπ, hW, Matrix.mul_assoc]
  have hZ : VS * (P₁ * L) = VS * (P₀ * (Yᴴ * W * (VS * (P₁ * L)))) := by
    have hs : π * (VS * (P₁ * L)) = VS * (P₁ * L) := by
      have := hfix
      rw [hsingle, Matrix.mul_smul] at this
      exact smul_right_injective _ hc this
    calc VS * (P₁ * L)
        = π * (VS * (P₁ * L)) := hs.symm
      _ = Y * (Yᴴ * W * (VS * (P₁ * L))) := by
          rw [hππ]; simp only [Matrix.mul_assoc]
      _ = VS * (P₀ * (Yᴴ * W * (VS * (P₁ * L)))) := by
          rw [hY]; simp only [Matrix.mul_assoc]
  have hcancel := hVS hZ
  calc P₁ * L
      = P₁ * (P₁ * L) := by rw [← Matrix.mul_assoc, hP₁.eq]
    _ = P₁ * (P₀ * (Yᴴ * W * (VS * (P₁ * L)))) := by conv_lhs => rw [hcancel]
    _ = 0 := by rw [← Matrix.mul_assoc, horth, Matrix.zero_mul]

/-- In `Fin m` with `1 < m`, the predecessor `0 - 1` of the zero sector is nonzero. -/
private lemma zero_sub_one_ne_zero {m : ℕ} [NeZero m] (hm : 1 < m) : ((0 : Fin m) - 1) ≠ 0 := by
  intro h
  have h01' : (0 : Fin m) = 1 := sub_eq_zero.mp h
  have hv : (0 : ℕ) = 1 % m := by
    have := congrArg Fin.val h01'
    simpa [Fin.val_one'] using this
  rw [Nat.mod_eq_of_lt hm] at hv
  exact absurd hv (by omega)

/-- Left cancellation for an isometry multiplied on the right by an invertible matrix. -/
private theorem left_cancel_isometry_mul_unit {D n : ℕ}
    {V : Matrix (Fin D) (Fin n) ℂ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hV : Vᴴ * V = 1) (hSdet : IsUnit S.det)
    {Z Z' : Matrix (Fin n) (Fin n) ℂ} (hZZ : V * S * Z = V * S * Z') : Z = Z' := by
  have h1 : ∀ W : Matrix (Fin n) (Fin n) ℂ, S⁻¹ * (Vᴴ * (V * S * W)) = W := fun W => by
    calc S⁻¹ * (Vᴴ * (V * S * W))
        = S⁻¹ * ((Vᴴ * V) * (S * W)) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * W) := by rw [hV, Matrix.one_mul]
      _ = W := Matrix.nonsing_inv_mul_cancel_left S W hSdet
  calc Z = S⁻¹ * (Vᴴ * (V * S * Z)) := (h1 Z).symm
    _ = S⁻¹ * (Vᴴ * (V * S * Z')) := by rw [hZZ]
    _ = Z' := h1 Z'

open MPSTensor in
private lemma displaced_cyclicProj_ne_braRightMul
    {d D n m : ℕ} [NeZero n] [NeZero m]
    (M : MPOTensor d D) (V : Matrix (Fin d) (Fin n) ℂ) (S : Matrix (Fin n) (Fin n) ℂ)
    (K : MPOTensor D n)
    (e : Fin (Fintype.card (Fin D × Fin D)) ≃ Fin D × Fin D)
    (K' : MPSTensor (Fintype.card (Fin D × Fin D)) n)
    (hK'K : ∀ v, K' (e.symm v) = K v)
    (P : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hcyclicLM' : ∀ k, Kraus.mapLM K' (P (k + 1)) = P k)
    (hcyclic : ∀ k : Fin m, Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) K (P (k + 1)) = P k)
    (c : ℂ) (hcne : c ≠ 0)
    (hkey : ∀ w : List (Fin D × Fin D),
      Kraus.evalWord (verticalTensor M) w * (V * S) =
        (c⁻¹ ^ w.length) • (V * S * Kraus.evalWord K w))
    (hVScancel : ∀ {Z Z' : Matrix (Fin n) (Fin n) ℂ}, V * S * Z = V * S * Z' → Z = Z')
    (h01 : ((0 : Fin m) - 1) ≠ 0) :
    let π : Matrix (Fin d) (Fin d) ℂ :=
      (Matrix.posSemidef_self_mul_conjTranspose (V * S * P 0)).supportProj
    ketLeftMul M (1 - π) ≠ braRightMul (ketLeftMul M (1 - π)) (1 - π) := by
  classical
  intro π hEq
  set Y : Matrix (Fin d) (Fin n) ℂ := V * S * P 0 with hY
  have hletter : ∀ v : Fin D × Fin D, (1 - π) * verticalTensor M v * π = 0 := by
    intro v
    have h1 : verticalTensor (ketLeftMul M (1 - π)) v =
        verticalTensor (braRightMul (ketLeftMul M (1 - π)) (1 - π)) v :=
      congrFun (congrArg verticalTensor hEq) v
    rw [verticalTensor_braRightMul, verticalTensor_ketLeftMul] at h1
    calc (1 - π) * verticalTensor M v * π
        = (1 - π) * verticalTensor M v * (1 - (1 - π)) := by rw [sub_sub_cancel]
      _ = (1 - π) * verticalTensor M v - (1 - π) * verticalTensor M v * (1 - π) := by
          rw [Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [← h1, sub_self]
  have hPK : ∀ v : Fin D × Fin D, P (0 - 1) * K v = 0 := by
    intro v
    have hKv0 : K v * P 0 = P (0 - 1) * K v := by
      have := Kraus.kraus_mul_cyclicProj K' P hPproj hPsum hcyclicLM' (e.symm v) (0 - 1)
      rwa [sub_add_cancel, hK'K] at this
    have hsingle : verticalTensor M v * Y = c⁻¹ • (V * S * (P (0 - 1) * K v)) := by
      have hkey1 := hkey [v]
      simp only [List.length_cons, List.length_nil, zero_add, pow_one,
        Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at hkey1
      calc verticalTensor M v * Y
          = verticalTensor M v * (V * S) * P 0 := by rw [hY]; simp only [Matrix.mul_assoc]
        _ = (c⁻¹ • (V * S * K v)) * P 0 := by rw [hkey1]
        _ = c⁻¹ • (V * S * (K v * P 0)) := by rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = c⁻¹ • (V * S * (P (0 - 1) * K v)) := by rw [hKv0]
    exact displaced_sector_mul_eq_zero (verticalTensor M v) (V * S) (P 0) (P (0 - 1)) (K v)
      c⁻¹ (inv_ne_zero hcne) hVScancel (hPproj (0 - 1)).2
      (orthogonalProjection_mul_eq_zero_of_sum_eq_one P hPproj hPsum h01) (hletter v) hsingle
  have hmap0 : Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) K (P 0) = 0 := by
    rw [Kraus.transferMap_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hKv0 : K v * P 0 = P (0 - 1) * K v := by
      have := Kraus.kraus_mul_cyclicProj K' P hPproj hPsum hcyclicLM' (e.symm v) (0 - 1)
      rwa [sub_add_cancel, hK'K] at this
    rw [hKv0, hPK v, Matrix.zero_mul]
  have hP1 : P (0 - 1) = 0 := by
    have := hcyclic (0 - 1)
    rwa [sub_add_cancel, hmap0, eq_comm] at this
  exact Kraus.cyclicProj_ne_zero K' P hPsum hcyclicLM' (0 - 1) hP1

open MPSTensor in
/-- **The displaced invariant projector of a nontrivial periodic vector**
(arXiv:1606.00608, lines 1888--1891, from Wolf 2012, Theorem 6.6).

A nontrivial periodic vector of the vertically viewed tensor — an irreducible
corner `B` reached through the isometry `V`, carrying a positive definite
transfer eigenvector of eigenvalue `r > 0` together with a transfer
eigenvalue `μ ≠ r` of modulus `r` — supplies a positive period `p` and an
orthogonal projector `Q` on the physical space such that

* `Q` is one-sided invariant for every length-`p` word of the vertically
  viewed tensor, and
* `Q` is displaced by a single vertical layer:
  $Q\widetilde M\ne Q\widetilde MQ$.

The projector is the complement of the orthogonal projection onto the
subspace carried by one cyclic sector of Wolf Theorem 6.6 for the rescaled
corner transfer map, transported through the isometry and the square root of
the transfer eigenvector.  A full cyclic period returns the sector to itself,
giving the word invariance; a single layer moves it to the neighboring
orthogonal sector, forbidding single-letter invariance. -/
theorem exists_displaced_invariant_projector_of_periodic_vector
    {d D : ℕ} (M : MPOTensor d D) {n : ℕ}
    (V : Matrix (Fin d) (Fin n) ℂ) (B : MPOTensor D n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (rad : ℝ)
    (hV : Vᴴ * V = 1)
    (hint : ∀ v : Fin D × Fin D, verticalTensor M v * V = V * B v)
    (hirr : Kraus.IsIrreducibleFamily B) (hρ : ρ.PosDef) (hrad : 0 < rad)
    (hfix : Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) B ρ = (rad : ℂ) • ρ)
    (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) B) μ)
    (hnorm : ‖μ‖ = rad) (hne : μ ≠ (rad : ℂ)) :
    ∃ (p : ℕ) (Q : Matrix (Fin d) (Fin d) ℂ),
      p ≠ 0 ∧ Q.IsHermitian ∧ IsIdempotentElem Q ∧
      (∀ w : List (Fin D × Fin D), w.length = p →
        Q * Kraus.evalWord (verticalTensor M) w =
          Q * Kraus.evalWord (verticalTensor M) w * Q) ∧
      ketLeftMul M Q ≠ braRightMul (ketLeftMul M Q) Q := by
  classical
  -- The corner space is nonzero: it carries an eigenvector.
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    have hXne : X ≠ 0 := (Module.End.hasEigenvector_iff.mp hX).2
    exact hXne (Matrix.ext fun i _ => i.elim0)
  have : NeZero n := ⟨hn⟩
  -- The unital gauge of the corner and its Wolf Theorem 6.6 data.  The Schwarz-map and
  -- cyclic-decomposition results are stated for Kraus families indexed by `Fin r`, so they are
  -- applied to the corner relabelled along `Fintype.equivFin`.
  set K : MPOTensor D n := Kraus.spectralUnitalGauge B rad ρ with hK
  let e : Fin (Fintype.card (Fin D × Fin D)) ≃ Fin D × Fin D := (Fintype.equivFin _).symm
  let B' : MPSTensor (Fintype.card (Fin D × Fin D)) n := Kraus.reindexPhysical e B
  let K' : MPSTensor (Fintype.card (Fin D × Fin D)) n := Kraus.spectralUnitalGauge B' rad ρ
  have hK'K : ∀ v, K' (e.symm v) = K v := fun v ↦ by
    simp only [K', B', K, Kraus.spectralUnitalGauge, Kraus.unitalGauge, Kraus.reindexPhysical,
      Equiv.apply_symm_apply]
  have hmapK' : Kraus.mapLM K' = Kraus.mapLM K := Kraus.transferMap_reindexPhysical_equiv e K
  have hfix' : Kraus.mapLM B' ρ = (rad : ℂ) • ρ := by
    rw [Kraus.transferMap_reindexPhysical_equiv]; exact hfix
  obtain ⟨hUnital', -, hIrrMap', -, -, -⟩ :=
    spectralUnitalGauge_schwarz_setup B' ((Kraus.isIrreducibleFamily_reindexPhysical_equiv e B).2
      hirr) ρ rad hρ hrad hfix'
  have hIrrMapLM' : IsIrreducibleMap (Kraus.mapLM K') := hIrrMap'
  obtain ⟨m, hm_pos, -, hperiph, -, -, P, -, -, hPproj, -, hPsum, -, hcyclicLM⟩ :=
    SchwarzMap.wolf_theorem_6_6 (Kraus.mapLM K') (Kraus.isPositiveMap_mapLM K')
      (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K' hUnital')
      (Kraus.mapLM_isSchwarzMap K' hUnital') hIrrMapLM'
  rw [hmapK'] at hperiph
  have : NeZero m := ⟨hm_pos.ne'⟩
  -- `μ / r` is a peripheral eigenvalue of the gauged transfer map, and it is
  -- not `1`, so the peripheral cyclic group has order at least two.
  have hradC : (rad : ℂ) ≠ 0 := by exact_mod_cast hrad.ne'
  have hμ'val : Module.End.HasEigenvalue
      (Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) K) (μ / rad) :=
    by
      have h := MPSTensor.hasEigenvalue_transferMap_spectralUnitalGauge B' ρ rad hρ hrad
        (by rw [Kraus.transferMap_reindexPhysical_equiv]; exact hμ)
      rwa [show Kraus.mapLM K' = Kraus.mapLM K from hmapK'] at h
  have hμ'norm : ‖μ / (rad : ℂ)‖ = 1 := by
    rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad,
      div_self hrad.ne']
  have hμ'ne1 : μ / (rad : ℂ) ≠ 1 := fun h =>
    hne (by rwa [div_eq_one_iff_eq hradC] at h)
  have hm2 : 1 < m := by
    by_contra hm1'
    have hm1 : m = 1 := le_antisymm (not_lt.mp hm1') hm_pos
    have hμ'mem : μ / (rad : ℂ) ∈
        peripheralEigenvalues (Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) K) :=
      ⟨hμ'val, hμ'norm⟩
    rw [hperiph] at hμ'mem
    obtain ⟨k, hk⟩ := hμ'mem
    apply hμ'ne1
    rw [← hk]
    subst hm1
    rw [Fin.eq_zero k]
    simp
  have hcyclicLM' := hcyclicLM
  simp only [hmapK'] at hcyclicLM
  have hcyclic : ∀ k : Fin m,
      Kraus.mapLM (ι := Fin D × Fin D) (n := Fin n) K (P (k + 1)) = P k :=
    fun k => by exact hcyclicLM k
  -- Notation for the square root of the eigenvector and the scaling factor.
  set S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ρ with hS
  have hSdet : IsUnit S.det := Matrix.PosDef.isUnit_det_cfc_sqrt hρ
  set c : ℂ := (↑((Real.sqrt rad)⁻¹) : ℂ) with hc
  have hcne : c ≠ 0 := by
    have hs : Real.sqrt rad ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrad)
    rw [hc]
    exact_mod_cast inv_ne_zero hs
  -- Words of the vertically viewed tensor act on `V * S` through words of the
  -- gauged corner letters.
  have hkey : ∀ w : List (Fin D × Fin D),
      Kraus.evalWord (verticalTensor M) w * (V * S) =
        (c⁻¹ ^ w.length) • (V * S * Kraus.evalWord K w) :=
    evalWord_verticalTensor_mul_sqrt M V B ρ rad hρ hrad hint
  -- The projector: complement of the support projection of the transported
  -- cyclic sector `V S · ran (P 0)`.
  set Y : Matrix (Fin d) (Fin n) ℂ := V * S * P 0 with hY
  set π : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.posSemidef_self_mul_conjTranspose Y).supportProj with hπ
  have hπproj : IsOrthogonalProjection π :=
    (Matrix.posSemidef_self_mul_conjTranspose Y).isOrthogonalProjection_supportProj
  have hQproj : IsOrthogonalProjection (1 - π) := hπproj.one_sub
  -- Left cancellation of `V * S`.
  have hVScancel : ∀ {Z Z' : Matrix (Fin n) (Fin n) ℂ},
      V * S * Z = V * S * Z' → Z = Z' :=
    fun hZZ => left_cancel_isometry_mul_unit hV hSdet hZZ
  -- The nonzero displaced sector index `0 - 1` in `Fin m`.
  have h01 : ((0 : Fin m) - 1) ≠ 0 := zero_sub_one_ne_zero hm2
  refine ⟨m, 1 - π, hm_pos.ne', hQproj.1, hQproj.2, ?_, ?_⟩
  · -- Word invariance for full-period words: the sector returns to itself.
    intro w hw
    have hKw : Kraus.evalWord K w * P 0 = P 0 * Kraus.evalWord K w := by
      have := MPSTensor.evalWord_mul_cyclicProj K' P hPproj hPsum hcyclicLM' (w.map e.symm) 0
      rw [show K' = Kraus.reindexPhysical e K from funext fun i ↦ by
          simpa [Kraus.reindexPhysical] using hK'K (e i), Kraus.evalWord_reindexPhysical,
        List.map_map, Equiv.self_comp_symm, List.map_id, List.length_map] at this
      rwa [hw, Fin.natCast_self, sub_zero] at this
    have hAY : Kraus.evalWord (verticalTensor M) w * Y =
        Y * ((c⁻¹ ^ w.length) • Kraus.evalWord K w) := by
      calc Kraus.evalWord (verticalTensor M) w * Y
          = Kraus.evalWord (verticalTensor M) w * (V * S) * P 0 := by
            rw [hY]; simp only [Matrix.mul_assoc]
        _ = ((c⁻¹ ^ w.length) • (V * S * Kraus.evalWord K w)) * P 0 := by
            rw [hkey w]
        _ = (c⁻¹ ^ w.length) • (V * S * (Kraus.evalWord K w * P 0)) := by
            rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = (c⁻¹ ^ w.length) • (V * S * (P 0 * Kraus.evalWord K w)) := by
            rw [hKw]
        _ = (c⁻¹ ^ w.length) • (Y * Kraus.evalWord K w) := by
            rw [hY]; simp only [Matrix.mul_assoc]
        _ = Y * ((c⁻¹ ^ w.length) • Kraus.evalWord K w) := by
            rw [Matrix.mul_smul]
    have hinv0 : (1 - π) * Kraus.evalWord (verticalTensor M) w * π = 0 :=
      Matrix.one_sub_supportProj_mul_mul_supportProj_eq_zero Y hAY
    calc (1 - π) * Kraus.evalWord (verticalTensor M) w
        = (1 - π) * Kraus.evalWord (verticalTensor M) w * 1 := by
          rw [Matrix.mul_one]
      _ = (1 - π) * Kraus.evalWord (verticalTensor M) w * (π + (1 - π)) := by
          rw [add_sub_cancel]
      _ = (1 - π) * Kraus.evalWord (verticalTensor M) w * (1 - π) := by
          rw [Matrix.mul_add, hinv0, zero_add]
  · -- Single-letter displacement: one layer moves the sector to the
    -- neighboring orthogonal sector.
    exact displaced_cyclicProj_ne_braRightMul M V S K e K' hK'K P hPproj hPsum hcyclicLM' hcyclic
      c hcne hkey hVScancel h01


/-- **The periodic-sector step for a single-letter injective matrix product
density operator, unconditionally.**

If `M`'s doubled-index tensor is (single-letter) injective, the vertically
viewed tensor has no nontrivial periodic vectors, with no further hypothesis.
Rather than needing the displaced-projector-noncommutation family at
*every* chain length, the contradiction only ever needs the commutation
family at chain
length `2`, where `ketLeftMul_eq_braRightMul_of_commute_of_isInjective`
(`TNLean/MPS/CanonicalForm/SimpleMPO/InvariantProjection.lean`) applies directly to `M`'s own
letters through injectivity's trace-pairing nondegeneracy — no horizontal
canonical-form decomposition or `SameMPV` transport is needed.

The word invariance of the constructed cyclic projector transfers to the
stacked tensor (`stackedTensor_ketLeftMul_invariant`), giving commutation with
$[H^{(2)}]^p$ unconditionally through the invariant-projection step applied to
the stack (`firstSiteMatrix_mul_mpo_comm`); positive semidefiniteness of the
density operators then removes the power (`mpo_commute_of_commute_pow`), and
injectivity turns the resulting commutation with $H^{(2)}$ into the
letter-level invariance that the displacement forbids.

**Scope restriction (single-letter injective tensors):** the source's
Proposition 4.13 allows `M` to be reducible, decomposed horizontally into
several gauge-inequivalent canonical-form blocks with weights; this theorem
covers the sub-case where `M`'s own tensor is already (single-letter)
injective.  The theorem `hasNoPeriodicVectors_verticalTensor_of_horizontalCF`
below treats BNT-refined horizontal form. -/
theorem hasNoPeriodicVectors_verticalTensor_of_isInjective
    {d D : ℕ} (M : MPOTensor d D) (hM : IsMPDO M)
    (hInj : Kraus.IsInjective M) :
    MPSTensor.HasNoPeriodicVectors (verticalTensor M) := by
  intro n V B ρ r hV hint hirr hρ hr hfix μ hμ hnorm
  by_contra hne
  obtain ⟨p, Q, hp, hQherm, hQidem, hword, hdisp⟩ :=
    exists_displaced_invariant_projector_of_periodic_vector M V B ρ r hV hint
      hirr hρ hr hfix μ hμ hnorm hne
  apply hdisp
  have hCommPow : Commute (firstSiteMatrix Q 1) (mpo M 2 ^ p) := by
    have h := firstSiteMatrix_mul_mpo_comm (stackedTensor M p) (hM.stackedTensor p) hQherm
      (stackedTensor_ketLeftMul_invariant M hword) 1
    rwa [mpo_stackedTensor] at h
  exact ketLeftMul_eq_braRightMul_of_commute_of_isInjective M
    hInj hQidem
    (mpo_commute_of_commute_pow M hM 2 (by omega) hp hCommPow)

/-- The vertically viewed tensor of an MPDO has no nontrivial periodic vectors whenever
every displaced idempotent fails to commute with the density operator at some chain length.

A periodic vector supplies a displaced projector invariant under one full period. At the
noncommuting length, full-period invariance gives commutation with the corresponding power of
the density operator, while positivity removes that power and yields a contradiction.

Source: arXiv:1606.00608, Proposition 4.13, lines 1888--1893. -/
theorem hasNoPeriodicVectors_verticalTensor_of_exists_not_commute_of_displaced
    (M : MPOTensor d D) (hM : IsMPDO M)
    (hNoncomm : ∀ {Q : Matrix (Fin d) (Fin d) ℂ}, IsIdempotentElem Q →
      ketLeftMul M Q ≠ braRightMul (ketLeftMul M Q) Q →
        ∃ N : ℕ, ¬ Commute (firstSiteMatrix Q N) (mpo M (N + 1))) :
    MPSTensor.HasNoPeriodicVectors (verticalTensor M) := by
  intro n V B ρ r hV hint hirr hρ hr hfix μ hμ hnorm
  by_contra hne
  obtain ⟨p, Q, hp, hQherm, hQidem, hword, hdisp⟩ :=
    exists_displaced_invariant_projector_of_periodic_vector M V B ρ r hV hint
      hirr hρ hr hfix μ hμ hnorm hne
  obtain ⟨N, hN⟩ := hNoncomm hQidem hdisp
  apply hN
  have hCommPow : Commute (firstSiteMatrix Q N) (mpo M (N + 1) ^ p) := by
    have h := firstSiteMatrix_mul_mpo_comm (stackedTensor M p)
      (hM.stackedTensor p) hQherm (stackedTensor_ketLeftMul_invariant M hword) N
    rwa [mpo_stackedTensor] at h
  exact mpo_commute_of_commute_pow M hM (N + 1) (by omega) hp hCommPow

/-- **The periodic-sector step for an MPDO in BNT-refined
horizontal form.**

The vertically viewed tensor of an MPDO in BNT-refined horizontal
form has no nontrivial periodic vector.  A periodic vector supplies an
orthogonal projector displaced by one vertical layer and invariant under every
word of one full period.  The BNT-refined horizontal form shows that this
displacement forces noncommutation with the density operator at some positive
length.
Full-period invariance gives commutation with the corresponding power of that
density operator, while positivity removes the power and gives a
contradiction.

This proves the periodic-sector paragraph of arXiv:1606.00608,
Proposition 4.13, lines 1888--1893, only under the stronger BNT-refined
horizontal hypothesis.  One noncommuting length is enough; the source states
the stronger all-length inequality, but the contradiction is pointwise in the
length.
-/
theorem hasNoPeriodicVectors_verticalTensor_of_horizontalCF
    (M : MPOTensor d D) (hM : IsMPDO M) (hHorizontal : IsHorizontalCF M) :
    MPSTensor.HasNoPeriodicVectors (verticalTensor M) := by
  exact hasNoPeriodicVectors_verticalTensor_of_exists_not_commute_of_displaced M hM
    fun hQidem hdisp => hHorizontal.exists_not_commute_of_displaced M hQidem hdisp

end MPOTensor
