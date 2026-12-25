/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Eigenspace.Zero
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.Irreducible.SpectralRadius
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.Examples.Wielandt.CyclicIndex
import TNLean.MPS.FundamentalTheorem.Compression.RingEmbedding
import TNLean.MPS.FundamentalTheorem.SectorBNT.NormalGauge
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible

/-!
# A generic tensor is normal

For at least two matrices of positive size `D` there is a nonzero polynomial in the entries such
that every tensor at which it does not vanish is normal: products of some fixed length span all
matrices. For a normal tensor the transfer map has a positive eigenvalue `r` that is a simple root
of the characteristic polynomial, and all other eigenvalues have a smaller modulus. So a generic
tensor has a unique largest eigenvalue without Jordan blocks. With one matrix this fails for
`D ≥ 2`.

The polynomial is the determinant of a fixed system of combinations of products, chosen so that
they are the matrix units for the cyclic tensor of the Wielandt bound.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section II.D, line 434]
-/

@[expose] public section

open Matrix MPTensor
open scoped ComplexOrder TNOperatorSpace

namespace MPSTensor

variable {d D : ℕ}

private lemma exists_isNBlkInjective (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ (A : MPSTensor d D) (N : ℕ), 0 < N ∧ Kraus.IsNBlkInjective A N := by
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨B, N, hN, hB⟩ : ∃ (B : MPSTensor 2 D) (N : ℕ), 0 < N ∧ Kraus.IsNBlkInjective B N := by
    rcases Nat.lt_or_ge 1 D with h | h
    · exact ⟨_, CyclicWielandt.isNormal h⟩
    · obtain rfl : D = 1 := by omega
      refine ⟨fun _ ↦ 1, 1, one_pos, eq_top_iff.mpr fun X _ ↦ ?_⟩
      have h1 : X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [h1]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ ↦ 0, ?_⟩)
      simp [Kraus.evalWord]
  let ι : Fin 2 → Fin d := Fin.castLE hd
  let A : MPSTensor d D := fun i ↦ if h : i.val < 2 then B ⟨i.val, h⟩ else 0
  have hA (w : List (Fin 2)) : Kraus.evalWord A (w.map ι) = Kraus.evalWord B w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, Kraus.evalWord, Kraus.evalWord, ih]
      congr 1
      exact dite_eq_left i.isLt
  refine ⟨A, N, hN, eq_top_iff.mpr ?_⟩
  rw [← hB]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  refine Submodule.subset_span ⟨ι ∘ w, ?_⟩
  change Kraus.evalWord A (List.ofFn (ι ∘ w)) = _
  rw [← List.map_ofFn, hA]

/-- **A generic tensor is normal.** There is a nonzero polynomial in the entries of `d ≥ 2` matrices
of size `D ≥ 1` such that all tensors at which it does not vanish are normal.
Source: CPGSV21, line 434. -/
theorem exists_mvPolynomial_isNormal (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 → Kraus.IsNormal A := by
  obtain ⟨A₀, N, hN, hA₀⟩ := exists_isNBlkInjective hd hD
  have hc (q : Fin D × Fin D) : ∃ c : (Fin N → Fin d) → ℂ,
      ∑ w, c w • Kraus.evalWord A₀ (List.ofFn w) = Matrix.single q.1 q.2 1 :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hA₀.span_eq_top ▸ Submodule.mem_top)
  choose c hc using hc
  let T : Fin d → Matrix (Fin D) (Fin D) (MvPolynomial (Fin d × Fin D × Fin D) ℂ) :=
    fun i ↦ Matrix.of fun k l ↦ MvPolynomial.X (i, k, l)
  let P : Matrix (Fin D × Fin D) (Fin D × Fin D) (MvPolynomial (Fin d × Fin D × Fin D) ℂ) :=
    Matrix.of fun q s ↦ ∑ w, MvPolynomial.C (c q w) * evalWordR T (List.ofFn w) s.1 s.2
  let b (A : MPSTensor d D) (q : Fin D × Fin D) : Matrix (Fin D) (Fin D) ℂ :=
    ∑ w, c q w • Kraus.evalWord A (List.ofFn w)
  have hP (A : MPSTensor d D) :
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) P.det =
        (Matrix.of fun q s : Fin D × Fin D ↦ b A q s.1 s.2).det := by
    rw [RingHom.map_det]
    congr 1
    ext q s
    have hT : A = fun i ↦ Matrix.complexOfRing
        (MvPolynomial.eval fun q ↦ A q.1 q.2.1 q.2.2) (T i) := by
      funext i; ext k l; simp [T, Matrix.complexOfRing]
    have hw (w : Fin N → Fin d) := evalWord_complexOfRing
      (MvPolynomial.eval fun q : Fin d × Fin D × Fin D ↦ A q.1 q.2.1 q.2.2) T (List.ofFn w)
    rw [← hT] at hw
    simp [P, b, hw, Matrix.sum_apply, Matrix.complexOfRing]
  refine ⟨P.det, fun h ↦ ?_, fun A hA ↦ ⟨N, hN, ?_⟩⟩
  · have h1 := hP A₀
    have h2 : (Matrix.of fun q s : Fin D × Fin D ↦ b A₀ q s.1 s.2) = 1 := by
      ext q s
      rw [Matrix.of_apply, show b A₀ q = _ from hc q]
      simp [Matrix.single_apply, Matrix.one_apply, Prod.ext_iff]
    rw [h, map_zero, h2, Matrix.det_one] at h1
    exact zero_ne_one h1
  · rw [hP] at hA
    have hli : LinearIndependent ℂ (b A) := by
      have h1 := Matrix.linearIndependent_rows_of_det_ne_zero hA
      exact LinearIndependent.of_comp (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm.toLinearMap h1
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
    refine eq_top_iff.mpr (hspan ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨q, rfl⟩
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

/-- **The largest eigenvalue of a normal tensor.** The transfer map has an eigenvalue `r > 0` that
is a simple root of the characteristic polynomial, and all other eigenvalues have a smaller modulus.
Source: CPGSV21, line 434. -/
theorem exists_simple_leading_eigenvalue_of_isNormal (hD : 0 < D) {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) :
    ∃ r : ℝ, 0 < r ∧ (Kraus.mapLM A).charpoly.rootMultiplicity (r : ℂ) = 1 ∧
      ∀ z : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) z → z ≠ r → ‖z‖ < r := by
  have : NeZero D := ⟨hD.ne'⟩
  have hirr := isIrreducibleMap_transferMap_of_isNormal A hA
  have hpos := Kraus.isPositiveMap_mapLM A
  have hne : ∃ i, A i ≠ 0 := by
    by_contra! h0
    obtain ⟨N, hN, hspan⟩ := hA
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Kraus.wordSpan A N := hspan ▸ Submodule.mem_top
    have h2 : Kraus.wordSpan A N ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp [List.ofFn_succ, h0]
    exact one_ne_zero ((Submodule.mem_bot ℂ).mp (h2 h1))
  obtain ⟨R, r, hR, hr, hRr⟩ := exists_posDef_transferMap_eigenvector_of_irreducible A
    (isIrreducibleFamily_of_isNormal A hA) hne
  have hR0 : R ≠ 0 := hR.isUnit.ne_zero
  obtain ⟨L, r', -, -, hL, hLr, -⟩ := exists_posDef_eigenvector_of_irreducible_positive_of_ne_zero
    (Kraus.mapLM fun i ↦ (A i)ᴴ) (Kraus.isPositiveMap_mapLM _)
    (Kraus.isIrreducibleMap_mapLM_conjTranspose A hirr)
    (Kraus.mapLM_ne_zero_of_exists_ne_zero _ (hne.imp fun i hi ↦ by simpa using hi))
  have hdual (Y : Matrix (Fin D) (Fin D) ℂ) :
      (L * Kraus.mapLM A Y).trace = (r' : ℂ) * (L * Y).trace := by
    rw [Kraus.trace_mul_mapLM_adjoint A rfl, hLr, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hLR : (L * R).trace ≠ 0 := (hL.trace_mul_pos_of_posSemidef_of_ne_zero hR.posSemidef hR0).ne'
  have hrr : (r' : ℂ) = r := by
    have h := hdual R
    rw [hRr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
    exact (mul_right_cancel₀ hLR h).symm
  refine ⟨r, hr, ?_, fun z hz hzr ↦ ?_⟩
  · have hE := eigenspace_eq_span_of_irreducible_positive _ hpos hirr hr.le hR hRr
    have hmax : Module.End.maxGenEigenspace (Kraus.mapLM A) (r : ℂ) =
        Module.End.eigenspace (Kraus.mapLM A) (r : ℂ) := by
      refine le_antisymm (fun Y hY ↦ ?_) Module.End.eigenspace_le_maxGenEigenspace
      have hstep (Y : Matrix (Fin D) (Fin D) ℂ)
          (hY : Kraus.mapLM A Y - (r : ℂ) • Y ∈ Module.End.eigenspace (Kraus.mapLM A) (r : ℂ)) :
          Kraus.mapLM A Y - (r : ℂ) • Y = 0 := by
        rw [hE, Submodule.mem_span_singleton] at hY
        obtain ⟨c, hc⟩ := hY
        have h := congrArg (fun Z ↦ (L * Z).trace) hc
        simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, hdual, hrr,
          smul_eq_mul, sub_self] at h
        rw [← hc, (mul_eq_zero.mp h).resolve_right hLR, zero_smul]
      have hmem (Y : Matrix (Fin D) (Fin D) ℂ) : Y ∈ Module.End.eigenspace (Kraus.mapLM A) (r : ℂ) ↔
          (Kraus.mapLM A - (r : ℂ) • 1 : Module.End ℂ _) Y = 0 := by
        rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
        rfl
      have hpow (k : ℕ) (Y : Matrix (Fin D) (Fin D) ℂ) :
          ((Kraus.mapLM A - (r : ℂ) • 1 : Module.End ℂ _) ^ (k + 1)) Y = 0 →
            (Kraus.mapLM A - (r : ℂ) • 1 : Module.End ℂ _) Y = 0 := by
        induction k generalizing Y with
        | zero => simp only [zero_add, pow_one, imp_self]
        | succ k ih =>
          intro hk
          rw [pow_succ, mul_apply_eq_comp] at hk
          exact hstep Y ((hmem _).mpr (ih _ hk))
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hY
      refine (hmem Y).mpr (hpow k Y ?_)
      rw [pow_succ', mul_apply_eq_comp, hk, map_zero]
    rw [← LinearMap.finrank_maxGenEigenspace_eq, hmax, hE, finrank_span_singleton hR0]
  · have hle (μ : ℂ) (hμ : Module.End.HasEigenvalue (Kraus.mapLM A) μ) : ‖μ‖ ≤ ‖(r : ℂ)‖ := by
      have hmem : μ ∈ spectrum ℂ
          (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ) (Kraus.mapLM A)) := by
        rw [AlgEquiv.spectrum_eq]
        exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hμ
      have h : ‖μ‖ₑ ≤ spectralRadius ℂ
          (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ) (Kraus.mapLM A)) :=
        le_iSup₂ (f := fun (k : ℂ) _ ↦ ‖k‖ₑ) μ (spectrum_subset_quasispectrum ℂ _ hmem)
      rw [spectralRadius_eq_of_posDef_eigenvector_of_positive _ hpos R r hR hr hRr] at h
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp (by rwa [ofReal_norm])
    have hrE : Module.End.HasEigenvalue (Kraus.mapLM A) (r : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hRr, hR0⟩
    obtain ⟨hr0, B, ζ, K, ρ, -, -, hK, hB, hBn, -, -, -, hAB, -⟩ :=
      exists_normalGauge_of_isNormal hA hrE hle
    refine lt_of_le_of_ne ((hle z hz).trans_eq (by simp [hr.le])) fun h ↦ hzr ?_
    have h1 := (isPrimitive_transferMap_of_isNormal B hBn ⟨K, hK, hB⟩).unique_peripheral _
      ((hAB z).mp hz) (by rw [norm_div, h]; simp [hr.ne', abs_of_pos hr])
    rwa [div_eq_one_iff_eq hr0] at h1

end MPSTensor
