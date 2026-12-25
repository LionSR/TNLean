/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.RFP.BoundaryClosure
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Complex.Module
import TNLean.MPS.CanonicalForm.Correlation.DecayingCorrelations
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Correlations between the two ends of an open chain

The ground states of the parent Hamiltonian of a normal tensor `A` on an open chain are the vectors
`w ↦ tr(A^w C)`, one for each boundary matrix `C`. Unless `C` has rank at most one, two observables
on fixed numbers of sites at the two ends have a connected correlation that converges to a nonzero
limit as the chain grows. A rank-one `C = u vᵀ` assigns one vector to each end.

If the chain has a symmetry whose virtual representation is irreducible of dimension at least two,
the boundary matrix of an invariant ground state is not of rank one, by Schur's lemma. Every
invariant ground state of a nontrivial symmetry-protected phase therefore has long-range
correlations between its ends. The singlet of the open AKLT chain is the case `C = 1`.

## Main declarations

* `MPSTensor.boundaryExpectation`: expectation values in the state `w ↦ tr(A^w C)`.
* `MPSTensor.exists_tendsto_edgeCorrelation`: the ends are correlated at every distance.
* `MPSTensor.ne_vecMulVec_of_forall_mul_eq_smul`: the boundary matrix of an invariant state.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 1174 of `Papers/2011.12127/TN-Review-main.tex`]
  (https://arxiv.org/abs/2011.12127)
-/

public section

open Filter Matrix MPTensor
open scoped Topology

namespace MPSTensor

variable {d D : ℕ}

/-- The expectation value of `O` in the state `w ↦ tr(A^w C)` of an open chain. -/
noncomputable def boundaryExpectation (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) : ℂ :=
  (star (groundSpaceMap A N C) ⬝ᵥ O *ᵥ groundSpaceMap A N C) /
    (star (groundSpaceMap A N C) ⬝ᵥ groundSpaceMap A N C)

private theorem star_dotProduct_groundSpaceMap (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ)
    {N : ℕ} (O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    star (groundSpaceMap A N C) ⬝ᵥ O *ᵥ groundSpaceMap A N C =
      LinearMap.trace ℂ _ (physicalObservableTransfer A N O * boundaryConj C) := by
  rw [trace_physicalObservableTransfer_comp_conj, Finset.sum_comm]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring

section Limit

open scoped Matrix.Norms.Operator

variable {A : MPSTensor d D} {ρ : Matrix (Fin D) (Fin D) ℂ}

private theorem tendsto_trace_mul_pow_mul [NeZero D] (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    (F G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)) :
    Tendsto (fun n : ℕ => LinearMap.trace ℂ _ (F * Kraus.mapLM A ^ n * G)) atTop
      (𝓝 ((G (F ρ)).trace / ρ.trace)) := by
  let T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.trace ℂ _ ∘ₗ LinearMap.mulRight ℂ G ∘ₗ LinearMap.mulLeft ℂ F
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D) (Fin D) ℂ)
  have hcont : Continuous (T ∘ₗ Φ.symm.toLinearMap) := LinearMap.continuous_of_finiteDimensional _
  have h := (hcont.tendsto _).comp hP.transferMap_pow_tendsto_fixedPointProj
  have hval : T (fixedPointProj ρ hP.trace_ne_zero) = (G (F ρ)).trace / ρ.trace := by
    have h1 : F * fixedPointProj ρ hP.trace_ne_zero * G =
        ((ρ.trace)⁻¹ • Matrix.traceLinearMap (Fin D) ℂ ℂ ∘ₗ G).smulRight (F ρ) := by
      refine LinearMap.ext fun X => ?_
      simp [fixedPointProj, div_eq_inv_mul]
    change LinearMap.trace ℂ _ (F * fixedPointProj ρ hP.trace_ne_zero * G) = _
    rw [h1, LinearMap.trace_smulRight]
    simp [div_eq_inv_mul]
  simpa [Function.comp_def, T, Φ, ← hval] using h

private theorem trace_mapLM_pow (hP : Kraus.HasComplementaryFixedPointGap A ρ) (n : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) : ((Kraus.mapLM A ^ n) X).trace = X.trace := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    exact (Kraus.isChannel_mapLM A hP.norm).tp X

private theorem mapLM_pow_fixed (hP : Kraus.HasComplementaryFixedPointGap A ρ) (n : ℕ) :
    (Kraus.mapLM A ^ n) ρ = ρ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, hP.fixedPoint_is_fixed, ih]

/-- The unnormalized limit of the expectation of `O₂` at one end and `O₁` at the other. -/
private noncomputable def edgeForm (A : MPSTensor d D) (C ρ : Matrix (Fin D) (Fin D) ℂ) {L : ℕ}
    (O₂ O₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) : ℂ :=
  (physicalObservableTransferₗ A L O₁ (C * physicalObservableTransferₗ A L O₂ ρ * Cᴴ)).trace

private theorem edgeForm_one_left (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    (C : Matrix (Fin D) (Fin D) ℂ) {L : ℕ} (O₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    edgeForm A C ρ 1 O₁ = (physicalObservableTransferₗ A L O₁ (C * ρ * Cᴴ)).trace := by
  rw [edgeForm, physicalObservableTransferₗ_apply A L 1, physicalObservableTransfer_one,
    mapLM_pow_fixed hP]

private theorem edgeForm_one_right (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    (C : Matrix (Fin D) (Fin D) ℂ) {L : ℕ} (O₂ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    edgeForm A C ρ O₂ 1 = (C * physicalObservableTransferₗ A L O₂ ρ * Cᴴ).trace := by
  rw [edgeForm, physicalObservableTransferₗ_apply A L 1, physicalObservableTransfer_one,
    trace_mapLM_pow hP]

private theorem tendsto_star_dotProduct [NeZero D] (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    (C : Matrix (Fin D) (Fin D) ℂ) {L : ℕ} (O₂ O₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    Tendsto (fun n : ℕ => star (groundSpaceMap A (L + n + L) C) ⬝ᵥ
      appendObservable (appendObservable O₂ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) O₁ *ᵥ
        groundSpaceMap A (L + n + L) C) atTop (𝓝 (edgeForm A C ρ O₂ O₁ / ρ.trace)) := by
  have h := tendsto_trace_mul_pow_mul hP (physicalObservableTransfer A L O₂)
    (physicalObservableTransfer A L O₁ * boundaryConj C)
  simpa only [star_dotProduct_groundSpaceMap, physicalObservableTransfer_appendObservable,
    physicalObservableTransfer_one, mul_assoc, edgeForm, physicalObservableTransferₗ_apply,
    mul_apply_eq_comp, boundaryConj_apply, Matrix.mul_assoc] using h

/-- Conjugation by a matrix that is not of rank one has more than one direction in its range. -/
private theorem exists_smul_sub_smul_ne_zero {C : Matrix (Fin D) (Fin D) ℂ}
    (hC : ∀ u v, C ≠ vecMulVec u v) {R : Matrix (Fin D) (Fin D) ℂ} (hR : R.trace ≠ 0) :
    ∃ Y, R.trace • (C * Y * Cᴴ) - (C * Y * Cᴴ).trace • R ≠ 0 := by
  by_contra! h
  obtain ⟨b, k, hbk⟩ : ∃ b k, C b k ≠ 0 := by
    by_contra! h0
    exact hC 0 0 (by ext i j; simp [h0])
  refine hC (fun a => (R.trace)⁻¹ * R a b * (star (C b k))⁻¹)
    (fun j => (C * single j k 1 * Cᴴ).trace) ?_
  ext a j
  have h1 := congrFun (congrFun (sub_eq_zero.mp (h (single j k 1))) a) b
  have h2 : (C * single j k (1 : ℂ) * Cᴴ) a b = C a j * star (C b k) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [Matrix.single_mul_apply_same]
    · intro x _ hx
      simp [Matrix.single_mul_apply_of_ne, hx]
    · simp
  rw [Matrix.smul_apply, Matrix.smul_apply, h2, smul_eq_mul, smul_eq_mul] at h1
  have hs : star (C b k) ≠ 0 := star_ne_zero.mpr hbk
  rw [vecMulVec_apply]
  field_simp
  linear_combination h1

private theorem exists_edgeForm_ne [NeZero D] (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    {C : Matrix (Fin D) (Fin D) ℂ} (hC : ∀ u v, C ≠ vecMulVec u v)
    (ht : (C * ρ * Cᴴ).trace ≠ 0) {L : ℕ} (hL : Kraus.IsNBlkInjective A L) :
    ∃ O₂ O₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
      (C * ρ * Cᴴ).trace * edgeForm A C ρ O₂ O₁ -
        edgeForm A C ρ O₂ 1 * edgeForm A C ρ 1 O₁ ≠ 0 := by
  obtain ⟨Y, hY⟩ := exists_smul_sub_smul_ne_zero hC ht
  set R := C * ρ * Cᴴ
  set M := R.trace • (C * Y * Cᴴ) - (C * Y * Cᴴ).trace • R with hM
  obtain ⟨O₂, hO₂⟩ := exists_physicalObservableTransfer_eq hL
    (((ρ.trace)⁻¹ • Matrix.traceLinearMap (Fin D) ℂ ℂ).smulRight Y)
  obtain ⟨O₁, hO₁⟩ := exists_physicalObservableTransfer_eq hL (LinearMap.mulLeft ℂ Mᴴ)
  have h2 : physicalObservableTransferₗ A L O₂ ρ = Y := by
    rw [physicalObservableTransferₗ_apply, hO₂]
    simp [hP.trace_ne_zero]
  refine ⟨O₂, O₁, ?_⟩
  rw [edgeForm_one_left hP, edgeForm_one_right hP, edgeForm, h2,
    physicalObservableTransferₗ_apply A L O₁, hO₁]
  have h3 : R.trace * (Mᴴ * (C * Y * Cᴴ)).trace - (C * Y * Cᴴ).trace * (Mᴴ * R).trace =
      (Mᴴ * M).trace := by
    rw [show (Mᴴ * M).trace = _ from congrArg (fun Z => (Mᴴ * Z).trace) hM]
    simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
  simp only [LinearMap.mulLeft_apply]
  rw [h3]
  open scoped ComplexOrder in
  exact fun h => hY (trace_conjTranspose_mul_self_eq_zero_iff.mp h)

/-- A form that is complex linear and nonzero is nonzero on a Hermitian matrix. -/
private theorem exists_isHermitian_ne_zero {n : Type*} (φ : Matrix n n ℂ → ℂ)
    (hφ : ∀ a b, φ (a + Complex.I • b) = φ a + Complex.I * φ b) {O : Matrix n n ℂ}
    (hO : φ O ≠ 0) : ∃ H, H.IsHermitian ∧ φ H ≠ 0 := by
  by_contra! h
  refine hO ?_
  rw [← realPart_add_I_smul_imaginaryPart O, hφ, h _ (realPart O).property,
    h _ (imaginaryPart O).property]
  simp

private theorem exists_isHermitian_edgeForm_ne [NeZero D]
    (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    {C : Matrix (Fin D) (Fin D) ℂ} (hC : ∀ u v, C ≠ vecMulVec u v)
    (ht : (C * ρ * Cᴴ).trace ≠ 0) {L : ℕ} (hL : Kraus.IsNBlkInjective A L) :
    ∃ O₂ O₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, O₂.IsHermitian ∧ O₁.IsHermitian ∧
      (C * ρ * Cᴴ).trace * edgeForm A C ρ O₂ O₁ -
        edgeForm A C ρ O₂ 1 * edgeForm A C ρ 1 O₁ ≠ 0 := by
  obtain ⟨P₂, P₁, h⟩ := exists_edgeForm_ne hP hC ht hL
  obtain ⟨O₂, hO₂, h⟩ := exists_isHermitian_ne_zero (fun O => (C * ρ * Cᴴ).trace *
    edgeForm A C ρ O P₁ - edgeForm A C ρ O 1 * edgeForm A C ρ 1 P₁) (fun a b => by
      simp only [edgeForm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul,
        smul_eq_mul]
      ring) h
  obtain ⟨O₁, hO₁, h⟩ := exists_isHermitian_ne_zero (fun O => (C * ρ * Cᴴ).trace *
    edgeForm A C ρ O₂ O - edgeForm A C ρ O₂ 1 * edgeForm A C ρ 1 O) (fun a b => by
      simp only [edgeForm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        trace_add, trace_smul, smul_eq_mul]
      ring) h
  exact ⟨O₂, O₁, hO₂, hO₁, h⟩

end Limit

/-- A change of gauge and scale of the tensor changes the boundary matrix by conjugation. -/
private theorem boundaryExpectation_eq_of_gauge {A B : MPSTensor d D} {ζ : ℂ} (hζ : ζ ≠ 0)
    {X : GL (Fin D) ℂ} (hX : ∀ i, B i = X * (ζ • A) i * (X⁻¹ : GL (Fin D) ℂ))
    (C : Matrix (Fin D) (Fin D) ℂ) {N : ℕ} (O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    boundaryExpectation B (X * C * (X⁻¹ : GL (Fin D) ℂ)) O = boundaryExpectation A C O := by
  have hXX : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * X = 1 := X.inv_mul
  have hword (w : List (Fin d)) : Kraus.evalWord B w * X = X * Kraus.evalWord (ζ • A) w :=
    Kraus.evalWord_intertwine _ _ _ (fun i => by rw [hX, Matrix.mul_assoc, hXX, Matrix.mul_one]) w
  have hψ : groundSpaceMap B N (X * C * (X⁻¹ : GL (Fin D) ℂ)) =
      ζ ^ N • groundSpaceMap A N C := by
    ext σ
    have h1 := Kraus.evalWord_smul ζ A (List.ofFn σ)
    rw [List.length_ofFn] at h1
    rw [groundSpaceMap_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (Kraus.evalWord B _), hword,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hXX, Matrix.mul_one,
      show Kraus.evalWord (ζ • A) (List.ofFn σ) = _ from h1, Pi.smul_apply, groundSpaceMap_apply,
      Matrix.smul_mul, trace_smul]
  have h0 : ζ ^ N * star (ζ ^ N) ≠ 0 :=
    mul_ne_zero (pow_ne_zero N hζ) (star_ne_zero.mpr (pow_ne_zero N hζ))
  simp only [boundaryExpectation, hψ, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ h0]

/-- **The two ends of an open chain are correlated at every distance.** Let the words of length `L`
of a normal tensor `A` span the matrix algebra and let `C` be a boundary matrix that is not of rank
at most one. Then there are Hermitian observables on `L` sites at the two ends whose connected
correlation in the state `w ↦ tr(A^w C)` converges to a nonzero number as the chain grows.
Source: arXiv:2011.12127, line 1174. -/
theorem exists_tendsto_edgeCorrelation {A : MPSTensor d D} {L : ℕ} (hL0 : 0 < L)
    (hL : Kraus.IsNBlkInjective A L) {C : Matrix (Fin D) (Fin D) ℂ}
    (hC : ∀ u v, C ≠ vecMulVec u v) :
    ∃ O₂ O₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, O₂.IsHermitian ∧ O₁.IsHermitian ∧
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n : ℕ =>
        let E := fun P₂ P₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ => boundaryExpectation A C
          (appendObservable (appendObservable P₂
            (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) P₁)
        E O₂ O₁ - E O₂ 1 * E 1 O₁) atTop (𝓝 c) := by
  have : NeZero D := ⟨by rintro rfl; exact hC 0 0 (Subsingleton.elim _ _)⟩
  obtain ⟨B, ζ, ρ, hζ, hgauge, -, hP, hρ, -⟩ :=
    exists_hasComplementaryFixedPointGap_gauge_of_isNormal (A := A) ⟨L, hL0, hL⟩
  have hBL : Kraus.IsNBlkInjective B L :=
    isNBlkInjective_of_gaugeEquiv ((isNBlkInjective_smul_iff hζ A L).mpr hL) hgauge
  obtain ⟨X, hX⟩ := hgauge
  set C' : Matrix (Fin D) (Fin D) ℂ := X * C * (X⁻¹ : GL (Fin D) ℂ) with hC'
  have hXX : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * X = 1 := X.inv_mul
  have hback : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * C' * X = C := by
    rw [hC', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXX, Matrix.one_mul, Matrix.mul_assoc, hXX,
      Matrix.mul_one]
  have hC1 (u v) : C' ≠ vecMulVec u v := fun h => hC ((X⁻¹ : GL (Fin D) ℂ).val *ᵥ u) (v ᵥ* X.val) <|
    by rw [← hback, h, mul_vecMulVec, vecMulVec_mul]
  have ht : (C' * ρ * C'ᴴ).trace ≠ 0 := by
    open scoped ComplexOrder in
    intro h
    have hne : C'ᴴ * C' ≠ 0 := fun h0 => hC1 0 0 <| by
      simpa using conjTranspose_mul_self_eq_zero.mp h0
    refine (Matrix.PosDef.trace_mul_pos_of_posSemidef_of_ne_zero hρ
      (posSemidef_conjTranspose_mul_self C') hne).ne' ?_
    rw [← h, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  obtain ⟨O₂, O₁, hO₂, hO₁, hne⟩ := exists_isHermitian_edgeForm_ne hP hC1 ht hBL
  have h11 : edgeForm B C' ρ (1 : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) 1 =
      (C' * ρ * C'ᴴ).trace := by
    rw [edgeForm_one_right hP, physicalObservableTransferₗ_apply, physicalObservableTransfer_one,
      mapLM_pow_fixed hP]
  have happ (n : ℕ) : appendObservable (appendObservable
      (1 : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ)
      (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ))
      (1 : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) = 1 := by
    simp [appendObservable]
  have hlim (P₂ P₁ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
      Tendsto (fun n : ℕ => boundaryExpectation A C (appendObservable (appendObservable P₂
        (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) P₁)) atTop
        (𝓝 (edgeForm B C' ρ P₂ P₁ / edgeForm B C' ρ
          (1 : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) 1)) := by
    have h := (tendsto_star_dotProduct hP C' P₂ P₁).div (tendsto_star_dotProduct hP C' 1 1)
      (div_ne_zero (h11 ▸ ht) hP.trace_ne_zero)
    rw [div_div_div_cancel_right₀ hP.trace_ne_zero] at h
    refine h.congr fun n => ?_
    rw [← boundaryExpectation_eq_of_gauge hζ hX, boundaryExpectation]
    simp only [Pi.div_apply, happ, one_mulVec, hC']
  refine ⟨O₂, O₁, hO₂, hO₁, _, ?_, (hlim O₂ O₁).sub ((hlim O₂ 1).mul (hlim 1 O₁))⟩
  rw [← h11] at ht
  refine fun h => hne ?_
  rw [← h11]
  field_simp at h
  linear_combination h

/-- **The boundary matrix of an invariant state.** Let the matrices `X g` have no common invariant
subspace except the trivial ones, let `D ≥ 2`, and let a nonzero `C` satisfy
`X g C (X g)⁻¹ = χ g C`. Then `C` is not of rank one.
Source: arXiv:2011.12127, line 1174. -/
theorem ne_vecMulVec_of_forall_mul_eq_smul {G : Type*} (hD : 2 ≤ D)
    {X : G → Matrix (Fin D) (Fin D) ℂ}
    (hirr : ∀ W : Submodule ℂ (Fin D → ℂ), (∀ g, ∀ w ∈ W, X g *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    {C : Matrix (Fin D) (Fin D) ℂ} (hC0 : C ≠ 0) {χ : G → ℂ}
    (hC : ∀ g, X g * C = χ g • (C * X g)) (u v : Fin D → ℂ) : C ≠ vecMulVec u v := by
  rintro rfl
  have hu : u ≠ 0 := fun h => hC0 (by simp [h])
  have hv : v ≠ 0 := fun h => hC0 (by simp [h])
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hW := hirr (Submodule.span ℂ {u}) fun g w hw => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [mulVec_smul]
    refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr
      ⟨(v k)⁻¹ * (χ g * (v ᵥ* X g) k), ?_⟩)
    have h := hC g
    rw [mul_vecMulVec, vecMulVec_mul] at h
    ext i
    have hi := congrFun (congrFun h i) k
    simp only [vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [show v k ≠ 0 from hk]
    linear_combination -hi
  obtain h | h := hW
  · exact hu (Submodule.span_singleton_eq_bot.mp h)
  · have h1 := finrank_span_singleton (K := ℂ) hu
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    omega

end MPSTensor
