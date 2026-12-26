/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalFaithfulSupport
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.FundamentalTheorem.TimeReversalIndex
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive
import QICLean.Kraus.Word
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Reflection-invariant matrix product states

The state of a normal tensor \(A\) is invariant under the reflection of the chain if and only if
\((A^i)^{\mathsf T}=\varepsilon X^{-1}A^iX\) for all \(i\), with one invertible matrix \(X\) and a
sign \(\varepsilon\).

**Local fix (reflection criterion):** the source states the criterion with a unitary matrix and
without the sign, for matrices with \(\sum_aV_a^\dagger V_a=1\). Then \(\sum_aV_aV_a^\dagger=1\) as
well (`sum_mul_conjTranspose_eq_one_of_transpose_eq`), which need not hold, and the sign \(-1\)
occurs for the state of Affleck, Kennedy, Lieb and Tasaki. Documented in
`docs/paper-gaps/nachtergaele96_reflection_criterion.tex`.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Section 5, lines 2334--2368](https://arxiv.org/abs/cond-mat/9410110)
-/

public section

open Matrix Filter
open MPTensor SpinChain
open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The amplitudes of the transposed matrices are those of the reflected configurations. -/
theorem mpv_transpose_apply (A : MPTensor α (Fin D)) {N : ℕ} (σ : Fin N → α) :
    mpv (fun i ↦ (A i)ᵀ) σ = mpv A (σ ∘ Fin.rev) := by
  rw [mpv_eq, mpv_eq, coeff_eq, coeff_eq, ← trace_transpose, Kraus.evalWord_transpose,
    ← List.ofFn_reverse]
  simp only [transpose_transpose]

/-- The transposed matrices of a normal tensor form a normal tensor. -/
theorem isNormal_transpose {A : MPTensor α (Fin D)} (hA : Kraus.IsNormal A) :
    Kraus.IsNormal fun i ↦ (A i)ᵀ := by
  obtain ⟨N, hN, h⟩ := hA
  refine ⟨N, hN, ?_⟩
  have h1 := congrArg (Submodule.map (transposeLinearEquiv (Fin D) (Fin D) ℂ ℂ).toLinearMap)
    h.span_eq_top
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h1
  rw [Kraus.IsNBlkInjective, eq_top_iff, ← h1, Submodule.span_le]
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  change (Kraus.evalWord A (List.ofFn σ))ᵀ ∈ _
  rw [Kraus.evalWord_transpose]
  simpa using Kraus.evalWord_mem_wordSpan (fun i ↦ (A i)ᵀ) (List.ofFn σ).reverse

/-- If the transposed matrices of a normal tensor are related to the tensor by a gauge and a scalar,
then the scalar is \(1\) or \(-1\), because two transpositions give its square. -/
private theorem exists_transpose_eq_of_gaugePhaseEquiv [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) (h : GaugePhaseEquiv A fun i ↦ (A i)ᵀ) :
    ∃ (X : GL (Fin D) ℂ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
      ∀ i, (A i)ᵀ = ε • (X⁻¹.val * A i * X.val) := by
  obtain ⟨X, ζ, -, hX⟩ := h
  replace hX (i) : (A i)ᵀ = ζ • (X.val * A i * X⁻¹.val) := hX i
  refine ⟨X⁻¹, ζ, ?_, fun i ↦ by rw [inv_inv]; exact hX i⟩
  let W : GL (Fin D) ℂ := ⟨X.valᵀ, X⁻¹.valᵀ, by simp [← Matrix.transpose_mul],
    by simp [← Matrix.transpose_mul]⟩
  have h1 := (gauge_phase_unique_of_isNormal hA (X := 1) (Y := (W⁻¹ * X)⁻¹) (c := ζ * ζ)
    fun i ↦ by
      have h2 := congrArg Matrix.transpose (hX i)
      rw [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, hX] at h2
      rw [inv_inv, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, _root_.mul_inv_rev,
        inv_inv, Units.val_mul, Units.val_mul]
      refine h2.trans ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rfl).1
  exact mul_self_eq_one_iff.mp h1

/-- **Reflection-invariant normal tensors.** Suppose that for infinitely many lengths of the ring
the reflected matrix product vector of a normal tensor \(A\) is a multiple of the vector itself.
Then \((A^i)^{\mathsf T}=\varepsilon X^{-1}A^iX\) with an invertible matrix \(X\) and
\(\varepsilon=1\) or \(\varepsilon=-1\). Source: arXiv:cond-mat/9410110, lines 2334--2368,
corrected. -/
theorem exists_transpose_eq_of_frequently_reflection [Finite α] [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A)
    (h : ∃ᶠ N in atTop, ∃ c : ℂ, ∀ σ : Fin N → α, mpv A (σ ∘ Fin.rev) = c * mpv A σ) :
    ∃ (X : GL (Fin D) ℂ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
      ∀ i, (A i)ᵀ = ε • (X⁻¹.val * A i * X.val) :=
  have ⟨_, hG⟩ := exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul hA (isNormal_transpose hA)
    (h.mono fun N ⟨c, hc⟩ ↦ ⟨c, fun σ ↦ by rw [mpv_transpose_apply, hc]⟩)
  exists_transpose_eq_of_gaugePhaseEquiv hA hG

/-- Conversely, matrices with \((A^i)^{\mathsf T}=\varepsilon X^{-1}A^iX\) give on every ring of
\(N\) sites a vector that the reflection multiplies by \(\varepsilon^N\). Source:
arXiv:cond-mat/9410110, lines 2334--2368. -/
theorem mpv_comp_rev_eq_of_transpose_eq {A : MPTensor α (Fin D)} {X : GL (Fin D) ℂ} {ε : ℂ}
    (h : ∀ i, (A i)ᵀ = ε • (X⁻¹.val * A i * X.val)) {N : ℕ} (σ : Fin N → α) :
    mpv A (σ ∘ Fin.rev) = ε ^ N * mpv A σ := by
  have h1 : (fun i ↦ (A i)ᵀ) = fun i ↦ ε • (X⁻¹.val * A i * X.val) := funext h
  rw [← mpv_transpose_apply, h1, mpv_smul]
  congr 1
  exact (GaugeEquiv.sameMPV (A := A) ⟨X⁻¹, fun i ↦ by simp⟩ N σ).symm

/-- The ground space of the transposed matrices consists of the reflected vectors. -/
private theorem mem_groundSpace_transpose_iff {A : MPTensor α (Fin D)} {k : ℕ}
    {ψ : (Fin k → α) → ℂ} :
    ψ ∈ groundSpace (fun i ↦ (A i)ᵀ) k ↔ (fun σ ↦ ψ (σ ∘ Fin.rev)) ∈ groundSpace A k := by
  have h (Y : Matrix (Fin D) (Fin D) ℂ) (σ : Fin k → α) :
      groundSpaceMap A k Y (σ ∘ Fin.rev) = groundSpaceMap (fun i ↦ (A i)ᵀ) k Yᵀ σ := by
    rw [groundSpaceMap_apply, groundSpaceMap_apply, ← trace_transpose, transpose_mul,
      Kraus.evalWord_transpose, ← List.ofFn_reverse, trace_mul_comm]
    simp
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨Yᵀ, funext fun σ ↦ ?_⟩
    simpa [Function.comp_assoc, Fin.rev_involutive.comp_self] using h Yᵀ (σ ∘ Fin.rev)
  · rintro ⟨Y, hY⟩
    refine ⟨Yᵀ, funext fun σ ↦ ?_⟩
    rw [← h, hY]
    simp [Function.comp_assoc, Fin.rev_involutive.comp_self]

/-- **Reflection-invariant pure states.** Let \(\omega\) be the state of the infinite chain given by
a normal tensor \(A\) with \(\sum_iA^{i\dagger}A^i=1\) and its invariant density matrix \(\rho\).
Then \(\omega\) is invariant under the reflection \(x\mapsto-x\) of the chain if and only if
\((A^i)^{\mathsf T}=\varepsilon X^{-1}A^iX\) for all \(i\), with an invertible matrix \(X\) and
\(\varepsilon=1\) or \(\varepsilon=-1\). The reflection takes an observable \(Y\) of the \(k\) sites
from \(a\) on to the one of the \(k\) sites from \(1-a-k\) on with the reversed configurations.
Source: arXiv:cond-mat/9410110, lines 2334--2368, corrected. -/
theorem quasiLocalExpectation_reflection_iff [Fintype α] [DecidableEq α] [Nonempty α] [NeZero D]
    {A : MPTensor α (Fin D)} (hA : Kraus.IsNormal A) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hfix : Kraus.mapLM A ρ = ρ) :
    (∀ (a : ℤ) (k : ℕ) (Y : Matrix (Fin k → α) (Fin k → α) ℂ),
      quasiLocalExpectation A hTP hρ.posSemidef hfix hρ.trace_pos.ne'
          (quasiLocalIntervalObservable α (1 - a - k) k
            (Y.submatrix (· ∘ Fin.rev) (· ∘ Fin.rev))) =
        quasiLocalExpectation A hTP hρ.posSemidef hfix hρ.trace_pos.ne'
          (quasiLocalIntervalObservable α a k Y)) ↔
      ∃ (X : GL (Fin D) ℂ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
        ∀ i, (A i)ᵀ = ε • (X⁻¹.val * A i * X.val) := by
  simp only [quasiLocalExpectation_quasiLocalIntervalObservable]
  constructor
  · intro h
    -- the reflection maps the ground space of every interval into itself
    have hG (k : ℕ) : groundSpace (fun i ↦ (A i)ᵀ) k = groundSpace A k := by
      obtain ⟨σ, -, -, hrep, hrange⟩ := exists_local_density_range_eq_map_groundSpace A hTP hρ k
      let e : (Fin k → α) ≃ (Fin k → α) := Fin.revPerm.arrowCongr (Equiv.refl α)
      have hσ : σ.submatrix e e = σ := Matrix.ext_iff_trace_mul_right.mpr fun Y ↦ by
        have h1 := h 0 k Y
        rw [hrep, hrep] at h1
        rw [← h1, ← trace_submatrix_equiv e (σ * _), ← submatrix_mul_equiv _ _ _ e]
        congr 2
        ext s t
        exact congrArg₂ Y (by ext; simp [e]) (by ext; simp [e])
      have hle {ψ : (Fin k → α) → ℂ} (hψ : ψ ∈ groundSpace A k) :
          (fun s ↦ ψ (s ∘ Fin.rev)) ∈ groundSpace A k := by
        have h1 : WithLp.toLp 2 ψ ∈ LinearMap.range (Matrix.toEuclideanLin σ) :=
          hrange ▸ Submodule.mem_map_of_mem hψ
        obtain ⟨φ, hφ⟩ := h1
        have h2 : WithLp.toLp 2 (fun s ↦ ψ (s ∘ Fin.rev)) ∈
            LinearMap.range (Matrix.toEuclideanLin σ) := by
          refine ⟨WithLp.toLp 2 fun s ↦ φ (s ∘ Fin.rev), ?_⟩
          ext s
          have h3 := congrFun (congrArg WithLp.ofLp hφ) (e s)
          change (σ *ᵥ _) s = ψ (e s)
          refine Eq.trans ?_ h3
          conv_lhs => rw [← hσ]
          change _ = (σ *ᵥ φ.ofLp) (e s)
          rw [mulVec, mulVec, dotProduct, dotProduct]
          exact Fintype.sum_equiv e _ _ fun t ↦ rfl
        rw [hrange] at h2
        obtain ⟨χ, hχ, h4⟩ := h2
        rwa [show χ = _ from congrArg WithLp.ofLp h4] at hχ
      ext ψ
      rw [mem_groundSpace_transpose_iff]
      refine ⟨fun hψ ↦ ?_, hle⟩
      simpa [Function.comp_def] using hle hψ
    obtain ⟨L, hL, hinj⟩ := id hA
    obtain ⟨_, hGPE⟩ := exists_gaugePhaseEquiv_of_groundSpace_eq hL hinj (isNormal_transpose hA)
      (Nat.lt_succ_self L) (hG _).symm
    exact exists_transpose_eq_of_gaugePhaseEquiv hA hGPE
  · rintro ⟨X, ε, hε, hX⟩ - k Y
    have hXi' : X.val * X⁻¹.val = 1 := Units.mul_inv X
    obtain ⟨η, hη, hXη⟩ : ∃ η : ℂ, star η * η = 1 ∧ X.valᵀ = η • X.val := by
      rcases transpose_eq_or_eq_neg_of_reflection_gauge hA hX with h1 | h1
      · exact ⟨1, by simp, by rw [h1, one_smul]⟩
      · exact ⟨-1, by simp, by rw [h1, neg_one_smul]⟩
    have hε2 : star ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
    have hXA (i) : A i * X.val = ε • (X.val * (A i)ᵀ) := by
      rw [hX, Matrix.mul_smul, smul_smul, show ε * ε = 1 by rcases hε with rfl | rfl <;> simp,
        one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXi', Matrix.one_mul]
    -- the density matrix is a multiple of \(XX^\dagger\)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, X.val * X.valᴴ = c • ρ := by
      obtain ⟨q, -, hq⟩ := exists_vectorSpreadSpan_eq_top_of_isNormal A hA
      refine Kraus.posSemidef_pow_fixedPoint_unique A hq ρ _ hρ.posSemidef (fun h0 ↦ ?_)
        (posSemidef_self_mul_conjTranspose _) (fun h0 ↦ ?_) one_pos (by rwa [pow_one]) ?_
      · exact hρ.trace_pos.ne' (by rw [h0, trace_zero])
      · exact X.ne_zero (self_mul_conjTranspose_eq_zero.mp h0)
      · have h2 : ∑ i, (A i)ᵀ * ((A i)ᵀ)ᴴ = 1 := by
          rw [← transpose_one, ← hTP, transpose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (transpose_mul _ _).symm
        rw [pow_one, Kraus.mapLM_apply, Kraus.map_apply]
        calc _ = ∑ i, X.val * ((A i)ᵀ * ((A i)ᵀ)ᴴ) * X.valᴴ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Matrix.mul_assoc, hXA, Matrix.mul_assoc _ X.valᴴ, ← conjTranspose_mul, hXA,
                conjTranspose_smul, smul_mul_smul_comm, mul_comm ε, hε2, one_smul,
                conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, h2, Matrix.mul_one]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact X.ne_zero (self_mul_conjTranspose_eq_zero.mp (hc.trans (zero_smul _ _)))
    have hw (w : List α) : Kraus.evalWord A w.reverse * X.val =
        ε ^ w.length • (X.val * (Kraus.evalWord A w)ᵀ) := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.reverse_cons, Kraus.evalWord_append,
          show Kraus.evalWord A [i] = A i by simp, Matrix.mul_assoc,
          hXA, Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul, smul_smul,
          Kraus.evalWord_cons, transpose_mul, List.length_cons, pow_succ', Matrix.mul_assoc]
    have hw' (s : Fin k → α) : Kraus.evalWord A (List.ofFn (s ∘ Fin.rev)) * X.val =
        ε ^ k • (X.val * (Kraus.evalWord A (List.ofFn s))ᵀ) := by
      simpa [List.ofFn_reverse, Function.comp_def] using hw (List.ofFn s)
    have key (s t : Fin k → α) :
        (Kraus.evalWord A (List.ofFn (s ∘ Fin.rev)) * ρ *
            (Kraus.evalWord A (List.ofFn (t ∘ Fin.rev)))ᴴ).trace =
          (Kraus.evalWord A (List.ofFn s) * ρ * (Kraus.evalWord A (List.ofFn t))ᴴ).trace := by
      refine mul_left_cancel₀ hc0 ?_
      have hεk : star (ε ^ k) * ε ^ k = 1 := by rw [star_pow, ← mul_pow, hε2, one_pow]
      have h1 : (X.valᴴ * X.val)ᵀ = X.val * X.valᴴ := by
        rw [transpose_mul, hXη, show X.valᴴᵀ = (X.valᵀ)ᴴ from rfl, hXη, conjTranspose_smul,
          smul_mul_smul_comm, mul_comm η, hη, one_smul]
      calc _ = ((Kraus.evalWord A (List.ofFn (s ∘ Fin.rev)) * X.val) *
              (Kraus.evalWord A (List.ofFn (t ∘ Fin.rev)) * X.val)ᴴ).trace := by
            rw [← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hc,
              conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = ((X.valᴴ * X.val) * ((Kraus.evalWord A (List.ofFn s))ᵀ *
              ((Kraus.evalWord A (List.ofFn t))ᵀ)ᴴ)).trace := by
            rw [hw', hw', conjTranspose_smul, smul_mul_smul_comm, mul_comm (ε ^ k), hεk, one_smul,
              conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [← trace_transpose, transpose_mul, h1, hc, transpose_mul, Matrix.mul_smul,
              trace_smul, smul_eq_mul, transpose_transpose, ← trace_mul_cycle]
            rfl
    rw [observableInsertionExpectation, observableInsertionExpectation,
      physicalObservableTransfer_apply, physicalObservableTransfer_apply]
    congr 1
    simp only [trace_sum, trace_smul]
    let e : (Fin k → α) ≃ (Fin k → α) := Fin.revPerm.arrowCongr (Equiv.refl α)
    refine Fintype.sum_equiv e _ _ fun s ↦ Fintype.sum_equiv e _ _ fun t ↦ ?_
    exact congrArg (Y (t ∘ Fin.rev) (s ∘ Fin.rev) • ·) (key s t).symm

/-- If \(\sum_aV_a^\dagger V_a=1\) and the matrices are transposed by a unitary matrix, up to a
sign, then \(\sum_aV_aV_a^\dagger=1\). So the criterion of arXiv:cond-mat/9410110, lines 2357--2364,
holds only for states whose virtual density matrix is a multiple of the identity. -/
theorem sum_mul_conjTranspose_eq_one_of_transpose_eq [Fintype α] {V : MPTensor α (Fin D)}
    (hV : ∑ a, (V a)ᴴ * V a = 1) (U : unitaryGroup (Fin D) ℂ) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ a, (V a)ᵀ = ε • (U.valᴴ * V a * U.val)) : ∑ a, V a * (V a)ᴴ = 1 := by
  have hU : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.property
  have hU' : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.property
  have hε2 : star ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have h1 (a) : (V a * (V a)ᴴ)ᵀ = U.valᴴ * ((V a)ᴴ * V a) * U.val := by
    have h2 : (V a * (V a)ᴴ)ᵀ = ((V a)ᵀ)ᴴ * (V a)ᵀ := by
      rw [transpose_mul]; rfl
    rw [h2, h a, conjTranspose_smul, smul_mul_smul_comm, hε2, one_smul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = U.valᴴ * ((V a)ᴴ * (U.val * U.valᴴ) * V a) * U.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  apply transpose_injective
  rw [transpose_sum, transpose_one]
  simp only [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hV, Matrix.mul_one, hU']

/-- A normal tensor with \(\sum_aV_a^\dagger V_a=1\) whose vectors on all rings are invariant under
reflection, although no unitary matrix satisfies the printed criterion
\(V_a^{\mathsf T}=U^\dagger V_aU\), with either sign. The matrices are
\(\operatorname{diag}(4/5,0)\) and \(\begin{pmatrix}0&1\\3/5&0\end{pmatrix}\). Counterexample to
arXiv:cond-mat/9410110, lines 2357--2364. -/
theorem exists_reflection_invariant_not_unitary_transpose :
    ∃ V : MPTensor (Fin 2) (Fin 2), Kraus.IsNormal V ∧ ∑ a, (V a)ᴴ * V a = 1 ∧
      (∀ (N : ℕ) (σ : Fin N → Fin 2), mpv V (σ ∘ Fin.rev) = mpv V σ) ∧
      ∀ (U : unitaryGroup (Fin 2) ℂ) (ε : ℂ), ε = 1 ∨ ε = -1 →
        ¬ ∀ a, (V a)ᵀ = ε • (U.valᴴ * V a * U.val) := by
  let V : MPTensor (Fin 2) (Fin 2) := ![!![4 / 5, 0; 0, 0], !![0, 1; 3 / 5, 0]]
  have hV : ∑ a, (V a)ᴴ * V a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    norm_num
  refine ⟨V, ⟨2, two_pos, ?_⟩, hV, fun N σ ↦ ?_, fun U ε hε h ↦ ?_⟩
  · have hw (i j : Fin 2) : V i * V j ∈ Kraus.wordSpan V 2 := by
      simpa [Kraus.evalWord] using Kraus.evalWord_mem_wordSpan V [i, j]
    rw [Kraus.IsNBlkInjective, eq_top_iff]
    intro M _
    have h1 : M = (25 / 16 * (M 0 0 - M 1 1)) • (V 0 * V 0) + (5 / 4 * M 0 1) • (V 0 * V 1) +
        (25 / 12 * M 1 0) • (V 1 * V 0) + (5 / 3 * M 1 1) • (V 1 * V 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [V] <;> ring
    rw [h1]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hw _ _))
      (Submodule.smul_mem _ _ (hw _ _))) (Submodule.smul_mem _ _ (hw _ _)))
      (Submodule.smul_mem _ _ (hw _ _))
  · let X : GL (Fin 2) ℂ := ⟨!![5, 0; 0, 3], !![1 / 5, 0; 0, 1 / 3], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    rw [mpv_comp_rev_eq_of_transpose_eq (X := X) (ε := 1), one_pow, one_mul]
    intro a
    change _ = (1 : ℂ) • (!![1 / 5, 0; 0, 1 / 3] * V a * !![5, 0; 0, 3])
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [V] <;> norm_num
  · have h1 := congrFun (congrFun (sum_mul_conjTranspose_eq_one_of_transpose_eq hV U hε h) 0) 0
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_two] at h1

end MPSTensor
