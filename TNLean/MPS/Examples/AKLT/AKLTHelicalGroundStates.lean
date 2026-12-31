/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.HasGapAboveKernel
public import TNLean.MPS.Examples.AKLT.AKLTHelical
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.Interaction.PrimitiveFamilyIntersection
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.MultiblockQuasiLocalSupport
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalEventualKernelGap
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalGroundStateSupport
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.ReflectionInvariance
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.StateGaugeEquivalence
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringPhase
import TNLean.MPS.Symmetry.StringOrder.PureTwistedSpectrum
import TNLean.MPS.Transfer.Primitivity.Equivalence
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.Algebra.QubitBasics

/-!
# The two helical ground states

The AKLT state with a twist by the angle `α` per site is reflected to the one with the twist `-α`.
The two states are equal if and only if `α` is a multiple of `π`. Otherwise there is an interaction
of finite range with exactly these two pure ground states and with a spectral gap that does not
depend on the length of the chain. So the reflection symmetry of this model is broken. The string
order along the `x`- and `y`-axes vanishes in this case.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Example 3, lines 2939--3098](https://arxiv.org/abs/cond-mat/9410110)
-/

public section

open Matrix Filter
open MPTensor SpinChain
open ManyBody.Interaction (chainTranslates)
open scoped ComplexOrder

namespace MPSTensor

/-! ### The twist -/

/-- **The twist.** The matrix products of the helical state are those of the AKLT state times the
phases `exp(-iα ∑ₓ x mₓ)`, where `mₓ` is the `z`-component of the spin at the site `x = 0, 1, …`,
and a rotation of the right virtual index. So on every interval the helical state is the AKLT state
with the site `x` rotated about the `z`-axis by an angle proportional to `xα`.
Source: arXiv:cond-mat/9410110, lines 3009--3027. -/
theorem evalWord_helicalAkltTensor (α : ℝ) (N : ℕ) (σ : Fin N → Fin 3) :
    Kraus.evalWord (helicalAkltTensor α) (List.ofFn σ) =
      Complex.exp (-(α * Complex.I) * ∑ x : Fin N, (x : ℂ) * ![0, 1, -1] (σ x)) •
        (Kraus.evalWord akltTensor (List.ofFn σ) *
          !![1, 0; 0, Complex.exp (α * Complex.I)] ^ N) := by
  have hcomm (i : Fin 3) (k : ℕ) :
      !![1, 0; 0, Complex.exp (α * Complex.I)] ^ k * akltTensor i =
        Complex.exp (-(α * Complex.I) * (k * ![0, 1, -1] i)) •
          (akltTensor i * !![1, 0; 0, Complex.exp (α * Complex.I)] ^ k) := by
    have hD : !![1, 0; 0, Complex.exp (α * Complex.I)] ^ k =
        !![1, 0; 0, Complex.exp (k * (α * Complex.I))] := by
      rw [show !![1, 0; 0, Complex.exp (α * Complex.I)] =
        Matrix.diagonal ![1, Complex.exp (α * Complex.I)] by
          ext i j; fin_cases i <;> fin_cases j <;> rfl, Matrix.diagonal_pow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← Complex.exp_natCast_mul]
    have hE : Complex.exp (k * (α * Complex.I)) * Complex.exp (-(α * Complex.I * k)) = 1 := by
      rw [← Complex.exp_add, mul_comm (k : ℂ), add_neg_cancel, Complex.exp_zero]
    rw [hD]
    fin_cases i <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [akltTensor]
    · ring
    · linear_combination -((√2 : ℝ) / (√3 : ℝ) : ℂ) * hE
    · ring_nf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append, Kraus.evalWord_append, ih,
      Fin.sum_univ_castSucc]
    simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, helicalAkltTensor]
    rw [smul_mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (_ ^ N), hcomm, mul_smul_comm,
      smul_mul_assoc, smul_smul, ← Complex.exp_add, mul_add, pow_succ]
    simp only [Matrix.mul_assoc]
    rfl

/-! ### Reflection -/

/-- The virtual gauge that reflects the helical state. -/
private noncomputable def helicalReflectionGauge (α : ℝ) : GL (Fin 2) ℂ where
  val := !![0, 1; -Complex.exp (α * Complex.I), 0]
  inv := !![0, -Complex.exp (-(α * Complex.I)); 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]

/-- The transposed helical matrices are related by a gauge and a phase to those of the opposite
twist. -/
private lemma helicalAkltTensor_transpose (α : ℝ) (i : Fin 3) :
    (helicalAkltTensor α i)ᵀ = -Complex.exp (α * Complex.I) •
      ((helicalReflectionGauge α)⁻¹.val * helicalAkltTensor (-α) i *
        (helicalReflectionGauge α).val) := by
  change _ = -Complex.exp (α * Complex.I) •
    (!![0, -Complex.exp (-(α * Complex.I)); 1, 0] * _ * !![0, 1; -Complex.exp (α * Complex.I), 0])
  have h1 : Complex.exp (α * Complex.I) * Complex.exp (-(α * Complex.I)) = 1 := by
    simp [← Complex.exp_add]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [helicalAkltTensor, akltTensor]
  · linear_combination -((√3 : ℝ) : ℂ)⁻¹ * (Complex.exp (α * Complex.I) *
      Complex.exp (-(α * Complex.I)) + 1) * h1
  · ring
  · linear_combination -((√2 : ℝ) : ℂ) / (√3 : ℝ) * Complex.exp (α * Complex.I) * h1
  · linear_combination -((√2 : ℝ) : ℂ) / (√3 : ℝ) * h1

/-- **Reflection reverses the twist.** On every ring of `N` sites the reflected vector of the twist
`α` is the vector of the twist `-α` times `(-e^{iα})^N`.
Source: arXiv:cond-mat/9410110, lines 2976--2982 and 3036--3041. -/
theorem mpv_helicalAkltTensor_comp_rev (α : ℝ) {N : ℕ} (σ : Fin N → Fin 3) :
    mpv (helicalAkltTensor α) (σ ∘ Fin.rev) =
      (-Complex.exp (α * Complex.I)) ^ N * mpv (helicalAkltTensor (-α)) σ := by
  rw [← mpv_transpose_apply]
  exact mpv_eq_pow_mul_of_gaugePhase _ _ (helicalReflectionGauge α)⁻¹ _
    (fun i ↦ by rw [inv_inv]; exact helicalAkltTensor_transpose α i) N σ

private lemma mpv_helicalAkltTensor_two (α : ℝ) : mpv (helicalAkltTensor α) ![1, 2] =
    -((√2 : ℝ) / (√3 : ℝ) : ℂ) ^ 2 * Complex.exp (α * Complex.I) := by
  simp [mpv, coeff, helicalAkltTensor, akltTensor, Matrix.trace_fin_two]
  ring

private lemma mpv_helicalAkltTensor_three (α : ℝ) : mpv (helicalAkltTensor α) ![0, 1, 2] =
    -((√3 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) / (√3 : ℝ) : ℂ) ^ 2 * Complex.exp (α * Complex.I) := by
  simp [mpv, coeff, helicalAkltTensor, akltTensor, Matrix.trace_fin_two]
  ring

/-- Helical tensors related by a gauge and a scalar have the same twist: compare the amplitudes of
two configurations on rings of two and three sites. -/
private lemma exp_eq_of_gaugePhaseEquiv_helicalAkltTensor {α β : ℝ}
    (h : GaugePhaseEquiv (helicalAkltTensor α) (helicalAkltTensor β)) :
    Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
  obtain ⟨X, ζ, hζ, hX⟩ := h
  have hpow := mpv_eq_pow_mul_of_gaugePhase _ _ X ζ hX
  have hs : -((√2 : ℝ) / (√3 : ℝ) : ℂ) ^ 2 ≠ 0 := by simp
  have ht : -((√3 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) / (√3 : ℝ) : ℂ) ^ 2 ≠ 0 := by simp
  have h2 : Complex.exp (β * Complex.I) = ζ ^ 2 * Complex.exp (α * Complex.I) :=
    mul_left_cancel₀ hs <| by
      rw [← mpv_helicalAkltTensor_two, hpow, mpv_helicalAkltTensor_two]; ring
  have h3 : Complex.exp (β * Complex.I) = ζ ^ 3 * Complex.exp (α * Complex.I) :=
    mul_left_cancel₀ ht <| by
      rw [← mpv_helicalAkltTensor_three, hpow, mpv_helicalAkltTensor_three]; ring
  have h1 : ζ = 1 := mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero 2 hζ) (Complex.exp_ne_zero (α * Complex.I)))
    (by linear_combination h2 - h3)
  rw [h2, h1, one_pow, one_mul]

private lemma mul_conjTranspose_rotation (α : ℝ) :
    !![1, 0; 0, Complex.exp (α * Complex.I)] * !![1, 0; 0, Complex.exp (α * Complex.I)]ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← Complex.exp_conj, ← Complex.exp_add]

/-- The products of two helical matrices span the full matrix algebra. -/
theorem helicalAkltTensor_isNBlkInjective (α : ℝ) :
    Kraus.IsNBlkInjective (helicalAkltTensor α) 2 := by
  let D := !![1, 0; 0, Complex.exp (α * Complex.I)]
  have hD : Dᴴ ^ 2 * D ^ 2 = 1 := by
    have h1 : Dᴴ * D = 1 := mul_eq_one_comm.mp (mul_conjTranspose_rotation α)
    rw [pow_two, pow_two, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ D, h1, Matrix.one_mul, h1]
  have h : (Submodule.span ℂ (Set.range fun σ : Fin 2 → Fin 3 ↦
      Kraus.evalWord akltTensor (List.ofFn σ))).map (LinearMap.mulRight ℂ (D ^ 2)) ≤
        Submodule.span ℂ (Set.range fun σ : Fin 2 → Fin 3 ↦
          Kraus.evalWord (helicalAkltTensor α) (List.ofFn σ)) := by
    refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨σ, rfl⟩
    refine (Submodule.smul_mem_iff _ (Complex.exp_ne_zero
      (-(α * Complex.I) * ∑ x : Fin 2, (x : ℂ) * ![0, 1, -1] (σ x)))).mp ?_
    rw [LinearMap.mulRight_apply, ← evalWord_helicalAkltTensor α 2 σ]
    exact Submodule.subset_span ⟨σ, rfl⟩
  have h2 : Submodule.span ℂ (Set.range fun σ : Fin 2 → Fin 3 ↦
      Kraus.evalWord akltTensor (List.ofFn σ)) = ⊤ := aklt_isNBlkInjective_two
  rw [h2] at h
  refine Submodule.eq_top_iff'.mpr fun X ↦ h ⟨X * Dᴴ ^ 2, trivial, ?_⟩
  rw [LinearMap.mulRight_apply, Matrix.mul_assoc, hD, Matrix.mul_one]

private lemma helicalAkltTensor_sum_conjTranspose_mul (α : ℝ) :
    ∑ i, (helicalAkltTensor α i)ᴴ * helicalAkltTensor α i = 1 := by
  simp only [helicalAkltTensor, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (akltTensor _)ᴴ, ← Matrix.mul_sum, ← Matrix.sum_mul,
    aklt_sum_conjTranspose_mul, Matrix.one_mul]
  exact mul_eq_one_comm.mp (mul_conjTranspose_rotation α)

private lemma helicalAkltTensor_mapLM_half (α : ℝ) :
    Kraus.mapLM (helicalAkltTensor α) ((1 / 2 : ℂ) • 1) = (1 / 2 : ℂ) • 1 := by
  rw [map_smul]
  congr 1
  conv_rhs => rw [← aklt_transferMap_one]
  rw [Kraus.mapLM_apply, Kraus.mapLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [helicalAkltTensor, Matrix.mul_one, Matrix.mul_one, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ᴴ, mul_conjTranspose_rotation, Matrix.one_mul]

/-- The state of the infinite chain given by the AKLT tensor with the twist `α` per site.
Source: arXiv:cond-mat/9410110, lines 2999--3008. -/
noncomputable def helicalAkltState (α : ℝ) : QuasiLocalAlgebra (Fin 3) →L[ℂ] ℂ :=
  quasiLocalExpectation (helicalAkltTensor α) (helicalAkltTensor_sum_conjTranspose_mul α)
    Matrix.posDef_half_one_fin_two.posSemidef (helicalAkltTensor_mapLM_half α)
        Matrix.posDef_half_one_fin_two.trace_pos.ne'

private lemma hasComplementaryFixedPointGap_helicalAkltTensor (α : ℝ) :
    Kraus.HasComplementaryFixedPointGap (helicalAkltTensor α) ((1 / 2 : ℂ) • 1) := by
  obtain ⟨ρ, hP, hρ⟩ := exists_hasComplementaryFixedPointGap_posDef_of_isNormal _
    (helicalAkltTensor_sum_conjTranspose_mul α) ⟨2, two_pos, helicalAkltTensor_isNBlkInjective α⟩
  have h1 := hP.fixedPoint_unique _ (helicalAkltTensor_mapLM_half α)
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h1
  have h2 := hP.smul_inv_trace hρ
  rwa [show (Matrix.trace ρ)⁻¹ • ρ = (1 / 2 : ℂ) • 1 by rw [h1]; congr 1; norm_num] at h2

/-- Two helical states are equal if and only if the twists differ by a multiple of `2π`.
Source: arXiv:cond-mat/9410110, lines 3022 and 3034--3041. -/
theorem helicalAkltState_eq_iff {α β : ℝ} : helicalAkltState α = helicalAkltState β ↔
    Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, X, ζ, hζ, hX⟩ := exists_unitGaugePhaseEquiv_of_quasiLocalExpectation_eq
      ⟨2, two_pos, helicalAkltTensor_isNBlkInjective α⟩
      ⟨2, two_pos, helicalAkltTensor_isNBlkInjective β⟩ _ _ Matrix.posDef_half_one_fin_two _
          Matrix.posDef_half_one_fin_two _ h
    exact exp_eq_of_gaugePhaseEquiv_helicalAkltTensor
      ⟨X, ζ, by rintro rfl; simp at hζ, hX⟩
  · have : helicalAkltTensor α = helicalAkltTensor β := by
      funext i; rw [helicalAkltTensor, helicalAkltTensor, h]
    simp only [helicalAkltState, this]

private lemma exp_eq_exp_neg_iff {α : ℝ} :
    Complex.exp (α * Complex.I) = Complex.exp ((-α : ℝ) * Complex.I) ↔ Real.sin α = 0 := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, add_right_inj,
    mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

/-- **A half turn about the `x`- or `y`-axis reverses the twist.** -/
private lemma gaugePhaseEquiv_halfTurn (α : ℝ) {a : Fin 3} (ha : a ≠ 2) :
    GaugePhaseEquiv (helicalAkltTensor (-α)) fun i ↦
      ∑ j, NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a) i j •
        helicalAkltTensor α j := by
  have h1 : Complex.exp (α * Complex.I) * Complex.exp (-(α * Complex.I)) = 1 := by
    simp [← Complex.exp_add]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp_all
  · refine ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], ?_, ?_⟩, Complex.exp (α * Complex.I),
      Complex.exp_ne_zero _, fun i ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · change _ = _ • (!![0, 1; 1, 0] * _ * !![0, 1; 1, 0])
      rw [exp_spinOneOperator_zero]
      ext j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Fin.sum_univ_three, helicalAkltTensor, akltTensor]
      · linear_combination -((√3 : ℝ) : ℂ)⁻¹ * h1
      · ring
      · linear_combination -((√2 : ℝ) / (√3 : ℝ) : ℂ) * h1
      · ring
  · refine ⟨⟨!![0, 1; -1, 0], !![0, -1; 1, 0], ?_, ?_⟩, Complex.exp (α * Complex.I),
      Complex.exp_ne_zero _, fun i ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · change _ = _ • (!![0, 1; -1, 0] * _ * !![0, -1; 1, 0])
      rw [exp_spinOneOperator_one]
      ext j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Fin.sum_univ_three, helicalAkltTensor, akltTensor]
      · linear_combination -((√3 : ℝ) : ℂ)⁻¹ * h1
      · ring
      · linear_combination -((√2 : ℝ) / (√3 : ℝ) : ℂ) * h1
      · ring

open scoped Matrix.Norms.Operator in
/-- **String order along the `x`- and `y`-axes, incommensurate twist.** It vanishes if `α` is not a
multiple of `π`: otherwise the half turn would be a symmetry of the state, but it turns the twist
`α` into `-α`.
Source: arXiv:cond-mat/9410110, lines 3074--3085. -/
theorem helicalAklt_stringOrder_tendsto_zero {α : ℝ} (hα : Real.sin α ≠ 0) {a : Fin 3}
    (ha : a ≠ 2) :
    Tendsto (physicalStringOrderParam (helicalAkltTensor α) ((1 / 2 : ℂ) • 1) (spinOneOperator a)
      (spinOneOperator a) (NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a)))
      atTop (nhds 0) := by
  have hN : Kraus.IsNormal (helicalAkltTensor α) :=
    ⟨2, two_pos, helicalAkltTensor_isNBlkInjective α⟩
  have hone : Kraus.mapLM (helicalAkltTensor α) 1 = 1 := by
    simpa [map_smul] using congrArg ((2 : ℂ) • ·) (helicalAkltTensor_mapLM_half α)
  have hu := exp_spinOneOperator_mul_conjTranspose a
  refine physicalStringOrderParam_tendsto_zero_of_spectralRadius_lt_one _ _ _ _ _
    ((twistedTransfer_spectralRadius_le_one _ _ hu hone).lt_of_ne fun h ↦ hα ?_)
  obtain ⟨V, μ, hV, hμ, hVA⟩ := (twistedTransfer_spectralRadius_eq_one_iff_intertwiner _
    (isIrreducibleMap_transferMap_of_isNormal _ hN) _ hu hone).mp h
  refine exp_eq_exp_neg_iff.mp (exp_eq_of_gaugePhaseEquiv_helicalAkltTensor
    (GaugePhaseEquiv.trans ?_ (gaugePhaseEquiv_halfTurn α ha).symm))
  exact ⟨⟨V, Vᴴ, hV, mul_eq_one_comm.mp hV⟩, μ, by rintro rfl; simp at hμ, hVA⟩

/-- **Reflection symmetry of the helical states.** The state with the twist `α` is invariant under
the reflection of the chain if and only if `α` is a multiple of `π`.
Source: arXiv:cond-mat/9410110, lines 2976--2982. -/
theorem helicalAkltState_reflection_iff (α : ℝ) :
    (∀ (a : ℤ) (k : ℕ) (Y : Matrix (Fin k → Fin 3) (Fin k → Fin 3) ℂ),
      helicalAkltState α (quasiLocalIntervalObservable (Fin 3) (1 - a - k) k
          (Y.submatrix (· ∘ Fin.rev) (· ∘ Fin.rev))) =
        helicalAkltState α (quasiLocalIntervalObservable (Fin 3) a k Y)) ↔ Real.sin α = 0 := by
  have hq := Complex.exp_ne_zero (α * Complex.I)
  refine (quasiLocalExpectation_reflection_iff
    ⟨2, two_pos, helicalAkltTensor_isNBlkInjective α⟩ _ Matrix.posDef_half_one_fin_two _).trans
        ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨X, ε, hε, hX⟩
    rw [← exp_eq_exp_neg_iff]
    refine exp_eq_of_gaugePhaseEquiv_helicalAkltTensor
      ⟨helicalReflectionGauge α * X⁻¹, -(Complex.exp (α * Complex.I))⁻¹ * ε, ?_, fun i ↦ ?_⟩
    · obtain rfl | rfl := hε <;> simp
    · have h1 := (helicalAkltTensor_transpose α i).symm.trans (hX i)
      have h2 := congrArg (fun M ↦ (helicalReflectionGauge α).val * M *
        (helicalReflectionGauge α)⁻¹.val) h1
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Units.mul_inv,
        Matrix.one_mul] at h2
      rw [Matrix.mul_assoc _ _ (helicalReflectionGauge α)⁻¹.val, Units.mul_inv,
        Matrix.mul_one] at h2
      rw [mul_smul, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
      simp only [← Matrix.mul_assoc]
      rw [← h2, smul_smul, neg_mul_neg, inv_mul_cancel₀ hq, one_smul]
  · have h1 := exp_eq_exp_neg_iff.mpr h
    refine ⟨helicalReflectionGauge α, -Complex.exp (α * Complex.I), ?_, fun i ↦ ?_⟩
    · have h2 : Complex.exp (α * Complex.I) * Complex.exp (α * Complex.I) = 1 := by
        nth_rw 2 [h1]
        rw [← Complex.exp_add]; simp
      obtain h3 | h3 := mul_self_eq_one_iff.mp h2 <;> simp [h3]
    · rw [helicalAkltTensor_transpose, helicalAkltTensor, helicalAkltTensor, h1]

/-- **Two ground states of opposite helicity.** If `α` is not a multiple of `π`, there is a positive
interaction of ten neighbouring sites with these properties. Its pure states of zero energy on the
infinite chain are exactly the two different states with the twists `α` and `-α`, and the
Hamiltonians of all finite open chains have a common spectral gap.
Source: arXiv:cond-mat/9410110, lines 3032--3045. -/
theorem exists_interaction_helicalAkltState {α : ℝ} (hα : Real.sin α ≠ 0) :
    helicalAkltState α ≠ helicalAkltState (-α) ∧
    ∃ h : Matrix (Fin 10 → Fin 3) (Fin 10 → Fin 3) ℂ, h.PosSemidef ∧
      (∀ φ : QuasiLocalAlgebra (Fin 3) →L[ℂ] ℂ,
        (φ ∈ parentGroundStateFace h ∧ IsPureQuasiLocalState (Fin 3) φ) ↔
          φ = helicalAkltState α ∨ φ = helicalAkltState (-α)) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ N, HasGapAboveKernel (chainTranslates 10 N h).hamiltonian γ := by
  have hne : Complex.exp (α * Complex.I) ≠ Complex.exp ((-α : ℝ) * Complex.I) :=
    fun h ↦ hα (exp_eq_exp_neg_iff.mp h)
  refine ⟨fun h ↦ hne (helicalAkltState_eq_iff.mp h), ?_⟩
  let θ : Fin 2 → ℝ := ![α, -α]
  let A : (j : Fin 2) → MPTensor (Fin 3) (Fin ((fun _ ↦ 2 : Fin 2 → ℕ) j)) :=
    fun j ↦ helicalAkltTensor (θ j)
  have hμ : ∀ j : Fin 2, (fun _ ↦ (1 : ℂ)) j ≠ 0 := fun _ ↦ one_ne_zero
  have hDistinct : BlocksNotGaugePhaseEquiv A := by
    intro j k hjk _ h
    have h1 := exp_eq_of_gaugePhaseEquiv_helicalAkltTensor h
    fin_cases j <;> fin_cases k <;> first | exact hjk rfl | exact hne h1 | exact hne h1.symm
  have hSpan : WordTupleSpanTop A 9 := wordTupleSpanTop_of_ge_of_isNBlkInjective A two_pos
    (fun j ↦ helicalAkltTensor_isNBlkInjective _) hDistinct (by norm_num)
  obtain ⟨h, -, hh, hker⟩ :=
    exists_posSemidef_eq_toMatrix'_parentInteraction_of_ker_hamiltonian_parentChainInteraction
      (toTensorFromBlocks (fun _ ↦ (1 : ℂ)) A) (R := 10) fun N hN ↦
        ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
          _ A hμ (by norm_num) hSpan le_rfl hN
  have hEv := (eventually_ge_atTop 10).mono hker
  have hP (j) : Kraus.HasComplementaryFixedPointGap (A j) ((1 / 2 : ℂ) • 1) :=
    hasComplementaryFixedPointGap_helicalAkltTensor _
  obtain ⟨γ, hγ, hgap, -⟩ := exists_pos_multiblock_quasiLocalCommutator_gap_of_eventual_kernel
    _ A hμ _ hP (fun _ ↦ Matrix.posDef_half_one_fin_two) hDistinct (by norm_num) h hh hEv
  refine ⟨h, hh, fun φ ↦ ?_, γ, hγ, hgap⟩
  have h1 := isPure_groundSpace_supported_iff_sector_of_hasComplementaryFixedPointGap
    _ A hμ _ hP (fun _ ↦ Matrix.posDef_half_one_fin_two) hDistinct φ
  rw [Fin.exists_fin_two] at h1
  rw [mem_parentGroundStateFace_iff_groundSpace_support_of_eventual_kernel _ h (by norm_num) hh hEv]
  refine Iff.trans ⟨fun h2 ↦ ⟨h2.1.2, h2.2⟩, fun h2 ↦ ⟨⟨h2.2.1, h2.1⟩, h2.2⟩⟩ h1

end MPSTensor
