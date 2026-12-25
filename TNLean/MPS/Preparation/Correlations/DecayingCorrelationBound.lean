/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.DecayingCorrelations
public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
import QICLean.Analysis.Real.UnitModulusPowerSum
import TNLean.MPS.CanonicalForm.Correlation.CorrelatorFiniteSize
import TNLean.MPS.CanonicalForm.Correlation.WindowClustering
import QICLean.Channel.KrausMap.KrausMap

/-!
# Exponentially decaying correlations of a normal matrix product state

This file proves the correlation estimate of arXiv:2307.01696, Supplemental
Material, Lemma 2, in the form of the chapter entry
`thm:ldp_decaying_correlations`: for a normal tensor with correlation length
`ξ > 0`, in the gauge `∑ (A^i)† A^i = 1`, `E_A(ρ) = ρ`, `ρ > 0`, `Tr ρ = 1`,
there are Hermitian observables `O, O'` of norm one on `L` sites and constants
`c > 0`, `K ∈ {1, 2}`, `s₀` such that every window of `K` consecutive
separations `s ≥ s₀` contains an `s'` with `|G_N(O,O';s')| ≥ c e^{-(s'-1)/ξ}`
for every `N ≥ 3s'`.

The observables are chosen from an eigenvector of the transfer map for the
subleading eigenvalue `λ₂`. The map `E_A - P` preserves Hermitian matrices, so a
Hermitian vector `v` and a Hermitian functional `ℓ` can be chosen with
`ℓ((E_A - P)^t v) = λ₂^t` when `λ₂` is real and `λ₂^t + conj(λ₂)^t` otherwise.
The limit correlator is then an exponential sum with at most two unimodular
frequencies, and the Vandermonde window estimate bounds it below at one of any
`K` consecutive separations. The finite-size corrections are controlled by
Gelfand's formula for `E_A - P`, whose spectral radius is `|λ₂|`, in
`exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le`.

## Main declarations

* `exists_isHermitian_physicalObservableTransfer_eq`: Hermitian observables
  realize every map preserving Hermitian matrices.
* `exists_hermitian_vector_functional_compl_pow`: the Hermitian vector and functional.
* `exists_decayingCorrelations`: the chapter statement.
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace NNReal ENNReal ComplexOrder
  Matrix.Norms.Operator

namespace MPSTensor

variable {d D : ℕ}

/-! ### Hermitian observables -/

/-- The inserted transfer map of the adjoint observable is `E_{X†}(Z) = E_X(Z†)†`.
This is the reality of the maps `E_O` of Hermitian observables used in
arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem physicalObservableTransfer_conjTranspose (A : MPSTensor d D) (L : ℕ)
    (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (Z : Matrix (Fin D) (Fin D) ℂ) :
    physicalObservableTransfer A L Xᴴ Z = (physicalObservableTransfer A L X Zᴴ)ᴴ := by
  simp only [physicalObservableTransfer, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply, Matrix.mul_assoc]
  rw [Finset.sum_comm]

/-- Every linear map preserving Hermitian matrices is the inserted transfer map of a
Hermitian observable on `L` sites, provided the products of `L` matrices of `A`
span the matrix algebra. This is the choice of Hermitian `O, O'` with prescribed
`E_O` in arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem exists_isHermitian_physicalObservableTransfer_eq {A : MPSTensor d D} {L : ℕ}
    (hL : Kraus.IsNBlkInjective A L)
    (Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hΦ : ∀ Z, Φ Zᴴ = (Φ Z)ᴴ) :
    ∃ X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, X.IsHermitian ∧
      physicalObservableTransfer A L X = Φ := by
  obtain ⟨X₀, hX₀⟩ := exists_physicalObservableTransfer_eq hL Φ
  refine ⟨(1 / 2 : ℂ) • (X₀ + X₀ᴴ), ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  · apply LinearMap.ext
    intro Z
    rw [← physicalObservableTransferₗ_apply, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, physicalObservableTransferₗ_apply, physicalObservableTransferₗ_apply,
      physicalObservableTransfer_conjTranspose, hX₀, hΦ, Matrix.conjTranspose_conjTranspose,
      ← two_smul ℂ (Φ Z), smul_smul]
    norm_num

/-! ### The transfer map on Hermitian matrices and on its eigenvectors -/

/-- An eigenvector of a trace-preserving transfer map for an eigenvalue other than `1`
is traceless. This is used for the correlators of arXiv:2307.01696, Supplemental
Material, proof of Lemma 2. -/
theorem trace_eq_zero_of_transferMap_eq_smul {A : MPSTensor d D}
    (hA : ∑ i, (A i)ᴴ * A i = 1) {R : Matrix (Fin D) (Fin D) ℂ} {lam : ℂ}
    (hR : Kraus.mapLM A R = lam • R) (hlam : lam ≠ 1) : Matrix.trace R = 0 := by
  have h : Matrix.trace (Kraus.mapLM A R) = Matrix.trace R :=
    Kraus.isTracePreservingMap_mapLM_of_isTP A hA R
  rw [hR, Matrix.trace_smul, smul_eq_mul] at h
  have : (lam - 1) * Matrix.trace R = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlam)

/-- On an eigenvector for an eigenvalue other than `1`, the complement `E_A - P` of the
fixed-point projection acts as the eigenvalue. This is used for the correlators of
arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem compl_pow_apply_of_transferMap_eq_smul {A : MPSTensor d D}
    (hA : ∑ i, (A i)ᴴ * A i = 1) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (htr : Matrix.trace ρ ≠ 0) {R : Matrix (Fin D) (Fin D) ℂ} {lam : ℂ}
    (hR : Kraus.mapLM A R = lam • R) (hlam : lam ≠ 1) (t : ℕ) :
    ((Kraus.mapLM A - fixedPointProj ρ htr) ^ t) R = lam ^ t • R := by
  have htrR := trace_eq_zero_of_transferMap_eq_smul hA hR hlam
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, hR]
    simp [fixedPointProj, htrR, smul_smul, pow_succ, mul_comm]

/-- The functional `Z ↦ f(Z) + conj(f(Z†))` takes conjugate values at `Z` and `Z†`. -/
private theorem exists_functional_add_star (f : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ) :
    ∃ ℓ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ,
      (∀ Z, ℓ Z = f Z + star (f Zᴴ)) ∧ ∀ Z, ℓ Zᴴ = star (ℓ Z) :=
  ⟨{  toFun := fun Z ↦ f Z + star (f Zᴴ)
      map_add' := fun Z W ↦ by
        simp only [map_add, Matrix.conjTranspose_add, star_add]
        ring
      map_smul' := fun c Z ↦ by
        simp only [map_smul, Matrix.conjTranspose_smul, smul_eq_mul, star_mul', star_star,
          RingHom.id_apply]
        ring }, fun _ ↦ rfl, fun Z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose, star_add,
        star_star, add_comm]⟩

/-- A Hermitian vector and a Hermitian linear functional whose pairing along the powers
of `E_A - P` is an exponential sum with at most two unimodular frequencies at the
rate `|λ|`. For real `λ` it is `λ^t`, for non-real `λ` it is `λ^t + conj(λ)^t`.

This replaces the choice "`⟨L_1|E_O|R_2⟩⟨L_2|E_{O'}|R_1⟩ = c' > 0`" of arXiv:2307.01696,
Supplemental Material, proof of Lemma 2, by one compatible with Hermitian
observables: for non-real `λ₂` the eigenvector `R_2` is not Hermitian, and a
Hermitian observable pairs it with its adjoint, the eigenvector for `conj(λ₂)`. -/
theorem exists_hermitian_vector_functional_compl_pow {A : MPSTensor d D}
    (hA : ∑ i, (A i)ᴴ * A i = 1) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (htr : Matrix.trace ρ ≠ 0) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue (Kraus.mapLM A) lam) (hlam1 : lam ≠ 1)
    (hlam0 : lam ≠ 0) :
    ∃ (ℓ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ) (v : Matrix (Fin D) (Fin D) ℂ),
      vᴴ = v ∧ Matrix.trace v = 0 ∧ (∀ Z, ℓ Zᴴ = star (ℓ Z)) ∧
      ∃ (K : ℕ) (μ : Fin K → ℂ) (a : Fin K → ℂ), 1 ≤ K ∧ K ≤ 2 ∧ (star lam = lam → K = 1) ∧
        Function.Injective μ ∧ (∀ j, ‖μ j‖ = 1) ∧ a ≠ 0 ∧
        ∀ t : ℕ, ℓ (((Kraus.mapLM A - fixedPointProj ρ htr) ^ t) v) =
          (‖lam‖ : ℂ) ^ t * ∑ j, a j * μ j ^ t := by
  classical
  obtain ⟨R, hRv⟩ := hlam.exists_hasEigenvector
  have hRE : Kraus.mapLM A R = lam • R := hRv.apply_eq_smul
  have hR0 : R ≠ 0 := hRv.2
  have hRHE : Kraus.mapLM A Rᴴ = star lam • Rᴴ := by
    rw [show Kraus.mapLM A Rᴴ = (Kraus.mapLM A R)ᴴ from
      (Kraus.map_conjTranspose A R).symm, hRE, Matrix.conjTranspose_smul]
  have hnorm0 : (‖lam‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hlam0
  have hpowdiv : ∀ (z : ℂ) (t : ℕ), (‖lam‖ : ℂ) ^ t * (z / ‖lam‖) ^ t = z ^ t := by
    intro z t
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hnorm0)]
  have hnormdiv : ∀ z : ℂ, ‖z‖ = ‖lam‖ → ‖z / (‖lam‖ : ℂ)‖ = 1 := by
    intro z hz
    rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hlam0)]
  by_cases hreal : star lam = lam
  · -- A Hermitian eigenvector for the real eigenvalue `λ`.
    obtain ⟨H, hHh, hH0, hHE⟩ : ∃ H : Matrix (Fin D) (Fin D) ℂ,
        Hᴴ = H ∧ H ≠ 0 ∧ Kraus.mapLM A H = lam • H := by
      by_cases h1 : R + Rᴴ = 0
      · exact ⟨Complex.I • R, by
          rw [Matrix.conjTranspose_smul, eq_neg_of_add_eq_zero_right h1]; simp,
          smul_ne_zero Complex.I_ne_zero hR0, by rw [map_smul, hRE, smul_comm]⟩
      · exact ⟨R + Rᴴ, by rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
          add_comm], h1, by rw [map_add, hRE, hRHE, hreal, smul_add]⟩
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hH0
    obtain ⟨ℓ, hℓ, hℓstar⟩ := exists_functional_add_star ((1 / 2 : ℂ) • g)
    refine ⟨ℓ, H, hHh, trace_eq_zero_of_transferMap_eq_smul hA hHE hlam1,
      hℓstar, 1, fun _ ↦ lam / ‖lam‖, fun _ ↦ 1, le_rfl, by norm_num,
      fun _ ↦ rfl, Function.injective_of_subsingleton _, fun _ ↦ hnormdiv lam rfl,
      fun h ↦ one_ne_zero (congrFun h 0), fun t ↦ ?_⟩
    have hℓH : ℓ H = 1 := by
      rw [hℓ, hHh, LinearMap.smul_apply, hg]
      norm_num
    rw [compl_pow_apply_of_transferMap_eq_smul hA htr hHE hlam1, map_smul, hℓH, smul_eq_mul,
      mul_one, Fin.sum_univ_one, one_mul, hpowdiv]
  · -- For non-real `λ`, pair `R` with its adjoint.
    have hstar1 : star lam ≠ 1 := fun h ↦ hlam1 (by rw [← star_star lam, h, star_one])
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hR0
    obtain ⟨ℓ, hℓ, hℓstar⟩ := exists_functional_add_star
      ((lam - star lam)⁻¹ • g ∘ₗ (Kraus.mapLM A - star lam • LinearMap.id))
    have hδ : lam - (starRingEnd ℂ) lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hreal)
    have hℓR : ℓ R = 1 := by simp [hℓ, hRE, hRHE, hg, inv_mul_cancel₀ hδ]
    have hℓRH : ℓ Rᴴ = 1 := by rw [hℓstar, hℓR, star_one]
    refine ⟨ℓ, R + Rᴴ, by rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm], by
        rw [Matrix.trace_add, trace_eq_zero_of_transferMap_eq_smul hA hRE hlam1,
          trace_eq_zero_of_transferMap_eq_smul hA hRHE hstar1, add_zero],
      hℓstar, 2, ![lam / ‖lam‖, star lam / ‖lam‖], ![1, 1], by norm_num, le_rfl,
      fun h ↦ absurd h hreal, ?_, ?_, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    · have h : lam / (‖lam‖ : ℂ) ≠ star lam / ‖lam‖ := fun h ↦
        hreal ((div_left_inj₀ hnorm0).mp h).symm
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h | exact absurd hab.symm h
    · intro k
      fin_cases k
      · exact hnormdiv lam rfl
      · exact hnormdiv (star lam) (norm_star lam)
    · intro t
      rw [map_add, compl_pow_apply_of_transferMap_eq_smul hA htr hRE hlam1,
        compl_pow_apply_of_transferMap_eq_smul hA htr hRHE hstar1, map_add, map_smul,
        map_smul, hℓR, hℓRH, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, mul_one, one_mul, mul_add, hpowdiv]

/-! ### The observables and the estimate -/

/-- Hermitian observables of norm one on `L` sites whose limit correlator is
`|λ|^t ∑_j a_j μ_j^t` with at most two distinct unimodular frequencies and `a ≠ 0`.

This is the choice of observables `O, O'` in arXiv:2307.01696, Supplemental
Material, proof of Lemma 2, adapted to Hermitian observables and normalized to
norm one as in the statement of Lemma 2. -/
theorem exists_normalized_observables_limitCorrelator {A : MPSTensor d D} {L : ℕ}
    (hL : Kraus.IsNBlkInjective A L) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρh : ρᴴ = ρ) (hρtr : Matrix.trace ρ = 1)
    (htr : Matrix.trace ρ ≠ 0) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue (Kraus.mapLM A) lam) (hlam1 : lam ≠ 1)
    (hlam0 : lam ≠ 0) :
    ∃ O O' : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
      O.IsHermitian ∧ O'.IsHermitian ∧
      ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O'‖ = 1 ∧
      ∃ (K : ℕ) (μ : Fin K → ℂ) (a : Fin K → ℂ), 1 ≤ K ∧ K ≤ 2 ∧ (star lam = lam → K = 1) ∧
        Function.Injective μ ∧ (∀ j, ‖μ j‖ = 1) ∧ a ≠ 0 ∧
        ∀ t : ℕ, limitCorrelator A ρ htr L O O' t = (‖lam‖ : ℂ) ^ t * ∑ j, a j * μ j ^ t := by
  classical
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨ℓ, v, hv, htrv, hℓ, K, μ, a, hK1, hK2, hKreal, hμ, hμ1, ha, hform⟩ :=
    exists_hermitian_vector_functional_compl_pow hA htr hlam hlam1 hlam0
  have hPv : fixedPointProj ρ htr v = 0 := by simp [fixedPointProj, htrv]
  obtain ⟨X, hXh, hXE⟩ := exists_isHermitian_physicalObservableTransfer_eq hL (ℓ.smulRight ρ)
    (fun Z ↦ by
      rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, hℓ,
        Matrix.conjTranspose_smul, hρh])
  obtain ⟨Y, hYh, hYE⟩ := exists_isHermitian_physicalObservableTransfer_eq hL
    ((Matrix.traceLinearMap (Fin D) ℂ ℂ).smulRight v)
    (fun Z ↦ by
      rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply,
        Matrix.traceLinearMap_apply, Matrix.traceLinearMap_apply, Matrix.trace_conjTranspose,
        Matrix.conjTranspose_smul, hv])
  have hG : ∀ t, limitCorrelator A ρ htr L X Y t =
      (‖lam‖ : ℂ) ^ t * ∑ j, a j * μ j ^ t := by
    intro t
    rw [← hform t]
    simp only [limitCorrelator, physicalConnectedCorrelator, hXE, hYE,
      LinearMap.smulRight_apply,
      Matrix.traceLinearMap_apply, hρtr, one_smul, hPv, sub_zero, Matrix.trace_smul,
      smul_eq_mul, mul_one]
  obtain ⟨c₁, hc₁, hwin₁⟩ := Complex.exists_window_le_norm_sum_mul_pow hμ hμ1 ha
  obtain ⟨u₁, hu₁⟩ := hwin₁ 0
  have hGu : limitCorrelator A ρ htr L X Y (0 + u₁) ≠ 0 := by
    rw [hG]
    refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hpos.ne')) fun h ↦ ?_
    rw [h, norm_zero] at hu₁
    linarith
  have hX0 : X ≠ 0 := fun h ↦ hGu (by rw [h, limitCorrelator_zero_left])
  have hY0 : Y ≠ 0 := fun h ↦ hGu (by rw [h, limitCorrelator_zero_right])
  have hnormalize : ∀ Z : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, Z.IsHermitian → Z ≠ 0 →
      ∃ k : ℝ, k ≠ 0 ∧ ((k : ℂ) • Z).IsHermitian ∧
        ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) ((k : ℂ) • Z)‖ = 1 := by
    intro Z hZ hZ0
    have hn : ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) Z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h ↦ hZ0 (by simpa using h)
    refine ⟨_, inv_ne_zero hn, hZ.smul (Complex.conj_ofReal _), ?_⟩
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨k, hk, hkh, hk1⟩ := hnormalize X hXh hX0
  obtain ⟨k', hk', hkh', hk1'⟩ := hnormalize Y hYh hY0
  refine ⟨_, _, hkh, hkh', hk1, hk1', K, μ, fun j ↦ ((k * k' : ℝ) : ℂ) * a j, hK1, hK2,
    hKreal, hμ, hμ1, ?_, ?_⟩
  · intro h
    apply ha
    funext j
    have hj := congrFun h j
    simp only [Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by exact_mod_cast mul_ne_zero hk hk')
  · intro t
    have hsum : ∑ j, ((k * k' : ℝ) : ℂ) * a j * μ j ^ t =
        ((k * k' : ℝ) : ℂ) * ∑ j, a j * μ j ^ t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, limitCorrelator_smul_smul, hG]
    push_cast
    ring

/-- **Exponentially decaying correlations** (chapter entry
`thm:ldp_decaying_correlations`; arXiv:2307.01696, Supplemental Material, Lemma 2,
in the chapter's corrected form).

Let `A` be a tensor whose products of `L ≥ 1` matrices span the matrix algebra (so
`A` is normal), in the gauge `∑ (A^i)† A^i = 1`, `E_A(ρ) = ρ`, `ρ > 0`, `Tr ρ = 1`
of the chapter display `eq:ldp_normal_gauge` (the gauge of arXiv:2307.01696,
eq. (5)), and let `λ₂` be an eigenvalue of `E_A` of largest modulus other than `1`,
with correlation length `ξ = -1/log|λ₂| > 0`. Then there are Hermitian operators
`O, O'` on `L` sites of norm one, a constant `c > 0`, an integer `K ∈ {1, 2}`, with
`K = 1` when `λ₂` is real, and `s₀ ≥ L + 2` such that for every `s ≥ s₀` some
`s' ∈ {s, …, s + K - 1}` satisfies
`|G_N(O,O';s')| ≥ c e^{-(s'-1)/ξ}` for every `N ≥ 3s'`, where
`G_N(O,O';s') = ⟨O_1 O'_{s'}⟩ - ⟨O_1⟩⟨O'_{s'}⟩` in the normalized vector `φ_N`
with `O` on the sites `1, …, L` and `O'` on the sites `s', …, s'+L-1`.

**Local fix (arXiv:2307.01696, Supplemental Material, Lemma 2):** the source
asserts, for injective `A` and `L = 1`, the bound at every `s > 1` for large `N`,
with vanishing one-point functions. The source's observables, which cannot be
Hermitian for nonreal `λ₂`, satisfy
\(\langle O_1 O'_s\rangle = \lambda_2^{s-2} / \operatorname{Tr}(E_A^N)\) up to
the positive rescaling constant, and therefore give the bound in modulus at
every separation, with one-point functions exactly zero; its printed real
inequality fails for nonreal and for negative `λ₂`. This theorem is a separate
Hermitian variant, as the proof of Theorem 1 needs Hermitian observables: for
complex `λ₂` their limit correlator is `|λ₂|^t (μ^t + conj(μ)^t)` up to scale,
which can vanish at individual separations, so the statement takes the bound in
windows of `K` consecutive separations and uses the connected correlator.
Documented in `docs/paper-gaps/mswc24_decaying_correlations_windowed_connected.tex`. -/
theorem exists_decayingCorrelations {A : MPSTensor d D} {L : ℕ} (hL1 : 1 ≤ L)
    (hL : Kraus.IsNBlkInjective A L) (hA : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hρfix : Kraus.mapLM A ρ = ρ)
    (hρtr : Matrix.trace ρ = 1) {lam₂ : ℂ}
    (hlam₂ : Module.End.HasEigenvalue (Kraus.mapLM A) lam₂) (hlam₂1 : lam₂ ≠ 1)
    (hmax : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) :
    ∃ O O' : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
      O.IsHermitian ∧ O'.IsHermitian ∧
      ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin L → Fin d) (𝕜 := ℂ) O'‖ = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 1 ≤ K ∧ K ≤ 2 ∧ (star lam₂ = lam₂ → K = 1) ∧
        ∃ s₀ : ℕ, ∃ _ : L + 2 ≤ s₀,
          ∀ s (_ : s₀ ≤ s), ∃ s', ∃ _ : s ≤ s', s' < s + K ∧ ∀ N (_ : 3 * s' ≤ N),
            c * Real.exp (-((s' : ℝ) - 1) / correlationLength lam₂) ≤
              ‖mpvConnectedCorrelator A N 0 (s' - 1) O O'‖ := by
  classical
  /- Elementary facts about the gauge and `λ₂`. -/
  have htr : Matrix.trace ρ ≠ 0 := by rw [hρtr]; exact one_ne_zero
  have : NeZero D := ⟨by rintro rfl; simp [Matrix.trace] at hρtr⟩
  obtain ⟨hpos, hlt1⟩ := norm_pos_and_lt_one_of_correlationLength_pos hξ
  have hlog : Real.log ‖lam₂‖ < 0 := Real.log_neg hpos hlt1
  have hlam0 : lam₂ ≠ 0 := norm_pos_iff.mp hpos
  /- The observables. -/
  obtain ⟨O, O', hOh, hO'h, hOn, hO'n, K, μ, a, hK1, hK2, hKreal, hμ, hμ1, ha, hGO⟩ :=
    exists_normalized_observables_limitCorrelator hL hA hρ.1 hρtr htr hlam₂ hlam₂1 hlam0
  obtain ⟨c₀, hc₀, hwin⟩ := Complex.exists_window_le_norm_sum_mul_pow hμ hμ1 ha
  /- The rate `r` and the decay of `E_A - P`. -/
  obtain ⟨r, hr1, hr2⟩ : ∃ r, ‖lam₂‖ < r ∧ r < Real.sqrt ‖lam₂‖ :=
    exists_between (Real.lt_sqrt_of_sq_lt (by nlinarith only [hpos, hlt1]))
  have hsq1 : Real.sqrt ‖lam₂‖ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hlt1
  have hr0 : 0 < r := hpos.trans hr1
  have hrlt1 : r < 1 := hr2.trans hsq1
  have hrsq : r ^ 2 < ‖lam₂‖ := (Real.lt_sqrt hr0.le).mp hr2
  /- The finite ring converges to the limit correlator at the rate `r`. -/
  obtain ⟨C, hC0, hC⟩ := exists_norm_mpvConnectedCorrelator_sub_limitCorrelator_le
    hL1 hL hA hρ hρfix hρtr htr hmax hr1 hrlt1.le zero_le_one
  set q : ℝ := r ^ 2 / ‖lam₂‖ with hq_def
  have hq0 : 0 < q := div_pos (pow_pos hr0 2) hpos
  have hq1 : q < 1 := by rw [hq_def, div_lt_one hpos]; exact hrsq
  have hqr : ∀ t : ℕ, r ^ (2 * t) = q ^ t * ‖lam₂‖ ^ t := by
    intro t
    rw [pow_mul, ← mul_pow, hq_def, div_mul_cancel₀ _ hpos.ne']
  clear_value q
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one (div_pos hc₀ (mul_pos two_pos hC0)) hq1
  refine ⟨O, O', hOh, hO'h, hOn, hO'n, c₀ / 2, half_pos hc₀, K, hK1, hK2, hKreal, L + 2 + t₀,
    by omega, ?_⟩
  intro s hs
  obtain ⟨u, hu⟩ := hwin (s - L - 1)
  have huK := u.isLt
  refine ⟨s + u, by omega, by omega, ?_⟩
  intro N hN
  set t' : ℕ := s - L - 1 + u with ht'_def
  have hs'1 : s + (u : ℕ) - 1 = L + t' := by omega
  obtain ⟨n, rfl⟩ : ∃ n, N = L + t' + L + n := ⟨N - (L + t' + L), by omega⟩
  simp only [hs'1]
  have hdiff := (hC L O O' hOn.le hO'n.le t' n (by omega) (by omega)).2
  set g : ℂ := limitCorrelator A ρ htr L O O' t' with hg_def
  have hglow : c₀ * ‖lam₂‖ ^ t' ≤ ‖g‖ := by
    rw [hg_def, hGO, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      mul_comm c₀]
    exact mul_le_mul_of_nonneg_left hu (pow_nonneg (norm_nonneg _) _)
  have hsmall : C * r ^ n ≤ c₀ / 2 * ‖lam₂‖ ^ t' := by
    have hrn : r ^ n ≤ q ^ t' * ‖lam₂‖ ^ t' :=
      (pow_le_pow_of_le_one hr0.le hrlt1.le (by omega)).trans_eq (hqr t')
    have hqt : C * q ^ t' ≤ c₀ / 2 := by
      have h := ((pow_le_pow_of_le_one hq0.le hq1.le (by omega : t₀ ≤ t')).trans ht₀.le)
      rw [le_div_iff₀ (mul_pos two_pos hC0)] at h
      linarith only [h]
    calc C * r ^ n ≤ C * (q ^ t' * ‖lam₂‖ ^ t') := mul_le_mul_of_nonneg_left hrn hC0.le
      _ = C * q ^ t' * ‖lam₂‖ ^ t' := (mul_assoc _ _ _).symm
      _ ≤ c₀ / 2 * ‖lam₂‖ ^ t' :=
          mul_le_mul_of_nonneg_right hqt (pow_nonneg (norm_nonneg _) _)
  have key : c₀ / 2 * ‖lam₂‖ ^ t' ≤
      ‖mpvConnectedCorrelator A (L + t' + L + n) 0 (L + t') O O'‖ := by
    have h := norm_le_norm_sub_add g (mpvConnectedCorrelator A (L + t' + L + n) 0 (L + t') O O')
    rw [norm_sub_rev] at h
    linarith only [h, hdiff, hsmall, hglow]
  refine le_trans ?_ key
  refine mul_le_mul_of_nonneg_left ?_ (half_pos hc₀).le
  exact exp_neg_div_correlationLength_le_norm_pow hpos hlog (by omega)

end MPSTensor
