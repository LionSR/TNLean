/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReversibleWeights
public import QICLean.Analysis.Isometry.UnitaryCongruence
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Gibbs decomposition in support coordinates

A common recoverable reference fixes the coefficient set. When the state
commutes with its reference, the relative spectral projections, extended
by zero through the support isometry, commute with the physical Hamiltonian.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 4 and 6.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

/-- The nonzero spectrum of the relative state on the reference support. -/
noncomputable def relativeCoefficients (K Y : Matrix κ κ ℂ) : Finset ℂ :=
  (Matrix.finite_spectrum ((CFC.sqrt K)⁻¹ * Y * (CFC.sqrt K)⁻¹)).toFinset.erase 0

private theorem relative_posSemidef (G : Matrix ι ι ℂ) {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : ((CFC.sqrt G)⁻¹ * X * (CFC.sqrt G)⁻¹).PosSemidef := by
  simpa only [conjTranspose_nonsing_inv, conjTranspose_cfc_sqrt] using
    hX.mul_mul_conjTranspose_same (B := (CFC.sqrt G)⁻¹)

/-- The coefficient set has at most the dimension of the reference space
many elements. Each coefficient is a strictly positive real number. -/
theorem relativeCoefficients_spec (K : Matrix κ κ ℂ) {Y : Matrix κ κ ℂ}
    (hY : Y.PosSemidef) :
    (relativeCoefficients K Y).card ≤ Fintype.card κ ∧
      ∀ z ∈ relativeCoefficients K Y, ∃ t : ℝ, 0 < t ∧ z = t := by
  classical
  have hp := relative_posSemidef K hY
  let f : κ → ℂ := fun i ↦ (hp.isHermitian.eigenvalues i : ℂ)
  have he (z) (hz : z ∈ relativeCoefficients K Y) : ∃ i, f i = z := by
    have hmem := (Matrix.finite_spectrum _).mem_toFinset.mp (Finset.mem_erase.mp hz).2
    rw [hp.isHermitian.spectrum_eq_image_range] at hmem
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hmem
    exact ⟨i, rfl⟩
  constructor
  · have hs : relativeCoefficients K Y ⊆ Finset.univ.image f := by
      intro z hz
      obtain ⟨i, hi⟩ := he z hz
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))
  · intro z hz
    obtain ⟨i, rfl⟩ := he z hz
    refine ⟨_, lt_of_le_of_ne (hp.eigenvalues_nonneg i) ?_, rfl⟩
    intro hi
    exact (Finset.mem_erase.mp hz).1 (by simp [f, ← hi])

private theorem projector_eigen (X : Matrix ι ι ℂ) [IsStarNormal X] {z : ℂ}
    (hz : z ∈ spectrum ℂ X) :
    X * spectralProjector X z = z • spectralProjector X z ∧
      spectralProjector X z * X = z • spectralProjector X z := by
  classical
  have hm := (Matrix.finite_spectrum X).mem_toFinset.mpr hz
  constructor
  · conv_lhs => lhs; rw [← sum_smul_spectralProjector X]
    rw [Matrix.sum_mul, Finset.sum_eq_single_of_mem _ hm]
    · simp [spectralProjector_mul]
    · intro w _ hw
      simp [spectralProjector_mul, hw]
  · conv_lhs => rhs; rw [← sum_smul_spectralProjector X]
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem _ hm]
    · simp [spectralProjector_mul]
    · intro w _ hw
      simp [spectralProjector_mul, Ne.symm hw]

/-- A reversible unital pair preserving faithful weights transports spectral
projections of a recovered normal matrix. The spectral multiplicities on
the two sides need not agree. -/
theorem IsWeightPreserving.map_spectralProjector {G X : Matrix ι ι ℂ} {K Y : Matrix κ κ ℂ}
    [IsStarNormal X] [IsStarNormal Y]
    {A : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {B : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h : IsWeightPreserving G K A) (k : IsWeightPreserving K G B)
    (ha : A X = Y) (hb : B Y = X) {z : ℂ} (hz : z ∈ spectrum ℂ Y) :
    A (spectralProjector X z) = spectralProjector Y z := by
  classical
  have hx : z ∈ spectrum ℂ X := (h.spectrum_eq k ha hb).symm ▸ hz
  have hoff (v w : ℂ) (hv : v ∈ spectrum ℂ Y) (hw : w ∈ spectrum ℂ X) (hne : v ≠ w) :
      spectralProjector Y v * A (spectralProjector X w) = 0 := by
    by_contra hn
    apply hne
    apply smul_left_injective ℂ hn
    dsimp only
    rw [← Matrix.smul_mul, ← (projector_eigen Y hv).2, Matrix.mul_assoc,
      ← h.map_mul k ha hb, (projector_eigen X hw).1, map_smul, Matrix.mul_smul]
  calc
    _ = spectralProjector Y z * A (spectralProjector X z) := by
      conv_lhs => rw [← Matrix.one_mul (A _), ← sum_spectralProjector Y, Matrix.sum_mul]
      exact Finset.sum_eq_single_of_mem z ((Matrix.finite_spectrum Y).mem_toFinset.mpr hz)
        fun v hv hvz ↦ hoff v z ((Matrix.finite_spectrum Y).mem_toFinset.mp hv) hx hvz
    _ = spectralProjector Y z := by
      symm
      conv_lhs =>
        rw [← Matrix.mul_one (spectralProjector _ _), ← h.unital, ← sum_spectralProjector X,
          map_sum, Matrix.mul_sum]
      exact Finset.sum_eq_single_of_mem z ((Matrix.finite_spectrum X).mem_toFinset.mpr hx)
        fun w hw hwz ↦ hoff z w hz ((Matrix.finite_spectrum X).mem_toFinset.mp hw) hwz.symm

/-- The probability of a relative spectral sector for a normalized commuting pair. -/
noncomputable def relativeSectorMass (K Y : Matrix κ κ ℂ) (z : ℂ) : ℂ :=
  z * trace (K * spectralProjector ((CFC.sqrt K)⁻¹ * Y * (CFC.sqrt K)⁻¹) z)

/-- Every nonzero spectral value has strictly positive mass. -/
theorem relativeSectorMass_pos {K Y : Matrix κ κ ℂ} (hK : K.PosDef) (hY : Y.PosSemidef)
    {z : ℂ} (hz : z ∈ relativeCoefficients K Y) : 0 < relativeSectorMass K Y z := by
  let Q := (CFC.sqrt K)⁻¹ * Y * (CFC.sqrt K)⁻¹
  have hq : Q.PosSemidef := relative_posSemidef K hY
  have hn : IsStarNormal Q := ⟨by rw [(isHermitian_iff_isSelfAdjoint.mp hq.isHermitian).star_eq]⟩
  have hmem : z ∈ spectrum ℂ Q :=
    (Matrix.finite_spectrum Q).mem_toFinset.mp (Finset.mem_erase.mp hz).2
  have hp := posSemidef_self_mul_conjTranspose (spectralProjector Q z)
  rw [conjTranspose_spectralProjector, spectralProjector_mul, ite_eq_left rfl] at hp
  have hne : spectralProjector Q z ≠ 0 := by
    intro he
    unfold spectralProjector at he
    rw [← cfc_zero ℂ Q] at he
    have hv := (cfc_eq_cfc_iff_eqOn hn ((Matrix.finite_spectrum Q).continuousOn _)
      ((Matrix.finite_spectrum Q).continuousOn _)).mp he hmem
    simp at hv
  obtain ⟨t, ht, rfl⟩ := (relativeCoefficients_spec K hY).2 z hz
  have hw := Complex.pos_iff.mp (hK.trace_mul_pos_of_posSemidef_of_ne_zero hp hne)
  apply Complex.pos_iff.mpr
  simpa [relativeSectorMass, Q, ← hw.2] using mul_pos ht hw.1

private theorem relative_mul (G X : Matrix ι ι ℂ) (hG : G.PosDef) (hc : Commute G X) :
    let Q := (CFC.sqrt G)⁻¹ * X * (CFC.sqrt G)⁻¹
    G * Q = X ∧ Q * G = X := by
  let S := CFC.sqrt G
  have hs : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hx : Commute S X := by
    unfold S
    rw [CFC.sqrt_eq_real_sqrt _ hG.posSemidef.nonneg, cfcₙ_eq_cfc]
    exact hc.cfc_real _
  have hl : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG.isUnit_det_cfc_sqrt
  have hr : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hG.isUnit_det_cfc_sqrt
  change G * (S⁻¹ * X * S⁻¹) = X ∧ S⁻¹ * X * S⁻¹ * G = X
  rw [← hs]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc S S S⁻¹,
      hl, Matrix.mul_one]
    rw [hx.eq, Matrix.mul_assoc, hl, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc _ S⁻¹, hr, Matrix.mul_one, Matrix.mul_assoc,
      ← hx.eq, ← Matrix.mul_assoc, hr, Matrix.one_mul]

omit [DecidableEq ι] in
private theorem lift_commute {H : Matrix α α ℂ} (hH : H.IsHermitian) {G P : Matrix ι ι ℂ}
    (hG : G.IsHermitian) {V : Matrix α ι ℂ} (he : exp (-H) * V = V * G)
    (hc : Commute P G) : Commute (V * P * Vᴴ) H := by
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_mul, hH.neg.exp.eq, hG.eq] at he'
  have hc' : Commute (exp (-H)) (V * P * Vᴴ) := by
    rw [commute_iff_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc V G,
      ← hc.eq, Matrix.mul_assoc, Matrix.mul_assoc P, ← he']
    simp only [Matrix.mul_assoc]
  have hlog : Commute (CFC.log (exp (-H))) (V * P * Vᴴ) := hc'.cfc_real _
  rw [CFC.log_exp _ (isHermitian_iff_isSelfAdjoint.mp hH.neg)] at hlog
  simpa using hlog.symm.neg_right

/-- The same finite list of coefficients, computed on the smaller system,
works on every jointly recoverable pair. The isometry puts the support
coordinates back into the physical space, allowing a singular reference
there. Their probabilities are fixed by the smaller pair as well. The
Hamiltonian is specified through its action on the support. -/
theorem exists_relative_gibbs_projections {G X : Matrix ι ι ℂ} {K Y : Matrix κ κ ℂ}
    (hG : G.PosDef) (hK : K.PosDef) (hX : X.PosSemidef) (hc : Commute G X)
    {A : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {B : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (ha : IsChannel A) (hb : IsChannel B) (hg : A G = K) (hk : B K = G)
    (hx : A X = Y) (hy : B Y = X)
    {V : Matrix α ι ℂ} (hv : Vᴴ * V = 1) {H : Matrix α α ℂ}
    (hH : H.IsHermitian) (he : exp (-H) * V = V * G) :
    ∃ P : ℂ → Matrix α α ℂ, (∀ z, IsOrthogonalProjection (P z)) ∧
      (∀ z w, z ≠ w → P z * P w = 0) ∧ (∀ z, Commute (P z) H) ∧
      (∀ z ∈ relativeCoefficients K Y, trace (V * X * Vᴴ * P z) = relativeSectorMass K Y z) ∧
      V * X * Vᴴ = exp (-H) * ∑ z ∈ relativeCoefficients K Y, z • P z := by
  classical
  let Q := (CFC.sqrt G)⁻¹ * X * (CFC.sqrt G)⁻¹
  have hp : Q.PosSemidef := relative_posSemidef G hX
  have hsa := isHermitian_iff_isSelfAdjoint.mp hp.isHermitian
  have hn : IsStarNormal Q := ⟨by rw [hsa.star_eq]⟩
  obtain ⟨hleft, hright⟩ := relative_mul G X hG hc
  have hq : Commute Q G := hright.trans hleft.symm
  have hs : relativeCoefficients K Y = (Matrix.finite_spectrum Q).toFinset.erase 0 := by
    unfold relativeCoefficients
    congr 1
    ext z
    simp only [Set.Finite.mem_toFinset]
    exact Set.ext_iff.mp
      (IsWeightPreserving.relative_spectrum_eq hG hK ha hb hg hk hx hy).symm z
  have hsum : ∑ z ∈ relativeCoefficients K Y, z • spectralProjector Q z = Q := by
    rw [hs]
    refine Eq.trans (Finset.sum_subset (Finset.erase_subset _ _) ?_)
      (sum_smul_spectralProjector Q)
    intro z hz hnz
    have hz0 : z = 0 := by
      by_contra hne
      exact hnz (Finset.mem_erase.mpr ⟨hne, hz⟩)
    simp [hz0]
  refine ⟨fun z ↦ V * spectralProjector Q z * Vᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    constructor
    · simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_spectralProjector, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul,
        Matrix.mul_assoc V, ← Matrix.mul_assoc (spectralProjector Q z) (spectralProjector Q z),
        spectralProjector_mul, ite_eq_left rfl, ← Matrix.mul_assoc]
  · intro z w hzw
    rw [Matrix.mul_assoc _ Vᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul,
      Matrix.mul_assoc V, ← Matrix.mul_assoc (spectralProjector Q z) (spectralProjector Q w),
      spectralProjector_mul, ite_eq_right hzw, Matrix.zero_mul, Matrix.mul_zero]
  · intro z
    exact lift_commute hH hG.isHermitian he (hsa.commute_cfc hq _)
  · intro z hz
    let R := (CFC.sqrt K)⁻¹ * Y * (CFC.sqrt K)⁻¹
    have hr : R.PosSemidef := relative_posSemidef K (hx ▸ ha.cp.isPositiveMap X hX)
    have hnr : IsStarNormal R :=
      ⟨by rw [(isHermitian_iff_isSelfAdjoint.mp hr.isHermitian).star_eq]⟩
    have hzr : z ∈ spectrum ℂ R :=
      (Matrix.finite_spectrum R).mem_toFinset.mp (Finset.mem_erase.mp hz).2
    rw [hs] at hz
    have hzq := (Matrix.finite_spectrum Q).mem_toFinset.mp (Finset.mem_erase.mp hz).2
    obtain ⟨F, hf, hf'⟩ := IsWeightPreserving.exists_of_channel hG hK ha hg
    obtain ⟨L, hl, hl'⟩ := IsWeightPreserving.exists_of_channel hK hG hb hk
    have hfp := hf.map_spectralProjector hl (show F Q = R by rw [hf', hx])
      (show L R = Q by rw [hl', hy]) hzr
    change trace (V * X * Vᴴ * (V * spectralProjector Q z * Vᴴ)) =
      z * trace (K * spectralProjector R z)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ, hv, Matrix.mul_one,
      trace_mul_cycle, ← Matrix.mul_assoc, hv, Matrix.one_mul,
      ← hfp, hf.weight, ← hleft, Matrix.mul_assoc G, (projector_eigen Q hzq).1,
      Matrix.mul_smul, trace_smul, smul_eq_mul]
  · have heq : ∑ z ∈ relativeCoefficients K Y, z • (V * spectralProjector Q z * Vᴴ) =
        V * Q * Vᴴ := by
      conv_rhs => rw [← hsum]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
    rw [heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc V G, hleft]

end MPOTensor
