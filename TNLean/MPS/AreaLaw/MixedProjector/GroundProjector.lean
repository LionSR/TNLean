/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.MixedProjector.MixedAGSP
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.Support.Compression
import QICLean.Algebra.Hermitian.OrthogonalProjection

/-!
# Mutual information of a normalized ground-space projector

Restrict to the supports of both marginals, in eigenbases. Neither the
filter nor the projector needs to have full-rank marginals. The restriction
preserves the two fixing equations, the entropy of each of the three states
and the trace of the projector. The error and operator Schmidt rank cannot
increase. The resulting mixed AGSP bound is independent of the degeneracy.
-/

@[expose] public section

open Matrix Finset Majorization
open scoped Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

variable {m n : ℕ}

private theorem support_basis {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    ∃ (k : ℕ) (V : Matrix (Fin m) (Fin k) ℂ) (p : Fin k → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = hR.supportProj ∧
        (∀ i, 0 < p i) ∧ Vᴴ * R * V = diagonal fun i ↦ (p i : ℂ) := by
  obtain ⟨k, W, hW, hRange⟩ := hR.isOrthogonalProjection_supportProj.exists_range_isometry
  have hd : (Wᴴ * R * W).PosDef := by
    simpa only [conjTranspose_conjTranspose] using
      hR.compression_on_support_posDef (V := Wᴴ)
        (by simpa only [conjTranspose_conjTranspose] using hW)
        (by simpa only [conjTranspose_conjTranspose] using hRange)
  let U : unitary (Matrix (Fin k) (Fin k) ℂ) := hd.isHermitian.eigenvectorUnitary
  let T : Matrix (Fin k) (Fin k) ℂ := U
  have hT : Tᴴ * T = 1 := Unitary.star_mul_self_of_mem U.prop
  have hT' : T * Tᴴ = 1 := Unitary.mul_star_self_of_mem U.prop
  refine ⟨k, W * T, hd.isHermitian.eigenvalues, ?_, ?_, hd.eigenvalues_pos, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hT]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc T, hT', Matrix.one_mul, hRange]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Tᴴ Wᴴ,
      Matrix.mul_assoc Tᴴ (Wᴴ * R)]
    simpa [U, T, star_eq_conjTranspose, Function.comp_def, Unitary.conjStarAlgAut_star_apply] using
      hd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem entropy_isometry {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (he : V * B * Vᴴ = A) :
    vonNeumannEntropy A hA = vonNeumannEntropy B hB := by
  have hleft : (V * B * Vᴴ).IsHermitian := by rwa [he]
  have hr : Vᴴ * (V * B) = B := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hright : (Vᴴ * (V * B)).IsHermitian := by rwa [hr]
  exact ((entropy_congr he.symm).trans
    (vonNeumannEntropy_mul_comm _ _ hleft hright)).trans (entropy_congr hr)

private theorem information_isometry {k l : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin n) (Fin l) ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    {σ : Matrix (Fin k × Fin l) (Fin k × Fin l) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (he : (A ⊗ₖ B) * σ * (A ⊗ₖ B)ᴴ = ρ) :
    mutualInformation ρ hρ = mutualInformation σ hσ := by
  have hV : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]
  rw [mutualInformation, mutualInformation, entropy_isometry hV hρ hσ he,
    entropy_isometry hA (partialTraceRight_isHermitian hρ) (partialTraceRight_isHermitian hσ)
      (by rw [← partialTraceRight_kronecker_conj_of_right_isometry A B hB, he]),
    entropy_isometry hB (partialTraceLeft_isHermitian hρ) (partialTraceLeft_isHermitian hσ)
      (by rw [← partialTraceLeft_kronecker_conj_of_left_isometry A B hA, he])]

omit [DecidableEq ι] in
private theorem compress_filter
    {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1) {P K : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (he : V * (Vᴴ * P * V) * Vᴴ = P)
    (hl : K * P = P) (hr : P * K = P) :
    let Q := Vᴴ * P * V
    let J := Vᴴ * K * V
    IsStarProjection Q ∧ J * Q = Q ∧ Q * J = Q := by
  let Q := Vᴴ * P * V
  have ha : V * Q = P * V := by
    calc
      _ = V * Q * Vᴴ * V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
      _ = _ := by rw [show V * Q * Vᴴ = P from he]
  have hb : Q * Vᴴ = Vᴴ * P := by
    calc
      _ = Vᴴ * (V * Q * Vᴴ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      _ = _ := by rw [show V * Q * Vᴴ = P from he]
  have hf {Z : Matrix ι ι ℂ} (hZ : Z * P = P) : Vᴴ * Z * V * Q = Q := by
    rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ Z, hZ]
  refine ⟨⟨hf hP.isIdempotentElem, ?_⟩, hf hl, ?_⟩
  · change (Vᴴ * P * V)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      show Pᴴ = P from hP.isSelfAdjoint, ← Matrix.mul_assoc]
  · change Q * (Vᴴ * K * V) = Q
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc Vᴴ P, hr]

private theorem compress_error
    {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1) (P K : Matrix ι ι ℂ) :
    ‖Vᴴ * K * V - Vᴴ * P * V‖ ^ 2 ≤ ‖K - P‖ ^ 2 := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_isometricCompression_le V hV _) _

/-- **Dimension-free mutual information bound from a mixed-state AGSP.**
`ρ` is the normalized projector onto the full ground space. The filter `K`
has operator Schmidt rank at most `D`, fixes that space on both sides and has
squared operator-norm error at most `Δ`. There is no assumption on either
marginal. If `D * Δ < 1`, the exponent condition holds for `t` sufficiently
close to `1/2` from below. The logarithm is natural. -/
theorem mutualInformation_le_of_agsp
    {P ρ K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hP : IsStarProjection P) {c : ℝ} (hc : 0 < c) (he : ρ = c • P)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hl : K * P = P) (hr : P * K = P)
    {D : ℕ} (hD : 2 ≤ D) (hrank : operatorSchmidtRank K ≤ D)
    {Δ t : ℝ} (herr : ‖K - P‖ ^ 2 ≤ Δ) (ht : 0 < t) (ht' : 2 * t < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - t) * (Δ ^ 2) ^ t < 1) :
    mutualInformation ρ hρ.isHermitian ≤
      Real.log (((D : ℝ) ^ 2) ^ (1 - t) / (1 - ((D : ℝ) ^ 2) ^ (1 - t) * (Δ ^ 2) ^ t)) /
        (1 - 2 * t) := by
  obtain ⟨k, A, p, hA, ha, hp, hpa⟩ := support_basis hρ.partialTraceRight
  obtain ⟨l, B, q, hB, hb, hq, hqb⟩ := support_basis hρ.partialTraceLeft
  let V := A ⊗ₖ B
  have hV : Vᴴ * V = 1 := by
    rw [show V = A ⊗ₖ B from rfl, conjTranspose_kronecker, ← mul_kronecker_mul,
      hA, hB, one_kronecker_one]
  let σ := Vᴴ * ρ * V
  have hσ : σ.PosSemidef := hρ.conjTranspose_mul_mul_same V
  have hex : V * σ * Vᴴ = ρ := hρ.eq_marginalSupport_expansion_compression A B ha hb
  have htrace : σ.trace = 1 := by
    rw [← hex, trace_mul_cycle, hV, Matrix.one_mul] at htr
    exact htr
  have hfix : V * (Vᴴ * P * V) * Vᴴ = P := by
    have e : c • (V * (Vᴴ * P * V) * Vᴴ) = c • P := by
      unfold σ at hex
      rwa [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at hex
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using
      congrArg (fun Z ↦ c⁻¹ • Z) e
  obtain ⟨hQ, hL, hR⟩ := compress_filter hV hP hfix hl hr
  have heσ : σ = c • (Vᴴ * P * V) := by
    unfold σ
    rw [he, Matrix.mul_smul, Matrix.smul_mul]
  have hpa' : partialTraceRight σ = diagonal fun i ↦ (p i : ℂ) :=
    (hρ.partialTraceRight_marginalSupport_compression A B hA hB ha hb).trans hpa
  have hqb' : partialTraceLeft σ = diagonal fun i ↦ (q i : ℂ) :=
    (hρ.partialTraceLeft_marginalSupport_compression A B hA hB ha hb).trans hqb
  have hK : operatorSchmidtRank (Vᴴ * K * V) ≤ D := by
    unfold V
    rw [conjTranspose_kronecker]
    exact (operatorSchmidtRank_local_mul_le _ _ _ _ K).trans hrank
  rw [information_isometry A B hA hB hρ.isHermitian hσ.isHermitian hex]
  exact mutualInformation_le_of_agsp_diagonal hQ hc.le heσ hσ htrace hp hq hpa' hqb'
    hL hR hD hK ((compress_error hV P K).trans herr) ht ht' hu

end TNLean.MPS.AreaLaw.MixedProjector
