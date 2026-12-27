/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Shell
public import QICLean.Analysis.TraceNorm.PureStateTraceDistance
public import QICLean.Channel.Schmidt.Rank
import QICLean.Entropy.Renyi.SchmidtRankMixture
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# A one-cut Schmidt approximation from a measured shell

Select one Schmidt term per shell value. Orthogonality on the shell makes
the captured masses additive. The maximal overlap theorem normalizes the
final approximation, so null shells need no arbitrary choice of unit vector.
-/

@[expose] public section

open Matrix ProbabilityTheory Entropy Real Finset
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace

noncomputable section

namespace ManyBody.Ferromagnet

variable {σ α β ι κ : Type} [Fintype σ] [Fintype α] [Fintype β]

private theorem unit_sqrt {p : α × β → ℝ} (hp : 0 ≤ p) (hn : ∑ x, p x = 1) :
    star (sqrtAmplitude p) ⬝ᵥ sqrtAmplitude p = 1 := by
  simp only [dotProduct, Pi.star_apply, sqrtAmplitude, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, mul_self_sqrt (hp _), ← Complex.ofReal_sum,
    hn, Complex.ofReal_one]

variable [DecidableEq α]

private theorem missed_mass (v : α × β → ℂ) (hv : star v ⬝ᵥ v = 1) :
    1 - (posSemidef_self_mul_conjTranspose (schmidtCoeffMatrix v)).isHermitian.kyFanNorm 1 ≤
      vonNeumannEntropy (partialTraceRight (vecMulVec v (star v)))
        (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian := by
  let h := posSemidef_self_mul_conjTranspose (schmidtCoeffMatrix v)
  let p := h.isHermitian.eigenvalues₀
  obtain ⟨hn, hs⟩ := eigenvalues₀_nonneg_and_sum_eq_one v hv
  rw [vonNeumannEntropy_congr (partialTraceRight_vecMulVec_eq v) _ h.isHermitian,
    vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀]
  let t := h.isHermitian.kyFanNorm 1
  have he : 1 - t = ∑ i, p i * (1 - t) := by rw [← sum_mul, show ∑ i, p i = 1 from hs, one_mul]
  rw [he]
  apply sum_le_sum
  intro i _
  have hi : p i ≤ t := by
    have H := h.descEigenvalue_antitone (Nat.zero_le i.val)
    rw [IsHermitian.descEigenvalue, dite_eq_left i.isLt] at H
    simpa only [t, IsHermitian.kyFanNorm, sum_range_one] using H
  rcases (show 0 ≤ p i from hn i).eq_or_lt with hz | hz
  · change p i * _ ≤ negMulLog (p i)
    rw [← hz]; simp
  have hlog := Real.log_le_sub_one_of_pos hz
  change p i * _ ≤ negMulLog (p i)
  unfold negMulLog
  nlinarith [mul_le_mul_of_nonneg_left (hlog.trans (sub_le_sub hi le_rfl)) hz.le]

/-- Coherent concatenation with one vector per observed shell value. -/
private def assemble (p : σ → ℝ) (v : σ → α × β → ℂ) (z : (σ × α) × β) :=
  (√(p z.1.1) : ℂ) * v z.1.1 (z.1.2, z.2)

omit [DecidableEq α] in
private theorem assemble_dot (p : σ → ℝ) (hp : 0 ≤ p) (v w : σ → α × β → ℂ) :
    star (assemble p v) ⬝ᵥ assemble p w = ∑ s, (p s : ℂ) * (star (v s) ⬝ᵥ w s) := by
  simp only [dotProduct, Fintype.sum_prod_type, assemble, Pi.star_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, mul_self_sqrt (hp _)]

omit [DecidableEq α] [Fintype α] [Fintype β] in
private theorem assemble_rank [Finite β] (p : σ → ℝ) (c : σ → ℂ) (v : σ → α × β → ℂ)
    (h : ∀ s, HasSchmidtRankLE 1 (v s)) :
    HasSchmidtRankLE (Fintype.card σ) (assemble p fun s ↦ c s • v s) := by
  classical
  choose P Q hPQ using fun s ↦ exists_mul_eq_of_rank_le (schmidtCoeffMatrix (v s)) (h s)
  let B : Matrix (σ × α) σ ℂ := Matrix.of fun x s ↦
    if x.1 = s then (√(p s) : ℂ) * c s * P s x.2 0 else 0
  let C : Matrix σ β ℂ := Matrix.of fun s j ↦ Q s 0 j
  have he : schmidtCoeffMatrix (assemble p fun s ↦ c s • v s) = B * C := by
    apply Matrix.ext
    rintro ⟨s, i⟩ j
    have h' := congrFun (congrFun (hPQ s) i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, schmidtCoeffMatrix_apply] at h'
    simp [B, C, Matrix.mul_apply, assemble, ite_mul, ← h', mul_assoc]
  rw [HasSchmidtRankLE, schmidtRank, he]
  exact (rank_mul_le_left B C).trans (rank_le_card_width _)

private theorem captured (v : α × β → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ (w : α × β → ℂ) (c : ℂ) (r : ℝ), HasSchmidtRankLE 1 w ∧
      star v ⬝ᵥ (c • w) = r ∧ star (c • w) ⬝ᵥ (c • w) = r ∧
      1 - r ≤ vonNeumannEntropy (partialTraceRight (vecMulVec v (star v)))
        (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian := by
  obtain ⟨w, hw, hr, he⟩ := (maximalSchmidtOverlap_eq_kyFanNorm v hv (le_refl 1)).1
  let z := star v ⬝ᵥ w
  refine ⟨w, star z, ‖z‖ ^ 2, hr, ?_, ?_, he.symm ▸ missed_mass v hv⟩
  · rw [dotProduct_smul, smul_eq_mul, Complex.ofReal_pow]
    exact RCLike.conj_mul z
  · rw [star_smul, star_star, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm, Complex.ofReal_pow]
    exact RCLike.conj_mul z

private theorem optimal_mass {v w : α × β → ℂ} {k : ℕ} (hk : HasSchmidtRankLE k w)
    {r : ℝ} (hv : star v ⬝ᵥ w = r) (hw : star w ⬝ᵥ w = r) :
    r ≤ (posSemidef_self_mul_conjTranspose (schmidtCoeffMatrix v)).isHermitian.kyFanNorm k := by
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans ((posSemidef_self_mul_conjTranspose
      (schmidtCoeffMatrix v)).kyFanNorm_nonneg _)
  have h := normSq_trace_conjTranspose_mul_le_kyFanNorm_mul_trace
    (schmidtCoeffMatrix v) (schmidtCoeffMatrix w) hk
  rw [← star_dotProduct_eq_trace_conjTranspose_mul, ← star_dotProduct_eq_trace_conjTranspose_mul,
    hv, hw, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, sq] at h
  exact le_of_mul_le_mul_right h hr

variable [DecidableEq σ] [DistribLattice σ] [DistribLattice α] [DistribLattice β]

/-- The coherent state, with shell and interior on the left of the cut. -/
def shellVector (p : σ × α × β → ℝ) : (σ × α) × β → ℂ :=
  fun z ↦ (√(p (z.1.1, z.1.2, z.2)) : ℂ)

private theorem shell_capture {p : σ × α × β → ℝ} (hp : IsMTP2 p) (hn : ∑ x, p x = 1) :
    1 - (posSemidef_self_mul_conjTranspose
      (schmidtCoeffMatrix (shellVector p))).isHermitian.kyFanNorm (Fintype.card σ) ≤
      ∑ s, shellMass p s * shellEntropy p s := by
  let m := shellMass p
  let v := fun s ↦ sqrtAmplitude (conditionalRow p s)
  have hm : 0 ≤ m := hp.marginal.1
  have hsum : ∑ s, m s = 1 := (Fintype.sum_prod_type p).symm.trans hn
  have he : shellVector p = assemble m v := by
    funext z
    simp only [shellVector, assemble, v, sqrtAmplitude, ← Complex.ofReal_mul]
    rw [← Real.sqrt_mul (hm _)]
    exact congrArg (fun x : ℝ ↦ (√x : ℂ)) (hp.mul_conditionalRow _ _).symm
  have term (s : σ) :
      ∃ (w : α × β → ℂ) (c : ℂ) (r : ℝ), HasSchmidtRankLE 1 w ∧
        star (v s) ⬝ᵥ (c • w) = r ∧ star (c • w) ⬝ᵥ (c • w) = r ∧
        m s * (1 - r) ≤ m s * shellEntropy p s := by
    rcases (show 0 ≤ m s from hm s).eq_or_lt with hs | hs
    · refine ⟨0, 0, 0, ?_, by simp, by simp, by simp [← hs]⟩
      exact (schmidtRank_zero (m := α) (n := β)).le.trans zero_le_one
    obtain ⟨w, c, r, hr, hv, hw, hb⟩ :=
      captured (v s) (unit_sqrt (hp.conditionalRow_nonneg s) (conditionalRow_sum hs))
    exact ⟨w, c, r, hr, hv, hw, mul_le_mul_of_nonneg_left hb hs.le⟩
  choose w c r hr hv hw hb using term
  let W := assemble m (fun s ↦ c s • w s)
  have h₁ : star (shellVector p) ⬝ᵥ W = ((∑ s, m s * r s : ℝ) : ℂ) := by
    unfold W
    rw [he, assemble_dot m hm]
    simp only [hv, Complex.ofReal_sum, Complex.ofReal_mul]
  have h₂ : star W ⬝ᵥ W = ((∑ s, m s * r s : ℝ) : ℂ) := by
    unfold W
    rw [assemble_dot m hm]
    simp only [hw, Complex.ofReal_sum, Complex.ofReal_mul]
  refine (sub_le_sub le_rfl (optimal_mass (assemble_rank m c w hr) h₁ h₂)).trans ?_
  have H := sum_le_sum fun s (_ : s ∈ univ) ↦ hb s
  simp only [mul_sub, mul_one, sum_sub_distrib, hsum] at H
  exact H

omit [DecidableEq α] [DecidableEq σ] in
private theorem shell_unit {p : σ × α × β → ℝ} (hp : IsMTP2 p) (hn : ∑ x, p x = 1) :
    star (shellVector p) ⬝ᵥ shellVector p = 1 := by
  simp only [dotProduct, Pi.star_apply, shellVector, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, mul_self_sqrt (hp.1 _), ← Complex.ofReal_sum]
  rw [← (Equiv.prodAssoc σ α β).sum_comp p] at hn
  rw [show (∑ z : (σ × α) × β, p (z.1.1, z.1.2, z.2)) = 1 from hn, Complex.ofReal_one]

omit [DecidableEq α] [DistribLattice α] [DistribLattice β] in
private theorem dot_unit {v : α × β → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (α × β))‖ = 1 := by
  let ψ : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 v
  have he : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hv
  rw [inner_self_eq_norm_sq_to_K] at he
  change (‖ψ‖ : ℂ) ^ 2 = 1 at he
  have hn := congrArg Complex.re he
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hn
  change ‖ψ‖ = 1
  nlinarith [norm_nonneg ψ]

/-- **One-cut approximation from unconditional covariances.** The rank
budget is the number of shell assignments. The error is squared trace
distance (half the trace norm before squaring), bounded in nats. -/
theorem shell_approximation [DecidableEq β] {p : σ × α × β → ℝ} (hp : IsMTP2 p) (hn : ∑ x, p x = 1)
    (S : ι → LatticeHom α Bool) (T : κ → LatticeHom β Bool) (I : Finset ι) (J : Finset κ)
    (hS : ∀ x y, (∀ i ∈ I, S i x = S i y) → x = y)
    (hT : ∀ x y, (∀ j ∈ J, T j x = T j y) → x = y) :
    ∃ φ : EuclideanSpace ℂ ((σ × α) × β), ‖φ‖ = 1 ∧
      HasSchmidtRankLE (Fintype.card σ) φ.ofLp ∧
      traceDistance (vecMulVec (shellVector p) (star (shellVector p)))
        (vecMulVec φ.ofLp (star φ.ofLp)) ^ 2 ≤
      ∑ i ∈ I, cappedBinaryEntropy (2 * ∑ j ∈ J, interiorCov p (S i) (T j)) := by
  have hs : 1 ≤ Fintype.card σ := by
    cases isEmpty_or_nonempty σ with
    | inl => simp at hn
    | inr => exact Fintype.card_pos
  let ψ : EuclideanSpace ℂ ((σ × α) × β) := WithLp.toLp 2 (shellVector p)
  have hψ : ‖ψ‖ = 1 := dot_unit (shell_unit hp hn)
  obtain ⟨v, hv, hr, he⟩ :=
    (maximalSchmidtOverlap_eq_kyFanNorm _ (shell_unit hp hn) hs).1
  let φ : EuclideanSpace ℂ ((σ × α) × β) := WithLp.toLp 2 v
  have hφ : ‖φ‖ = 1 := dot_unit hv
  refine ⟨φ, hφ, hr, ?_⟩
  refine le_trans ?_ ((shell_capture hp hn).trans (avg_shellEntropy_le hp hn S T I J hS hT))
  have hb : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by simpa [hψ, hφ] using norm_inner_le_norm ψ φ (𝕜 := ℂ)
  have hsq : 0 ≤ 1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ]
  change traceDistance (vecMulVec ψ.ofLp (star ψ.ofLp)) _ ^ 2 ≤ _
  rw [traceDistance_vecMulVec_eq hψ hφ, Real.sq_sqrt hsq,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact (congrArg (fun a ↦ 1 - a) he).le

end ManyBody.Ferromagnet
