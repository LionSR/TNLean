/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.Transition
public import QICLean.Probability.MTP2Entropy
public import QICLean.ManyBody.Hamiltonian.GroundPatch
public import QICLean.ManyBody.Hamiltonian.ExponentialClustering

/-!
# Entropy of an ordered transverse ferromagnet

The unique ground projection is entrywise nonnegative. It therefore agrees
with the outer product of the square roots of its diagonal, independent of
the phase chosen for the ground vector. See §§2 and 4 of
`docs/new-results/ferromagnetic-mtp2-area-law.md`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator
open Matrix ProbabilityTheory Entropy Real Finset

noncomputable section

namespace ManyBody.Ferromagnet

variable {Ω : Type*} [Fintype Ω]

/-- The diagonal of the pure state, in the chosen ordered basis. -/
def born (ψ : EuclideanSpace ℂ Ω) (x : Ω) : ℝ := ‖ψ x‖ ^ 2

theorem born_sum {ψ : EuclideanSpace ℂ Ω} (hψ : ‖ψ‖ = 1) : ∑ x, born ψ x = 1 := by
  simpa [born, hψ] using (EuclideanSpace.norm_sq_eq ψ).symm

variable [DistribLattice Ω] [DecidableEq Ω] {H : Matrix Ω Ω ℂ}
  {ψ : EuclideanSpace ℂ Ω} {E δ : ℝ}

private theorem conj_mul (z : ℂ) : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 :=
  RCLike.conj_mul z

/-- The diagonal of a simple ground projection is log-supermodular. -/
theorem IsTransverseFerromagnet.born_mtp2 (h : IsTransverseFerromagnet H)
    (hH : H.IsHermitian) (hg : IsGapped H E δ) (hδ : 0 ≤ δ)
    (hψ : ‖ψ‖ = 1) (hl : groundSpace H E = Submodule.span ℂ {ψ}) :
    IsMTP2 (born ψ) := by
  have he : born ψ = fun x ↦ (groundProjection H x x).re := by
    funext x
    rw [hg.groundProjection_eq_vecMulVec hH hδ hψ hl, vecMulVec_apply, Pi.star_apply,
      mul_comm, Complex.star_def, conj_mul]
    simp [born, ← Complex.ofReal_pow]
  rw [he]
  exact h.ground_mtp2 hH

/-- Removing the common phase leaves the ground projector unchanged. -/
theorem IsTransverseFerromagnet.outer_eq (h : IsTransverseFerromagnet H)
    (hH : H.IsHermitian) (hg : IsGapped H E δ) (hδ : 0 ≤ δ)
    (hψ : ‖ψ‖ = 1) (hl : groundSpace H E = Submodule.span ℂ {ψ}) :
    vecMulVec ψ.ofLp (star ψ.ofLp) =
      vecMulVec (fun x ↦ (√(born ψ x) : ℂ)) (star fun x ↦ (√(born ψ x) : ℂ)) := by
  have hK := h.generates.groundProjection hH
  rw [hg.groundProjection_eq_vecMulVec hH hδ hψ hl] at hK
  apply Matrix.ext
  intro i j
  have hn : 0 ≤ vecMulVec ψ.ofLp (star ψ.ofLp) i j :=
    Complex.nonneg_iff.mpr ⟨hK.2.1 (i, j), (hK.1 i j).symm⟩
  rw [Complex.eq_coe_norm_of_nonneg hn]
  simp [born, vecMulVec_apply]

variable {α β ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [DistribLattice α] [DistribLattice β] {A : Matrix (α × β) (α × β) ℂ}
  {v : EuclideanSpace ℂ (α × β)}

/-- Entropy in nats bounded by the sum of square roots of cross covariances. -/
theorem IsTransverseFerromagnet.entropy_le (h : IsTransverseFerromagnet A)
    (hA : A.IsHermitian) (hg : IsGapped A E δ) (hδ : 0 ≤ δ)
    (hv : ‖v‖ = 1) (hl : groundSpace A E = Submodule.span ℂ {v})
    (S : ι → LatticeHom α Bool) (T : κ → LatticeHom β Bool) (I : Finset ι) (J : Finset κ)
    (hS : ∀ x y, (∀ i ∈ I, S i x = S i y) → x = y)
    (hT : ∀ x y, (∀ j ∈ J, T j x = T j y) → x = y) :
    vonNeumannEntropy (partialTraceRight (vecMulVec v.ofLp (star v.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      2 * √2 * ∑ i ∈ I, ∑ j ∈ J, √(crossCov (born v) (S i) (T j)) := by
  have hp := h.born_mtp2 hA hg hδ hv hl
  have he := congrArg partialTraceRight (h.outer_eq hA hg hδ hv hl)
  rw [vonNeumannEntropy_congr he _
    (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian]
  refine (hp.entropy_le (born_sum hv) S T I J hS hT).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ cappedBinaryEntropy_sum_le _ _
    (fun j _ ↦ hp.crossCov_nonneg (born_sum hv) _ _)

/-- The computational projection of a binary observation. -/
def bitProjection {X : Type*} [DecidableEq X] (t : X → Bool) : Matrix X X ℂ :=
  diagonal (fun x ↦ if t x then 1 else 0)

omit [DistribLattice Ω] in
theorem norm_bitProjection_le (t : Ω → Bool) : ‖bitProjection t‖ ≤ 1 := by
  rw [bitProjection, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by split <;> simp

omit [DistribLattice Ω] in
private theorem exp_diagonal (ψ : EuclideanSpace ℂ Ω) (d : Ω → ℂ) :
    ⟪ψ, toEuclideanCLM (𝕜 := ℂ) (diagonal d) ψ⟫_ℂ =
      ∑ i, (born ψ i : ℂ) * d i := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  change ⟪ψ i, (diagonal d *ᵥ ψ.ofLp) i⟫_ℂ = _
  rw [Matrix.mulVec_diagonal, RCLike.inner_apply]
  simp only [born, Complex.ofReal_pow]
  rw [← conj_mul]
  ring

omit [DecidableEq α] [DecidableEq β] [DistribLattice Ω] in
/-- The classical and quantum connected correlations coincide. -/
theorem crossCov_eq (ψ : EuclideanSpace ℂ Ω) (e : Ω ≃ α × β) (s : LatticeHom α Bool)
    (t : LatticeHom β Bool) :
    let U := bitProjection (fun z : Ω ↦ s (e z).1)
    let V := bitProjection (fun z : Ω ↦ t (e z).2)
    (crossCov (fun z ↦ born ψ (e.symm z)) s t : ℂ) =
      ⟪ψ, toEuclideanCLM (𝕜 := ℂ) (U * V) ψ⟫_ℂ -
      ⟪ψ, toEuclideanCLM (𝕜 := ℂ) U ψ⟫_ℂ * ⟪ψ, toEuclideanCLM (𝕜 := ℂ) V ψ⟫_ℂ := by
  dsimp only [bitProjection]
  rw [diagonal_mul_diagonal, exp_diagonal, exp_diagonal, exp_diagonal]
  have he (f : Ω → ℂ) : ∑ x, f x = ∑ z, f (e.symm z) := (e.symm.sum_comp f).symm
  conv_rhs => simp only [he, e.apply_symm_apply]
  simp only [crossCov, bitCov, bitMass, mul_ite, apply_ite Complex.ofReal, mul_one, mul_zero,
    LatticeHom.comp_apply, LatticeHom.fst_apply, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_zero]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  · congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    change ((if s i.1 then born ψ (e.symm i) else 0 : ℝ) : ℂ) = _
    cases s i.1 <;> simp

end ManyBody.Ferromagnet
