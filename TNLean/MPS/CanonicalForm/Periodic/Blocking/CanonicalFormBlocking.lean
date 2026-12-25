/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import QICLean.Kraus.Blocking
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.CanonicalForm.Periodic.Blocking.IrreducibleFormBlocking
import TNLean.MPS.CanonicalForm.Periodic.Blocking.StepOrbitSectors
import TNLean.MPS.CanonicalForm.Periodic.NormalCanonicalPeriodOne
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.Tensor.DirectSum.BlockGauge
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.Transfer.Irreducible.DiagonalFixedPoint

/-!
# From irreducible form to canonical form by blocking

Blocking a common multiple of the periods turns a tensor in irreducible form into a tensor in
canonical form, for arbitrary nonzero weights.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 426--428.
-/

public section

open MPTensor
open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- **Blocking a common multiple of the periods gives canonical form II.** Let the `A k` be
trace-preserving irreducible blocks and let `p > 0` be a multiple of all their periods. For
arbitrary nonzero weights the tensor `⨁ₖ μ k • A k`, blocked over `p` sites, is a direct sum of
normal tensors in suitable orthonormal coordinates of its bond space. The weights are
the `μ k ^ p`; every block has a diagonal positive fixed point.

Source: arXiv:1708.00029, lines 426--428, where `p` is the least common multiple of the periods. -/
theorem isCanonicalFormII_block_toTensorFromBlocks {r : ℕ} {dim : Fin r → ℕ} {μ : Fin r → ℂ}
    (hμ : ∀ k, μ k ≠ 0) {A : (k : Fin r) → MPTensor α (Fin (dim k))} {period : Fin r → ℕ}
    (hA : ∀ k, IsPeriodic (period k) (A k)) {p : ℕ} (hp : 0 < p) (hdvd : ∀ k, period k ∣ p) :
    IsCanonicalFormII (Kraus.block (toTensorFromBlocks μ A) p) := by
  classical
  choose P sd B V hproj hsum hne hshift hdim htotal hcan hSame hiso hV hcomp hperiod
    using fun k ↦ (hA k).exists_stepOrbit_blockDecomposition p
  -- a unitary diagonalizes the fixed point of each block
  choose Q Λ hΛ hΛdiag hC hΛfix using fun k a ↦
    exists_unitary_diag_posDef_fixedPoint_of_TP_of_isIrreducibleFamily (B k a) (hcan k a)
      (hperiod k hp a).irreducible (hdim k a)
  let R (k) (a : Fin ((period k).gcd p)) : Matrix (Fin (sd k a)) (Fin (sd k a)) ℂ := Q k a
  let C (k) (a : Fin ((period k).gcd p)) : MPTensor (Fin p → α) (Fin (sd k a)) :=
    fun i ↦ (R k a)ᴴ * B k a i * R k a
  have hQ (k a) : R k a * (R k a)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (Q k a).prop
  let n (k : Fin r) : ℕ := (period k).gcd p
  let e := (finSigmaFinEquiv (n := n)).symm
  let ν (j : Fin (∑ k, n k)) : ℂ := μ (e j).1 ^ p
  let W (j : Fin (∑ k, n k)) : Matrix (Fin (∑ k, dim k)) (Fin (sd (e j).1 (e j).2)) ℂ :=
    blockInclusion dim (e j).1 * (V (e j).1 (e j).2 * R (e j).1 (e j).2)
  have hVA (k a i) : Kraus.block (A k) p i * (V k a * R k a) = V k a * R k a * C k a i := by
    have : NeZero (period k) := ⟨(hA k).period_pos.ne'⟩
    have h := stepOrbitProjection_mul_block (P k) (A k) (hshift k) p a i
    rw [← hV] at h
    have hVB : Kraus.block (A k) p i * V k a = V k a * B k a i := by
      rw [hcomp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc,
        hiso, Matrix.mul_one]
    simp only [C, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (V k a) _ (_)ᴴ, hQ, Matrix.mul_one, hVB]
  have hW : ∑ j, W j * (W j)ᴴ = 1 := by
    rw [Equiv.sum_comp e fun x : (k : Fin r) × Fin (n k) ↦
        blockInclusion dim x.1 * (V x.1 x.2 * R x.1 x.2) *
          (blockInclusion dim x.1 * (V x.1 x.2 * R x.1 x.2))ᴴ,
      Fintype.sum_sigma, ← sum_blockInclusion_mul_conjTranspose]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : NeZero (period k) := ⟨(hA k).period_pos.ne'⟩
    have h1 : ∑ a, V k a * (V k a)ᴴ = 1 := by
      simp only [hV]
      exact (sum_stepOrbitProjection (P k) p).trans (hsum k)
    have h2 (a : Fin ((period k).gcd p)) :
        V k a * R k a * (V k a * R k a)ᴴ = V k a * (V k a)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (V k a)ᴴ, hQ,
        Matrix.one_mul]
    calc _ = ∑ a, blockInclusion dim k * (V k a * (V k a)ᴴ) * (blockInclusion dim k)ᴴ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.conjTranspose_mul (blockInclusion dim k), ← h2]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, h1, Matrix.mul_one]
  have hD : ∑ j, sd (e j).1 (e j).2 = ∑ k, dim k := by
    rw [Equiv.sum_comp e fun x : (k : Fin r) × Fin (n k) ↦ sd x.1 x.2, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ htotal k
  obtain ⟨U, hU, hU', -, hrec⟩ := exists_unitary_toTensorFromBlocks_of_resolution
    (Kraus.block (toTensorFromBlocks μ A) p) (fun j i ↦ ν j • C (e j).1 (e j).2 i) W hW hD
    fun j i ↦ by
      simp only [W, ν]
      rw [block_toTensorFromBlocks_apply, ← Matrix.mul_assoc, toTensorFromBlocks_mul_blockInclusion,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hVA, Matrix.mul_smul,
        ← Matrix.mul_assoc]
  exact ⟨{
    r := ∑ k, n k
    dim := fun j ↦ sd (e j).1 (e j).2
    dim_pos := fun j ↦ hdim _ _
    weights := ν
    weights_ne_zero := fun j ↦ pow_ne_zero p (hμ _)
    blocks := fun j ↦ C (e j).1 (e j).2
    ambient_coisometry := Uᴴ
    coisometric := by rw [Matrix.conjTranspose_conjTranspose, hU']
    reconstruct := fun i ↦ by
      rw [Matrix.conjTranspose_conjTranspose, hrec i]
      simp only [toTensorFromBlocks, one_smul]
    blocks_normal := fun j ↦ by
      have h := (hperiod (e j).1 hp (e j).2).isSpectrallyPeriodic
      rw [Nat.gcd_eq_left (hdvd _), Nat.div_self (hA _).period_pos] at h
      exact (isSpectrallyPeriodic_one_iff.mp h).of_gaugeEquiv
        (GaugeEquiv.symm ⟨(unitaryGL (Q _ _))⁻¹, fun i ↦ by simp [C, R, unitaryGL]⟩)
    total_dim_le := hD.le
    blocks_left_canonical := fun j ↦ hC _ _
    blocks_fixed_point := fun j ↦ ⟨_, hΛ _ _, hΛdiag _ _, hΛfix _ _⟩ }⟩

/-- **Blocking a common multiple of the periods gives a canonical form.** A tensor in irreducible
form, blocked over a positive multiple `p` of all periods, is similar to a tensor in canonical
form II, for arbitrary nonzero weights.

Source: arXiv:1708.00029, lines 426--428. -/
theorem exists_gaugeEquiv_isCanonicalFormII_block {r : ℕ} {dim : Fin r → ℕ} {μ : Fin r → ℂ}
    (hμ : ∀ k, μ k ≠ 0) {A : (k : Fin r) → MPTensor α (Fin (dim k))} {period : Fin r → ℕ}
    (hA : ∀ k, IsSpectrallyPeriodic (period k) (A k)) {p : ℕ} (hp : 0 < p)
    (hdvd : ∀ k, period k ∣ p) :
    ∃ T, GaugeEquiv (Kraus.block (toTensorFromBlocks μ A) p) T ∧ IsCanonicalFormII T := by
  choose σ _ _ hG hB using fun k ↦ (hA k).exists_isPeriodic_tpGauge
  exact ⟨_, (gaugeEquiv_toTensorFromBlocks_of_blockGauge μ _ _ hG).block p,
    isCanonicalFormII_block_toTensorFromBlocks hμ hB hp hdvd⟩

end MPSTensor
