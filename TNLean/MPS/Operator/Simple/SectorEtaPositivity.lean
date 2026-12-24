/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Simple.SectorEtaOperator
public import TNLean.MPS.Operator.Simple.SectorFactorization
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum

/-!
# Positivity of the neighboring operators of a simple MPDO

For an MPDO every finite-chain operator is positive semidefinite.  In the
sector-adapted coordinates of the Hayashi decomposition each diagonal sector
block of the basis-conjugated chain is a compression of a positive operator,
and by the sector-adapted decomposition it is the cyclic tensor product of
the neighboring operators:
\[
  0 \le \bigl[Q_{k_1}\otimes\cdots\otimes Q_{k_N}\bigr]\,\tilde\sigma\,
  \bigl[Q_{k_1}\otimes\cdots\otimes Q_{k_N}\bigr]
  = \bigotimes_{n=1}^{N}\eta_{k_n,k_{n+1}} .
\]
This is the positivity from which the source chooses positive semidefinite
neighboring operators at lines 1446--1450. The choice itself, made by one phase
for every sector, is
`MPOTensor.exists_rephased_inverseMapPhysicalSectorFactorization` under
recurrence of the neighboring support, and
`MPOTensor.exists_positive_physicalSectorFactorization_of_isSAL` from the
hypotheses of the source.

## References

- [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, lines 1434--1455
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace MPOTensor

variable {d D : ℕ}
variable {ρ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}

/-! ### The conjugated chain is a congruence of the original chain -/

/-- Expansion of one basis-conjugated local entry over the physical indices. -/
private theorem conjugatePhysical_entry_expand (K : MPOTensor d D)
    (U : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) (β α : Fin D) :
    conjugatePhysical K U (a, b) β α =
      ∑ p : Fin d × Fin d, U a p.1 * K (p.1, p.2) β α * star (U b p.2) := by
  simp only [conjugatePhysical, Matrix.mul_apply, Matrix.conjTranspose_apply,
    physicalSlice, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The conjugated chain is a congruence.** The operator family of the
physically conjugated tensor is the congruence of the original family by the
sitewise product matrix of `U`:
\[
  \rho^{(N)}(\widetilde{\mathcal K})
  = U^{\otimes N}\,\rho^{(N)}({\mathcal K})\,\bigl(U^{\otimes N}\bigr)^\dagger.
\]

Source: arXiv:1606.00608, Appendix C.2, lines 1434--1448 (the basis change
defining $\tilde\sigma$). -/
theorem mpo_conjugatePhysical_eq (K : MPOTensor d D)
    (U : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} [NeZero N] :
    mpo (conjugatePhysical K U) N =
      Matrix.of (fun σ σ' : Fin N → Fin d => ∏ n, U (σ n) (σ' n)) *
        mpo K N *
        (Matrix.of (fun σ σ' : Fin N → Fin d => ∏ n, U (σ n) (σ' n)))ᴴ := by
  ext σ τ
  rw [mpo_apply_eq_sum_cyclic]
  have hexp : ∀ g : Fin N → Fin D,
      (∏ n : Fin N, conjugatePhysical K U (σ n, τ n) (g n) (g (n + 1))) =
      ∑ P : Fin N → Fin d × Fin d, ∏ n : Fin N,
        (U (σ n) (P n).1 * K ((P n).1, (P n).2) (g n) (g (n + 1)) *
          star (U (τ n) (P n).2)) := by
    intro g
    simp_rw [conjugatePhysical_entry_expand]
    rw [Finset.prod_univ_sum
      (fun _ : Fin N => (Finset.univ : Finset (Fin d × Fin d)))
      (fun n p => U (σ n) p.1 * K (p.1, p.2) (g n) (g (n + 1)) *
        star (U (τ n) p.2))]
    simp only [Fintype.piFinset_univ]
  simp_rw [hexp]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  simp_rw [mpo_apply_eq_sum_cyclic K, star_prod, Finset.mul_sum,
    Finset.sum_mul]
  simp_rw [← Finset.prod_mul_distrib]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  exact Eq.trans
    (Fintype.sum_equiv
      (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Fin d)
        (fun _ => Fin d))
      _ (fun pr : (Fin N → Fin d) × (Fin N → Fin d) => ∏ n : Fin N,
        U (σ n) (pr.1 n) * K (pr.1 n, pr.2 n) (g n) (g (n + 1)) *
          star (U (τ n) (pr.2 n)))
      fun P => rfl)
    (Fintype.sum_prod_type
      (f := fun pr : (Fin N → Fin d) × (Fin N → Fin d) => ∏ n : Fin N,
        U (σ n) (pr.1 n) * K (pr.1 n, pr.2 n) (g n) (g (n + 1)) *
          star (U (τ n) (pr.2 n))))

/-- The chain operators of the physically conjugated tensor inherit positive
semidefiniteness from the chain operators of the original tensor. -/
theorem mpo_conjugatePhysical_posSemidef (K : MPOTensor d D)
    (U : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} [NeZero N]
    (hN : (mpo K N).PosSemidef) :
    (mpo (conjugatePhysical K U) N).PosSemidef := by
  rw [mpo_conjugatePhysical_eq]
  exact hN.mul_mul_conjTranspose_same _

/-! ### Positivity of the cyclic sector blocks -/

/-- **Positivity of the projected chain blocks.** For an MPDO with a sector
factorization of its physical slices, every cyclic tensor product of the
neighboring operators is positive semidefinite: it is a diagonal sector block
of the positive basis-conjugated chain,
\[
  0 \le \bigl[Q_{k_1}\otimes\cdots\otimes Q_{k_N}\bigr]\,\tilde\sigma\,
  \bigl[Q_{k_1}\otimes\cdots\otimes Q_{k_N}\bigr]
  = \bigotimes_{n=1}^{N}\eta_{k_n,k_{n+1}} .
\]

Source: arXiv:1606.00608, Appendix C.2, lines 1446--1450. -/
theorem cyclicEtaTensorProduct_posSemidef
    (K : MPOTensor d D) (hη : EtaStructure ρ)
    (l : (q : Fin hη.m) → Fin D →
      Matrix (Fin (hη.dL q)) (Fin (hη.dL q)) ℂ)
    (r : (q : Fin hη.m) → Fin D →
      Matrix (Fin (hη.dR q)) (Fin (hη.dR q)) ℂ)
    (hfactor : ∀ β α,
      Matrix.reindex hη.decompB hη.decompB
          ((hη.U_B : Matrix (Fin d) (Fin d) ℂ) * physicalSlice K β α *
            (hη.U_B : Matrix (Fin d) (Fin d) ℂ)ᴴ)
        = Matrix.blockDiagonal' fun q =>
            Matrix.kroneckerMap (· * ·) (l q β) (r q α))
    {N : ℕ} [NeZero N] (hN : (mpo K N).PosSemidef)
    (k : Fin N → Fin hη.m) :
    (cyclicEtaTensorProduct hη (etaOfSectorTensors hη l r) k).PosSemidef := by
  rw [← mpo_submatrix_sector_eq_cyclicEtaTensorProduct K hη l r hfactor k]
  exact (mpo_conjugatePhysical_posSemidef K hη.U_B hN).submatrix _

/-! ### The neighboring operators of the sector tensors -/

/-- The `sectorEta` operator computed from the concrete sector-tensor
representatives `sectorTensorL` and `sectorTensorR` equals the generic
`etaOfSectorTensors` family applied to the same tensors. -/
theorem sectorEta_eq_etaOfSectorTensors
    (K : MPOTensor d D) (hK : Kraus.IsInjective K) (hη : EtaStructure ρ)
    (R : Matrix (Fin D) (Fin D) ℂ) (α₁ β₃ : Fin D) (k h : Fin hη.m) :
    sectorEta K hK hη R α₁ β₃ k h =
      etaOfSectorTensors hη (fun q => sectorTensorL K hK hη R α₁ β₃ q)
        (fun q => sectorTensorR K hK hη β₃ q) k h := by
  ext x y
  simp [sectorEta, etaOfSectorTensors, Matrix.sum_apply]

end MPOTensor
