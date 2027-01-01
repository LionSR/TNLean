/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.ReplicaSwap
import QICLean.ManyBody.Sites.PairSwapPermutation

/-!
# The two choices of swap for one cut

Exchanging the replicas on either side of a cut gives exactly the same
twisted Hamiltonian. We can therefore use a different representative
of the twist for each site at which we need a locality bound.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Paired-site coordinates for the two copies. -/
def pack (V : Type) (q : ℕ) :
    ((V → Fin q) × (V → Fin q)) ≃ (V → Fin (q * q)) :=
  (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Fin q) fun _ ↦ Fin q).symm.trans
    (Equiv.arrowCongr (Equiv.refl V) finProdFinEquiv)

/-- The swap on `A` in paired-site coordinates. -/
noncomputable def exchange (q : ℕ) (A : Finset V) :
    Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ :=
  let e := Equiv.arrowCongr (Equiv.refl V) (@finProdFinEquiv q q)
  reindex e e (pairSwapOp (X := fun _ ↦ Fin q) A)

theorem exchange_unitary (q : ℕ) (A : Finset V) :
    exchange q A ∈ unitaryGroup _ ℂ :=
  reindex_mem_unitaryGroup _ _ (pairSwapOp_mem_unitaryGroup A)

theorem exchange_supported (q : ℕ) (A : Finset V) :
    exchange q A ∈ supportedOperators (fun _ ↦ Fin (q * q)) A := by
  have h := reindex_siteConfigurationEquiv_mem_supportedOperators (Equiv.refl V)
    (X' := fun _ ↦ Fin (q * q)) (fun _ ↦ finProdFinEquiv) (D' := A) (fun _ ↦ Iff.rfl)
    (pairSwapOp_mem_supportedOperators (X := fun _ ↦ Fin q) A)
  convert h using 1
  ext x y
  rfl

private theorem exchange_compl (q : ℕ) (A : Finset V) :
    exchange q Aᶜ = exchange q A * exchange q Finset.univ := by
  unfold exchange
  simp only [← coe_reindexRingEquiv, ← map_mul,
    pairSwapOp_mul_of_subset (Finset.subset_univ A), Finset.compl_eq_univ_sdiff]

/-- Swapping either side realizes the same cut. -/
theorem exchange_twist (H : Matrix (V → Fin q) (V → Fin q) ℂ) (A : Finset V) :
    let K := reindex (pack V q) (pack V q) (doubledHamiltonian H)
    exchange q Aᶜ * K * (exchange q Aᶜ)ᴴ = exchange q A * K * (exchange q A)ᴴ := by
  intro K
  have hH : H ∈ supportedOperators (fun _ ↦ Fin q) Finset.univ := by
    rw [supportedOperators_univ]; exact StarSubalgebra.mem_top
  have hK : exchange q Finset.univ * K * (exchange q Finset.univ)ᴴ = K := by
    let e := Equiv.arrowCongr (Equiv.refl V) (@finProdFinEquiv q q)
    have h := congrArg (reindex e e) (pairSwapOp_conj_doubled_of_subset (Finset.Subset.refl _) hH)
    simp only [← coe_reindexRingEquiv, map_mul] at h
    exact h
  rw [exchange_compl, conjTranspose_mul, mul_assoc, mul_assoc, ← mul_assoc _ K,
    ← mul_assoc _ (exchange q Finset.univ)ᴴ, hK, mul_assoc]

end TNLean.PEPS.Approximation.Tips
