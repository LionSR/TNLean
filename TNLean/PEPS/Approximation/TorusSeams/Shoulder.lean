/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Exchange

/-!
# Reproducing an exchange on the adjacent spins

If `B` has little information about everything beyond `B ∪ S`,
the swap of `B` on two copies can be reproduced on `S` alone.
The estimate is independent of the dimensions of all three regions.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

omit [Fintype V] in
private theorem both_fixed (R : Finset V) (B : Finset V) (v : V ⊕ V) :
    v ∈ R.disjSum R ↔ replicaSwap B v ∈ R.disjSum R := by
  rcases v with (i | i) <;> by_cases hi : i ∈ B <;> simp [hi]

theorem exchange_information (hy : ‖y‖ = 1) (B E : Finset V) :
    regionMutualInformation (toEuclideanLin (exchange q B) (pairState y y))
      (B.disjSum B) (E.disjSum E) = 2 * regionMutualInformation y B E := by
  have hv : toEuclideanLin (exchange q B) (pairState y y) =
      relabelVector (X := Qudits (V ⊕ V) q) (X' := Qudits (V ⊕ V) q)
        (replicaSwap B) (fun _ ↦ Equiv.refl _) (pairState y y) :=
    sitePermOp_mulVec_eq_relabelVector (α := Fin q) (replicaSwap B) (pairState y y)
  rw [hv, ← pair_information hy]
  exact regionMutualInformation_relabel _ _ _ _ (replicaSwap B)
    (both_fixed B B) (both_fixed E B) (fun _ ↦ Equiv.refl _) _

/-- The exchange and the identity are locally indistinguishable
on the union up to twice the Pinsker estimate for the two copies. -/
theorem exchange_error (hy : ‖y‖ = 1) (hd : Disjoint B E)
    (hi : regionMutualInformation y B E ≤ μ) :
    let K := (B ∪ E).disjSum (B ∪ E)
    traceNorm (regionState (pairState y y) K -
      regionState (toEuclideanLin (exchange q B) (pairState y y)) K) ≤ 4 * √μ := by
  have hp := pair_norm hy hy
  have hh := compare_pair hp ((unitary_norm (exchange_unitary q B) _).trans hp)
    (disjoint_sum hd hd) (exchange_inside B y).symm (exchange_outside hd y).symm
  rw [union_both, exchange_information hy, pair_information hy] at hh
  have he : √(2 * (2 * regionMutualInformation y B E)) ≤ 2 * √μ := by
    rw [← mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
  exact hh.trans (by linarith)

theorem shoulder_unitary [NeZero q] (hy : ‖y‖ = 1) (hd : Disjoint B S)
    (hi : regionMutualInformation y B (B ∪ S)ᶜ ≤ μ) :
    ∃ U ∈ unitaryGroup (V ⊕ V → Fin q) ℂ,
      U ∈ supportedOperators (Qudits (V ⊕ V) q) (S.disjSum S) ∧
      ‖toEuclideanLin U (pairState y y) -
        toEuclideanLin (exchange q B) (pairState y y)‖ ≤ 2 * √(√μ) := by
  have h := exchange_error hy ((disjoint_compl_right (a := B ∪ S)).mono_left
    Finset.subset_union_left) hi
  have he : B ∪ (B ∪ S)ᶜ = Sᶜ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_compl]
    have hn : i ∈ B → i ∉ S := fun hi ↦ Finset.disjoint_left.mp hd hi
    tauto
  obtain ⟨U, hu, hs, hv⟩ := correct h
  have hc : (Sᶜ.disjSum Sᶜ)ᶜ = S.disjSum S := by ext (i | i) <;> simp
  rw [he, hc] at hs
  have h4 : √4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  rw [Real.sqrt_mul (by norm_num), h4] at hv
  exact ⟨U, hu, hs, hv⟩

end TNLean.PEPS.TorusSeams
