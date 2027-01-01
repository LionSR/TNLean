/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.LocalSwap
public import QICLean.ManyBody.Hamiltonian.PlaneLocalization
public import QICLean.ManyBody.Sites.Lattice.SupDistance
import QICLean.ManyBody.Hamiltonian.PlaneLocality
import QICLean.ManyBody.Hamiltonian.Chain.Doubled
import QICLean.ManyBody.Dynamics.GraphPropagation

/-!
# A single-site propagation bound on a doubled sample

The test on the other side of the commutator can have arbitrary
support. Only its norm and distance enter.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Propagation with unit spatial decay and velocity `v`. -/
def Propagates (H : Matrix (V → Fin q) (V → Fin q) ℂ) (d : V → V → ℝ) (v : ℝ) : Prop :=
  ∀ (x : V) (U : Matrix (V → Fin q) (V → Fin q) ℂ),
    U ∈ supportedOperators (fun _ ↦ Fin q) {x} → U ∈ unitary _ →
    ∀ (Y : Finset V) (B : Matrix (V → Fin q) (V → Fin q) ℂ),
    B ∈ supportedOperators (fun _ ↦ Fin q) Y → ∀ r : ℝ, (∀ y ∈ Y, r ≤ d x y) →
    ∀ t : ℝ, ‖heisenbergEvolution H t U * B - B * heisenbergEvolution H t U‖ ≤
      4 * ‖B‖ * Real.exp (v * |t| - r)

variable {Λ : Finset (ℤ × ℤ)} {R : ℕ} {J : ℝ}

private theorem propagation (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hJ : 0 ≤ J) (hhJ : ∀ X, ‖h.term X‖ ≤ J) :
    Propagates h.hamiltonian (fun x y ↦ supDist x.val y.val)
      (2 * graphBallLocalizationVelocity R J) := by
  intro x U hU hu Y B hB r hd t
  have hdist : ∀ a ∈ ({x} : Finset ↥Λ), ∀ y ∈ Y, (⌈r⌉₊ : ℕ∞) ≤
      (planeDomainGraph Λ).edist a y := by
    intro a ha y hy
    rw [Finset.mem_singleton.mp ha]
    by_cases he : (planeDomainGraph Λ).edist x y = ⊤
    · rw [he]; exact le_top
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top he
    rw [← hp]
    exact_mod_cast (Nat.ceil_le.mpr (hd y hy)).trans (supDist_le_of_walk p le_rfl)
  have hc := h.isUniformlyLocal hhJ
  have ht := norm_heisenberg_commutator_le_graphDistance_finsets_numeric
    (𝓕 := supportedOperators (fun _ ↦ Fin q)) (planeDomainGraph Λ) h hh R hc.edist_le
    _ hc.card_le _ hc.sum_norm_le _ hU Y hB 1 zero_le_one _ hdist t
  rw [Finset.card_singleton, Nat.cast_one, mul_one, abs_of_nonneg (by positivity),
    one_mul, show (2 : ℝ) * 1 = 2 by norm_num] at ht
  have hv : 4 * (1 + 2 * R * (R + 1) : ℕ) * ((2 ^ (1 + 2 * R * (R + 1) - 1) : ℕ) * J) *
      Real.exp (2 * R) = 2 * graphBallLocalizationVelocity R J := by
    unfold graphBallLocalizationVelocity; ring
  rw [hv] at ht
  refine ht.trans ?_
  conv_rhs => lhs; lhs; rw [← mul_one (4 : ℝ)]
  gcongr
  · exact CStarRing.norm_le_one_of_mem_unitary hu
  · exact Nat.le_ceil r

/-- The original term bound suffices after pairing both copies at each site. -/
theorem doubled_propagates (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hJ : 0 ≤ J) (hhJ : ∀ X, ‖h.term X‖ ≤ J) :
    Propagates (reindex (pack ↥Λ q) (pack ↥Λ q) (doubledHamiltonian h.hamiltonian))
      (fun x y ↦ supDist x.val y.val) (2 * graphBallLocalizationVelocity R (2 * J)) := by
  have hH : h.doubledFin.hamiltonian =
      reindex (pack ↥Λ q) (pack ↥Λ q) (doubledHamiltonian h.hamiltonian) :=
    h.hamiltonian_doubledFin
  rw [← hH]
  apply propagation h.doubledFin _ (by positivity)
  · intro X
    exact (Interaction.norm_relabel_term _ _ _ _ _ X).trans_le
      ((Interaction.norm_doubled_term_le h X).trans (by linarith [hhJ X]))
  · intro X
    exact Interaction.isHermitian_relabel_term _ _ _ _ (Interaction.isHermitian_doubled_term (hh X))

end TNLean.PEPS.Approximation.Tips
