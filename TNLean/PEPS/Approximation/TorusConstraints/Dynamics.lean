/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Footprint
public import TNLean.PEPS.Approximation.TorusConstraints.Density
public import TNLean.PEPS.Approximation.TorusConstraints.Velocity

/-!
# Truncation on the actual torus

Every omitted term is disjoint from an observable outside the
discarded set. The light cone therefore depends only on the fixed
interaction, uniformly over all system sizes.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

/-- Velocity depending only on the fixed range and the one-term norm. -/
noncomputable def velocity (k : ℕ) (J : ℝ) := speed ((k : ℝ) ^ 2 * J) (k ^ 2)

theorem velocity_pos (k : ℕ) (J : ℝ) : 0 < velocity k J := speed_pos ..

theorem agrees_off_discarded (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :
    ∀ Z : Finset (Site n), Disjoint Z (discarded hk hn x) →
      ∀ M ∈ supportedOperators (Qudits _ q) Z, Commute
        (truncated hk hn h x - (model ((fits k d).trans hn) h).hamiltonian) M := by
  intro Z hZ M hM
  let Φ := model ((fits k d).trans hn) h
  have he : truncated hk hn h x + ∑ y ∈ (kept hk hn x)ᶜ, Φ.term y = Φ.hamiltonian :=
    Finset.sum_add_sum_compl _ _
  change Commute (truncated hk hn h x - Φ.hamiltonian) M
  rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]
  refine Commute.neg_left (Commute.sum_left _ _ _ fun y hy ↦ ?_)
  have hdis : Disjoint Z (window ((fits k d).trans hn) y) :=
    hZ.mono_right (Finset.subset_biUnion_of_mem _ hy)
  exact (commute_of_mem_supportedOperators_of_disjoint hM (Φ.mem y) hdis).symm

theorem dynamics (hk : 0 < k) (hn : side k d ≤ n) (hh : h.IsHermitian)
    (hJ : ‖h‖ ≤ J) (l : ℕ) (hd : (l + 2) * k ≤ d) (x : Site n) (t : ℝ) :
    let Φ := model ((fits k d).trans hn) h
    ‖heisenbergEvolution Φ.hamiltonian t (Φ.term x) -
      heisenbergEvolution (truncated hk hn h x) t (Φ.term x)‖ ≤
        2 * ‖Φ.term x‖ * Real.exp (velocity k J * |t| - l) := by
  let hs := (fits k d).trans hn
  have hf := fixed_terms hk hs hh hJ
  refine cut_dynamics (torusBoxGraph id) (model hs h) hf.hermitian k ?_
    (k ^ 2) (fun y ↦ (window_card hs y).le) _ hf.incident
    (truncated_hermitian hk hn hh x) (discarded hk hn x) (agrees_off_discarded hk hn x)
    l x (discarded_far hk hn x l hd) t
  intro i a ha b hb
  exact mem_graphBall.mp (torusBox_subset_graphBall Function.surjective_id a hk
    (boxGap_le_iff.mp (hf.diameter i b hb a ha)))

end TNLean.PEPS.TorusConstraints
