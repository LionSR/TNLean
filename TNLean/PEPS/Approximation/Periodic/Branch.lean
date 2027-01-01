/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Local.CoherentMarginals
public import TNLean.PEPS.Approximation.Periodic.Records

/-!
# Normalized branches with physical exterior records

Off-patch spins are fixed basis vectors. Restricting to these
configurations and separating copies gives a unit vector, and the
witness sites give the exterior projections needed by the coherent
marginal theorem.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.Periodic

abbrev Ket (V : Type) (q : ℕ) := EuclideanSpace ℂ (Config (Qudits V q))

variable {m n q r : ℕ} [NeZero n]

noncomputable def branchKet (hq : 2 ≤ q) (g : Grid (period r m) n)
    (ψ : Ket (Point m) q) : Ket (Site n) q :=
  WithLp.toLp 2 (branch hq g ψ.ofLp)

theorem norm_branchKet (hq : 2 ≤ q) (g : Grid (period r m) n)
    (ψ : Ket (Point m) q) (hψ : ‖ψ‖ = 1) : ‖branchKet hq g ψ‖ = 1 := by
  let f (_ : g.Tile) (u : Point m → Fin q) := ‖ψ u‖ ^ 2
  let h (v : g.layout.Filler) (s : Fin q) :=
    if s = record hq r (g.read v.val) then (1 : ℝ) else 0
  have he : ∑ u, ‖ψ.ofLp u‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  suffices ht : ‖branchKet hq g ψ‖ ^ 2 = 1 from
    (sq_eq_one_iff.mp ht).resolve_right (neg_one_lt_zero.trans_le (norm_nonneg _)).ne'
  rw [EuclideanSpace.norm_sq_eq]
  refine Eq.trans ?_ ((g.layout.sum_products f h).trans ?_)
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hnorm (s t : Fin q) : ‖if s = t then (1 : ℂ) else 0‖ ^ 2 =
        if s = t then (1 : ℝ) else 0 := by split <;> simp
    simp only [branchKet, branch, WithLp.ofLp_toLp, norm_mul, norm_prod, mul_pow,
      ← Finset.prod_pow, hnorm, f, h]
  · simp [f, h, he]

theorem branchKet_vanish (hq : 2 ≤ q) (g : Grid (period r m) n) (ψ : Ket (Point m) q)
    {v : Site n} (hv : v ∉ Set.range g.layout) (σ : Site n → Fin q)
    (he : σ v ≠ record hq r (g.read v)) : branchKet hq g ψ σ = 0 := by
  change branch hq g ψ.ofLp σ = 0
  unfold branch
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨v, hv⟩ : g.layout.Filler))
    (show (if σ v = record hq r (g.read v) then (1 : ℂ) else 0) = 0 from ite_eq_right he),
    mul_zero]

theorem branchKet_exterior (hq : 2 ≤ q) (ψ : Ket (Point m) q) {R : Finset (Site n)}
    (hn : (period r m + 1) * R.card < n)
    (g h : Grid (period r m) n) (hne : g ≠ h) :
    HasExteriorRecord R (branchKet hq g ψ) (branchKet hq h ψ) := by
  obtain ⟨v, hv, hg, hh, he⟩ := Grid.separated hq hn hne
  exact hasExteriorRecord_of_site hv he (branchKet_vanish hq g ψ hg) (branchKet_vanish hq h ψ hh)

end TNLean.PEPS.Approximation.Periodic
