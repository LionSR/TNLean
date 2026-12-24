/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.BlockedConfiguration
public import TNLean.QCA.QuasiLocal.QuasiLocalBlocking
public import TNLean.QCA.QuasiLocal.QuasiLocalInterval

/-!
# Consecutive interval coordinates under site blocking

Grouping \(L>0\) consecutive sites expands the integer interval
\([a,a+N)\) into \([aL,(a+N)L)\). The finite observable coordinates
are transported by decoding each blocked spin in increasing residue order.
Consequently, quasi-local blocking sends an interval observable to the
expanded interval observable, with both matrix indices reindexed by the
existing blocked-configuration equivalence.

The finite-coordinate identities require only \(L>0\). The quasi-local
identity also assumes a positive physical dimension. Negative interval starts
and empty intervals are included.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2308 and
  2313--2320: site grouping and the induced observable-algebra equivalence.
* Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*, Commun.
  Math. Phys. 175 (1996), arXiv:cond-mat/9410110, Section 3: the consecutive-interval
  convention.
-/

@[expose] public section

namespace SpinChain

open SpinSystem

/-- Expanding a consecutive blocked interval multiplies its start and
length by the block length. This includes negative starts and empty intervals.
Source: CPGSV17, arXiv:1703.09188, Appendix, lines 2308 and 2313--2320. -/
theorem expandedRegion_finiteChainRegion (L : ℕ) [NeZero L] (a : ℤ) (N : ℕ) :
    expandedRegion L (finiteChainRegion a N) = finiteChainRegion (a * L) (N * L) := by
  ext z
  simp only [mem_expandedRegion, finiteChainRegion, Finset.mem_Ico, Int.divModEquiv_apply]
  have hL : 0 < (L : ℤ) := by exact_mod_cast NeZero.pos L
  rw [Int.le_ediv_iff_mul_le hL, Int.ediv_lt_iff_lt_mul hL]
  simp [Nat.cast_mul, add_mul]

private theorem finiteChainConfigEquiv_blocking_symm (α : Type*) (L : ℕ) [NeZero L]
    (a : ℤ) (N : ℕ)
    (hs : expandedRegion L (finiteChainRegion a N) ⊆ finiteChainRegion (a * L) (N * L))
    (σ : Fin (N * L) → α) :
    (finiteChainConfigEquiv (Fin L → α) N a).symm
      ((Config.blocking α L (finiteChainRegion a N)).symm
        (Config.restrict hs (finiteChainConfigEquiv α (N * L) (a * L) σ))) =
      (Kraus.blockConfigEquiv α N L).symm σ := by
  funext i r
  change σ _ = σ _
  apply congrArg σ
  apply Fin.ext
  change (((a + i.val) * L + r.val - a * L).toNat) = r.val + L * i.val
  have hsite : (a + i.val) * (L : ℤ) + r.val - a * L =
      ((r.val + L * i.val : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hsite, Int.toNat_natCast]

/-- In consecutive matrix coordinates, finite blocking reindexes both
indices by the blocked-configuration equivalence. The local inclusion
transports across the equality of the two interval regions.
Source: CPGSV17, arXiv:1703.09188, Appendix, lines 2308 and 2313--2320. -/
theorem intervalCoordinates_localBlocking (α : Type*) [Fintype α] [DecidableEq α]
    (L : ℕ) [NeZero L] (a : ℤ) (N : ℕ)
    (X : Matrix (Fin N → Fin L → α) (Fin N → Fin L → α) ℂ) :
    intervalCoordinates α (a * L) (N * L)
      (localInclusion (expandedRegion_finiteChainRegion L a N).le
        (localBlocking α L (finiteChainRegion a N)
          ((intervalCoordinates (Fin L → α) a N).symm X))) =
      Matrix.reindex (Kraus.blockConfigEquiv α N L)
        (Kraus.blockConfigEquiv α N L) X := by
  ext σ τ
  have hcomp :
      (Config.splitEquiv (expandedRegion_finiteChainRegion L a N).le
        (finiteChainConfigEquiv α (N * L) (a * L) σ)).2 =
      (Config.splitEquiv (expandedRegion_finiteChainRegion L a N).le
        (finiteChainConfigEquiv α (N * L) (a * L) τ)).2 := by
    funext z
    have hz := Finset.mem_sdiff.mp z.property
    exact (hz.2 ((expandedRegion_finiteChainRegion L a N).ge hz.1)).elim
  simp only [intervalCoordinates_apply, localInclusion_apply, localBlocking_apply,
    hcomp, ite_true, mul_one]
  change X ((finiteChainConfigEquiv (Fin L → α) N a).symm _)
    ((finiteChainConfigEquiv (Fin L → α) N a).symm _) =
      X ((Kraus.blockConfigEquiv α N L).symm σ)
        ((Kraus.blockConfigEquiv α N L).symm τ)
  rw [finiteChainConfigEquiv_blocking_symm, finiteChainConfigEquiv_blocking_symm]

/-- Quasi-local blocking sends an interval observable to its expanded
interval observable, with both matrix indices reindexed in the consecutive
block order. Source: CPGSV17, arXiv:1703.09188, Appendix,
lines 2308 and 2313--2320. -/
theorem quasiLocalBlocking_quasiLocalIntervalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (L : ℕ) [NeZero L] (a : ℤ) (N : ℕ)
    (X : Matrix (Fin N → Fin L → α) (Fin N → Fin L → α) ℂ) :
    quasiLocalBlocking α L
        (quasiLocalIntervalObservable (Fin L → α) a N X) =
      quasiLocalIntervalObservable α (a * L) (N * L)
        (Matrix.reindex (Kraus.blockConfigEquiv α N L)
          (Kraus.blockConfigEquiv α N L) X) := by
  rw [quasiLocalIntervalObservable_apply, quasiLocalBlocking_quasiLocalObservable,
    ← quasiLocalObservable_localInclusion (fun _ ↦ α) (expandedRegion_finiteChainRegion L a N).le]
  rw [quasiLocalIntervalObservable_apply]
  apply congrArg (quasiLocalObservable α (finiteChainRegion (a * L) (N * L)))
  apply (intervalCoordinates α (a * L) (N * L)).injective
  change intervalCoordinates α (a * L) (N * L) _ =
    intervalCoordinates α (a * L) (N * L) _
  rw [intervalCoordinates_localBlocking, StarAlgEquiv.apply_symm_apply]

end SpinChain
