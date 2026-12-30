/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QubitInvolutions
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum

/-!
# Exact refinement test at Choi rank two

For an irreducible channel of Choi rank two, a root of order \(p>1\)
exists precisely for odd \(p\), bond dimension two, and vanishing
one-site ring. This includes singular transfer maps. In particular
there is no nontrivial refinement for a primitive irreducible tensor
of Choi rank two.

## References

* G. De las Cuevas, J. I. Cirac, N. Schuch, D. Pérez-García,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, Section 4.1.
* B. V. R. Bhat, R. Hillier, N. Mallick, V. Kumar U,
  *Roots of completely positive maps*, arXiv:1812.08123, Problem 3.11.
-/

@[expose] public section

open Matrix Channel

namespace MPSTensor

variable {α : Type*} [Fintype α] {D d m p : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

open LayerCut

/-- **Rank-two channel test.** The system dimension, the parity of the
order, and the traces of the Kraus operators decide channel divisibility. -/
theorem isPDivisibleChannel_rank_two_iff {K : α → Mat}
    (hK : IsChannel (Kraus.mapLM K)) (hi : Kraus.IsIrreducibleFamily K)
    (hr : choiRank (Kraus.mapLM K) = 2) (hp : 1 < p) :
    IsPDivisibleChannel (Kraus.mapLM K) p ↔ D = 2 ∧ Odd p ∧ ∀ i, (K i).trace = 0 := by
  constructor
  · intro hdiv
    obtain ⟨hd, ho, J, hu, ha⟩ := rank_two_grading hi hr hp hdiv
    exact ⟨hd, ho, fun i ↦ trace_zero_of_anticommute hu (ha i)⟩
  · rintro ⟨rfl, ho, ht⟩
    exact (isInvolutionMixture_of_traceless hK hi hr ht).odd_root ho

/-- **Rank-two MPS test.** At any physical dimension the one-site
vector and bond dimension suffice for all orders \(p>1\). -/
theorem isPRefinable_rank_two_iff {B : MPSTensor d D} (hB : IsPeriodic m B)
    (hr : choiRank (Kraus.mapLM B) = 2) (hp : 1 < p) :
    IsPRefinable B p ↔ D = 2 ∧ Odd p ∧ ∀ i, (B i).trace = 0 := by
  have hc := isPDivisibleChannel_rank_two_iff
    (Kraus.isChannel_mapLM B hB.leftCanonical) hB.irreducible hr hp
  constructor
  · exact fun h ↦ hc.mp (isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hB
      (Nat.zero_lt_of_lt hp) h)
  · intro h
    have hd := hc.mpr h
    obtain ⟨rfl, _⟩ := h
    exact isPRefinable_of_isPDivisibleChannel_fin_two B (Nat.zero_lt_of_lt hp) hd

/-- A proper power of irreducible rank two has a peripheral eigenvalue
\(-1\) and hence cannot be primitive. -/
theorem neg_one_peripheral_of_rank_two_root [NeZero D] {K : α → Mat}
    (htp : Kraus.IsTP K) (hi : Kraus.IsIrreducibleFamily K)
    (hr : choiRank (Kraus.mapLM K) = 2) (hp : 1 < p)
    (hdiv : IsPDivisibleChannel (Kraus.mapLM K) p) :
    (-1 : ℂ) ∈ peripheralEigenvalues (Kraus.mapLM K) := by
  obtain ⟨_, _, J, hu, ha⟩ := rank_two_grading hi hr hp hdiv
  have he : Kraus.mapLM (fun i ↦ (K i)ᴴ) J = (-1 : ℂ) • J := by
    have h (i : α) : (K i)ᴴ * J * K i = -((K i)ᴴ * K i * J) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (K i)ᴴ (K i), ha, Matrix.mul_neg, neg_neg]
    change ∑ i, (K i)ᴴ * K i = 1 at htp
    simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      h, Finset.sum_neg_distrib, ← Matrix.sum_mul, htp, Matrix.one_mul, neg_one_smul]
  have hh := (Kraus.hasEigenvalue_mapLM_conjTranspose_iff K (-1)).mp
    (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hu.ne_zero⟩)
  exact ⟨by simpa using hh, by simp⟩

/-- **Primitive obstruction.** There are no nontrivial refinements of
a period-one tensor of Choi rank two, regardless of bond dimension. -/
theorem not_isPRefinable_rank_two_primitive {B : MPSTensor d D} (hB : IsPeriodic 1 B)
    (hr : choiRank (Kraus.mapLM B) = 2) (hp : 1 < p) : ¬IsPRefinable B p := by
  let : NeZero D := ⟨hB.bondDim_ne_zero⟩
  intro h
  have hd := isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hB (Nat.zero_lt_of_lt hp) h
  have he := neg_one_peripheral_of_rank_two_root hB.leftCanonical hB.irreducible hr hp hd
  rw [hB.peripheral_eq] at he
  have hf : (-1 : ℂ) ^ (1 : ℕ) = 1 := he
  norm_num at hf

end MPSTensor
