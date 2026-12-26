/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Analysis.Order.LowEnergyPerturbation
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds

/-!
# Truncation of the sums on consecutive regions of a chain

Cuts `k 0 ≤ ⋯ ≤ k n` divide a chain into consecutive intervals. The bond terms internal to the
intervals form commuting sums `A j`, and a set `J` of at most `C` further bonds forms a sum `Y`.
Replacing `A j` by `min (A j, e j + t)`, with `e j` the minimum of `A j`, on a set of intervals
changes the operator by an amount exponentially small in `t` on every low-energy space, before or
after the replacement. The case `C = 2` of one truncated interval and the case `C = 4` of three
truncated intervals are used for the truncated Hamiltonians of Arad, Landau, Vazirani and Vidick.

## References

* I. Arad, Z. Landau, U. Vazirani and T. Vidick, arXiv:1602.08828v2, `def:hard-trunc`,
  lines 873–886, Proposition 4.4(1), lines 909–921, and `c:goodagsphardtrunc`, lines 979–1005.
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The tail coefficient at `s = 1/8` and `u = η + 3C + 1`: at most `C` crossing bonds and a ground
energy at most `C` leave a denominator at least one. -/
private theorem regional_tail_le {c C E η t : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ C) (hE : E ≤ C) :
    (Real.exp (-(1 / 8) * (t - (η + 3 * C + 1)) - 1) / (1 / 8)) *
        ((2 * c) / ((η + 3 * C + 1) - (E + η) - 2 * c)) ≤
      16 * C * Real.exp ((3 * C - 7) / 8) * Real.exp (-(t - η) / 8) := by
  have hd : 1 ≤ (η + 3 * C + 1) - (E + η) - 2 * c := by linarith
  have hq : (2 * c) / ((η + 3 * C + 1) - (E + η) - 2 * c) ≤ 2 * C :=
    (div_le_self (by linarith) hd).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
  rw [mul_assoc (16 * C), ← Real.exp_add]
  ring_nf

/-- **Truncation of the sums on consecutive regions.** Let `A j` be the sums of the bond terms
internal to the intervals `[k j, k (j + 1))`, let `Y` be the sum of a set `J` of at most `C` bond
terms, and let `B t T` be `Y` plus the sum of the `F j - e j`, where `F j = min (A j, e j + t)` for
`j ∈ T` and `F j = A j` otherwise; `B t ∅` is the sum of the bond terms shifted by the sum of the
`e j`. The minima `e j` of the `A j` are attained by one unit vector;
every `B t T` is positive with an attained minimum in `[0, C]`, is at most `B t ∅`, and is bounded
in norm by the sum of the thresholds and of the numbers of bonds. If `E ≤ C` and
`η + 3 C + 1 ≤ t`, then `B t ∅ - B t K` has norm at most
`16 C |K| exp ((3 C - 7) / 8) exp (-(t - η) / 8)` on the spectral space of every `B t T` at
energies at most `E + η`.
ALVV, arXiv:1602.08828v2, `def:hard-trunc`, lines 873–886, and Proposition 4.4(1),
lines 909–921. -/
theorem exists_consecutive_regional_truncation_residual {L q n : ℕ} (hq : 0 < q)
    (k : Fin (n + 1) → ℕ) (hk : Monotone k) (J : Finset (Fin (L - 1))) (C : ℕ) (hJ : J.card ≤ C)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let I : Fin n → Finset (Fin (L - 1)) := fun j ↦
      Finset.univ.filter (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
    let A : Fin n → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦ ∑ i ∈ I j, Φ.term i
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
    let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
    ∃ (e : Fin n → ℝ) (x : (Fin L → Fin q) → ℂ),
      let B : ℝ → Finset (Fin n) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun t T ↦
        (∑ j, ((if j ∈ T then cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
          (e j : ℂ) • 1)) + Y
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      (∀ t, B t ∅ = (∑ j, A j) + Y - (((∑ j, e j) : ℝ) : ℂ) • 1) ∧ (∀ t T, B t T ≤ B t ∅) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ T, (B t T).PosSemidef ∧
        ‖B t T‖ ≤ (∑ j, if j ∈ T then t else ((I j).card : ℝ)) + (J.card : ℝ) ∧
        ∃ (E : ℝ) (z : (Fin L → Fin q) → ℂ), star z ⬝ᵥ z = 1 ∧ B t T *ᵥ z = (E : ℂ) • z ∧
          (B t T - (E : ℂ) • 1).PosSemidef ∧ 0 ≤ E ∧ E ≤ C) ∧
      ∀ (K T : Finset (Fin n)) (E η t : ℝ), E ≤ C → 0 ≤ η → η + 3 * C + 1 ≤ t →
        ∀ (v : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
          (lam : (Fin L → Fin q) → ℝ), (∀ j, ι (B t T) (v j) = (lam j : ℂ) • v j) →
        ‖(ι (B t ∅ - B t K)).domRestrict (Submodule.spectralSpanLE v lam (E + η))‖ ≤
          K.card * (16 * C * Real.exp ((3 * C - 7) / 8) * Real.exp (-(t - η) / 8)) := by
  intro I A Y ι
  have : NeZero q := ⟨hq.ne'⟩
  have hdisj : Pairwise fun i j : Fin n ↦ Disjoint (interval L (k i.castSucc) (k i.succ))
      (interval L (k j.castSucc) (k j.succ)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hi hj
    rw [ManyBody.mem_interval] at hi hj
    rcases lt_or_gt_of_ne hij with h | h <;> have := hk (Fin.succ_le_castSucc_iff.mpr h) <;> omega
  have hsupp (j : Fin n) : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (A j)
      (interval L (k j.castSucc) (k j.succ)) :=
    ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds L q _ _ Φ
  have hcap (I : Finset (Fin (L - 1))) := Matrix.sum_posSemidef_and_le_card_of_positive_unit_terms
    I Φ.term (fun i _ ↦ h0 i) (fun i _ ↦ h1 i)
  obtain ⟨e, x, hxunit, hx, hlo, hclip⟩ :=
    ManyBody.exists_disjoint_regional_clipping_structure (X := fun _ ↦ Fin q)
      (fun j : Fin n ↦ interval L (k j.castSucc) (k j.succ)) A (fun j ↦ (I j).card) hdisj
      hsupp
      (fun j ↦ (hcap (I j)).1) (fun j ↦ (hcap (I j)).2) Y J.card (hcap J).1 (hcap J).2
  have hJ' : (J.card : ℝ) ≤ C := by exact_mod_cast hJ
  refine ⟨e, x, hxunit, hx, hlo, fun t ↦ ?_, fun t T ↦ ?_, fun t ht T ↦ ?_,
    fun K T E η t hE hη ht v lam hEigen ↦ ?_⟩
  · simp only [Finset.notMem_empty, ite_false, Finset.sum_sub_distrib, ← Finset.sum_smul]
    push_cast
    abel
  · refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ sub_le_sub_right ?_ _) Y
    rw [ite_eq_right (Finset.notMem_empty j)]
    split_ifs
    · exact (hcap (I j)).1.isHermitian.energyTruncation_le _
    · exact le_rfl
  · obtain ⟨hX, -, -, -, -, hnorm, E, z, hz, hEz, hlow, hE0, hEJ⟩ := hclip t ht T
    exact ⟨hX.add (hcap J).1, hnorm, E, z, hz, hEz, hlow, hE0, hEJ.trans hJ'⟩
  · have hsum := Matrix.norm_centered_clipping_discrepancy_domRestrict_le_sum
      A (fun j ↦ cfc (fun r : ℝ ↦ min r (e j + t)) (A j)) (fun j ↦ (e j : ℂ)) K
      (Submodule.spectralSpanLE v lam (E + η))
    simp only [Finset.notMem_empty, ite_false, add_sub_add_right_eq_sub]
    refine hsum.trans ((Finset.sum_le_card_nsmul K _ _ fun j _ ↦ ?_).trans_eq (nsmul_eq_mul _ _))
    exact (ManyBody.BondInteraction.norm_consecutive_regional_truncation_low_le k hk Φ h0 h1
      e T j J (η + 3 * C + 1) (E + η) (1 / 8) t (by norm_num) le_rfl (by positivity) ht v lam
      (fun i ↦ Matrix.le_iff.mpr (hlo i)) hEigen (by linarith)).trans
        (regional_tail_le (Nat.cast_nonneg _) hJ' hE)

end TNLean.MPS.AreaLaw
