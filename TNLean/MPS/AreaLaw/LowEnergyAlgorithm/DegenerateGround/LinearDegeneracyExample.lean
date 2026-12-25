/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.Models
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A gapped frustration-free chain with linearly growing degeneracy

On a chain of `n` qubits let every bond carry the projection `|10⟩⟨10|`. The Hamiltonian is diagonal
and counts the places where a `1` is followed by a `0`. Its zero space is spanned by the `n + 1`
words `0…01…1`, and its other eigenvalues are at least one. The chain is therefore frustration free
with spectral gap one, and its ground space has dimension `n + 1`.

## Main definitions

* `sortedWordChain`: the chain with the projection `|10⟩⟨10|` on every bond.

## Main results

* `sortedWordChain_properties`: frustration freeness, the gap and the dimension.

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, lines 292–295: systems with a spectral gap
  and a ground space whose dimension is linear in the number of particles.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- The value at a word of the term `|10⟩⟨10|` on a bond: one if the bond reads `10`. -/
def descentValue {n : ℕ} (i : Fin (n - 1)) (σ : Fin n → Fin 2) : ℕ :=
  if σ ⟨i.val, by omega⟩ = 1 ∧ σ ⟨i.val + 1, by omega⟩ = 0 then 1 else 0

/-- The chain of `n` qubits with the projection `|10⟩⟨10|` on every bond. -/
def sortedWordChain (n : ℕ) : BondInteraction n 2 where
  term i := diagonal fun σ ↦ (descentValue i σ : ℂ)
  mem i := diagonal_mem_supportedOperators fun σ τ h ↦ by
    have h0 : σ ⟨i.val, by omega⟩ = τ ⟨i.val, by omega⟩ :=
      h _ (mem_interval.mpr ⟨le_rfl, by simp⟩)
    have h1 : σ ⟨i.val + 1, by omega⟩ = τ ⟨i.val + 1, by omega⟩ :=
      h _ (mem_interval.mpr ⟨by simp, by simp⟩)
    simp only [descentValue, h0, h1]

/-- A word without a descent is `0` before some position and `1` from there on. -/
private theorem exists_threshold_of_descentValue_eq_zero {n : ℕ} {σ : Fin n → Fin 2}
    (h : ∀ i, descentValue i σ = 0) :
    ∃ k : Fin (n + 1), ∀ j : Fin n, σ j = if j.val < k.val then 0 else 1 := by
  have h01 (x : Fin 2) : x ≠ 1 → x = 0 := by revert x; decide
  have hstep (a b : ℕ) (hab : a ≤ b) : ∀ hb : b < n, σ ⟨a, by omega⟩ = 1 → σ ⟨b, hb⟩ = 1 := by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ h1 ↦ h1
    | succ b hab ih =>
      intro hb h1
      have hd := h ⟨b, by omega⟩
      by_contra hne
      simp [descentValue, ih (by omega) h1, h01 _ hne] at hd
  by_cases hex : ∃ k, ∃ hk : k < n, σ ⟨k, hk⟩ = 1
  · classical
    obtain ⟨hk, h1⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, by omega⟩, fun j ↦ ?_⟩
    split_ifs with hj
    · exact h01 _ fun h ↦ Nat.find_min hex hj ⟨j.isLt, h⟩
    · exact hstep _ j.val (not_lt.mp hj) j.isLt h1
  · exact ⟨Fin.last n, fun j ↦ by
      simpa using h01 _ fun h ↦ hex ⟨j.val, j.isLt, h⟩⟩

/-- **Linear degeneracy with a gap.** The chain with the projection `|10⟩⟨10|` on every bond of
`n ≥ 2` qubits is frustration free, has spectral gap one, and has a ground space of dimension
`n + 1`. This is an instance of the systems with a gap and a linearly degenerate ground space named
in ALVV, arXiv:1602.08828v2, lines 292–295. -/
theorem sortedWordChain_properties (n : ℕ) (hn : 2 ≤ n) :
    let Φ := sortedWordChain n
    (∀ i, IsStarProjection (Φ.term i)) ∧ Φ.IsFrustrationFree ∧
      0 ∈ spectrum ℝ Φ.hamiltonian ∧ 1 ∈ spectrum ℝ Φ.hamiltonian ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ 1 ≤ z) ∧
      Module.finrank ℂ (groundSpace Φ.hamiltonian 0) = n + 1 := by
  classical
  intro Φ
  let c (σ : Fin n → Fin 2) : ℕ := ∑ i, descentValue i σ
  let w (k : Fin (n + 1)) (j : Fin n) : Fin 2 := if j.val < k.val then 0 else 1
  have hH : Φ.hamiltonian = diagonal fun σ ↦ (c σ : ℂ) := by
    ext σ τ
    change (∑ i, diagonal fun σ ↦ (descentValue i σ : ℂ)) σ τ = _
    rw [Matrix.sum_apply]
    by_cases h : σ = τ
    · subst h; simp [c]
    · simp [Matrix.diagonal_apply_ne _ h]
  have hw (k : Fin (n + 1)) (i : Fin (n - 1)) : descentValue i (w k) = 0 := by
    simp only [descentValue, w]
    split_ifs <;> simp_all
    omega
  have hwinj : Function.Injective w := by
    intro k l hkl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := congrFun hkl ⟨k.val, by omega⟩
      simp [w, h] at this
    · have := congrFun hkl ⟨l.val, by omega⟩
      simp [w, h] at this
  have hc0 (σ : Fin n → Fin 2) : c σ = 0 ↔ ∃ k, w k = σ := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨k, hk⟩ := exists_threshold_of_descentValue_eq_zero fun i ↦
        (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
      exact ⟨k, funext fun j ↦ (hk j).symm⟩
    · rintro ⟨k, rfl⟩
      exact Finset.sum_eq_zero fun i _ ↦ hw k i
  have hspec (z : ℝ) : z ∈ spectrum ℝ Φ.hamiltonian ↔ ∃ σ, (c σ : ℝ) = z := by
    rw [← spectrum.algebraMap_mem_iff ℂ, hH, spectrum_diagonal]
    simp only [Set.mem_range, Complex.coe_algebraMap]
    exact exists_congr fun σ ↦ by norm_cast
  have hfin : Module.finrank ℂ (groundSpace Φ.hamiltonian 0) = n + 1 := by
    have hker : groundSpace Φ.hamiltonian 0 =
        LinearMap.ker (toEuclideanLin (diagonal fun σ ↦ (c σ : ℂ))) := by
      rw [groundSpace_eq_ker, Complex.ofReal_zero, zero_smul, sub_zero, hH]
    have hrank := LinearMap.finrank_range_add_finrank_ker
      (toEuclideanLin (diagonal fun σ ↦ (c σ : ℂ)))
    have hr : Module.finrank ℂ (LinearMap.range (toEuclideanLin (diagonal fun σ ↦ (c σ : ℂ)))) =
        (Finset.univ.filter (¬ c · = 0)).card := by
      rw [toEuclideanLin_eq_toLin_orthonormal, ← Matrix.rank_eq_finrank_range_toLin,
        Matrix.rank_diagonal, Fintype.card_subtype]
      simp only [ne_eq, Nat.cast_eq_zero]
    have hzero : (Finset.univ.filter (c · = 0)).card = n + 1 := by
      rw [show Finset.univ.filter (c · = 0) = Finset.univ.image w by ext σ; simp [hc0],
        Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun σ ↦ c σ = 0)
    simp only [hr, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin] at hrank
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
    rw [hker]
    refine Eq.trans ?_ (show Module.finrank ℂ (LinearMap.ker (toEuclideanLin
      (diagonal fun σ ↦ (c σ : ℂ)))) = n + 1 by omega)
    congr!
  have hproj (i : Fin (n - 1)) : IsStarProjection (Φ.term i) := by
    refine ⟨?_, (isHermitian_diagonal_of_self_adjoint _ (funext fun σ ↦ by simp)).isSelfAdjoint⟩
    change diagonal _ * diagonal _ = diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext σ
    unfold descentValue
    split_ifs <;> simp
  have hpos (i : Fin (n - 1)) : (Φ.term i).PosSemidef := (hproj i).nonneg.posSemidef
  refine ⟨hproj, ?_, (hspec 0).mpr ⟨w 0, by exact_mod_cast (hc0 _).mpr ⟨0, rfl⟩⟩,
    (hspec 1).mpr ⟨fun j ↦ if j.val = 0 then 1 else 0, ?_⟩, fun z hz ↦ ?_, ?_⟩
  · refine Interaction.isFrustrationFree_of_zeroSpace_ne_bot hpos fun hbot ↦ ?_
    rw [← Interaction.zeroSpace_eq_groundSpace hpos, hbot, finrank_bot] at hfin
    omega
  · norm_cast
    refine (Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi ↦ ?_) (by simp)).trans ?_
    · have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [descentValue, this]
    · simp [descentValue]
  · obtain ⟨σ, rfl⟩ := (hspec z).mp hz
    rcases Nat.eq_zero_or_pos (c σ) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  · exact hfin

end TNLean.MPS.AreaLaw
