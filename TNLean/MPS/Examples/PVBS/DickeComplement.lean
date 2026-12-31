/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeMaximum
public import TNLean.MPS.Examples.PVBS.WStatePairs

/-!
# Particle-hole symmetry of the optimal gap

Simultaneous bit reversal transports an arbitrary translated
realization, with no change of range or normalization. This identifies
the entire sets of feasible gaps at complementary fillings.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody Fin.CommRing
open scoped MatrixOrder ComplexOrder

namespace ManyBody

/-- Apply the same physical permutation on every site. -/
def uniformSitePerm (V : Type*) {α : Type*} (e : Equiv.Perm α) : Equiv.Perm (V → α) :=
  Equiv.arrowCongr (Equiv.refl V) e

/-- An identical physical permutation can be applied before summing
the translates of a local operator. -/
theorem hamiltonian_translationInvariant_onSitePerm {N L : ℕ} [NeZero N] (hL : L ≤ N)
    {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (A : Matrix (Fin L → α) (Fin L → α) ℂ) :
    (Interaction.translationInvariant N
      (A.submatrix (uniformSitePerm (Fin L) e) (uniformSitePerm (Fin L) e))).hamiltonian =
    (Interaction.translationInvariant N A).hamiltonian.submatrix
      (uniformSitePerm (Fin N) e) (uniformSitePerm (Fin N) e) := by
  ext σ τ
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hL,
    Interaction.hamiltonian_translationInvariant_of_le _ hL, Matrix.sum_apply, submatrix_apply,
    Matrix.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  have he (x : Fin N → α) (v : Fin N) : uniformSitePerm (Fin N) e x v = e (x v) := rfl
  simp only [submatrix_apply, placeAlong_apply, he, e.injective.eq_iff]
  split_ifs <;> rfl

end ManyBody

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] {N k L : ℕ} [NeZero N] {δ : ℝ}

theorem weight_onSitePerm_rev (σ : V → Fin 2) :
    weight (uniformSitePerm V Fin.revPerm σ) = Fintype.card V - weight σ := by
  have he (i : V) : (uniformSitePerm V Fin.revPerm σ i).val + (σ i).val = 1 := by
    change (σ i).rev.val + (σ i).val = 1
    simp only [Fin.val_rev]
    omega
  rw [← Nat.eq_sub_of_add_eq (show weight (uniformSitePerm V Fin.revPerm σ) + weight σ =
    Fintype.card V by
      rw [weight_eq_sum_val, weight_eq_sum_val, ← sum_add_distrib]
      simp [he])]

theorem stateProjection_onSitePerm_rev (hk : k ≤ Fintype.card V) :
    (stateProjection V k).submatrix (uniformSitePerm V Fin.revPerm) (uniformSitePerm V Fin.revPerm)
        =
      stateProjection V (Fintype.card V - k) := by
  ext σ τ
  have he (σ : V → Fin 2) : Fintype.card V - weight σ = k ↔
      weight σ = Fintype.card V - k := by have := weight_le_card σ; omega
  simp only [submatrix_apply, stateProjection_apply, weight_onSitePerm_rev, he, Nat.choose_symm hk]

/-- Feasibility at the complementary filling. -/
theorem AdmitsGap.complement (h : AdmitsGap N k L δ) (hk : k ≤ N) (hL : L ≤ N) :
    AdmitsGap N (N - k) L δ := by
  obtain ⟨A, E, h₀, h₁, _, _, ha⟩ := h.exists_symmetric hk hL
  let u := uniformSitePerm (Fin N) (Fin.revPerm (n := 2))
  let v := uniformSitePerm (Fin L) (Fin.revPerm (n := 2))
  have hb : GapBounds (Interaction.translationInvariant N A).hamiltonian
      (stateProjection (Fin N) k) E δ :=
    (gapBounds_stateProjection_iff (by simpa) h.1).mpr
      ⟨Interaction.isHermitian_hamiltonian ha.isHermitian, ha.gap, ha.ground⟩
  have hc : GapBounds (Interaction.translationInvariant N (A.submatrix v v)).hamiltonian
      (stateProjection (Fin N) (N - k)) E δ := by
    rw [hamiltonian_translationInvariant_onSitePerm hL]
    simpa only [u, stateProjection_onSitePerm_rev (show k ≤ Fintype.card (Fin N) by simpa),
      Fintype.card_fin] using hb.submatrix_equiv u
  obtain ⟨_, hg, hs⟩ := (gapBounds_stateProjection_iff
    (show N - k ≤ Fintype.card (Fin N) by simp) h.1).mp hc
  have ht : A.submatrix v v ≤ 1 := (Matrix.submatrix_mono v h₁).trans_eq (submatrix_one_equiv v)
  exact admitsGap_of_translationInvariant hL h.1 (A := A.submatrix v v) (E := E)
    ⟨Interaction.translationInvariant_term_nonneg (Matrix.submatrix_mono v h₀),
      Interaction.translationInvariant_term_le_one ht, hg, hs⟩

/-- The optimum depends only on the minority count. -/
theorem maximumGap_complement (hk : k ≤ N) (hL : L ≤ N) :
    maximumGap N (N - k) L = maximumGap N k L := by
  unfold maximumGap
  congr 1
  ext δ
  change AdmitsGap N (N - k) L δ ↔ AdmitsGap N k L δ
  exact ⟨fun (h : AdmitsGap N (N - k) L δ) ↦ by
    simpa only [Nat.sub_sub_self hk] using h.complement (Nat.sub_le N k) hL,
    fun (h : AdmitsGap N k L δ) ↦ h.complement hk hL⟩

end MPSTensor.Dicke
