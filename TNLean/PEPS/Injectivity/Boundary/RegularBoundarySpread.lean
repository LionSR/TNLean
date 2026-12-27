/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryCentral

/-!
# Sharp full separability from an abelian spread

Suppose a group of order `p D²` has a central subgroup of size `p` consisting
exactly of the commutators, and an abelian cover over it with excess `D`.
This includes the symplectic spread construction for extraspecial groups.
The cover and the PPT obstruction force every nonlinear degree to be at
least `D`. The two central counts then force equality throughout. Neither
a character table nor primality of `p` is needed.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- Group-theoretic data for the sharp cover construction. -/
structure CentralCover (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (ι : Type*) [Fintype ι] (D : ℕ) where
  Z : Finset G
  S : ι → Finset G
  large : 1 < D
  nontrivial : 1 < Z.card
  order : Fintype.card G = Z.card * D ^ 2
  central : ∀ z ∈ Z, ∀ x, z * x = x * z
  commutators : ∀ z, z ∈ Z ↔ ∃ x y : G, x * y * x⁻¹ * y⁻¹ = z
  subgroup : AbelianSet Z
  abelian : ∀ i, AbelianSet (S i)
  overlap : ∀ g, (∑ i, if g ∈ S i then 1 else 0 : ℕ) = 1 + if g ∈ Z then D else 0

namespace CentralCover

variable {D : ℕ} (C : CentralCover G ι D)
include C

theorem min_degree (l : IrrepLabel G) (hl : 1 < l.dim) : D ≤ l.dim := by
  let v : ℝ := 1 / (1 + D * (C.Z.card : ℝ))
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : v * (1 + D * (C.Z.card : ℝ)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hv' : v ≤ 1 := by nlinarith [show 0 ≤ v * (D * (C.Z.card : ℝ)) by positivity]
  have h := fullySeparable_of_cover C.Z C.S D C.subgroup C.abelian C.overlap 1 hv hb.le
  let e : Fin (1 + 1) ≃ Fin (0 + 1) ⊕ Fin (0 + 1) := finSumFinEquiv.symm
  have hp := (ppt_iff_negativity_zero e v).mpr (h.negativity_eq_zero e)
  have hh := (ppt_noisy_cut_iff e hv hv').mp hp l hl
  have hd : 0 < D := by have := C.large; omega
  have hz : 0 < C.Z.card := by have := C.nontrivial; omega
  unfold v at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity), C.order] at hh
  push_cast at hh
  suffices (D : ℝ) ≤ l.dim by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < C.Z.card * (D : ℝ) by positivity)
  linarith

theorem degrees :
    (univ.filter fun l : IrrepLabel G => 1 < l.dim).card = C.Z.card - 1 ∧
      ∀ l : IrrepLabel G, 1 < l.dim → l.dim = D := by
  classical
  let s := univ.filter fun l : IrrepLabel G => 1 < l.dim
  have hs : C.Z.card - 1 ≤ s.card := by
    have := central_commutators_le C.central (fun z hz => (C.commutators z).mp hz)
    unfold s
    omega
  have ht := card_labels_of_central_cosets C.central
    (fun x y => (C.commutators _).mpr ⟨x, y, rfl⟩) C.order
  let f := fun l : IrrepLabel G => l.dim ^ 2 - 1
  have hf : (∑ l ∈ s, f l) + Fintype.card (IrrepLabel G) = C.Z.card * D ^ 2 := by
    have ha : ∑ l ∈ s, f l = ∑ l, f l := by
      refine sum_subset (filter_subset _ _) fun l _ h => ?_
      have := l.dim_pos
      simp only [s, mem_filter, mem_univ, true_and] at h
      simp [f, show l.dim = 1 by omega]
    rw [ha, ← C.order, ← IrrepLabel.sum_dim_sq G]
    conv_lhs => rhs; rw [← card_univ, Finset.card_eq_sum_ones]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => Nat.sub_add_cancel (Nat.one_le_pow _ _ l.dim_pos)
  have hd := C.large
  have hz := C.nontrivial
  have h₀ : 0 < D ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have he : (C.Z.card - 1) * (D ^ 2 - 1) + (D ^ 2 + (C.Z.card - 1)) = C.Z.card * D ^ 2 := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ C.Z.card by omega),
      Nat.sub_add_cancel (show 1 ≤ D ^ 2 by omega)]
  have hle (l) (hl : l ∈ s) : D ^ 2 - 1 ≤ f l :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_left (C.min_degree l (mem_filter.mp hl).2) _) _
  have hb := sum_le_sum hle
  rw [sum_const, smul_eq_mul] at hb
  have hc : s.card = C.Z.card - 1 :=
    le_antisymm (le_of_mul_le_mul_right (by omega) h₀) hs
  rw [hc] at hb
  refine ⟨hc, fun l hl => ?_⟩
  have hh : ∑ _l ∈ s, (D ^ 2 - 1) = ∑ l ∈ s, f l := by
    rw [sum_const, smul_eq_mul, hc]
    omega
  have h := (Finset.sum_eq_sum_iff_of_le hle).mp hh l (mem_filter.mpr ⟨mem_univ _, hl⟩)
  unfold f at h
  have : D ^ 2 = l.dim ^ 2 := by omega
  nlinarith

theorem negativity_cut_eq {a b n : ℕ} (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    negativity (noisy v (cut G e)) =
      ((C.Z.card - 1 : ℕ) : ℝ) * contribution (Fintype.card G) D v := by
  classical
  rw [negativity_noisy_cut e hv hv', ← C.degrees.1, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  split
  · next h => rw [C.degrees.2 l h]
  · next h =>
      have := l.dim_pos
      simp [contribution, show l.dim = 1 by omega]

theorem fullySeparable_iff (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    FullySeparable (noisy v (regularBoundaryDensity (G := G) (n + 1))) ↔
      v ≤ 1 / (1 + D * (C.Z.card : ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  refine ⟨fun h => ?_, fullySeparable_of_cover C.Z C.S D C.subgroup C.abelian C.overlap _ hv⟩
  have hh := h.negativity_eq_zero (a := n) (b := 0) finSumFinEquiv.symm
  have hd := C.large
  have hz := C.nontrivial
  have hne : 0 < C.Z.card - 1 := by omega
  rw [C.negativity_cut_eq _ hv hv', mul_eq_zero, or_iff_right (by positivity),
    contribution_eq_zero_iff Fintype.card_pos (by omega)] at hh
  have hle := hh hd
  rw [le_div_iff₀ (by positivity), C.order] at hle
  push_cast at hle
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < D by exact_mod_cast Nat.zero_lt_of_lt hd)
  linarith

end CentralCover

end TNLean.PEPS.RegularBoundary
