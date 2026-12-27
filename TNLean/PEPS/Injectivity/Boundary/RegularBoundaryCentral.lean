/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryThreshold
import QICLean.Representation.Character.IrrepLabelCount
import Mathlib.GroupTheory.ClassEquation

/-!
# Counting nonlinear labels from central commutators

For a central set of commutators all degree-one labels have the same
restriction. Linear independence of the corresponding group algebra basis
vectors therefore forces at least one fewer nonlinear labels than elements
in the set. In the other direction, bounding conjugacy classes by translates
of that set gives a lower bound on the total number of labels.
-/

@[expose] public section

noncomputable section

open Finset IrrepLabel MonoidAlgebra

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] {Z : Finset G}

private theorem linear_commutator (l : IrrepLabel G) (hl : l.dim = 1) (x y : G) :
    wedderburnEquiv G (single (x * y * x⁻¹ * y⁻¹) 1) l = 1 := by
  have hc (A B : Matrix (Fin l.dim) (Fin l.dim) ℂ) : A * B = B * A := by
    revert A B
    rw [hl]
    intro A B
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  let f := fun g : G => wedderburnEquiv G (single g 1) l
  have hm (g h : G) : f (g * h) = f g * f h := by
    have := congrArg (fun a => wedderburnEquiv G a l)
      (single_mul_single g h (1 : ℂ) 1)
    simpa only [one_mul, map_mul, Pi.mul_apply, f] using this.symm
  change f _ = 1
  rw [hm, hm, hm x, hc (f x), mul_assoc (f y), ← hm x, mul_inv_cancel, ← hm, mul_one, ← hm,
    mul_inv_cancel]
  simp [f, ← MonoidAlgebra.one_def]

theorem central_commutators_le (hz : ∀ z ∈ Z, ∀ x, z * x = x * z)
    (hc : ∀ z ∈ Z, ∃ x y : G, x * y * x⁻¹ * y⁻¹ = z) :
    Z.card ≤ 1 + (univ.filter fun l : IrrepLabel G => 1 < l.dim).card := by
  classical
  let L := {l : IrrepLabel G // 1 < l.dim}
  let v : Z → ℂ × (L → ℂ) := fun z => (1, fun l =>
    wedderburnEquiv G (single (z : G) 1) l.val ⟨0, l.val.dim_pos⟩ ⟨0, l.val.dim_pos⟩)
  have hi : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c he z
    have ha : ∑ i : Z, c i • single (i : G) (1 : ℂ) = 0 := by
      apply eq_zero_of_central_of_entry
      · intro a
        rw [Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc, mul_smul_comm]
        congr 1
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [mul_add, add_mul, ha, hb]
        | single g t => simp [single_mul_single, hz i i.property]
      · intro l
        simp only [map_sum, map_smul, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hl : 1 < l.dim
        · have := congrArg (fun a : ℂ × (L → ℂ) => a.2 ⟨l, hl⟩) he
          simpa [v, Prod.snd_sum, Finset.sum_apply] using this
        · have ht (i : Z) : wedderburnEquiv G (single (i : G) 1) l = 1 := by
            obtain ⟨x, y, h⟩ := hc i i.property
            rw [← h]
            have := l.dim_pos
            exact linear_commutator l (by omega) x y
          simpa [ht, v, Prod.fst_sum] using congrArg Prod.fst he
    have hb := congrArg (fun a : MonoidAlgebra ℂ G => a.coeff (z : G)) ha
    simpa [coeff_sum, Finset.sum_apply, Finsupp.single_apply, ← Subtype.ext_iff] using hb
  simpa [Module.finrank_prod, Module.finrank_pi, L, Fintype.card_subtype]
    using hi.fintype_card_le_finrank

open ConjClasses in
theorem card_labels_of_central_cosets (hz : ∀ z ∈ Z, ∀ x, z * x = x * z)
    (hc : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Z) {D : ℕ}
    (hq : Fintype.card G = Z.card * D ^ 2) :
    D ^ 2 + (Z.card - 1) ≤ Fintype.card (IrrepLabel G) := by
  classical
  let : Fintype (ConjClasses G) := Fintype.ofFinite _
  let T := Z.image ConjClasses.mk
  have ht (z) (h : z ∈ Z) (x : G) (hx : ConjClasses.mk x = ConjClasses.mk z) : x = z := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp hx.symm)
    rw [← hg, ← hz z h g, mul_inv_cancel_right]
  have hT : T.card = Z.card := card_image_of_injOn fun _ _ _ hy h => ht _ hy _ h
  have h₁ (c : ConjClasses G) (h : c ∈ T) : c.carrier.toFinset.card = 1 := by
    obtain ⟨z, hz', rfl⟩ := mem_image.mp h
    apply Finset.card_eq_one.mpr
    refine ⟨z, ?_⟩
    ext x
    simp only [Set.mem_toFinset, mem_carrier_iff_mk_eq, mem_singleton]
    exact ⟨ht z hz' x, fun he => he ▸ rfl⟩
  have h₂ (c : ConjClasses G) (_ : c ∈ univ \ T) : c.carrier.toFinset.card ≤ Z.card := by
    obtain ⟨y, rfl⟩ := exists_rep c
    refine (card_le_card (t := Z.image (· * y)) ?_).trans card_image_le
    intro x h
    obtain ⟨g, rfl⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp
      (mem_carrier_iff_mk_eq.mp (Set.mem_toFinset.mp h)).symm)
    exact mem_image.mpr ⟨_, hc g y, inv_mul_cancel_right _ _⟩
  have h := sum_conjClasses_card_eq_card G
  rw [← sum_sdiff T.subset_univ, sum_congr rfl h₁, sum_const, smul_eq_mul, mul_one, hT, hq] at h
  have hb := Finset.sum_le_sum h₂
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset T.subset_univ, card_univ, hT] at hb
  have hp := card_pos.mpr (show Z.Nonempty from ⟨_, hc 1 1⟩)
  have hd : D ^ 2 ≤ (Fintype.card (ConjClasses G) - Z.card) + 1 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add, mul_one, mul_comm Z.card (_ - _)]
    omega
  rw [card_eq_card_conjClasses]
  have hcard := T.card_le_univ
  rw [hT] at hcard
  omega

end TNLean.PEPS.RegularBoundary
