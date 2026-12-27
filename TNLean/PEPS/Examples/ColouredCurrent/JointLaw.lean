/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Nine

/-!
# Spin and bond law of the zero-period vector

A closed bond carries the spin difference. An open bond can occur only at
zero difference and is marked by one of three colours. Uniform sampling of
these records with spins gives the critical nine-state Potts spin law and
the Swendsen–Wang open-bond probabilities.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

/-- Periodic dual Potts spins. -/
abbrev Spins (n : ℕ) := TorusVertex n n → ZMod 9

/-- Legal coloured configurations in the zero-period sector. -/
abbrev ZeroSector (n : ℕ) [NeZero n] := {z : Bonds n Label // InSector charge 0 z}

/-- The spin and coloured bond samples, all with equal weight. -/
abbrev Sample (n : ℕ) := {x : Spins n × Bonds n Label //
    horizontal x.1 = charge ∘ x.2.1 ∧ vertical x.1 = charge ∘ x.2.2}

variable {n : ℕ} [NeZero n]

local notation "T" => TorusVertex n n

/-- Forget the spins in a joint sample. -/
def bonds (x : Sample n) : ZeroSector n :=
  ⟨x.val.2, by
    unfold InSector
    rw [← x.property.1, ← x.property.2]
    exact ⟨conserved_difference _, periods_difference _⟩⟩

/-- The critical edge interaction is four on equality and one elsewhere. -/
def pottsWeight (s : Spins n) : ℝ :=
  (∏ u, if horizontal s u = 0 then (4 : ℝ) else 1) *
    ∏ u, if vertical s u = 0 then (4 : ℝ) else 1

private theorem bond_count (r : T → ZMod 9) :
    (∑ x : T → Label, if r = charge ∘ x then (1 : ℝ) else 0) =
      ∏ u, if r u = 0 then (4 : ℝ) else 1 := by
  have he (i : ZMod 9) :
      (∑ a : Label, if i = charge a then (1 : ℝ) else 0) = if i = 0 then 4 else 1 := by
    rw [Fintype.sum_sum_type]
    change ((∑ j : ZMod 9, if i = j then (1 : ℝ) else 0) +
      ∑ _ : Fin 3, if i = 0 then (1 : ℝ) else 0) = _
    rw [Fintype.sum_ite_eq i (fun _ ↦ (1 : ℝ))]
    by_cases hi : i = 0 <;> norm_num [hi]
  simp_rw [← he]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const,
    funext_iff, Function.comp_apply]

open Classical in
/-- Spin marginal of the joint law, including the partition function. -/
theorem sum_sample_spins (f : Spins n → ℝ) :
    (∑ x : Sample n, f x.val.1) = ∑ s, pottsWeight s * f s := by
  let p (x : Spins n × Bonds n Label) :=
    horizontal x.1 = charge ∘ x.2.1 ∧ vertical x.1 = charge ∘ x.2.2
  rw [← Finset.sum_subtype (Finset.univ.filter p) (p := p)
      (by simp) (fun x ↦ f x.1), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, pottsWeight, ← bond_count, ← bond_count,
    Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp_all

variable [Fact (1 < n)]

/-- The loss of information on passing to physical records is exactly
one global shift. Any prescribed spin at the origin removes it. -/
theorem bijective_bonds_with_origin :
    Function.Bijective (fun x : Sample n ↦ (bonds x, x.val.1 0)) := by
  constructor
  · intro x y h
    have he : x.val.2 = y.val.2 := congrArg Subtype.val (congrArg Prod.fst h)
    obtain ⟨c, hc⟩ := shift_of_same_current
      (x.property.1.trans (he ▸ y.property.1.symm : charge ∘ x.val.2.1 = horizontal y.val.1))
      (x.property.2.trans (he ▸ y.property.2.symm : charge ∘ x.val.2.2 = vertical y.val.1))
    have hz : x.val.1 0 = y.val.1 0 := congrArg Prod.snd h
    have h0 := hc 0
    rw [hz, sub_self] at h0
    exact Subtype.ext (Prod.ext (funext fun u ↦ sub_eq_zero.mp ((hc u).trans h0.symm)) he)
  · rintro ⟨z,b⟩
    obtain ⟨s, hh, hv⟩ := exists_potential z.property.1 z.property.2
    let t : Spins n := fun u ↦ s u + (b - s 0)
    have ht : horizontal t = horizontal s := by ext; simp [horizontal, t]
    have vt : vertical t = vertical s := by ext; simp [vertical, t]
    exact ⟨⟨(t,z.val), ht.trans hh, vt.trans hv⟩, Prod.ext (Subtype.ext rfl)
      (show t 0 = b by simp [t])⟩

open Classical in
/-- Uniform coloured currents represent the spin and bond measure modulo shifts. -/
theorem sum_sample_bonds (f : ZeroSector n → ℝ) :
    (∑ x : Sample n, f (bonds x)) = 9 * ∑ z, f z := by
  let e := Equiv.ofBijective _ (bijective_bonds_with_origin (n := n))
  rw [Fintype.sum_equiv e (fun x ↦ f (bonds x)) (fun p ↦ f p.1) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp [ZMod.card, Finset.mul_sum]

omit [Fact (1 < n)] in
/-- A shift-invariant spin test descends to the two fields of differences. -/
theorem exists_descended (f : Spins n → ℝ)
    (hf : ∀ s c, f (fun u ↦ s u + c) = f s) :
    ∃ F : Bonds n (ZMod 9) → ℝ, ∀ s, F (horizontal s, vertical s) = f s := by
  let g : Spins n → Bonds n (ZMod 9) := fun s ↦ (horizontal s, vertical s)
  refine ⟨fun z ↦ f (Function.invFun g z), fun s ↦ ?_⟩
  let t := Function.invFun g (g s)
  have he : g t = g s := Function.invFun_eq ⟨s, rfl⟩
  obtain ⟨c, hc⟩ := shift_of_same_current (congrArg Prod.fst he) (congrArg Prod.snd he)
  have ht : t = fun u ↦ s u + c := funext fun u ↦ by
    exact (sub_eq_iff_eq_add'.mp (hc u))
  exact (congrArg f ht).trans (hf s c)

end TNLean.PEPS.ColouredCurrent
