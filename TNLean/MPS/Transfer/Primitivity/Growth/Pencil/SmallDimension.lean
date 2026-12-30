/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Binary
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The companion threshold through dimension five

Three eigenspaces of dimension at least two require at least six
dimensions. The same argument gives a lower rank bound of four on
every shift of a relative letter with three eigenvalues at a putative failure.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Pencil

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular

variable {a b c : F} {B : (End F V)ˣ} {D k : ℕ}

omit [Module.Finite F V] in
/-- Shifting by a different scalar preserves an entire eigenspace
in the range. -/
theorem eigenspace_le (X : End F V) (hne : a ≠ b) :
    X.eigenspace a ≤ range (X - b • 1) := by
  intro v hv
  refine ⟨(a - b)⁻¹ • v, ?_⟩
  rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    End.mem_eigenspace_iff.mp hv, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

/-- Two different eigenspaces avoiding the shift contribute their
full dimensions to the shifted rank. -/
theorem add_le_rank (X : End F V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    finrank F (X.eigenspace a) + finrank F (X.eigenspace b) ≤ finrank F (range (X - c • 1)) := by
  have hd : Disjoint (X.eigenspace a) (X.eigenspace b) := by
    refine Submodule.disjoint_def.mpr fun v hv hv' ↦ ?_
    have hh : (a - b) • v = 0 := by
      rw [sub_smul, ← End.mem_eigenspace_iff.mp hv, ← End.mem_eigenspace_iff.mp hv', sub_self]
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hab)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (X.eigenspace a) (X.eigenspace b)
  rw [hd.eq_bot, finrank_bot, add_zero] at hh
  rw [← hh]
  exact Submodule.finrank_mono (sup_le (eigenspace_le X hac) (eigenspace_le X hbc))

namespace Failure

variable [IsAlgClosed F] [CharZero F] (h : Failure S D N)
include h

private theorem shifted (hb : B.val ∈ S) (hx : X ∈ layer S B 1)
    (ha : X.HasEigenvalue a) (hb' : X.HasEigenvalue b)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 4 ≤ finrank F (range (X - c • 1)) :=
  (Nat.add_le_add (h.multiplicity hb hx ha) (h.multiplicity hb hx hb')).trans
    (add_le_rank X hab hac hbc)

/-- The companion bound can fail only from dimension six onwards. -/
theorem six : 6 ≤ D := by
  obtain ⟨B, hb⟩ := h.exists_unit
  obtain ⟨X, hx, a, b, c, ha, hb', hc, hab, hbc, hac⟩ := h.exists_three hb
  have hr := h.shifted hb hx ha hb' hab hac hbc
  have hk := h.multiplicity hb hx hc
  have hh := (X - c • 1).finrank_range_add_finrank_ker
  rw [← End.genEigenspace_one] at hh
  change finrank F (range (X - c • 1)) + finrank F (X.eigenspace c) = _ at hh
  rw [h.dim]
  omega

/-- A relative letter with three eigenvalues keeps rank at least
four under every scalar shift. -/
theorem rank_shift (hb : B.val ∈ S) (hx : X ∈ layer S B 1) (ht : HasThree X) (t : F) :
    4 ≤ finrank F (range (X - t • 1)) := by
  obtain ⟨a, b, c, ha, hb', hc, hab, hbc, hac⟩ := ht
  by_cases h₁ : a = t
  · exact h.shifted hb hx hb' hc hbc (h₁ ▸ hab.symm) (h₁ ▸ hac.symm)
  by_cases h₂ : b = t
  · exact h.shifted hb hx ha hc hac h₁ (h₂ ▸ hbc.symm)
  exact h.shifted hb hx ha hb' hab h₁ h₂

end Failure

/-- The exact-length companion bound, unconditionally in dimensions
two through five. -/
theorem full_of_le_five [IsAlgClosed F] [CharZero F]
    (hd : 2 ≤ finrank F V) (hu : finrank F V ≤ 5)
    (hn : 0 < N) (he : S ^ N = ⊤) (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) :
    S ^ k = ⊤ := by
  refine Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos _) ?_ hk
  by_contra hc
  have h : Failure S (finrank F V) N := ⟨rfl, hd, hn, he, hc⟩
  exact hu.not_gt h.six

end MPSTensor.WordGrowth.Pencil
