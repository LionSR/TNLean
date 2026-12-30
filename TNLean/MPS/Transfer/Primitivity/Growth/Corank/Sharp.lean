/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.TraceZero
import TNLean.MPS.Transfer.Primitivity.Growth.Corank.Periodic
import TNLean.MPS.Transfer.Primitivity.Growth.Quadratic
import QICLean.Kraus.Wielandt.Inequality.Shitov
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Sharp Wielandt bounds from the two extreme singular ranks

A letter of rank one or of corank one implies fullness at `D(D−1)+1`,
including the nilpotent case. This gives an unconditional bound of
seven in dimension three. The companion examples attain these bounds.

Project refinements of the inequalities surveyed in arXiv:1903.09439,
Questions 2 and 3, for exact-length spanning.
-/
@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}
variable [IsAlgClosed F] [CharZero F] {k : ℕ}
variable (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
  (hk : finrank F V * (finrank F V - 1) + 1 ≤ k)

include hd hN he hk

/-- A corank-one letter suffices for the companion bound, even if its
spectrum consists only of zero. -/
theorem full_of_corank_one (hx : X ∈ S) (hr : finrank F (ker X) = 1) : S ^ k = ⊤ := by
  by_cases hd' : 3 ≤ finrank F V
  · let K := finrank F V * (finrank F V - 1) + 1
    suffices S ^ K = ⊤ from Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos _) this hk
    by_contra hf
    have hK : finrank F V * (finrank F V - 1) + 1 ≤ K := le_rfl
    have hn := nilpotent_of_failure hd hN he hK hf hx (by
      intro hu
      rw [(isUnit_iff_ker_eq_bot _).mp hu, finrank_bot] at hr
      omega)
    by_cases hu : ∃ B ∈ S, IsUnit B
    · obtain ⟨Y, hy, hu⟩ := hu
      have ho : ¬ (ker X).map Y ≤ range X := fun h ↦
        hf (full_of_nullity_defect hd hN he hx hr hy hu h hK)
      obtain ⟨Z, ⟨c⟩⟩ := Corank.exists_chain hd' rfl hx hn hr hy
        (trace_zero_of_failure hd hN he hK hf hy) ho
        (Corank.small_commutators hd hN he hx hr hy hu ho hK hf)
      have hz : S ^ K ≤ ker (trace F V) := fun _ hm ↦ mem_ker.mpr (not_not.mp fun ht ↦
        hf (full_of_nullity_one_of_trace hd hN he hx hr hK hm ht))
      exact c.not_full hz N he
    push Not at hu
    exact hf (full_of_no_units hd hN he hu hK)
  apply pow_eq_top S hd hN he
  rw [show finrank F V = 2 by omega] at hk ⊢
  exact hk

omit hd hN he hk [IsAlgClosed F] [CharZero F] in
/-- The geometric multiplicity of a nonzero relative eigenvalue is
bounded by the rank of the numerator. -/
theorem finrank_relative_ker_le (X : End F V) (hu : IsUnit Y) {μ : F} (hμ : μ ≠ 0) :
    finrank F (ker (X - μ • Y)) ≤ finrank F (range X) := by
  let U := ker (X - μ • Y)
  have h : U.map Y ≤ range X := by
    rintro _ ⟨z, hz, rfl⟩
    have heq : X z = μ • Y z := sub_eq_zero.mp (mem_ker.mp hz)
    exact ⟨μ⁻¹ • z, by rw [map_smul, heq, inv_smul_smul₀ hμ]⟩
  have hi : Function.Injective Y := ker_eq_bot.mp ((isUnit_iff_ker_eq_bot _).mp hu)
  have hf := finrank_range_of_inj (f := Y.comp U.subtype) (fun _ _ h ↦ Subtype.ext (hi h))
  rw [range_comp, Submodule.range_subtype] at hf
  exact hf.ge.trans (Submodule.finrank_mono h)

/-- A rank-one combination also suffices. The relative eigenvalue either
creates a defect or supplies a corank-one combination. -/
theorem full_of_rank_one (hx : X ∈ S) (hr : finrank F (range X) = 1) : S ^ k = ⊤ := by
  by_contra hf
  by_cases hu : ∃ B ∈ S, IsUnit B
  · obtain ⟨B, hb, hu⟩ := hu
    have hne : X ≠ 0 := by
      intro h
      rw [range_eq_bot.mpr h, finrank_bot] at hr
      omega
    obtain ⟨μ, hμ, hs⟩ := exists_relative_eigenvalue hd hN he hk hf hx hne (B := hu.unit) hb
    have hl := finrank_relative_ker_le X hu hμ
    have hp := Nat.pos_of_ne_zero fun h ↦
      hs ((isUnit_iff_ker_eq_bot _).mpr (Submodule.finrank_eq_zero.mp h))
    apply hf
    apply full_of_corank_one hd hN he hk (S.sub_mem hx (S.smul_mem μ hb))
    exact le_antisymm (hl.trans_eq hr) hp
  push Not at hu
  exact hf (full_of_no_units hd hN he hu hk)

/-- The sharp bound in dimensions two and three. -/
theorem full_of_le_three (h3 : finrank F V ≤ 3) : S ^ k = ⊤ := by
  by_contra hf
  by_cases hu : ∃ B ∈ S, IsUnit B
  · obtain ⟨B, hb, hu⟩ := hu
    obtain ⟨X, hx, hne, hs⟩ := exists_nonzero_singular hd hN he hk hf (B := hu.unit) hb
    have hr := Nat.pos_of_ne_zero fun h ↦ hne (range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
    have hl := Nat.pos_of_ne_zero fun h ↦
      hs ((isUnit_iff_ker_eq_bot _).mpr (Submodule.finrank_eq_zero.mp h))
    have := X.finrank_range_add_finrank_ker
    by_cases h : finrank F (range X) = 1
    · exact hf (full_of_rank_one hd hN he hk hx h)
    exact hf (full_of_corank_one hd hN he hk hx (by omega))
  push Not at hu
  exact hf (full_of_no_units hd hN he hu hk)

end MPSTensor.WordGrowth
