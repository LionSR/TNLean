/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Singular
public import TNLean.MPS.Transfer.Primitivity.Growth.StableRank
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TNLean.MPS.Transfer.Primitivity.Growth.UnitGrowth
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A trace obstruction on the letter space

If the companion bound fails then every singular letter is nilpotent
and the relative operator `B⁻¹X` has semisimple zero eigenvalue, for
each invertible letter `B`. Over an algebraically closed field this
forces **all** one-letter traces to vanish.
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
variable {k : ℕ} {B : (End F V)ˣ}
variable (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
  (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) (hfail : S ^ k ≠ ⊤)

include hd hN he hk hfail

/-- Singular letters in a putative counterexample are nilpotent. -/
theorem nilpotent_of_failure (hx : X ∈ S) (hu : ¬IsUnit X) : IsNilpotent X := by
  by_contra hn
  exact hfail (full_of_singular hd hN he hx hn hu hk)

/-- A generalized vector at the relative eigenvalue zero contradicts
the defect bound even if its geometric multiplicity is large. -/
theorem zero_of_relative_defect (hx : X ∈ S) (hy : Y ∈ S) (hu : IsUnit Y)
    {z : V} (hz : X z = 0) (hm : Y z ∈ range X) : z = 0 := by
  by_contra h
  apply hfail
  apply full_of_defect hd hN he hx hy hu (K := Submodule.span F {z})
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
  · rw [Submodule.map_span, Set.image_singleton]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hm
  rw [finrank_span_singleton h, Nat.sub_mul]
  have := Nat.mul_le_mul_right (finrank F V - 1) hd
  omega

/-- A nonzero letter and any unit determine a *nonzero* relative
eigenvalue. In particular, the pencil contains a second singular
direction if the first letter was singular. -/
theorem exists_relative_eigenvalue [IsAlgClosed F] (hx : X ∈ S) (hx' : X ≠ 0)
    (hb : B.val ∈ S) : ∃ μ : F, μ ≠ 0 ∧ ¬IsUnit (X - μ • B.val) := by
  let R := (B⁻¹).val * X
  have hr : B.val * R = X := by unfold R; rw [ ← mul_assoc, Units.mul_inv, one_mul]
  have hne : R ≠ 0 := fun h ↦ hx' (by rw [← hr, h, mul_zero])
  have : Nontrivial (range R) := Submodule.nontrivial_iff_ne_bot.mpr (mt range_eq_bot.mp hne)
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue (R.rangeRestrict.comp (range R).subtype)
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  have hz' : z.val ≠ 0 := fun h ↦ hz.2 (Subtype.ext h)
  have heig : R z.val = μ • z.val := congrArg Subtype.val hz.apply_eq_smul
  have heq : X z.val = μ • B.val z.val := by
    rw [← hr, mul_apply_eq_comp, heig, map_smul]
  refine ⟨μ, ?_, ?_⟩
  · intro h
    apply hz'
    apply zero_of_relative_defect hd hN he hk hfail hx hb B.isUnit (by rw [heq, h, zero_smul])
    obtain ⟨y, hy⟩ := z.property
    exact ⟨y, by rw [← hr, mul_apply_eq_comp, hy]⟩
  intro hu
  have hm : z.val ∈ ker (X - μ • B.val) := by
    rw [mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, heq, sub_self]
  rw [(isUnit_iff_ker_eq_bot _).mp hu] at hm
  exact hz' hm

omit hk hfail in
/-- The presence of a unit and a full power in dimension at least two
forces a second independent letter. -/
theorem exists_independent_letter (hy : Y ∈ S) (hu : IsUnit Y) :
    ∃ A ∈ S, ∀ t : F, A ≠ t • Y := by
  by_contra! h
  have hS : S ≤ Submodule.span F {Y} := fun A ha ↦
    Submodule.mem_span_singleton.mpr (by obtain ⟨t, ht⟩ := h A ha; exact ⟨t, ht.symm⟩)
  have hne : S ^ 0 ≠ ⊤ := by
    rw [pow_zero, Submodule.one_eq_span]
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    intro ht
    have hn := finrank_span_singleton (K := F) (one_ne_zero (α := End F V))
    rw [ht, finrank_top, show finrank F (End F V) = _ from finrank_linearMap F F V V] at hn
    nlinarith
  have ht := finrank_lt_of_isUnit hy hu hN he hne
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  rw [pow_zero, Submodule.one_eq_span, finrank_span_singleton one_ne_zero, pow_one] at ht
  have hl := Submodule.finrank_mono hS
  rw [finrank_span_singleton hu.ne_zero] at hl
  omega

/-- A nonzero singular combination under failure of the bound. -/
theorem exists_nonzero_singular [IsAlgClosed F] (hb : B.val ∈ S) :
    ∃ A ∈ S, A ≠ 0 ∧ ¬IsUnit A := by
  obtain ⟨X, hx, hi⟩ := exists_independent_letter hd hN he hb B.isUnit
  obtain ⟨μ, _, hμ⟩ := exists_relative_eigenvalue hd hN he hk hfail hx
    (by simpa using hi 0) hb
  exact ⟨_, S.sub_mem hx (S.smul_mem μ hb), sub_ne_zero.mpr (hi μ), hμ⟩

/-- In particular even the units are traceless. -/
theorem trace_zero_of_failure [IsAlgClosed F] (hy : Y ∈ S) : trace F V Y = 0 := by
  by_cases hu : IsUnit Y
  · obtain ⟨X, hx, hx', hs⟩ := exists_nonzero_singular hd hN he hk hfail (B := hu.unit) hy
    obtain ⟨μ, hμ, h⟩ := exists_relative_eigenvalue hd hN he hk hfail hx hx' (B := hu.unit) hy
    have htx := (isNilpotent_trace_of_isNilpotent
      (nilpotent_of_failure hd hN he hk hfail hx hs)).eq_zero
    have ht := (isNilpotent_trace_of_isNilpotent
      (nilpotent_of_failure hd hN he hk hfail (S.sub_mem hx (S.smul_mem μ hy)) h)).eq_zero
    rw [map_sub, htx, zero_sub, neg_eq_zero, map_smul, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left hμ
  exact (isNilpotent_trace_of_isNilpotent (nilpotent_of_failure hd hN he hk hfail hy hu)).eq_zero

omit hfail in
/-- A single nonzero one-letter trace suffices, including when the
letter with nonzero trace is invertible. -/
theorem full_of_trace [IsAlgClosed F] (hy : Y ∈ S) (ht : trace F V Y ≠ 0) :
    S ^ k = ⊤ := by
  by_contra hf
  exact ht (trace_zero_of_failure hd hN he hk hf hy)

end MPSTensor.WordGrowth
