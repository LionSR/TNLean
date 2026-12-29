/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Centralizer
import TNLean.MPS.Transfer.Primitivity.Growth.Generic
import TNLean.MPS.Transfer.Primitivity.Growth.MaxRank
import TNLean.MPS.Transfer.Primitivity.Growth.RankPencil
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Maximal commutator rank forces one-dimensional eigenspaces

Perturb an operator while fixing its kernel, to make the induced
operator on the quotient invertible. Maximality persists by rank
avoidance. Flanders' lemma applied to the space of commutator maps
then excludes two independent kernel vectors.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

/-- An operator with the largest possible commutator image. -/
def IsRegular (X : End F V) : Prop :=
  finrank F V * (finrank F V - 1) ≤ finrank F (range (sylvester (F := F) X X))

omit [Module.Finite F V] in
private def ad : End F V →ₗ[F] End F (End F V) where
  toFun X := sylvester (F := F) X X
  map_add' X Y := by
    ext Z z
    simp only [sylvester_apply, LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, map_add]
    abel
  map_smul' c X := by
    ext Z z
    simp only [sylvester_apply, RingHom.id_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, map_smul, smul_sub]

/-- At maximal rank the variation of the commutator map sends the
centralizer into the commutator image. -/
theorem IsRegular.variation [Infinite F] (hx : IsRegular X) (Y : End F V)
    {P : End F V} (hp : Commute X P) :
    Y * P - P * Y ∈ range (sylvester (F := F) X X) := by
  have hm : ∀ T ∈ range (ad (F := F) (V := V)), finrank F (range T) ≤
      finrank F (range (ad X)) := by
    rintro _ ⟨Z, rfl⟩
    exact (finrank_commutator_le Z).trans hx
  exact map_ker_le_range_of_max_rank (mem_range_self ad X) hm (mem_range_self ad Y)
    ⟨P, mem_ker.mpr (sub_eq_zero.mpr hp.eq), rfl⟩

private theorem split_kernel [Infinite F] (hx : IsRegular X) :
    ∃ Y : End F V, IsRegular Y ∧ ker X ≤ ker Y ∧ Disjoint (ker X) (range Y) := by
  let U := ker X
  obtain ⟨g, hg⟩ := U.mkQ.exists_rightInverse_of_surjective
    (range_eq_top.mpr U.mkQ_surjective)
  let P := g.comp U.mkQ
  let A := U.liftQ (U.mkQ.comp X) (ker_le_ker_comp X U.mkQ)
  obtain ⟨t, ht⟩ := ((finite_rank_drop_const (ad P) (ad X)).union
    (finite_not_isUnit isUnit_one A)).exists_notMem
  have hu : IsUnit (t • 1 - A) := not_not.mp fun h ↦ ht (.inr h)
  let Y := t • P - X
  have hy : IsRegular Y := by
    have he : ad Y = t • ad P - ad X := by unfold Y; rw [map_sub, map_smul]
    have hl : finrank F (range (ad X)) ≤ finrank F (range (t • ad P - ad X)) :=
      le_of_not_gt fun h ↦ ht (.inl h)
    rw [← he] at hl
    exact le_trans hx hl
  have hk : U ≤ ker Y := by
    intro v hv
    have hv' : U.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hv
    rw [mem_ker]
    change t • g (U.mkQ v) - X v = 0
    rw [hv', map_zero, smul_zero, mem_ker.mp hv, sub_zero]
  refine ⟨Y, hy, hk, Submodule.disjoint_def.mpr ?_⟩
  rintro _ hm ⟨v, rfl⟩
  have hz : (t • 1 - A) (U.mkQ v) = 0 := by
    have h : U.mkQ (Y v) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hm
    change U.mkQ (t • g (U.mkQ v) - X v) = 0 at h
    rw [map_sub, map_smul, ← comp_apply, hg, id_apply] at h
    exact h
  have hv := ((End.isUnit_iff _).mp hu).1 (hz.trans (map_zero _).symm)
  exact mem_ker.mp (hk ((Submodule.Quotient.mk_eq_zero U).mp hv))

/-- A maximal commutator image leaves room for at most one kernel vector. -/
theorem IsRegular.nullity [Infinite F] (hx : IsRegular X) :
    finrank F (ker X) ≤ 1 := by
  by_cases hn : ker X = ⊥
  · rw [hn, finrank_bot]; omega
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨A, ha, hk, hd⟩ := split_kernel hx
  have hn' : v ∉ range A := fun hm ↦ hv' (Submodule.disjoint_def.mp hd v hv hm)
  obtain ⟨P, hp, hpv⟩ := separate_vector _ hn' v
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hv'
  let R := f.smulRight v * P
  have hr : Commute A R := by
    change A * R = R * A
    ext z
    simp only [R, mul_apply_eq_comp, smulRight_apply, map_smul, mem_ker.mp (hk hv),
      smul_zero, hp (A z) (mem_range_self _ _), map_zero]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_span_singleton (K := F) hv').le
  intro w hw
  obtain ⟨Z, hz⟩ := ha.variation (f.smulRight w) hr
  have hzw := LinearMap.congr_fun hz v
  simp only [sylvester_apply, LinearMap.sub_apply, R, mul_apply_eq_comp,
    smulRight_apply, hpv, hf, one_smul, mem_ker.mp (hk hv), map_zero, sub_zero] at hzw
  exact Submodule.mem_span_singleton.mpr ⟨f (P w), (sub_eq_zero.mp
    (Submodule.disjoint_def.mp hd _ ((ker X).sub_mem hw ((ker X).smul_mem _ hv))
      ⟨Z v, hzw⟩)).symm⟩

/-- Every eigenspace has dimension at most one, over the ground field. -/
theorem IsRegular.geometric [Infinite F] (hx : IsRegular X) (μ : F) :
    finrank F (ker (X - μ • 1)) ≤ 1 := by
  apply IsRegular.nullity
  have he : sylvester (F := F) (X - μ • 1) (X - μ • 1) = sylvester (F := F) X X := by
    apply LinearMap.ext
    intro Z
    simp only [sylvester_apply, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
      one_mul, mul_one]
    abel
  unfold IsRegular
  rw [he]
  exact hx

end MPSTensor.WordGrowth.Regular
