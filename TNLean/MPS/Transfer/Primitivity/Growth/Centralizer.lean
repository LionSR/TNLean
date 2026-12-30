/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear
import TNLean.MPS.Transfer.Primitivity.Growth.RankPencil
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Dimension of the commutator space

Over an infinite field a `D`-dimensional operator commutes with at
least `D` independent operators. We give an elementary perturbation
proof without Jordan or rational canonical form. One can extend a
partial cyclic orbit while never decreasing the rank of the commutator
map. At a cyclic operator evaluation on a single vector already maps
the centralizer onto the whole space.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

/-- The Sylvester map `T ↦ XT - TY`. Its kernel for `Y=X` is the
centralizer of `X`. -/
def sylvester {E : Type*} [Ring E] [Algebra F E] (X Y : E) : End F E :=
  mulLeft F X - mulRight F Y

theorem sylvester_apply {E : Type*} [Ring E] [Algebra F E] (X Y T : E) :
    sylvester (F := F) X Y T = X * T - T * Y := rfl

private theorem perturb [Infinite F] (X Y : End F V) :
    ∃ t : F, t ≠ 0 ∧
      finrank F (range (sylvester (F := F) X X)) ≤
      finrank F (range (sylvester (F := F) (t • X - Y) (t • X - Y))) := by
  obtain ⟨t, ht⟩ :=
    ((finite_rank_drop (sylvester (F := F) X X) (sylvester (F := F) Y Y)).insert 0).exists_notMem
  have he : sylvester (F := F) (t • X - Y) (t • X - Y) =
      t • sylvester (F := F) X X - sylvester (F := F) Y Y := by
    apply LinearMap.ext
    intro Z
    change (t • X - Y) * Z - Z * (t • X - Y) =
      t • (X * Z - Z * X) - (Y * Z - Z * Y)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  refine ⟨t, fun h ↦ ht (.inl h), ?_⟩
  rw [he]
  exact le_of_not_gt (fun h ↦ ht (Set.mem_insert_of_mem _ h))

omit [Module.Finite F V] in
/-- An operator killing a subspace can be prescribed arbitrarily on a
single vector outside it. -/
theorem separate_vector (U : Submodule F V) {w : V} (hw : w ∉ U) (v : V) :
    ∃ Y : End F V, (∀ z ∈ U, Y z = 0) ∧ Y w = v := by
  have h : U.mkQ w ≠ 0 := by
    intro hz
    have := mem_ker.mpr hz
    rw [Submodule.ker_mkQ] at this
    exact hw this
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F h
  refine ⟨(f.comp U.mkQ).smulRight v, ?_, by change f (U.mkQ w) • v = v; rw [hf, one_smul]⟩
  intro z hz
  have hker : z ∈ ker U.mkQ := by rwa [Submodule.ker_mkQ]
  simp [mem_ker.mp hker]

/-- A partial orbit of length `n+1` forced by the action on its first `n`
dimensions. Enlarging the orbit can be done without losing commutator rank. -/
private theorem partial_orbit [Infinite F] (X : End F V) (v : V) (hv : v ≠ 0)
    (n : ℕ) (hn : n < finrank F V) :
    ∃ (A : End F V) (U : Submodule F V) (w : V), finrank F U = n ∧ w ∉ U ∧
      finrank F (range (sylvester (F := F) X X)) ≤
        finrank F (range (sylvester (F := F) A A)) ∧
      ∀ T : Submodule F V, v ∈ T → (∀ z ∈ U, z ∈ T → A z ∈ T) → U ≤ T ∧ w ∈ T := by
  induction n with
  | zero =>
    exact ⟨X, ⊥, v, finrank_bot F V, by simpa using hv, le_rfl, fun _ h _ ↦ ⟨bot_le, h⟩⟩
  | succ n ih =>
    obtain ⟨A, U, w, hu, hw, hr, hT⟩ := ih (by omega)
    let L := U ⊔ Submodule.span F {w}
    have hl : finrank F L = n + 1 := by
      rw [show L = _ from rfl, Submodule.finrank_sup_span_singleton hw, hu]
    have extend (B : End F V)
        (he : ∀ T : Submodule F V, ∀ z ∈ U, B z ∈ T → A z ∈ T) :
        ∀ T : Submodule F V, v ∈ T → (∀ z ∈ L, z ∈ T → B z ∈ T) → L ≤ T ∧ B w ∈ T := by
      intro T hvt hbt
      obtain ⟨huT, hwT⟩ := hT T hvt (fun z hz ht ↦
        he T z hz (hbt z (Submodule.mem_sup_left hz) ht))
      exact ⟨sup_le huT ((Submodule.span_singleton_le_iff_mem _ _).mpr hwT),
        hbt w (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)) hwT⟩
    by_cases h : A w ∉ L
    · exact ⟨A, L, A w, hl, h, hr, extend A (fun _ _ _ hz ↦ hz)⟩
    obtain ⟨u, hh⟩ := L.exists_of_finrank_lt (by omega)
    obtain ⟨Y, hY, hy⟩ := separate_vector U hw u
    obtain ⟨t, ht, hle⟩ := perturb A Y
    have hb : (t • A - Y) w ∉ L := by
      intro hh'
      have hlo : t • A w - u ∈ L := by rw [← hy]; exact hh'
      apply hh 1 one_ne_zero
      rw [one_smul]
      simpa using L.sub_mem (L.smul_mem t (not_not.mp h)) hlo
    refine ⟨_, L, _, hl, hb, hr.trans hle, extend _ ?_⟩
    intro T z hz htz
    apply (T.smul_mem_iff ht).mp
    change t • A z - Y z ∈ T at htz
    rwa [hY z hz, sub_zero] at htz

/-- The dimension of the centralizer is at least the dimension of the
underlying space. No eigenvalue or splitting hypothesis is needed. -/
theorem finrank_le_centralizer [Infinite F] (X : End F V) :
    finrank F V ≤ finrank F (ker (sylvester (F := F) X X)) := by
  by_cases hd : finrank F V = 0
  · omega
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨A, U, w, hu, hw, hr, hT⟩ := partial_orbit X v hv (finrank F V - 1) (by omega)
  let C := ker (sylvester (F := F) A A)
  let g : C →ₗ[F] V := (applyₗ v).comp C.subtype
  have him : (1 : End F V) ∈ C := mem_ker.mpr (by simp [sylvester_apply])
  have hfull := hT (range g) ⟨⟨1, him⟩, rfl⟩ (by
    rintro _ _ ⟨Z, rfl⟩
    have hz : A * Z.val = Z.val * A := sub_eq_zero.mp (mem_ker.mp Z.property)
    have hm : A * Z.val ∈ C :=
      mem_ker.mpr (by rw [sylvester_apply, mul_assoc A Z.val, ← hz, sub_self])
    exact ⟨⟨_, hm⟩, rfl⟩)
  have hle := Submodule.finrank_mono (sup_le hfull.1
    ((Submodule.span_singleton_le_iff_mem w _).mpr hfull.2))
  rw [Submodule.finrank_sup_span_singleton hw] at hle
  have hl : finrank F (range g) ≤ finrank F C := g.finrank_range_le
  have := (sylvester (F := F) X X).finrank_range_add_finrank_ker
  have := (sylvester (F := F) A A).finrank_range_add_finrank_ker
  dsimp [C] at hl
  omega

/-- At most `D(D-1)` linearly independent commutators with a fixed operator. -/
theorem finrank_commutator_le [Infinite F] (X : End F V) :
    finrank F (range (sylvester (F := F) X X)) ≤ finrank F V * (finrank F V - 1) := by
  have h := (sylvester (F := F) X X).finrank_range_add_finrank_ker
  rw [show finrank F (End F V) = _ from finrank_linearMap F F V V] at h
  rw [Nat.mul_sub, mul_one]
  have := finrank_le_centralizer X
  omega

end MPSTensor.WordGrowth
