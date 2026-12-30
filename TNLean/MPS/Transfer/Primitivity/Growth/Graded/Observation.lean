/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Resolution
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import QICLean.Kraus.Wielandt.Shitov.HeadQuotients
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Passing the cyclic projections through a head observation

Products whose columns lie in earlier heads form a right ideal generated
by words of a single length. This makes it stable under projection and
allows the exact same column quotients to be used in every degree.

Project result.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth.Graded

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {m n : ℕ} {S : Submodule F (End F V)}

namespace Resolution

/-- All maps of degree `n` can be matched on the observation `P` by
linear combinations of words of length exactly `n`. -/
def Saturated (r : Resolution S m) (P : V →ₗ[F] W) (n : ℕ) : Prop :=
  (range (r.proj n)).map (postcomp V P) ≤ (S ^ n).map (postcomp V P)

variable {ι : Type*} [LinearOrder ι] {A : ι → End F V} {w : List ι} {h : ℕ}
variable (r : Resolution (Submodule.span F (Set.range A)) m)

/-- Membership can be tested on right multiples of the earlier words. -/
theorem of_earlier {U : Submodule F (End F V)} {T : End F V}
    (ht : range T ≤ earlierColumns A w)
    (hp : ∀ v : List ι, v.length = w.length → v < w → ∀ Y : End F V, wordEval A v * Y ∈ U) :
    T ∈ U := by
  let I := {v : List ι // v.length = w.length ∧ v < w}
  have hm := (mem_iSup_range_postcomp_iff (fun v : I ↦ wordEval A v.val) T).mpr ht
  refine (show (⨆ v : I, range (postcomp V (wordEval A v.val))) ≤ U from ?_) hm
  refine iSup_le fun v ↦ ?_
  rintro _ ⟨Y, rfl⟩
  exact hp _ v.prop.1 v.prop.2 Y

private theorem preserve_ker {Y : End F V} (hy : (headMap A w).comp Y = 0) (n : ℕ) :
    (headMap A w).comp (r.proj n Y) = 0 := by
  let U := earlierColumns A w
  have hr : range (wordEval A w * Y) ≤ U := by
    rw [← Submodule.ker_mkQ U, range_le_ker_iff]
    exact hy
  have ht : r.proj (w.length + n) (wordEval A w * Y) ∈ ker (postcomp V U.mkQ) := by
    apply of_earlier (U := (ker (postcomp V U.mkQ)).comap (r.proj (w.length + n))) hr
    intro v hv hl Z
    change U.mkQ.comp (r.proj (w.length + n) (wordEval A v * Z)) = 0
    rw [← hv, r.shift (wordEval_mem_pow A v), End.mul_eq_comp, ← comp_assoc]
    rw [show U.mkQ.comp (wordEval A v) = 0 from earlierColumns_mkQ_comp_eval_eq_zero hv hl,
      zero_comp]
  rw [r.shift (wordEval_mem_pow A w)] at ht
  exact mem_ker.mp ht

/-- Projecting two indistinguishable inputs keeps them indistinguishable. -/
theorem observe {Y Z : End F V} (hy : (headMap A w).comp Y = (headMap A w).comp Z) (n : ℕ) :
    (headMap A w).comp (r.proj n Y) = (headMap A w).comp (r.proj n Z) := by
  have hh := r.preserve_ker (w := w) (Y := Y - Z) (by rw [comp_sub, hy, sub_self]) n
  rwa [map_sub, comp_sub, sub_eq_zero] at hh

private theorem lift_comp {P Q : V →ₗ[F] W} (h : range Q = range P) (Y : End F V) :
    ∃ Z : End F V, Q.comp Z = P.comp Y := by
  have he := mem_iSup_range_postcomp_iff (fun _ : Unit ↦ Q) (P.comp Y)
  simp only [iSup_const] at he
  exact he.mpr ((range_comp_le_range _ _).trans_eq h.symm)

/-- Saturation propagates back one step along a transition. -/
theorem back {Q : V →ₗ[F] Z} {X : End F V}
    (ht : Follows (headMap A w) X Q) (hx : X ∈ Submodule.span F (Set.range A))
    (hs : r.Saturated Q n) : r.Saturated (headMap A w) (n + 1) := by
  rintro _ ⟨_, ⟨Y, rfl⟩, rfl⟩
  obtain ⟨H, hh⟩ := lift_comp ht.1 Y
  have he := r.observe (w := w) (Y := X * H) (Z := Y) hh (n + 1)
  have hx' : X ∈ Submodule.span F (Set.range A) ^ 1 := by rwa [pow_one]
  rw [Nat.add_comm n, r.shift hx', Nat.add_comm 1] at he
  obtain ⟨B, hb, hq⟩ := hs (Submodule.mem_map_of_mem (mem_range_self (r.proj n) H))
  refine ⟨X * B, by rw [pow_succ']; exact Submodule.mul_mem_mul hx hb, ?_⟩
  refine Eq.trans ?_ he
  ext v
  have hk : B v - r.proj n H v ∈ ker Q := mem_ker.mpr
    (by rw [map_sub]; exact sub_eq_zero.mpr (LinearMap.congr_fun hq v))
  have hk' := mem_ker.mp (ht.2 hk)
  rw [map_sub, sub_eq_zero] at hk'
  exact hk'

end Resolution

end MPSTensor.WordGrowth.Graded
