/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Projections
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Packing three independent copies of the opposite factor

If `T` contains three orthogonal projections, and multiplying any
nonzero element of `U` by each projection is nonzero, the three
projected copies of `U` are independent. We apply this in both
directions to an algebra and its commutant.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {L U : Submodule F (End F V)} {A : Subalgebra F (End F V)}

/-- Multiplication by the three projections packs three copies of
the opposite space into the endomorphisms. -/
theorem Split.triple_le (p : Split T)
    (hm : ∀ i, ∀ X ∈ U, X ≠ 0 → p.p i * X ≠ 0) :
    3 * finrank F U ≤ finrank F (End F V) := by
  let f : (Fin 3 → U) →ₗ[F] End F V :=
    lsum F (fun _ : Fin 3 ↦ U) F (fun i ↦ (mulLeft F (p.p i)).comp U.subtype)
  have hf : Function.Injective f := by
    apply ker_eq_bot.mp
    refine ker_eq_bot'.mpr fun x hx ↦ ?_
    have hs : (∑ i, p.p i * (x i).val) = 0 := by
      simpa only [f, lsum_apply, LinearMap.sum_apply, comp_apply, mulLeft_apply,
        Submodule.subtype_apply, proj_apply] using hx
    funext i
    apply Subtype.ext
    by_contra hn
    apply hm i _ (x i).property hn
    have hh := congrArg (p.p i * ·) hs
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ← mul_assoc,
      p.idem, mul_zero] at hh
    · exact hh
    intro j _ hji
    rw [← mul_assoc, p.orth i j hji.symm, zero_mul]
  have he := Submodule.finrank_le (range f)
  rw [finrank_range_of_inj hf, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at he
  exact he

/-- If both sides contain three complementary projections their
combined dimension is at most two thirds of the ambient dimension. -/
theorem capacity [CharZero F] [IsAlgClosed F] (he : L ^ N = ⊤)
    (hl : L ≤ lieNormalizer A.toSubmodule) (p : Split A.toSubmodule)
    (q : Split (commutant A).toSubmodule) :
    3 * (finrank F A.toSubmodule + finrank F (commutant A).toSubmodule) ≤
      2 * (finrank F V * finrank F V) := by
  have hc := p.triple_le (U := (commutant A).toSubmodule) fun i _ hx hn ↦
    mul_nonzero he hl (p.mem i) hx (p.ne i) hn
  have ha := q.triple_le (U := A.toSubmodule) fun i _ hx hn ↦ by
    rw [← swap (A := A) hx (q.mem i)]
    exact mul_nonzero he hl hx (q.mem i) hn (q.ne i)
  rw [← finrank_linearMap F F V V]
  change _ ≤ 2 * finrank F (End F V)
  omega

end MPSTensor.WordGrowth.Corners
