/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Observation
import QICLean.Kraus.Wielandt.Shitov.PrefixSpans
import Mathlib.Data.List.Shortlex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Assembling saturated heads in one degree

The last column quotient may be matched exactly on that degree. The
residual has earlier columns, so shortlex induction handles it. Applying
the projection once more to the residual prevents any contamination by
components of a different degree.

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

variable {ι : Type*} [LinearOrder ι] {A : ι → End F V} {w : List ι} {h : ℕ}
variable (r : Resolution (Submodule.span F (Set.range A)) m)
variable [WellFoundedLT ι]

private theorem projected_word (hs : ∀ i : Head A h, r.Saturated (headMap A i.val) n)
    (w : List ι) (hw : w.length = h) (Y : End F V) :
    r.proj (h + n) (wordEval A w * Y) ∈ Submodule.span F (Set.range A) ^ (h + n) := by
  let S := Submodule.span F (Set.range A)
  induction w using (List.Shortlex.wf (r := (· < · : ι → ι → Prop)) wellFounded_lt).induction
      generalizing Y with
  | h w ih =>
    have prev {T : End F V} (ht : range T ≤ earlierColumns A w) :
        r.proj (h + n) T ∈ S ^ (h + n) := by
      apply of_earlier (U := (S ^ (h + n)).comap (r.proj (h + n))) ht
      exact fun v hv hl ↦ ih v (List.Shortlex.of_lex hv hl) (hv.trans hw)
    by_cases hp : IsPersistentPrefix A w
    · have hw' : wordEval A w ∈ S ^ h := hw ▸ wordEval_mem_pow A w
      obtain ⟨B, hb, he⟩ := hs ⟨w, hw, hp⟩ (Submodule.mem_map_of_mem (mem_range_self (r.proj n) Y))
      have hm : wordEval A w * B ∈ S ^ (h + n) := by
        rw [pow_add]
        exact Submodule.mul_mem_mul hw' hb
      have hres : range (wordEval A w * r.proj n Y - wordEval A w * B) ≤
          earlierColumns A w := by
        rw [← Submodule.ker_mkQ (earlierColumns A w), range_le_ker_iff, comp_sub]
        exact sub_eq_zero.mpr he.symm
      have hr := prev hres
      rw [map_sub, r.fixed hm, ← r.shift hw', r.idempotent] at hr
      exact sub_add_cancel (r.proj (h + n) (wordEval A w * Y)) _ ▸
        (S ^ (h + n)).add_mem hr hm
    exact prev ((range_comp_le_range _ _).trans (not_not.mp hp))

/-- All head observations saturated at a common tail length give the full
degree at the sum of head and tail lengths. -/
theorem eq_of_heads (hs : ∀ i : Head A h, r.Saturated (headMap A i.val) n) :
    Submodule.span F (Set.range A) ^ (h + n) = range (r.proj (h + n)) := by
  let S := Submodule.span F (Set.range A)
  let U := (S ^ (h + n)).comap (r.proj (h + n))
  have hle : S ^ h * ⊤ ≤ U := by
    rw [show S ^ h = _ from (span_evalWords_eq_pow (F := F) A h).symm]
    apply Submodule.mul_le.mpr
    intro X hx Y _
    have hspan : Submodule.span F (wordEval A '' {w | w.length = h}) ≤
        U.comap ((LinearMap.mul F (End F V)).flip Y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact r.projected_word hs v hv Y
    exact hspan hx
  rw [r.pow_mul_top] at hle
  refine le_antisymm (r.le_range _) ?_
  rintro _ ⟨Y, rfl⟩
  exact hle Submodule.mem_top

end Resolution

end MPSTensor.WordGrowth.Graded
