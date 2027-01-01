/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.SixTips
public import TNLean.PEPS.Approximation.TorusHorizontal.TwoFamilies
import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Information bounds across the horizontal cuts

The retained band costs two contact estimates per cell. Reinserting
the two missing pieces in that cell costs at most two more. Narrowing
to two flat separated bands retains the first bound.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {D ε J Δ C : ℝ} {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)}
  {u : EuclideanSpace ℂ (TorusVertex m n → Fin q)}

variable {I : Type} (σ : Cells m h I) (Y : Rows n h)

/-- Each missing piece has bounded information with the entire
exterior of its insertion support. -/
theorem ContactBound.missing (hi : ContactBound u 6 b h C) (hw : 16 * h + 8 * b ≤ min m n)
    (p : Bool × I) :
    regionMutualInformation u (gap h (slab σ Y p)) (slab σ Y p).sitesᶜ ≤ C :=
  hi ((Nat.add_le_add_right (σ.upper p.2) _).trans hw) (gap_marked rfl) le_rfl

variable [Fintype I]

/-- Horizontal information between the two retained parts of
the torus, with a cost proportional to the number of cells. -/
theorem ContactBound.retained (hi : ContactBound u 6 b h C) (hu : ‖u‖ = 1)
    (hw : 16 * h + 8 * b ≤ min m n) :
    regionMutualInformation u (inside σ Y) (outside σ Y) ≤ 2 * Fintype.card I * C := by
  refine hi.two_families hu (TorusHorizontal.two_families σ Y) (retained_disjoint σ Y)
    (slices_disjoint σ Y)
    (shields_disjoint σ Y) (separate_families σ Y) ?_ ?_
  · intro i
    exact ⟨(Nat.add_le_add_right (σ.upper i) _).trans hw, interior_marked, outside_slice⟩
  · intro i
    exact ⟨show 4 * h + 8 * b ≤ min m n by omega, wedge_marked rfl, shield_inside⟩

theorem middle_outside {x : TorusVertex m n} (h₁ : Y.len + h ≤ (x.2 - Y.start).val)
    (h₂ : (x.2 - Y.start).val + h < n) : x ∈ outside σ Y := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (fun hx ↦ ?_), ?_⟩
  · have := mem_rows.mp hx
    omega
  intro he
  obtain ⟨⟨c, j⟩, -, hx⟩ := Finset.mem_biUnion.mp he
  have hd : depth h (σ.len j) (x.1 - σ.start j).val ≤ h := min_le_left _ _
  obtain ⟨-, ht⟩ := gap_at_cut.mp hx
  cases c
  · change (x.2 - Y.start).val < _ ∨ n ≤ (x.2 - Y.start).val + _ at ht
    omega
  · change (x.2 - (Y.start + ↑Y.len)).val < _ ∨
      n ≤ (x.2 - (Y.start + ↑Y.len)).val + _ at ht
    rw [advance (by omega : Y.len ≤ (x.2 - Y.start).val)] at ht
    omega

include σ in
/-- The same estimate applies to arbitrary tests in the separated
flat bands. Neither test has to fit inside any single matched strip. -/
theorem ContactBound.flat (hi : ContactBound u 6 b h C) (hu : ‖u‖ = 1)
    (hw : 16 * h + 8 * b ≤ min m n) {A E : Finset (TorusVertex m n)}
    (hA : ∀ x ∈ A, h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < Y.len)
    (hE : ∀ x ∈ E, Y.len + h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < n) :
    regionMutualInformation u A E ≤ 2 * Fintype.card I * C := by
  have ha : A ⊆ inside σ Y := fun x hx ↦ middle_inside (hA x hx).1 (hA x hx).2
  have he : E ⊆ outside σ Y := fun x hx ↦ middle_outside σ Y (hE x hx).1 (hE x hx).2
  exact (regionMutualInformation_mono_left (Qudits _ q) u _ _ _ ha
    ((retained_disjoint σ Y).mono_right he)).trans
      ((regionMutualInformation_mono_right (Qudits _ q) u he (retained_disjoint σ Y)).trans
        (hi.retained σ Y hu hw))

end TNLean.PEPS.TorusHorizontal
