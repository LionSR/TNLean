/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Binary
import TNLean.MPS.Transfer.Primitivity.Growth.Columns
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A singular product in a two-dimensional letter space

If the product of two independent-of-reference letters is a nonzero
multiple of the reference square, then a relative eigenvector and all
its reference iterates see only one-dimensional word spaces. A zero
product of independent letters leaves a proper kernel invariant.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular

variable {B : (End F V)ˣ} {v : V} {c : F} {D : ℕ}

section
omit [Module.Finite F V]

/-- The letters take a given input to multiples of a fixed output. -/
def Determined (S : Submodule F (End F V)) (B : (End F V)ˣ) (v : V) : Prop :=
  ∀ Z ∈ S, ∃ a : F, Z v = a • B.val v

/-- A relative eigenvector determines a single output direction. -/
theorem determined (hp : ∀ Z ∈ S, ∃ a b : F, Z = a • B.val + b • X)
    (h : ∃ a : F, X v = a • B.val v) : Determined S B v := by
  obtain ⟨t, ht⟩ := h
  intro Z hz
  obtain ⟨a, b, rfl⟩ := hp Z hz
  exact ⟨a + b * t, by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ht,
      smul_smul, add_smul]⟩

/-- A determined orbit is incompatible with a full power. -/
theorem no_orbit (hd : 2 ≤ finrank F V) (he : S ^ N = ⊤) (hn : v ≠ 0)
    (h : ∀ j : ℕ, Determined S B ((B.val ^ j) v)) : False := by
  have hall (j : ℕ) : ∀ Z ∈ S ^ j, ∃ a : F, Z v = a • (B.val ^ j) v := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, one_apply_eq_self, Submodule.one_eq_span]
      intro Z hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨a, rfl⟩
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp]
      intro Z hz
      refine Submodule.mul_induction_on hz
        (C := fun Z ↦ ∃ a : F, Z v = a • B.val ((B.val ^ j) v)) ?_ ?_
      · intro A ha C hc
        obtain ⟨a, heq⟩ := h j A ha
        obtain ⟨b, hq⟩ := ih C hc
        exact ⟨b * a, by rw [mul_apply_eq_comp, hq, map_smul, heq, smul_smul]⟩
      rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb, add_smul]⟩
  have ht : Submodule.span F {(B.val ^ N) v} = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hn
    obtain ⟨a, ha⟩ := hall N (f.smulRight w) (he.symm ▸ Submodule.mem_top)
    rw [smulRight_apply, hf, one_smul] at ha
    exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩
  have hl := finrank_span_le_card (R := F) ({(B.val ^ N) v} : Set V)
  rw [ht, finrank_top] at hl
  simp at hl
  omega

/-- A nonzero scalar product transports determined inputs. -/
theorem next (hp : ∀ Z ∈ S, ∃ a b : F, Z = a • B.val + b • X) (hy : Y ∈ S)
    (hc : c ≠ 0) (he : X * Y = c • (B.val * B.val)) (h : Determined S B v) :
    Determined S B (B.val v) := by
  obtain ⟨a, ha⟩ := h Y hy
  have hh := LinearMap.congr_fun he v
  rw [mul_apply_eq_comp, ha, map_smul, LinearMap.smul_apply, mul_apply_eq_comp] at hh
  apply determined hp
  by_cases hn : a = 0
  · rw [hn, zero_smul] at hh
    have hz := (smul_eq_zero.mp hh.symm).resolve_left hc
    have hv : B.val v = 0 := by
      calc
        B.val v = (B⁻¹).val (B.val (B.val v)) := by
          rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
        _ = 0 := by rw [hz, map_zero]
    exact ⟨0, by rw [hv, map_zero, zero_smul]⟩
  exact ⟨a⁻¹ * c, by rw [mul_smul, ← hh, inv_smul_smul₀ hn]⟩

end

/-- An independent zero product makes the kernel of its first factor
a nonzero proper invariant space. -/
theorem dependent_of_zero (hs : finrank F S = 2) (he : S ^ N = ⊤)
    (hx : X ∈ S) (hn : X ≠ 0) (hy : Y ∈ S) (hm : Y ≠ 0) (hz : X * Y = 0) :
    ∃ a : F, Y = a • X := by
  by_contra! hi
  have hk : ker X ≠ ⊥ := by
    intro h
    apply hm
    ext v
    change Y v = 0
    exact (show Y v ∈ (⊥ : Submodule F V) by
      rw [← h]
      exact mem_ker.mpr (LinearMap.congr_fun hz v))
  apply hn
  apply ker_eq_top.mp
  apply eq_top_of_invariant he hk
  intro Z hZ v hv
  obtain ⟨a, b, rfl⟩ := plane hs hx hn hy hi hZ
  apply mem_ker.mpr
  simp [map_smul, mem_ker.mp hv, ← mul_apply_eq_comp, hz]

/-- The factored relation has zero scalar term. -/
theorem zero_scalar [IsAlgClosed F] (h : Separated S B D N) (hx : X ∈ S)
    (hi : ∀ a : F, X ≠ a • B.val) (hy : Y ∈ S) (he : X * Y = c • (B.val * B.val)) :
    c = 0 := by
  have hd : 2 ≤ finrank F V := by rw [← h.dim]; have := h.pos; omega
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨μ, hm⟩ := End.exists_eigenvalue ((B⁻¹).val * X)
  obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
  have hp := fun Z (hz : Z ∈ S) ↦ plane (two h) h.letter B.isUnit.ne_zero hx hi hz
  have hh : X v = μ • B.val v := by
    have ha := congrArg B.val hv.apply_eq_smul
    rw [← mul_apply_eq_comp, Units.mul_inv_cancel_left, map_smul] at ha
    exact ha
  by_contra hc
  apply no_orbit (B := B) hd h.full hv.2
  intro j
  induction j with
  | zero => rw [pow_zero, one_apply_eq_self]; exact determined hp ⟨μ, hh⟩
  | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact next hp hy hc he ih

end MPSTensor.WordGrowth.Long
