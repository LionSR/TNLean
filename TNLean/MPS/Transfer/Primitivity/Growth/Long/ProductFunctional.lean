/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Increments
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Product functionals from consecutive codimension-one steps

For a fixed unit `B ∈ S`, the spaces `S^(j+1)/(S^j B)` admit left
multiplication by letters. Along a string of one-dimensional spaces
these maps are scalar. Pull back a nonzero terminal functional, choosing
coordinates only on the successive lines. This gives a product functional
which respects every linear relation on every subinterval of the string.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

section

variable {F E : Type*} [Field F] [Ring E] [Algebra F E] [Module.Finite F E]
  {S : Submodule F E} {B : Eˣ} {a n : ℕ}

/-- Linear functionals on successive powers, with one-letter transition
amplitudes. All the restricted functionals are nonzero. -/
structure ProductRule (S : Submodule F E) (a n : ℕ) (f g : ℕ → E →ₗ[F] F) : Prop where
  live : ∀ i ≤ n, ∃ Z ∈ S ^ (a + i + 1), f i Z ≠ 0
  letter : ∀ i < n, ∃ Y ∈ S, g i Y ≠ 0
  step : ∀ i < n, ∀ Y ∈ S, ∀ Z ∈ S ^ (a + i + 1), f (i + 1) (Y * Z) = g i Y * f i Z

private def Detects (S : Submodule F E) (B : Eˣ) (n : ℕ) (f : E →ₗ[F] F) : Prop :=
  (∃ Z ∈ S ^ (n + 1), f Z ≠ 0) ∧ ∀ W ∈ S ^ n, f (W * B.val) = 0

omit [Module.Finite F E] in
private theorem right_dimension (T : Submodule F E) (B : Eˣ) :
    finrank F (T.map (mulRight F B.val)) = finrank F T := by
  have h := finrank_range_of_inj (f := (mulRight F B.val).comp T.subtype)
    (fun _ _ h ↦ Subtype.ext (B.isUnit.mul_right_cancel h))
  rwa [range_comp, Submodule.range_subtype] at h

private theorem terminal (B : Eˣ)
    (hs : finrank F (S ^ n : Submodule F E) < finrank F (S ^ (n + 1) : Submodule F E)) :
    ∃ f, Detects S B n f := by
  have hn : ¬ S ^ (n + 1) ≤ (S ^ n).map (mulRight F B.val) := by
    intro he
    exact hs.not_ge ((Submodule.finrank_mono he).trans (right_dimension _ B).le)
  obtain ⟨Z, hz, hne⟩ := Set.not_subset.mp hn
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hne
  exact ⟨f, ⟨Z, hz, hf⟩, fun W hw ↦ mem_ker.mp (hk ⟨W, hw, rfl⟩)⟩

private theorem pull (hb : B.val ∈ S) {φ : E →ₗ[F] F} (hφ : Detects S B (n + 1) φ)
    (he : finrank F (S ^ (n + 1) : Submodule F E) = finrank F (S ^ n : Submodule F E) + 1) :
    ∃ f g : E →ₗ[F] F, Detects S B n f ∧ (∃ Y ∈ S, g Y ≠ 0) ∧
      ∀ Y ∈ S, ∀ Z ∈ S ^ (n + 1), φ (Y * Z) = g Y * f Z := by
  obtain ⟨A, ha, X, hx, hax⟩ : ∃ A ∈ S, ∃ X ∈ S ^ (n + 1), φ (A * X) ≠ 0 := by
    by_contra! hc
    obtain ⟨Z, hz, hn⟩ := hφ.1
    rw [pow_succ'] at hz
    exact hn (Submodule.mul_induction_on hz (C := fun Z ↦ φ Z = 0) hc
      (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]))
  let T := (S ^ n).map (mulRight F B.val)
  have hz (Y : E) (hy : Y ∈ S) (W : E) (hw : W ∈ T) : φ (Y * W) = 0 := by
    obtain ⟨Z, hZ, rfl⟩ := hw
    rw [mulRight_apply, ← mul_assoc]
    exact hφ.2 _ (by rw [pow_succ']; exact Submodule.mul_mem_mul hy hZ)
  have hxt : X ∉ T := fun h ↦ hax (hz A ha X h)
  have span : T ⊔ Submodule.span F {X} = S ^ (n + 1) := by
    have hl : T ≤ S ^ (n + 1) := by
      rw [pow_succ]
      rintro _ ⟨W, hw, rfl⟩
      exact Submodule.mul_mem_mul hw hb
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le hl ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
    rw [Submodule.finrank_sup_span_singleton hxt, he, right_dimension _ B]
  let g := (φ (A * X))⁻¹ • φ.comp (mulRight F X)
  have hg (Y : E) : g Y = (φ (A * X))⁻¹ * φ (Y * X) := rfl
  refine ⟨φ.comp (mulLeft F A), g, ⟨⟨X, hx, hax⟩, fun W hw ↦ hz A ha _ ⟨W, hw, rfl⟩⟩,
    ⟨A, ha, by rw [hg, inv_mul_cancel₀ hax]; exact one_ne_zero⟩, ?_⟩
  intro Y hy Z hZ
  obtain ⟨W, hw, _, hU, rfl⟩ := Submodule.mem_sup.mp (span.ge hZ)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hU
  simp only [comp_apply, mulLeft_apply, mul_add, mul_smul_comm, map_add, map_smul, hz Y hy W hw,
    hz A ha W hw, zero_add, smul_eq_mul, hg]
  field_simp

private theorem pull_all (hb : B.val ∈ S) {φ : E →ₗ[F] F} (hφ : Detects S B (a + n) φ)
    (he : ∀ j < n, finrank F (S ^ (a + j + 1) : Submodule F E) =
      finrank F (S ^ (a + j) : Submodule F E) + 1) :
    ∃ f g, ProductRule S a n f g ∧ f n = φ := by
  induction n generalizing φ with
  | zero =>
    refine ⟨fun _ ↦ φ, 0, ⟨fun i hi ↦ ?_, fun i hi ↦ by omega, fun i hi ↦ by omega⟩, rfl⟩
    obtain rfl : i = 0 := by omega
    exact hφ.1
  | succ n ih =>
    obtain ⟨ψ, γ, hψ, hγ, hstep⟩ := pull hb hφ (he n (Nat.lt_succ_self _))
    obtain ⟨f, g, h, rfl⟩ := ih hψ (fun j hj ↦ he j (by omega))
    refine ⟨fun i ↦ if i ≤ n then f i else φ, fun i ↦ if i < n then g i else γ,
      ⟨?_, ?_, ?_⟩, by simp⟩
    · intro i hi
      by_cases hle : i ≤ n
      · simpa only [ite_eq_left hle] using h.live i hle
      · obtain rfl : i = n + 1 := by omega
        simpa only [ite_eq_right hle] using hφ.1
    · intro i hi
      by_cases hlt : i < n
      · simpa only [ite_eq_left hlt] using h.letter i hlt
      · simpa only [ite_eq_right hlt] using hγ
    · intro i hi Y hy Z hz
      have hle : i ≤ n := by omega
      rw [ite_eq_left hle]
      rcases hle.eq_or_lt with rfl | hlt
      · rw [ite_eq_right (by omega : ¬ i + 1 ≤ i), ite_eq_right (lt_irrefl i)]
        exact hstep Y hy Z hz
      rw [ite_eq_left hlt, ite_eq_left (show i + 1 ≤ n from hlt)]
      exact h.step i hlt Y hy Z hz

/-- A product of nonzero letter functionals descends to the algebra on every
subinterval of consecutive one-dimensional increments. -/
theorem product_rule (hb : B.val ∈ S)
    (he : ∀ j < n, finrank F (S ^ (a + j + 1) : Submodule F E) =
      finrank F (S ^ (a + j) : Submodule F E) + 1)
    (hs : finrank F (S ^ (a + n) : Submodule F E) <
      finrank F (S ^ (a + n + 1) : Submodule F E)) :
    ∃ f g, ProductRule S a n f g := by
  obtain ⟨φ, hφ⟩ := terminal B hs
  obtain ⟨f, g, h, _⟩ := pull_all hb hφ he
  exact ⟨f, g, h⟩

end

end MPSTensor.WordGrowth.Long
