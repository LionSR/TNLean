/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryStack
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Physical sections of a separator on a chosen set of columns

A right inverse need only recover the physical coordinates seen by the
separator. This avoids imposing artificial restrictions on invisible
virtual rows. We give a linear test and a finite dual obstruction.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {L E R H α a c γ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Virtual right rows, including the physical spectator. -/
abbrev Row (E R γ : Type*) := E → R → γ → ℂ

/-- Set all unselected columns to zero. -/
def select (f : γ → Bool) : End ℂ (Row E R γ) where
  toFun w e r j := if f j then w e r j else 0
  map_add' x y := by funext e r j; cases h : f j <;> simp [h]
  map_smul' z x := by funext e r j; cases h : f j <;> simp [h]

variable (M : (L → E → R → ℂ) →ₗ[ℂ] H) (C : c → R → γ → ℂ)

/-- Physical output at one spectator label. -/
def output (j : γ) : (L → Row E R γ) →ₗ[ℂ] H where
  toFun x := M (fun l e r ↦ x l e r j)
  map_add' x y := M.map_add (fun l e r ↦ x l e r j) (fun l e r ↦ y l e r j)
  map_smul' z x := M.map_smul z (fun l e r ↦ x l e r j)

/-- Row operators with range in the right constraint and preserving the
physical kernel. Idempotence is not required. -/
def intoRight : Submodule ℂ (End ℂ (Row E R γ)) where
  carrier := {T | (∀ w, T w ∈ rightSpace C) ∧ PreservesRows (spectatorKernel γ M) T}
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _⟩
  add_mem' {_ _} ht hs := ⟨fun w ↦ Submodule.add_mem _ (ht.1 w) (hs.1 w),
    fun x hx ↦ Submodule.add_mem _ (ht.2 x hx) (hs.2 x hx)⟩
  smul_mem' z _ ht := ⟨fun w ↦ Submodule.smul_mem _ z (ht.1 w),
    fun x hx ↦ Submodule.smul_mem _ z (ht.2 x hx)⟩

/-- Recover the physical values of right-constrained rows on a flag of
columns using only the values on that flag. This is linear feasibility. -/
def HasSection (f : γ → Bool) : Prop :=
  ∃ T ∈ intoRight M C, ∀ x : L → Row E R γ, (∀ l, x l ∈ rightSpace C) →
    ∀ j, f j = true → output M j (T ∘ select f ∘ x) = output M j x

lemma output_select (f : γ → Bool) (x : L → Row E R γ) (j : γ) :
    output M j (select f ∘ x) = if f j then output M j x else 0 := by
  change M (fun l e r ↦ if f j then x l e r j else 0) = _
  split
  · rfl
  · exact map_zero _

lemma intoRight.congr {T : End ℂ (Row E R γ)} (ht : T ∈ intoRight M C)
    {x y : L → Row E R γ} (h : ∀ j, output M j x = output M j y) (j : γ) :
    output M j (T ∘ x) = output M j (T ∘ y) := by
  have hx : x - y ∈ spectatorKernel γ M := fun i ↦
    (map_sub (output M i) x y).trans (sub_eq_zero.mpr (h i))
  have he : T ∘ (x - y) = T ∘ x - T ∘ y := funext fun _ ↦ T.map_sub _ _
  have hxy := ht.2 _ hx
  rw [he] at hxy
  exact sub_eq_zero.mp ((map_sub (output M j) _ _).symm.trans (hxy j))

private lemma section_joint {f : γ → Bool} (hu : HasSection M C (fun _ ↦ true))
    (ht : HasSection M C f) :
    ∃ P : End ℂ (Row E R γ), (∀ z, P z ∈ rightSpace C) ∧
      ∀ x y : L → Row E R γ, (∀ l, y l ∈ rightSpace C) →
        (∀ j, f j = true → output M j x = output M j y) →
        ∀ j, (f j = true ∨ ∀ k, output M k x = output M k y) →
          output M j (P ∘ x) = output M j x := by
  obtain ⟨U, hu, hu'⟩ := hu
  obtain ⟨T, ht, ht'⟩ := ht
  let V := T.comp (select f)
  let P := U - V.comp U + V
  have he (x : L → Row E R γ) : P ∘ x = U ∘ x - V ∘ U ∘ x + V ∘ x := rfl
  have hv (x y : L → Row E R γ) (h : ∀ j, f j = true → output M j x = output M j y) (j) :
      output M j (V ∘ x) = output M j (V ∘ y) := by
    apply intoRight.congr M C ht (x := select f ∘ x) (y := select f ∘ y)
    intro i
    rw [output_select, output_select]
    split
    · exact h _ ‹_›
    · rfl
  refine ⟨P, fun z ↦ (rightSpace C).add_mem
    ((rightSpace C).sub_mem (hu.1 z) (ht.1 _)) (ht.1 _), fun x y hy h j hj ↦ ?_⟩
  rw [he, map_add, map_sub, hv x y h]
  rcases hj with hj | hall
  · have hx : output M j (V ∘ U ∘ x) = output M j (U ∘ x) :=
      ht' _ (fun l ↦ hu.1 (x l)) j hj
    rw [hx, sub_self, zero_add, h j hj]
    exact ht' _ hy j hj
  · have hU (i) : output M i (U ∘ x) = output M i y := by
      rw [intoRight.congr M C hu hall]
      exact hu' _ hy i rfl
    rw [hv (U ∘ x) y (fun i _ ↦ hU i), sub_add_cancel, hU j, hall j]

/-- A section on the full space and a section on a single flag suffice
for every left exterior and every binary deletion with this right flag. -/
theorem gluesThrough_of_sections [Finite α] [Finite L]
    (A : a → α → L → ℂ) (p : α → ℕ) (q : γ → ℕ) (hq : ∀ j, q j ≤ 1)
    (hu : HasSection M C (fun _ ↦ true))
    (ht : HasSection M C (fun j ↦ q j == 0)) :
    GluesThrough M C A p q 1 := by
  obtain ⟨P, hr, hp⟩ := section_joint M C hu ht
  refine le_antisymm (le_inf
    (Submodule.map_mono (Submodule.map_mono (both_le_left A C)))
    (Submodule.map_mono (Submodule.map_mono (both_le_right A C)))) ?_
  rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨y, hy, rfl⟩, he⟩
  refine ⟨_, Submodule.mem_map_of_mem (act_mem_both C A P hr hx), ?_⟩
  ext ⟨i, j⟩
  change (if p i + q j ≤ 1 then output M j (P ∘ x i) else 0) =
    if p i + q j ≤ 1 then output M j (x i) else 0
  split
  · rename_i hj
    have h (k) (hk : p i + q k ≤ 1) : output M k (x i) = output M k (y i) := by
      have he' : (if p i + q k ≤ 1 then output M k (y i) else 0) =
          if p i + q k ≤ 1 then output M k (x i) else 0 :=
        congrArg (fun w ↦ w (i, k)) he
      rw [ite_eq_left hk, ite_eq_left hk] at he'
      exact he'.symm
    refine hp _ (y i) ((mem_right_iff C).mp hy i) (fun k hk ↦ h _ ?_) j ?_
    · have := beq_iff_eq.mp hk
      omega
    · by_cases hqj : q j = 0
      · exact .inl (beq_iff_eq.mpr hqj)
      exact .inr fun k ↦ h k (by have := hq k; omega)
  · rfl

/-- The full family of physical sections implies a strict uniform angle. -/
theorem robust_of_sections [Finite L] [Finite E] [Finite R] [FiniteDimensional ℂ H]
    (hs : ∀ n g : ℕ, ∀ (D : Fin n → R → Fin g → ℂ) (f : Fin g → Bool), HasSection M D f) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε :=
  (robust_iff_binary M).mpr fun _ _ _ _ C A p q _ hq ↦
    gluesThrough_of_sections M C A p q hq (hs _ _ _ _) (hs _ _ _ _)

/-- A dual failure certificate. A finite family of right-constrained rows
and physical readouts separates the identity from all attempted sections. -/
structure Obstruction (f : γ → Bool) where
  /-- Number of readouts. -/
  n : ℕ
  /-- Right-constrained input rows. -/
  x : Fin n → L → Row E R γ
  /-- Selected spectator coordinates. -/
  q : Fin n → γ
  /-- Physical readouts, including the separating coefficients. -/
  φ : Fin n → Dual ℂ H
  /-- Each input satisfies the exterior constraint. -/
  mem : ∀ i l, x i l ∈ rightSpace C
  /-- Every readout belongs to the flag. -/
  retained : ∀ i, f (q i) = true
  /-- The identity has nonzero score. -/
  normalized : ∑ i, φ i (output M (q i) (x i)) = 1
  /-- Every attempted section has zero score. -/
  vanishes : ∀ T ∈ intoRight M C, ∑ i, φ i (output M (q i) (T ∘ select f ∘ x i)) = 0

lemma Obstruction.not_section {f : γ → Bool} (w : Obstruction M C f) :
    ¬HasSection M C f := by
  rintro ⟨T, ht, hs⟩
  have h := w.vanishes T ht
  rw [sum_congr rfl (fun i _ ↦ congrArg (w.φ i) (hs _ (w.mem i) _ (w.retained i))),
    w.normalized] at h
  exact one_ne_zero h

private def constrained (D : c → R → γ → ℂ) :
    (L → rightSpace (E := E) D) →ₗ[ℂ] (L → Row E R γ) :=
  (rightSpace D).subtype.compLeft L

/-- Existence of finite separating readouts is equivalent to failure of
a physical section. The readout count is bounded by the number of
selected columns times the dimension of the constrained inputs. -/
theorem obstruction_iff [Finite L] [Finite E] [Finite R] [Finite γ]
    (f : γ → Bool) :
    (∃ w : Obstruction M C f, w.n ≤ Nat.card {j // f j = true} *
      finrank ℂ (L → rightSpace (E := E) C)) ↔ ¬HasSection M C f := by
  classical
  refine ⟨fun ⟨w, _⟩ ↦ w.not_section M C, fun h ↦ ?_⟩
  let := Fintype.ofFinite γ
  let d := finrank ℂ (L → rightSpace (E := E) C)
  let n := Fintype.card {j // f j = true} * d
  let b := finBasis ℂ (L → rightSpace (E := E) C)
  let e : Fin n ≃ {j // f j = true} × Fin d :=
    (Fintype.equivFinOfCardEq (by simp [n])).symm
  let x (i : Fin n) := constrained C (b (e i).2)
  let q (i : Fin n) := (e i).1.val
  let target (i : Fin n) := output M (q i) (x i)
  let m : (intoRight M C) →ₗ[ℂ] (Fin n → H) :=
    { toFun T i := output M (q i) (T.val ∘ select f ∘ x i)
      map_add' S T := funext fun i ↦ (output M (q i)).map_add
        (S.val ∘ select f ∘ x i) (T.val ∘ select f ∘ x i)
      map_smul' z T := funext fun i ↦ (output M (q i)).map_smul z
        (T.val ∘ select f ∘ x i) }
  have hn : target ∉ m.range := by
    rintro ⟨T, ht⟩
    apply h
    refine ⟨T.val, T.property, fun y hy j hj ↦ ?_⟩
    have he : (output M j).comp (((T.val.comp (select f)).compLeft L).comp
        (constrained C)) = (output M j).comp (constrained C) := by
      apply b.ext
      intro i
      have h' := congrFun ht (e.symm (⟨j, hj⟩, i))
      dsimp only [m, target, x, q, LinearMap.coe_mk, AddHom.coe_mk] at h'
      rw [e.apply_symm_apply] at h'
      exact h'
    exact LinearMap.congr_fun he (fun l ↦ ⟨y l, hy l⟩)
  obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let φ (i : Fin n) := (g target)⁻¹ • g.comp (LinearMap.single ℂ (fun _ : Fin n ↦ H) i)
  have hd (z : Fin n → H) : ∑ i, φ i (z i) = (g target)⁻¹ * g z := by
    simp only [φ, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.single_apply,
      smul_eq_mul, ← mul_sum, ← map_sum, univ_sum_single]
  refine ⟨⟨n, x, q, φ, fun i l ↦ (b (e i).2 l).property, fun i ↦ (e i).1.property,
    (hd target).trans (inv_mul_cancel₀ hg), fun T hT ↦ ?_⟩, ?_⟩
  · have hv : g (m ⟨T, hT⟩) = 0 := hk (LinearMap.mem_range_self _ _)
    exact (hd (m ⟨T, hT⟩)).trans (by rw [hv, mul_zero])
  · rw [Nat.card_eq_fintype_card]

lemma select_preserves (f : γ → Bool) :
    PreservesRows (spectatorKernel γ M) (select f) := by
  intro x hx i
  change output M i (select f ∘ x) = 0
  rw [output_select]
  split
  · exact hx i
  · rfl

/-- After deleting right columns, the section on a flag only needs
the section on the corresponding smaller flag of the original tensor. -/
theorem HasSection.cut (q : γ → ℕ) (f : γ → Bool)
    (h : HasSection M C (fun j ↦ (q j == 0) && f j)) :
    HasSection M (scaleRight q 0 C) f := by
  let g := fun j ↦ q j == 0
  let F : End ℂ (Row E R γ) := select g
  have hr : (rightSpace C).map F = rightSpace (scaleRight q 0 C) := by
    simp only [rightSpace, Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span ℂ)
    apply congrArg Set.range
    funext ⟨j, t⟩ e r i
    change (if q i == 0 then t e * C j r i else 0) = t e * (0 ^ q i * C j r i)
    by_cases hq : q i = 0
    · simp [hq]
    · simp [hq, zero_pow hq]
  obtain ⟨T, ht, he⟩ := h
  refine ⟨F.comp T, ⟨fun w ↦ ?_, fun x hx ↦
    select_preserves M g _ (ht.2 _ hx)⟩, fun x hx j hj ↦ ?_⟩
  · rw [← hr]
    exact Submodule.mem_map_of_mem (ht.1 w)
  · rw [← hr] at hx
    choose y hy hz using fun l ↦ (show ∃ w ∈ rightSpace C, F w = x l from hx l)
    have hx' : x = F ∘ y := (funext hz).symm
    rw [hx']
    change output M j (select g ∘ T ∘ select f ∘ F ∘ y) = output M j (select g ∘ y)
    rw [output_select, output_select]
    split
    · rename_i hg
      have hfg : select f ∘ F ∘ y = select (fun i ↦ (q i == 0) && f i) ∘ y := by
        funext l e r i
        by_cases hi : q i = 0 <;> simp [F, select, g, hi]
      rw [hfg]
      exact he _ hy _ (Bool.and_eq_true_iff.mpr ⟨hg, hj⟩)
    · rfl

section Characterization

variable [Finite L] [Finite E] [Finite R] [FiniteDimensional ℂ H]

/-- Recovering the physical columns from any given flag is necessary
for a strict uniform angle, including when the separator is singular. -/
theorem hasSection_of_robust [Finite γ] (f : γ → Bool)
    (h : ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) : HasSection M C f := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite γ
  let D := canonical M
  let q := fun j ↦ if f j then 0 else 1
  have hq (j) : q j ≤ 1 := by unfold q; split <;> decide
  obtain ⟨n, A, p, _, _, hp⟩ := D.flag_test_iff (canonical_normalized M) C q hq
  obtain ⟨T, ht, _, hg, hk⟩ :=
    hp.mp (D.gluesThrough_of_average ((robust_iff M).mp h) C A p q 1)
  let P := D.project γ
  obtain ⟨s, hs, hy⟩ := adapted_section (D.project_onto γ) (rightSpace C)
  rw [D.project_image] at hy
  let U := s.comp (T.comp P)
  have hm (x : L → Row E R γ) (j : γ) :
      output M j x = columns γ D.m (P ∘ x) j := (D.eval (fun l e r ↦ x l e r j)).symm
  have he (x : L → Row E R γ) : P ∘ U ∘ x = T ∘ P ∘ x :=
    funext fun l ↦ hs _
  refine ⟨U, ⟨fun z ↦ hy _ (ht _), fun x hx j ↦ ?_⟩, fun x hx j hj ↦ ?_⟩
  · have hz : columns γ D.m (P ∘ x) = 0 := by
      ext i
      rw [← hm]
      exact hx i
    change output M j (U ∘ x) = 0
    rw [hm, he, hk (P ∘ x) hz]
    rfl
  · rw [hm, hm, he]
    have hc (l i) (hi : q i = 0) : P (select f (x l)) i = P (x l) i := by
      have hi' : f i = true := by
        unfold q at hi
        split at hi
        · assumption
        · contradiction
      change D.π (fun e r ↦ if f i then x l e r i else 0) = _
      simp only [hi', ↓reduceIte]
      rfl
    have hh (l) : T (P (select f (x l))) j = P (x l) j := by
      have hz : P (x l) ∈ effective D.π C := by
        rw [← D.project_image]
        exact Submodule.mem_map_of_mem (hx l)
      have hj' : q j = 0 := by simp [q, hj]
      exact (hg _ _ hz (hc l) j hj').trans (hc l j hj')
    exact congrArg D.m (funext hh)

/-- Quantifying the physical section test over right attachments is
equivalent to a uniform strict bound over both attachments. -/
theorem robust_iff_sections :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      ∀ n g : ℕ, ∀ (C : Fin n → R → Fin g → ℂ) (f : Fin g → Bool), HasSection M C f :=
  ⟨fun h _ _ C f ↦ hasSection_of_robust M C f h, robust_of_sections M⟩

/-- **Three nested flags of a single attachment.** The whole flag, an
intermediate one, and a subflag suffice to decide two-sided robustness. -/
theorem Reduction.section_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Fintype L] [DecidableEq L] (D : Reduction M V)
    (hn : D.Normalized) :
    ∃ (k : ℕ) (C : Fin k → R → Fin D.rightSize → ℂ) (f g : Fin D.rightSize → Bool),
      k ≤ finrank ℂ (R → Fin D.rightSize → ℂ) ∧
      ((HasSection M C (fun _ ↦ true) ∧ HasSection M C f ∧
        HasSection M C (fun j ↦ f j && g j)) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) := by
  obtain ⟨k, C, q, r, a, b, A, p, B, t, hk, _, _, hq, hr, _, _, u, v, h⟩ :=
    D.binary_tests hn
  refine ⟨k, C, fun j ↦ q j == 0, fun j ↦ r j == 0, hk, fun ⟨ha, hf, hg⟩ ↦ ?_, fun hu ↦
    ⟨hasSection_of_robust M C _ hu, hasSection_of_robust M C _ hu,
      hasSection_of_robust M C _ hu⟩⟩
  have hq' : HasSection M C (fun j ↦ (q j == 0) && true) := by simpa using hf
  exact D.uniform_of_average (h.mp ⟨u.lifts_of_gluesThrough
    (gluesThrough_of_sections M C A p q hq ha hf), v.lifts_of_gluesThrough
    (gluesThrough_of_sections M _ B t r hr (HasSection.cut M C q _ hq')
      (HasSection.cut M C q _ hg))⟩)

end Characterization

end TNLean.PEPS.Overlap.Robust
