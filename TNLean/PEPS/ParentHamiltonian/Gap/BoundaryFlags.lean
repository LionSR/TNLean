/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryRobust
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryMask
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Abel

/-!
# One test for a right space and a binary flag

A projected intersection asks for a common lift of low physical
coordinates. On a prescribed space of inputs this forces a linear
correction preserving both the physical kernel and a flag of right
spectators. Only one adapted basis of the compatible stacks is used.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {L E R V H X U Q γ c α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup U] [Module ℂ U]

section Basis

private lemma binary_basis [FiniteDimensional ℂ U] (S : ℕ → Submodule ℂ U)
    (hs : S 0 ≤ S 1) :
    ∃ (h : ℕ) (p : Fin h → ℕ) (a : Fin h → U), h ≤ finrank ℂ U ∧
      (∀ i, p i ≤ 1) ∧ (∀ i, a i ∈ S (p i)) ∧
      ∀ (f : U →ₗ[ℂ] H) (k : ℕ), (∀ i, p i + k ≤ 1 → f (a i) = 0) →
        ∀ d, d + k ≤ 1 → ∀ x ∈ S d, f x = 0 := by
  obtain ⟨B, hb⟩ := (S 0).exists_isCompl
  let D := S 1 ⊓ B
  have hd : Disjoint (S 0) D := hb.disjoint.mono_right inf_le_right
  have he : S 0 ⊔ D = S 1 := by
    rw [show D = B ⊓ S 1 from inf_comm _ _, ← sup_inf_assoc_of_le B hs, hb.sup_eq_top,
      top_inf_eq]
  let b := finBasis ℂ (S 0)
  let e := finBasis ℂ D
  let w : _ → ℕ := Sum.elim (fun _ : Fin (finrank ℂ (S 0)) ↦ 0)
    (fun _ : Fin (finrank ℂ D) ↦ 1)
  let u := Sum.elim (fun i ↦ (b i).val) (fun j ↦ (e j).val)
  let t : Fin (finrank ℂ (S 0)) ⊕ Fin (finrank ℂ D) ≃ _ := finSumFinEquiv
  refine ⟨_, w ∘ t.symm, u ∘ t.symm, ?_, ?_, ?_, fun f k hf d hk x hx ↦ ?_⟩
  · have hn := Submodule.finrank_sup_add_finrank_inf_eq (S 0) D
    rw [he, hd.eq_bot, finrank_bot, add_zero] at hn
    exact hn ▸ (S 1).finrank_le
  · intro i
    rcases ht : t.symm i with j | j <;> simp [ht, w]
  · intro i
    simp only [Function.comp_apply]
    rcases t.symm i with j | j
    · exact (b j).property
    · exact (e j).property.1
  · have h₀ : S 0 ≤ f.ker := by
      have hz : f.comp (S 0).subtype = 0 := by
        apply b.ext
        intro i
        have hu := hf (t (.inl i))
        rw [Function.comp_apply, Function.comp_apply, t.symm_apply_apply] at hu
        exact hu (by change 0 + k ≤ 1; omega)
      exact fun v hv ↦ LinearMap.congr_fun hz ⟨v, hv⟩
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · exact h₀ hx
    have hd' : d = 1 := by omega
    subst d
    have h₁ : D ≤ f.ker := by
      have hz : f.comp D.subtype = 0 := by
        apply e.ext
        intro i
        have hu := hf (t (.inr i))
        rw [Function.comp_apply, Function.comp_apply, t.symm_apply_apply] at hu
        exact hu hk
      exact fun v hv ↦ LinearMap.congr_fun hz ⟨v, hv⟩
    exact (show S 1 ≤ f.ker from he ▸ sup_le h₀ h₁) hx

end Basis

/-- A partial lift onto a right space `Y`, on inputs specified by `g`.
It fixes inputs already in `Y`, preserves the middle kernel and respects
the flag whose low degrees have `q j = 0`. -/
def SplitOn (m : (L → V) →ₗ[ℂ] H) (Y : Submodule ℂ (γ → V)) (q : γ → ℕ)
    (g : X →ₗ[ℂ] γ → V) : Prop :=
  ∃ F : X →ₗ[ℂ] γ → V, (∀ x, F x ∈ Y) ∧ (∀ x, g x ∈ Y → F x = g x) ∧
    (∀ x y, y ∈ Y → (∀ j, q j = 0 → g x j = y j) →
      ∀ j, q j = 0 → F x j = g x j) ∧
    ∀ x, columns γ m (g ∘ x) = 0 → columns γ m (F ∘ x) = 0

private def atColumn (m : (L → V) →ₗ[ℂ] H) (j : γ) :
    (L → γ → V) →ₗ[ℂ] H where
  toFun x := m (fun l ↦ x l j)
  map_add' x y := m.map_add (fun l ↦ x l j) (fun l ↦ y l j)
  map_smul' z x := m.map_smul z (fun l ↦ x l j)

/-- A stack is eligible if every retained physical column can be
matched by the same right tensor. -/
private def eligible (m : (L → V) →ₗ[ℂ] H) (Y : Submodule ℂ (γ → V)) (q : γ → ℕ)
    (s : Q →ₗ[ℂ] γ → V) (d : ℕ) : Submodule ℂ (L → Q) where
  carrier := {x | ∃ y : L → γ → V, (∀ l, y l ∈ Y) ∧
    ∀ j, d + q j ≤ 1 → atColumn m j (s ∘ x) = atColumn m j y}
  zero_mem' := ⟨0, fun _ ↦ Y.zero_mem, fun j _ ↦ by
    rw [show s ∘ (0 : L → Q) = 0 from funext fun _ ↦ s.map_zero]⟩
  add_mem' {x t} hx ht := by
    obtain ⟨y, hy, he⟩ := hx
    obtain ⟨v, hv, hf⟩ := ht
    refine ⟨y + v, fun l ↦ Y.add_mem (hy l) (hv l), fun j hj ↦ ?_⟩
    rw [show s ∘ (x + t) = s ∘ x + s ∘ t from funext fun l ↦ s.map_add _ _,
      map_add, map_add, he j hj, hf j hj]
  smul_mem' z x hx := by
    obtain ⟨y, hy, he⟩ := hx
    refine ⟨z • y, fun l ↦ Y.smul_mem _ (hy l), fun j hj ↦ ?_⟩
    rw [show s ∘ (z • x) = z • s ∘ x from funext fun l ↦ s.map_smul _ _,
      map_smul, map_smul, he j hj]

variable {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V)

private lemma split_of_match [Fintype L] [DecidableEq L] (hn : D.Normalized)
    (Y : Submodule ℂ (γ → V)) (q : γ → ℕ) (hq : ∀ j, q j ≤ 1)
    (g : X →ₗ[ℂ] γ → V) (ρ : X →ₗ[ℂ] Q) (hz : ∀ x, g x ∈ Y → ρ x = 0)
    (s T : Q →ₗ[ℂ] γ → V) (hs : ∀ x, g x - s (ρ x) ∈ Y) (ht : ∀ v, T v ∈ Y)
    (he : ∀ j d, d + q j ≤ 1 → ∀ u ∈ eligible D.m Y q s d,
      atColumn D.m j ((s - T) ∘ u) = 0) :
    SplitOn D.m Y q g := by
  let F := g - (s - T).comp ρ
  have hF (x) : F x = g x - (s (ρ x) - T (ρ x)) := rfl
  have hy (x) : s (ρ x) - g x ∈ Y := by simpa only [neg_sub] using Y.neg_mem (hs x)
  refine ⟨F, fun x ↦ ?_, fun x hx ↦ ?_, fun x y hY hv j hj ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hF, ← sub_add]
    exact Y.add_mem (hs _) (ht _)
  · rw [hF, hz x hx, map_zero, map_zero, sub_zero, sub_zero]
  · have h (l : L) : Pi.single l (ρ x) ∈ eligible D.m Y q s 1 := by
      refine ⟨Pi.single l (s (ρ x) - g x + y), fun i ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hi : i = l
        · subst i
          rw [Pi.single_eq_same]
          exact Y.add_mem (hy _) hY
        · rw [Pi.single_eq_of_ne hi]
          exact Y.zero_mem
      · apply congrArg D.m
        funext i
        by_cases hi : i = l
        · subst i
          simp only [Function.comp_apply, Pi.single_eq_same, Pi.add_apply, Pi.sub_apply,
            hv k (by omega), sub_add_cancel]
        · simp [hi]
    have hh : (s - T) (ρ x) j = 0 := by
      have hw (l : L) : D.m (Pi.single l ((s - T) (ρ x) j)) = 0 := by
        refine Eq.trans ?_ (he j 1 (by omega) _ (h l))
        apply congrArg D.m
        funext i
        by_cases hi : i = l <;> simp [hi]
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← hn]
      exact sum_eq_zero fun l _ ↦ by rw [hw, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sub_eq_zero.mp (by
      change g x j - (s - T) (ρ x) j - g x j = 0
      rw [hh, sub_zero, sub_self])
  · have h : ρ ∘ x ∈ eligible D.m Y q s 0 := by
      refine ⟨s ∘ ρ ∘ x - g ∘ x, fun l ↦ hy (x l), fun j _ ↦ ?_⟩
      have hw : atColumn D.m j (g ∘ x) = 0 := congrArg (fun z ↦ z j) hx
      rw [map_sub, hw, sub_zero]
    ext j
    change atColumn D.m j (g ∘ x - (s - T) ∘ ρ ∘ x) = 0
    rw [map_sub, he j 0 (by simpa using hq j) _ h, sub_zero]
    exact congrArg (fun z ↦ z j) hx

/-- Two physical amplitudes agreeing off the high-high rectangle. -/
structure Common {a : Type*} (M : (L → E → R → ℂ) →ₗ[ℂ] H)
    (C : c → R → γ → ℂ) (A : a → α → L → ℂ) (p : α → ℕ) (q : γ → ℕ) where
  /-- Left amplitude. -/
  x : PiLp 2 (fun _ : α × γ ↦ H)
  /-- Left admissibility. -/
  hx : x ∈ (left A).map (contract M)
  /-- Right amplitude. -/
  y : PiLp 2 (fun _ : α × γ ↦ H)
  /-- Right admissibility. -/
  hy : y ∈ (right C).map (contract M)
  /-- The matching coordinates. -/
  agrees : lowDegrees (total p q) 1 x = lowDegrees (total p q) 1 y

section Membership

variable {a : Type*} {C : c → R → γ → ℂ} {A : a → α → L → ℂ} {p : α → ℕ} {q : γ → ℕ}

/-- A single linear membership in the projected joint space. -/
def Common.Lifts (u : Common M C A p q) : Prop :=
  let F := lowDegrees (H := H) (total p q) 1
  F u.x ∈ ((both A C).map (contract M)).map F

theorem Common.lifts_of_gluesThrough (u : Common M C A p q)
    (hg : GluesThrough M C A p q 1) : u.Lifts := by
  unfold GluesThrough at hg
  dsimp only at hg
  unfold Common.Lifts
  dsimp only
  rw [hg]
  exact ⟨Submodule.mem_map_of_mem u.hx, u.y, u.hy, u.agrees.symm⟩

/-- A single joint membership forces `P`. -/
def Detects (M : (L → E → R → ℂ) →ₗ[ℂ] H)
    (C : c → R → γ → ℂ) (A : a → α → L → ℂ) (p : α → ℕ) (q : γ → ℕ) (P : Prop) : Prop :=
  ∃ u : Common M C A p q, u.Lifts → P

theorem Detects.of_gluesThrough {P : Prop} (h : Detects M C A p q P)
    (hg : GluesThrough M C A p q 1) : P := by
  obtain ⟨u, hu⟩ := h
  exact hu (u.lifts_of_gluesThrough hg)

/-- If the common vector has no joint lift, the original squared
distance is positive and determines a quantitative obstruction. -/
theorem Common.failure [FiniteDimensional ℂ H] [Fintype α] [Fintype γ]
    (u : Common M C A p q) (hu : ¬u.Lifts) :
    let d := discrepancy M C A p q 1 u.x
    0 < d ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 → ∀ ε : ℝ,
      Angle M (scaleRight q s C) (scaleLeft p s A) ε →
        1 - ε ^ 2 ≤ ‖s‖ ^ 2 * ‖u.x - u.y‖ ^ 2 / d := by
  have hd : 0 < discrepancy M C A p q 1 u.x :=
    lt_of_le_of_ne (sq_nonneg _) (fun h ↦ hu ((discrepancy_eq_zero _ _ _ _ _ _ _).mp h.symm))
  refine ⟨hd, fun s hs hs' ε he ↦ (le_div_iff₀ hd).mpr ?_⟩
  by_cases hl : ε < 1
  · exact discrepancy_bound M C A p q s 1 hs hs' ((norm_nonneg _).trans he) hl he
      u.hx u.hy u.agrees
  · have hn : 1 ≤ ε ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one (le_of_not_gt hl) 2
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hd.le).trans
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end Membership

private lemma contract_entry (x : Amplitude α L E R γ) (i : α) (j : γ) :
    contract M x (i, j) = atColumn D.m j (D.project γ ∘ x i) :=
  (D.eval (fun l e r ↦ x i l e r j)).symm

/-- **The binary flag test.** For any specified input map there is
one left tensor and one common low-degree vector testing the required
partial lift. Its two dimensions use only the input quotient. -/
theorem Reduction.exists_flag_test [Fintype L] [DecidableEq L] [FiniteDimensional ℂ X]
    (hn : D.Normalized) (C : c → R → γ → ℂ) (q : γ → ℕ) (hq : ∀ j, q j ≤ 1)
    (g : X →ₗ[ℂ] γ → V) :
    let n := finrank ℂ (X ⧸ (effective D.π C).comap g)
    ∃ (h : ℕ) (A : Fin n → Fin h → L → ℂ) (p : Fin h → ℕ),
      h ≤ Fintype.card L * n ∧ (∀ i, p i ≤ 1) ∧
      Detects M C A p q (SplitOn D.m (effective D.π C) q g) := by
  let Y := effective D.π C
  let Z := Y.comap g
  let ρ := Z.mkQ
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective ρ
    (LinearMap.range_eq_top.mpr Z.mkQ_surjective)
  let s := g.comp r
  have hs (x) : g x - s (ρ x) ∈ Y := by
    rw [show s (ρ x) = g (r (ρ x)) from rfl, ← map_sub]
    change x - r (ρ x) ∈ Z
    rw [← Submodule.Quotient.mk_eq_zero]
    change ρ _ = 0
    rw [map_sub, show ρ (r (ρ x)) = ρ x from LinearMap.congr_fun hr _, sub_self]
  have h₀ : eligible D.m Y q s 0 ≤ eligible D.m Y q s 1 := by
    rintro x ⟨y, hy, he⟩
    exact ⟨y, hy, fun j hj ↦ he j (by omega)⟩
  obtain ⟨h, p, a, hh, hp, ha, hb⟩ := binary_basis (H := H) _ h₀
  let A := leftCoordinates Z a
  let P := D.project γ
  obtain ⟨v, hv, hy⟩ := adapted_section (D.project_onto γ) (rightSpace C)
  rw [D.project_image] at hy
  let x := fun i ↦ (v.comp s) ∘ a i
  have hx : x ∈ left A := lift_mem_leftCoordinates Z a (v.comp s)
  choose y hY he using ha
  have hy' : (fun i ↦ v ∘ y i) ∈ right C :=
    (mem_right_iff C).mpr fun i l ↦ hy _ (hY i l)
  have hP (i) : P ∘ x i = s ∘ a i := funext fun l ↦ hv _
  refine ⟨h, A, p, by simpa [finrank_pi_fintype] using! hh, hp,
    ⟨_, Submodule.mem_map_of_mem hx, _, Submodule.mem_map_of_mem hy', ?_⟩, ?_⟩
  · ext ⟨i, j⟩
    change (if p i + q j ≤ 1 then contract M x (i, j) else 0) =
      if p i + q j ≤ 1 then contract M (fun i ↦ v ∘ y i) (i, j) else 0
    have hv' : D.project γ ∘ v ∘ y i = y i := funext fun _ ↦ hv _
    split
    · rename_i hi
      rw [contract_entry D, contract_entry D, hv', hP, he i j hi]
    · rfl
  · rintro ⟨_, ⟨z, hz, rfl⟩, heq⟩
    obtain ⟨F, hf, hf'⟩ := form_of_both_leftCoordinates C (Y := Z) a hz
    let T := P.comp F
    have ht (u) : T u ∈ Y := by
      have hs' := Submodule.mem_map_of_mem (f := D.project γ) (hf u)
      rwa [D.project_image] at hs'
    refine split_of_match D hn Y q hq g ρ
      (fun _ h ↦ (Submodule.Quotient.mk_eq_zero Z).mpr h) s T hs ht (fun j ↦ ?_)
    refine hb ((atColumn D.m j).comp ((s - T).compLeft L)) (q j) (fun i hi ↦ ?_)
    have he' : (if p i + q j ≤ 1 then contract M z (i, j) else 0) =
        if p i + q j ≤ 1 then contract M x (i, j) else 0 :=
      congrArg (fun u ↦ u (i, j)) heq
    have hz' : D.project γ ∘ z i = T ∘ a i :=
      funext fun l ↦ congrArg P (hf' i l).symm
    rw [ite_eq_left hi, ite_eq_left hi, contract_entry D, contract_entry D, hz', hP] at he'
    change atColumn D.m j (s ∘ a i - T ∘ a i) = 0
    rw [map_sub, he', sub_self]

private lemma column_preserved {m : (L → V) →ₗ[ℂ] H}
    {T : End ℂ (γ → V)} {q : γ → ℕ} (hq : ∀ j, q j ≤ 1)
    (hf : ∀ x, (∀ j, q j = 0 → x j = 0) → ∀ j, q j = 0 → T x j = 0)
    (hk : ∀ x, columns γ m x = 0 → columns γ m (T ∘ x) = 0)
    (x : L → γ → V) (d : ℕ) (h : ∀ j, d + q j ≤ 1 → atColumn m j x = 0) :
    ∀ j, d + q j ≤ 1 → atColumn m j (T ∘ x) = 0 := by
  intro j hj
  by_cases hd : d = 0
  · subst d
    have he : columns γ m x = 0 := by ext i; exact h i (by simpa using hq i)
    exact congrArg (fun z ↦ z j) (hk _ he)
  have hj' : q j = 0 := by omega
  let y := fun l i ↦ if q i = 0 then x l i else 0
  have hy : columns γ m y = 0 := by
    ext i
    change m (fun l ↦ if q i = 0 then x l i else 0) = 0
    by_cases hi : q i = 0
    · simp only [hi, ↓reduceIte]
      exact h i (by omega)
    · simpa only [hi, ↓reduceIte] using! m.map_zero
  have he (l) : T (x l) j = T (y l) j := by
    have hp := hf (x l - y l) (fun i hi ↦ by simp [y, hi]) j hj'
    rwa [map_sub, Pi.sub_apply, sub_eq_zero] at hp
  change m (fun l ↦ T (x l) j) = 0
  simp only [he]
  exact congrArg (fun z ↦ z j) (hk _ hy)

/-- In full input space the partial lift is also sufficient, for
every left tensor and any assignment of its degrees. -/
theorem Reduction.gluesThrough_of_split [Finite L] [Finite α] {a : Type*}
    (C : c → R → γ → ℂ) (q : γ → ℕ) (hq : ∀ j, q j ≤ 1)
    (h : SplitOn D.m (effective D.π C) q LinearMap.id)
    (A : a → α → L → ℂ) (p : α → ℕ) : GluesThrough M C A p q 1 := by
  obtain ⟨T, ht, hf, hg, hk⟩ := h
  let P := D.project γ
  obtain ⟨v, hv, hv'⟩ := adapted_section (D.project_onto γ) (rightSpace C)
  rw [D.project_image] at hv'
  let S := v.comp (T.comp P)
  have hS (x) : S x ∈ rightSpace C := hv' _ (ht _)
  refine le_antisymm (le_inf
    (Submodule.map_mono (Submodule.map_mono (both_le_left A C)))
    (Submodule.map_mono (Submodule.map_mono (both_le_right A C)))) ?_
  rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨y, hy, rfl⟩, he⟩
  refine ⟨_, Submodule.mem_map_of_mem (act_mem_both C A S hS hx), ?_⟩
  ext ⟨i, j⟩
  let z := fun i ↦ S ∘ x i
  change (if p i + q j ≤ 1 then contract M z (i, j) else 0) =
    if p i + q j ≤ 1 then contract M x (i, j) else 0
  split
  · rename_i hj
    let u := P ∘ x i - P ∘ y i
    have hu (k) (hk' : p i + q k ≤ 1) : atColumn D.m k u = 0 := by
      have he' : (if p i + q k ≤ 1 then contract M y (i, k) else 0) =
          if p i + q k ≤ 1 then contract M x (i, k) else 0 :=
        congrArg (fun w ↦ w (i, k)) he
      rw [ite_eq_left hk', ite_eq_left hk', contract_entry D, contract_entry D] at he'
      exact (map_sub _ _ _).trans (sub_eq_zero.mpr he'.symm)
    have hz : T ∘ u = P ∘ z i - P ∘ y i := by
      funext l
      have hl : P (y i l) ∈ effective D.π C := by
        rw [← D.project_image]
        exact Submodule.mem_map_of_mem ((mem_right_iff C).mp hy _ _)
      change T (P (x i l) - P (y i l)) = D.project γ (v (T (P (x i l)))) - P (y i l)
      rw [map_sub, hf (P (y i l)) hl, hv, LinearMap.id_apply]
    have hh := column_preserved (T := T) (m := D.m) hq
      (fun w hw k hq' ↦ (hg w 0 (Submodule.zero_mem _) hw k hq').trans (hw k hq'))
      hk u (p i) hu j hj
    rw [hz, map_sub, sub_eq_zero] at hh
    rw [contract_entry D, contract_entry D]
    exact hh.trans (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hu j hj))).symm
  · rfl

/-- **One test for all left tensors and flags.** The external size is
the effective codimension. Both flags take only the values zero and one. -/
theorem Reduction.flag_test_iff [FiniteDimensional ℂ V] [Finite γ]
    [Fintype L] [DecidableEq L] (hn : D.Normalized) (C : c → R → γ → ℂ)
    (q : γ → ℕ) (hq : ∀ j, q j ≤ 1) :
    let n := finrank ℂ ((γ → V) ⧸ effective D.π C)
    ∃ (h : ℕ) (A : Fin n → Fin h → L → ℂ) (p : Fin h → ℕ),
      h ≤ Fintype.card L * n ∧ (∀ i, p i ≤ 1) ∧
      (GluesThrough M C A p q 1 ↔ SplitOn D.m (effective D.π C) q LinearMap.id) := by
  have ht := D.exists_flag_test hn C q hq LinearMap.id
  rw [Submodule.comap_id] at ht
  obtain ⟨h, A, p, hh, hp, he⟩ := ht
  exact ⟨h, A, p, hh, hp, he.of_gluesThrough, fun hs ↦
    D.gluesThrough_of_split C q hq hs A p⟩

end TNLean.PEPS.Overlap.Robust
