/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryWitness
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryNest

/-!
# Stacking PEPS separators with coupled exteriors

Stack two middle tensors by pairing their virtual legs. Arbitrary
exteriors can couple the two layers. A fixed triangular tensor with
two input bits and three output labels converts binary projected
intersection into ordinary exact gluing of the stack.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {L E R H I F J τ α γ a c : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact intersection for every pair of finite exteriors. -/
def GluesAll (M : (L → E → R → ℂ) →ₗ[ℂ] H) : Prop :=
  ∀ i p j q : ℕ, ∀ (A : Fin i → Fin p → L → ℂ) (C : Fin j → R → Fin q → ℂ),
    Glues M C A

/-- Tensor product of two middle tensors in physical coordinates of the second.
Exterior tensors on the resulting legs need not be tensor products. -/
def stack (M : (L → E → R → ℂ) →ₗ[ℂ] H) (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ) :
    (L × I → E × F → R × J → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : τ ↦ H) where
  toFun x := WithLp.toLp 2 fun k ↦ M fun l e r ↦ N (fun i f j ↦ x (l, i) (e, f) (r, j)) k
  map_add' x y := by
    ext k
    change M (fun l e r ↦ N ((fun i f j ↦ x (l, i) (e, f) (r, j)) +
      fun i f j ↦ y (l, i) (e, f) (r, j)) k) = _
    simp only [map_add, PiLp.add_apply]
    exact M.map_add _ _
  map_smul' z x := by
    ext k
    change M (fun l e r ↦ N (z • fun i f j ↦ x (l, i) (e, f) (r, j)) k) = _
    simp only [map_smul, PiLp.smul_apply, RingHom.id_apply]
    exact M.map_smul _ _

/-- The three retained coordinates of a pair of bits. -/
abbrev Triangle := {p : Fin 2 × Fin 2 // p.1.val + p.2.val ≤ 1}

/-- Retain 00, 01, 10 in separate output coordinates. Kill 11. -/
def triangle : (Fin 2 → Unit → Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ Triangle where
  toFun x := WithLp.toLp 2 fun p ↦ x p.val.1 () p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem mem_triangle_ker {x : Fin 2 → Unit → Fin 2 → ℂ} :
    x ∈ triangle.ker ↔ ∀ i j : Fin 2, i.val + j.val ≤ 1 → x i () j = 0 := by
  refine ⟨fun h i j h' ↦ congrArg (fun y ↦ y ⟨(i, j), h'⟩)
    (show triangle x = 0 from h), fun h ↦ ?_⟩
  change triangle x = 0
  ext p
  exact h _ _ p.property

/-- The triangular tensor itself glues for every exterior pair. -/
theorem triangle_gluesAll : GluesAll triangle := by
  refine (glues_all_iff_isNest triangle).mpr ⟨?_, ?_⟩
  · intro x hx
    refine Submodule.subset_span ⟨hx, Pi.single 1 1, x 1, ?_⟩
    funext i u j
    change (Pi.single 1 1 : Fin 2 → ℂ) i * x 1 u j = x i u j
    by_cases h : i = 1
    · simp [h]
    · rw [Pi.single_eq_of_ne h, zero_mul]
      exact ((mem_triangle_ker.mp hx) i j (by omega)).symm
  · intro f g
    by_cases h : f 0 = 0
    · by_cases h' : g 0 = 0
      · by_cases h'' : f 1 = 0
        · have hz : f = 0 := by
            funext i
            fin_cases i <;> assumption
          subst f
          exact Or.inr fun w _ ↦ mem_triangle_ker.mpr fun i j _ ↦ zero_smul ℂ _
        · refine Or.inl fun w hw ↦ mem_triangle_ker.mpr fun i j hij ↦ ?_
          change g i * w () j = 0
          by_cases hi : i = 0
          · rw [hi, h', zero_mul]
          have hj : j = 0 := by omega
          exact mul_eq_zero_of_right _ ((mul_eq_zero.mp
            (show f 1 * w () j = 0 from mem_triangle_ker.mp hw 1 j (by omega))).resolve_left h'')
      · refine Or.inr fun w hw ↦ mem_triangle_ker.mpr fun i j _ ↦ ?_
        exact mul_eq_zero_of_right _ ((mul_eq_zero.mp
          (show g 0 * w () j = 0 from mem_triangle_ker.mp hw 0 j (by omega))).resolve_left h')
    · refine Or.inl fun w hw ↦ mem_triangle_ker.mpr fun i j _ ↦ ?_
      exact mul_eq_zero_of_right _ ((mul_eq_zero.mp
        (show f 0 * w () j = 0 from mem_triangle_ker.mp hw 0 j (by omega))).resolve_left h)

section Encode

variable (p : α → Fin 2) (q : γ → Fin 2)

private def tag (p : α → Fin 2) (q : γ → Fin 2) :
    Amplitude α L E R γ →ₗ[ℂ] Amplitude α (L × Fin 2) (E × Unit) (R × Fin 2) γ where
  toFun x i l e r j :=
    if l.2 = p i ∧ r.2 = q j then x i l.1 e.1 r.1 j else 0
  map_add' x y := by
    funext i l e r j
    by_cases h : l.2 = p i ∧ r.2 = q j <;> simp [h]
  map_smul' z x := by
    funext i l e r j
    by_cases h : l.2 = p i ∧ r.2 = q j <;> simp [h]

private def untag (p : α → Fin 2) (q : γ → Fin 2) :
    Amplitude α (L × Fin 2) (E × Unit) (R × Fin 2) γ →ₗ[ℂ] Amplitude α L E R γ where
  toFun x i l e r j := x i (l, p i) (e, ()) (r, q j) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Copy the chosen left grades into the auxiliary input. -/
def tagLeft (p : α → Fin 2) (A : a → α → L → ℂ) :
    a → α → L × Fin 2 → ℂ := fun k i l ↦ if l.2 = p i then A k i l.1 else 0

/-- Copy the chosen right grades into the auxiliary input. -/
def tagRight (q : γ → Fin 2) (C : c → R → γ → ℂ) :
    c → R × Fin 2 → γ → ℂ := fun k r j ↦ if r.2 = q j then C k r.1 j else 0

variable (M : (L → E → R → ℂ) →ₗ[ℂ] H) (C : c → R → γ → ℂ) (A : a → α → L → ℂ)

private lemma tag_left :
    left (E := E) (R := R) A ≤ (left (tagLeft p A)).comap (tag p q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k, x⟩, rfl⟩
  refine Submodule.subset_span ⟨(k, fun e r j ↦ if r.2 = q j then x e.1 r.1 j else 0), ?_⟩
  funext i l e r j
  by_cases h : l.2 = p i <;> by_cases h' : r.2 = q j <;> simp [tagLeft, tag, h, h']

private lemma tag_right :
    right (E := E) (L := L) C ≤ (right (tagRight q C)).comap (tag p q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k, x⟩, rfl⟩
  refine Submodule.subset_span ⟨(k, fun i l e ↦ if l.2 = p i then x i l.1 e.1 else 0), ?_⟩
  funext i l e r j
  by_cases h : l.2 = p i <;> by_cases h' : r.2 = q j <;> simp [tagRight, tag, h, h']

private lemma untag_both :
    both (tagLeft p A) (tagRight q C) ≤ (both (E := E) A C).comap (untag p q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k, l, f⟩, rfl⟩
  refine Submodule.subset_span ⟨(k, l, fun e ↦ f (e, ())), ?_⟩
  funext i l e r j
  simp [untag, tagLeft, tagRight]

private lemma tag_eq {x y : Amplitude α L E R γ}
    (h : lowDegrees (total (fun i ↦ (p i).val) (fun j ↦ (q j).val)) 1 (contract M x) =
      lowDegrees (total (fun i ↦ (p i).val) (fun j ↦ (q j).val)) 1 (contract M y)) :
    contract (stack M triangle) (tag p q x) = contract (stack M triangle) (tag p q y) := by
  ext ⟨i, j⟩ ⟨⟨u, v⟩, huv⟩
  change M (fun l e r ↦ if u = p i ∧ v = q j then x i l e r j else 0) =
    M (fun l e r ↦ if u = p i ∧ v = q j then y i l e r j else 0)
  by_cases ht : u = p i ∧ v = q j
  · simp only [ht]
    obtain ⟨rfl, rfl⟩ := ht
    have hh := congrArg (fun z ↦ z (i, j)) h
    change (if (p i).val + (q j).val ≤ 1 then M (slice x (i, j)) else 0) =
      (if (p i).val + (q j).val ≤ 1 then M (slice y (i, j)) else 0) at hh
    rw [ite_eq_left huv, ite_eq_left huv] at hh
    exact hh
  · simp only [ht, ↓reduceIte]

/-- Coupling the bits to prescribed physical labels makes the triangular
layer implement an arbitrary rectangular deletion. -/
theorem gluesThrough_of_triangle
    (h : Glues (stack M triangle) (tagRight q C) (tagLeft p A)) :
    GluesThrough M C A (fun i ↦ (p i).val) (fun j ↦ (q j).val) 1 := by
  refine le_antisymm (le_inf
    (Submodule.map_mono (Submodule.map_mono (both_le_left A C)))
    (Submodule.map_mono (Submodule.map_mono (both_le_right A C)))) ?_
  rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨y, hy, rfl⟩, he⟩
  have hm : contract (stack M triangle) (tag p q x) ∈
      (both (tagLeft p A) (tagRight q C)).map (contract (stack M triangle)) := by
    rw [h]
    exact ⟨⟨_, tag_left p q A hx, rfl⟩, _, tag_right p q C hy, tag_eq p q M he⟩
  obtain ⟨z, hz, hzx⟩ := hm
  refine ⟨_, ⟨untag p q z, untag_both p q C A hz, rfl⟩, ?_⟩
  ext ⟨i, j⟩
  by_cases hd : (p i).val + (q j).val ≤ 1
  · have hh := congrArg (fun w ↦ w (i, j) ⟨(p i, q j), hd⟩) hzx
    simp only [lowDegrees, total, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hd, ↓reduceIte]
    change M (fun l e r ↦ z i (l, p i) (e, ()) (r, q j) j) =
      M (fun l e r ↦ if p i = p i ∧ q j = q j then x i l e r j else 0) at hh
    simp only [and_self, ↓reduceIte] at hh
    exact hh
  · simp [lowDegrees, total, hd]

end Encode

/-- **A single fixed obstruction.** Universal exact gluing of the stack
with the triangular tensor forces uniform strict gluing of the first layer. -/
theorem robust_of_stack_triangle [Finite L] [Finite E] [Finite R] [FiniteDimensional ℂ H]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H) (h : GluesAll (stack M triangle)) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε := by
  apply (robust_iff_binary M).mpr
  intro k g n l C A p q hp hq
  exact gluesThrough_of_triangle (fun i ↦ ⟨p i, Nat.lt_succ_of_le (hp i)⟩)
    (fun j ↦ ⟨q j, Nat.lt_succ_of_le (hq j)⟩) M C A (h _ _ _ _ _ _)

end TNLean.PEPS.Overlap.Robust
