/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundarySections

/-!
# Coupling two failed gluing tests

A stack of nonzero separators glues for every coupled exterior pair exactly
when each factor glues universally and at least one has a uniform strict
angle. In particular, exact intersection on the tensor square suffices to
test robustness. To combine two failed section tests, delete a rectangle
from the product right attachment. A projection for the remaining columns
would turn separating readouts on the first layer into a physical section
for the second layer.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {L E R H I F J τ α β c d : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Reindex

private def reorder {n : ℕ} (e : Fin n ≃ α) :
    Row E R α ≃ₗ[ℂ] Row E R (Fin n) where
  toFun x i r j := x i r (e j)
  invFun y i r j := y i r (e.symm j)
  left_inv x := by funext i r j; simp
  right_inv y := by funext i r j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The quantified intersection property supplies a row projection for
every right attachment, independent of how its columns are indexed. -/
theorem GluesAll.splits [Finite L] [Finite E] [Finite R] [Finite α]
    {M : (L → E → R → ℂ) →ₗ[ℂ] H} (h : GluesAll M) (C : c → R → α → ℂ) :
    SplitsRows (spectatorKernel α M) (rightSpace C) := by
  classical
  let := Fintype.ofFinite α
  let e := (Fintype.equivFin α).symm
  let f := reorder (E := E) (R := R) e
  let g := regroup (Fin (Fintype.card α)) E R
  let D := fun t r j ↦ C t r (e j)
  have hd : rightSpace D = (rightSpace C).map f.toLinearMap := by
    simp only [rightSpace, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨n, A, _, ha⟩ := (rawRight_stable E D).realize
  have he : rightSpace A = (rightSpace C).map f.toLinearMap :=
    (Submodule.map_injective_of_injective
      (show Function.Injective g.toLinearMap from g.injective) ha).trans hd
  have hk (x : L → Row E R α) :
      f ∘ x ∈ spectatorKernel _ M ↔ x ∈ spectatorKernel α M :=
    ⟨fun hx j ↦ by
      have hj : output M (e (e.symm j)) x = 0 := hx (e.symm j)
      rw [e.apply_symm_apply] at hj
      exact hj, fun hx j ↦ hx (e j)⟩
  have hs := (glues_testLeft_iff M A).mp (h _ _ _ _ _ _)
  rw [he] at hs
  obtain ⟨P, hp, hf, hP⟩ := hs
  refine ⟨f.symm.toLinearMap.comp (P.comp f.toLinearMap), fun x ↦
    (rightSpace C).mem_map_equiv.mp (hp (f x)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (congrArg f.symm (hf _ (Submodule.mem_map_of_mem hx))).trans (f.symm_apply_apply x)
  · apply (hk _).mp
    rw [show f ∘ (f.symm.toLinearMap.comp (P.comp f.toLinearMap)) ∘ x = P ∘ f ∘ x from
      funext fun _ ↦ f.apply_symm_apply _]
    exact hP _ ((hk x).mpr hx)

end Reindex

/-- Pair the right tensors and delete exactly the rectangle outside both
selected sets. No auxiliary spectator is needed. -/
def couple (C : c → R → α → ℂ) (D : d → J → β → ℂ) (p : α → Bool) (q : β → Bool) :
    c × d → R × J → α × β → ℂ :=
  fun t r u ↦ if p u.1 || q u.2 then C t.1 r.1 u.1 * D t.2 r.2 u.2 else 0

/-- Right rows expressed in the two layer coordinates. -/
abbrev Joint (E F R J α β : Type*) := Row (E × F) (R × J) (α × β)

private def feed :
    Row E R α →ₗ[ℂ] Row F J β →ₗ[ℂ] Joint E F R J α β :=
  LinearMap.mk₂ ℂ (fun x y e r u ↦ x e.1 r.1 u.1 * y e.2 r.2 u.2)
    (by intro x y z; funext e r u; exact add_mul _ _ _)
    (by intro t x y; funext e r u; exact mul_assoc _ _ _)
    (by intro x y z; funext e r u; exact mul_add _ _ _)
    (by intro t x y; funext e r u; exact mul_left_comm _ _ _)

section Constraints

variable (C : c → R → α → ℂ) (D : d → J → β → ℂ) (p : α → Bool) (q : β → Bool)

private lemma joint_mem {x : Row E R α} {y : Row F J β}
    (hx : x ∈ rightSpace C) (hy : y ∈ rightSpace D) :
    feed (select p x) y + feed (select (fun i ↦ !p i) x) (select q y) ∈
      rightSpace (couple C D p q) := by
  let B : Row E R α →ₗ[ℂ] Row F J β →ₗ[ℂ] Joint E F R J α β :=
    feed.comp (select p) + (feed.flip.comp (select q)).flip.comp (select (fun i ↦ !p i))
  let Y := rightSpace (E := E × F) (couple C D p q)
  suffices ∀ t : c × (E → ℂ), rightSpace D ≤ Y.comap
      (B (fun e r i ↦ t.2 e * C t.1 r i)) by
    have h : rightSpace C ≤ Y.comap (B.flip y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact this t hy
    exact h hx
  intro t
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s, z⟩, rfl⟩
  refine Submodule.subset_span ⟨((t.1, s), fun e ↦ t.2 e.1 * z e.2), ?_⟩
  funext e r u
  rcases u with ⟨i, j⟩
  change t.2 e.1 * z e.2 * couple C D p q (t.1, s) r (i, j) =
    (if p i then t.2 e.1 * C t.1 r.1 i else 0) * (z e.2 * D s r.2 j) +
    (if !p i then t.2 e.1 * C t.1 r.1 i else 0) * (if q j then z e.2 * D s r.2 j else 0)
  cases h : p i <;> cases k : q j <;> simp [couple, h, k, mul_mul_mul_comm]

private lemma joint_left {z : Joint E F R J α β} (hz : z ∈ rightSpace (couple C D p q))
    (e' : F) (r' : J) {j : β} (hj : q j = true) :
    (fun e r i ↦ z (e, e') (r, r') (i, j)) ∈ rightSpace C := by
  induction hz using Submodule.span_induction with
  | mem z h' =>
    obtain ⟨⟨⟨u, v⟩, w⟩, rfl⟩ := h'
    refine Submodule.subset_span ⟨(u, fun e ↦ w (e, e') * D v r' j), ?_⟩
    funext e r i
    simp [couple, hj, mul_assoc, mul_comm (C u r i)]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul z _ _ hx => exact Submodule.smul_mem _ z hx

private lemma joint_right {z : Joint E F R J α β} (hz : z ∈ rightSpace (couple C D p q))
    (e : E) (r : R) {i : α} (hi : p i = true) :
    (fun e' r' j ↦ z (e, e') (r, r') (i, j)) ∈ rightSpace D := by
  induction hz using Submodule.span_induction with
  | mem z h' =>
    obtain ⟨⟨⟨u, v⟩, w⟩, rfl⟩ := h'
    refine Submodule.subset_span ⟨(v, fun e' ↦ w (e, e') * C u r i), ?_⟩
    funext e' r' j
    simp [couple, hi, mul_assoc]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul z _ _ hx => exact Submodule.smul_mem _ z hx

end Constraints

section Evaluation

variable (φ : Dual ℂ (L → E → R → ℂ))

private lemma expand [Finite L] [Finite E] [Finite R] :
    ∃ (s : Finset (L × E × R)) (w : L × E × R → ℂ), ∀ x,
      φ x = ∑ i ∈ s, w i • x i.1 i.2.1 i.2.2 := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite E
  let := Fintype.ofFinite R
  let d := fun t : L × E × R ↦ fun l e r ↦ if (l, e, r) = t then (1 : ℂ) else 0
  refine ⟨univ, φ ∘ d, fun x ↦ ?_⟩
  have he : ∑ i, x i.1 i.2.1 i.2.2 • d i = x := by
    funext l e r
    simp [d]
  conv_lhs => rw [← he, map_sum]
  exact sum_congr rfl fun i _ ↦ (φ.map_smul _ _).trans (mul_comm _ _)

private lemma read_mem [Finite L] [Finite E] [Finite R] (Y : Submodule ℂ (Row F J β))
    (x : L → E → R → Row F J β) (h : ∀ l e r, x l e r ∈ Y) :
    (fun f j v ↦ φ (fun l e r ↦ x l e r f j v)) ∈ Y := by
  obtain ⟨s, w, hw⟩ := expand φ
  have he : (fun f j v ↦ φ (fun l e r ↦ x l e r f j v)) =
      ∑ t ∈ s, w t • x t.1 t.2.1 t.2.2 := by
    funext f j v
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    exact hw _
  rw [he]
  exact Y.sum_mem fun _ _ ↦ Y.smul_mem _ (h _ _ _)

private lemma exchange [Finite L] [Finite E] [Finite R]
    (ψ : Dual ℂ (I → F → J → ℂ)) (x : L → E → R → I → F → J → ℂ) :
    φ (fun l e r ↦ ψ (x l e r)) = ψ (fun i f j ↦ φ (fun l e r ↦ x l e r i f j)) := by
  obtain ⟨s, w, hw⟩ := expand φ
  have he : (fun i f j ↦ φ (fun l e r ↦ x l e r i f j)) =
      ∑ t ∈ s, w t • x t.1 t.2.1 t.2.2 := by
    funext i f j
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    exact hw _
  rw [he, map_sum, hw]
  exact sum_congr rfl fun _ _ ↦ (ψ.map_smul _ _).symm

private def readLeft (P : End ℂ (Joint E F R J α β))
    (u : α) (x : L → Row E R α) : End ℂ (Row F J β) where
  toFun y f j v := φ (fun l e r ↦ P (feed (x l) y) (e, f) (r, j) (u, v))
  map_add' y z := by
    funext f j v
    simp only [map_add, Pi.add_apply]
    exact φ.map_add (fun l e r ↦ P (feed (x l) y) (e, f) (r, j) (u, v))
      (fun l e r ↦ P (feed (x l) z) (e, f) (r, j) (u, v))
  map_smul' t y := by
    funext f j v
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact φ.map_smul t (fun l e r ↦ P (feed (x l) y) (e, f) (r, j) (u, v))

private def readRight (ψ : Dual ℂ (I → F → J → ℂ)) (P : End ℂ (Joint E F R J α β))
    (v : β) (y : I → Row F J β) : End ℂ (Row E R α) where
  toFun x e r u := ψ (fun i f j ↦ P (feed x (y i)) (e, f) (r, j) (u, v))
  map_add' x z := by
    funext e r u
    simp only [map_add, Pi.add_apply, LinearMap.add_apply]
    exact ψ.map_add (fun i f j ↦ P (feed x (y i)) (e, f) (r, j) (u, v))
      (fun i f j ↦ P (feed z (y i)) (e, f) (r, j) (u, v))
  map_smul' t x := by
    funext e r u
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply]
    exact ψ.map_smul t (fun i f j ↦ P (feed x (y i)) (e, f) (r, j) (u, v))

private def component (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)
    (k : τ) : Dual ℂ (I → F → J → ℂ) where
  toFun y := N y k
  map_add' x y := congrArg (fun z ↦ z k) (N.map_add x y)
  map_smul' z x := congrArg (fun w ↦ w k) (N.map_smul z x)

end Evaluation

section Slices

variable [Fintype τ] (M : (L → E → R → ℂ) →ₗ[ℂ] H)
    (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

private def input (x : L → Row E R α) (y : I → Row F J β) :
    L × I → Joint E F R J α β := fun li ↦ feed (x li.1) (y li.2)

private lemma input_value (x : L → Row E R α) (y : I → Row F J β)
    (u : α) (v : β) (k : τ) :
    output (stack M N) (u, v) (input x y) k = output N v y k • output M u x := by
  change M (fun l e r ↦ N (fun i f j ↦ x l e r u * y i f j v) k) =
    output N v y k • M (fun l e r ↦ x l e r u)
  rw [← M.map_smul]
  apply congrArg M
  funext l e r
  have he := congrArg (fun z ↦ z k)
    (N.map_smul (x l e r u) (fun i f j ↦ y i f j v))
  exact he.trans (mul_comm _ _)

variable (P : End ℂ (Joint E F R J α β))

private lemma readLeft_value [Finite L] [Finite E] [Finite R]
    (x : L → Row E R α) (y : I → Row F J β)
    (φ : Dual ℂ H) (u : α) (v : β) (k : τ) :
    output N v (readLeft (φ.comp M) P u x ∘ y) k =
      φ (output (stack M N) (u, v) (P ∘ input x y) k) :=
  (exchange (φ.comp M) (component N k)
    (fun l e r i f j ↦ P (feed (x l) (y i)) (e, f) (r, j) (u, v))).symm

private lemma readRight_value (x : L → Row E R α) (y : I → Row F J β)
    (u : α) (v : β) (k : τ) :
    output M u (readRight (component N k) P v y ∘ x) =
      output (stack M N) (u, v) (P ∘ input x y) k := rfl

variable (C : c → R → α → ℂ) (D : d → J → β → ℂ) (p : α → Bool) (q : β → Bool)
    (hp : P ∈ intoRight (stack M N) (couple C D p q))

include hp in
private lemma readLeft_mem [Finite L] [Finite E] [Finite R]
    (x : L → Row E R α) (φ : Dual ℂ H) (u : α) (hu : p u = true) :
    readLeft (φ.comp M) P u x ∈ intoRight N D := by
  refine ⟨fun w ↦ ?_, fun y hy v ↦ ?_⟩
  · exact read_mem (φ.comp M) (rightSpace D)
      (fun l e r f j v ↦ P (feed (x l) w) (e, f) (r, j) (u, v))
      (fun _ e r ↦ joint_right C D p q (hp.1 _) e r hu)
  have hk : input x y ∈ spectatorKernel _ (stack M N) := by
    rintro ⟨s, t⟩
    change output (stack M N) (s, t) _ = 0
    ext k
    have hz : output N t y = 0 := hy t
    rw [input_value, hz]
    exact zero_smul ℂ _
  change output N v (readLeft (φ.comp M) P u x ∘ y) = 0
  ext k
  have hz : output (stack M N) (u, v) (P ∘ input x y) = 0 :=
    hp.2 _ hk (u, v)
  rw [readLeft_value, hz, PiLp.zero_apply, map_zero]
  rfl

include hp in
private lemma readRight_mem [Finite I] [Finite F] [Finite J]
    (y : I → Row F J β) (v : β) (k : τ) (hv : q v = true) :
    readRight (component N k) P v y ∈ intoRight M C := by
  refine ⟨fun w ↦ ?_, fun x hx u ↦ ?_⟩
  · exact read_mem (component N k) (rightSpace C)
      (fun i f j e r u ↦ P (feed w (y i)) (e, f) (r, j) (u, v))
      (fun _ f j ↦ joint_left C D p q (hp.1 _) f j hv)
  have hk : input x y ∈ spectatorKernel _ (stack M N) := by
    rintro ⟨s, t⟩
    change output (stack M N) (s, t) _ = 0
    ext k'
    have hz : output M s x = 0 := hx s
    rw [input_value, hz]
    exact smul_zero _
  have hz : output (stack M N) (u, v) (P ∘ input x y) = 0 := hp.2 _ hk (u, v)
  exact congrArg (fun z ↦ z k) hz

private lemma couple_identity [Finite L] [Finite E] [Finite R]
    (hf : ∀ z ∈ rightSpace (couple C D p q), P z = z)
    (x : L → Row E R α) (y : I → Row F J β)
    (hx : ∀ l, x l ∈ rightSpace C) (hy : ∀ i, y i ∈ rightSpace D)
    (φ : Dual ℂ H) {u : α} {v : β} (hu : p u = true) (hv : q v = true) (k : τ) :
    φ (output M u (readRight (component N k) P v y ∘ select p ∘ x)) +
        output N v (readLeft (φ.comp M) P u (select (fun i ↦ !p i) ∘ x) ∘ select q ∘ y) k =
      φ (output M u x) * output N v y k := by
  let z := input (select p ∘ x) y
  let w := input (select (fun i ↦ !p i) ∘ x) (select q ∘ y)
  have hfix : P ∘ z + P ∘ w = z + w := by
    funext t
    exact (P.map_add (z t) (w t)).symm.trans
      (hf _ (joint_mem C D p q (hx t.1) (hy t.2)))
  rw [readRight_value, readLeft_value, ← map_add, ← PiLp.add_apply, ← map_add, hfix,
    map_add, PiLp.add_apply]
  unfold z w
  rw [input_value, input_value, output_select, output_select, output_select]
  simp only [hu, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, smul_zero,
    add_zero, map_smul, smul_eq_mul, mul_comm]

end Slices

section Dichotomy

variable [Finite L] [Finite E] [Finite R] [Finite I] [Finite F] [Finite J] [Fintype τ]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H) (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

/-- **Two failed tests cannot coexist in a gluing stack.** An exact
splitting on the paired attachment forces at least one of the two
individual physical section equations to have a solution. -/
theorem section_or_section [Finite α]
    (C : c → R → α → ℂ) (D : d → J → β → ℂ) (p : α → Bool) (q : β → Bool)
    (h : SplitsRows (spectatorKernel (α × β) (stack M N))
      (rightSpace (couple C D p q))) :
    HasSection M C p ∨ HasSection N D q := by
  classical
  by_cases hs : HasSection M C p
  · exact .inl hs
  right
  obtain ⟨w, _⟩ := (obstruction_iff M C p).mpr hs
  obtain ⟨P, hr, hf, hk⟩ := h
  have hp : P ∈ intoRight (stack M N) (couple C D p q) := ⟨hr, hk⟩
  let S (i : Fin w.n) := readLeft ((w.φ i).comp M) P (w.q i)
    (select (fun u ↦ !p u) ∘ w.x i)
  have hS (i) : S i ∈ intoRight N D :=
    readLeft_mem M N P C D p q hp _ _ _ (w.retained i)
  refine ⟨∑ i, S i, (intoRight N D).sum_mem (fun i _ ↦ hS i), fun y hy v hv ↦ ?_⟩
  ext k
  let T := readRight (component N k) P v y
  have ht : T ∈ intoRight M C := readRight_mem M N P C D p q hp _ _ _ hv
  have he (i : Fin w.n) :
      w.φ i (output M (w.q i) (T ∘ select p ∘ w.x i)) +
        output N v (S i ∘ select q ∘ y) k =
      w.φ i (output M (w.q i) (w.x i)) * output N v y k :=
    couple_identity M N P C D p q hf (w.x i) y (w.mem i) hy
      (w.φ i) (w.retained i) hv k
  have hh := sum_congr (s₁ := univ) rfl (fun i _ ↦ he i)
  rw [sum_add_distrib, w.vanishes T ht, zero_add, ← sum_mul, w.normalized, one_mul] at hh
  have he' : (∑ i, S i : End ℂ (Row F J β)) ∘ select q ∘ y = ∑ i, S i ∘ select q ∘ y := by
    funext j
    rw [Function.comp_apply, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  rw [he', map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  exact hh

/-- **Explicit failed intersection.** Pair the two right tensors,
delete the rectangle outside both flags, and use the kernel probe on
the left. This uses just the product of the two right label sets. -/
theorem not_glues_couple [Finite α] [Finite β]
    (C : c → R → α → ℂ) (D : d → J → β → ℂ) (p : α → Bool) (q : β → Bool)
    (hc : ¬HasSection M C p) (hd : ¬HasSection N D q) :
    let B := couple C D p q
    ¬Glues (stack M N) B (testLeft (spectatorKernel (α × β) (stack M N)) (rightSpace B)) :=
  fun h ↦ (section_or_section M N C D p q
    ((glues_testLeft_iff _ _).mp h)).elim hc hd

variable [FiniteDimensional ℂ H]

/-- **Two-layer obstruction.** If every pair of coupled exteriors has
exact intersection, at least one layer has a uniform strict angle. -/
theorem robust_or_robust (h : GluesAll (stack M N)) :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ∨ (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform N ε) := by
  rw [robust_iff_sections, robust_iff_sections]
  by_cases hs : ∀ n g : ℕ, ∀ (C : Fin n → R → Fin g → ℂ) (p : Fin g → Bool), HasSection M C p
  · exact .inl hs
  push Not at hs
  obtain ⟨n, a, C, p, hc⟩ := hs
  exact .inr fun _ _ D q ↦
    (section_or_section M N C D p q (h.splits (couple C D p q))).resolve_left hc

/-- A uniform strict bound implies universal exact intersection for
the same layer. -/
theorem gluesAll_of_robust (h : ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) : GluesAll M := by
  intro i a j b A C
  have ht := (robust_iff_binary M).mp h j b i a C A (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
  have he : lowDegrees (H := H) (total (fun _ : Fin a ↦ 0) (fun _ : Fin b ↦ 0)) 1 =
      LinearMap.id := by ext x t; simp [lowDegrees, total]
  unfold GluesThrough at ht
  simpa only [Glues, he, Submodule.map_id] using ht

/-- **Two identical copies suffice.** The strict angle condition is
equivalent to exact intersection of the tensor square for all coupled
exteriors, with no rank or symmetry assumption. -/
theorem robust_iff_square :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform N ε) ↔ GluesAll (stack N N) := by
  constructor
  · intro h
    exact gluesAll_stack N N h (gluesAll_of_robust N h)
  · intro h
    exact or_self_iff.mp (robust_or_robust N N h)

end Dichotomy

section FiniteSquare

variable [Finite F] [Finite J] [Fintype τ] (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

/-- Test one specified exterior pair on the square. -/
def SquareTest [Finite I] [Finite α] (C : c → J → α → ℂ) (p : α → Bool) : Prop :=
  let B := couple C C p p
  Glues (stack N N) B (testLeft (spectatorKernel (α × α) (stack N N)) (rightSpace B))

/-- **Three exact intersections suffice.** Pair the graph attachment
with itself and use the same one of the three flags on each copy. -/
theorem Reduction.square_tests [Fintype I] [DecidableEq I]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (D : Reduction N V) (hn : D.Normalized) :
    ∃ (k : ℕ) (C : Fin k → J → Fin D.rightSize → ℂ) (f g : Fin D.rightSize → Bool),
      k ≤ finrank ℂ (J → Fin D.rightSize → ℂ) ∧
      ((SquareTest N C (fun _ ↦ true) ∧ SquareTest N C f ∧
        SquareTest N C (fun j ↦ f j && g j)) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform N ε) := by
  obtain ⟨k, C, f, g, hk, he⟩ := D.section_tests N hn
  have hs (p) (h : SquareTest N C p) : HasSection N C p :=
    of_not_not fun h' ↦ not_glues_couple N N C C p p h' h' h
  refine ⟨k, C, f, g, hk, fun ⟨a, b, c⟩ ↦ he.mp ⟨hs _ a, hs _ b, hs _ c⟩, fun h ↦ ?_⟩
  have hh (p) : SquareTest N C p :=
    (glues_testLeft_iff _ _).mpr (((robust_iff_square N).mp h).splits (couple C C p p))
  exact ⟨hh _, hh _, hh _⟩

end FiniteSquare

section Reflection

variable [Finite L] [Finite E] [Finite R] [Finite I] [Finite F] [Finite J] [Fintype τ]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H) (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

private lemma nonzero_right (hn : N ≠ 0) :
    ∃ (D : (J → ℂ) → J → Unit → ℂ) (y : I → Row F J Unit) (k : τ),
      (∀ i, y i ∈ rightSpace D) ∧ output N () y k ≠ 0 := by
  classical
  let := Fintype.ofFinite F
  have hx : ∃ x k, N x k ≠ 0 := by
    by_contra! h
    exact hn (by ext x k; exact h _ _)
  obtain ⟨x, k, hk⟩ := hx
  let D := fun (w : J → ℂ) j (_ : Unit) ↦ w j
  refine ⟨D, fun i f j _ ↦ x i f j, k, fun i ↦ ?_, hk⟩
  have he : (fun f j (_ : Unit) ↦ x i f j) =
      ∑ r : F, fun f j (_ : Unit) ↦ (if f = r then (1 : ℂ) else 0) * x i r j := by
    funext f j u
    simp
  change (fun f j (_ : Unit) ↦ x i f j) ∈ rightSpace D
  rw [he]
  exact (rightSpace D).sum_mem fun r _ ↦
    Submodule.subset_span ⟨(x i r, fun f ↦ if f = r then 1 else 0), rfl⟩

/-- Universal intersection passes to a factor when the other layer
is nonzero. Extract a row projection using one nonzero physical readout. -/
theorem GluesAll.left_of_stack (h : GluesAll (stack M N)) (hn : N ≠ 0) : GluesAll M := by
  classical
  intro i a j b A C
  obtain ⟨D, y, k, hy, hk⟩ := nonzero_right N hn
  let B := couple C D (fun _ ↦ true) (fun _ ↦ true)
  obtain ⟨P, hr, hf, ht⟩ := h.splits B
  have hp : P ∈ intoRight (stack M N) B := ⟨hr, ht⟩
  let T := readRight (component N k) P () y
  have hT : T ∈ intoRight M C :=
    readRight_mem M N P C D (fun _ ↦ true) (fun _ ↦ true) hp y () k rfl
  let z := output N () y k
  have hg := (intoRight M C).smul_mem z⁻¹ hT
  apply Glues.of_splitsRows M C _ A
  refine ⟨_, hg.1, fun x hx ↦ ?_, hg.2⟩
  have he (s) : P (feed x (y s)) = feed x (y s) := by
    have hmem := joint_mem C D (fun _ ↦ true) (fun _ ↦ true) hx (hy s)
    have hz : select (fun _ : Fin b ↦ !true) x = 0 := rfl
    rw [hz, map_zero, LinearMap.zero_apply, add_zero] at hmem
    exact hf _ hmem
  have hx' : T x = z • x := by
    funext e r u
    change component N k (fun s f t ↦ P (feed x (y s)) (e, f) (r, t) (u, ())) =
      z * x e r u
    have ha : (fun s f t ↦ P (feed x (y s)) (e, f) (r, t) (u, ())) =
        x e r u • (fun s f t ↦ y s f t ()) := by
      funext s f t
      rw [he]
      rfl
    exact (congrArg (component N k) ha).trans (((component N k).map_smul _ _).trans
      (mul_comm _ _))
  change z⁻¹ • T x = x
  rw [hx', inv_smul_smul₀ (show z ≠ 0 from hk)]

end Reflection

section Classification

variable {σ : Type*} [Finite L] [Finite E] [Finite R] [Finite I] [Finite F] [Finite J]
    [Fintype σ] [Fintype τ] (M : (L → E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ σ)
    (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

private def swapRow : Row (E × F) (R × J) α ≃ₗ[ℂ] Row (F × E) (J × R) α where
  toFun x e r u := x e.swap r.swap u
  invFun y e r u := y e.swap r.swap u
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite E] [Finite R] [Finite F] [Finite J] in
private lemma swap_mem (C : c → R × J → α → ℂ) {x : Row (E × F) (R × J) α}
    (hx : x ∈ rightSpace C) :
    swapRow x ∈ rightSpace (fun i r ↦ C i r.swap) := by
  suffices rightSpace C ≤
      (rightSpace (fun i r ↦ C i r.swap)).comap swapRow.toLinearMap from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, w⟩, rfl⟩
  exact Submodule.subset_span ⟨(i, fun e ↦ w e.swap), rfl⟩

omit [Finite I] [Finite F] [Finite J] in
private lemma swap_kernel {x : L × I → Row (E × F) (R × J) α}
    (hx : x ∈ spectatorKernel α (stack M N)) :
    swapRow ∘ x ∘ Prod.swap ∈ spectatorKernel α (stack N M) := by
  intro u
  change output (stack N M) u (swapRow ∘ x ∘ Prod.swap) = 0
  ext s k
  have h : output (stack M N) u x = 0 := hx u
  have he := exchange (component M s) (component N k)
    (fun l e r i f j ↦ x (l, i) (e, f) (r, j) u)
  exact he.symm.trans (congrArg (fun z ↦ z k s) h)

/-- Swapping two layers does not change the universal intersection property. -/
theorem GluesAll.swap (h : GluesAll (stack M N)) : GluesAll (stack N M) := by
  intro i a j b A C
  obtain ⟨P, hr, hf, hp⟩ := h.splits (fun t r ↦ C t r.swap)
  apply Glues.of_splitsRows _ C _ A
  refine ⟨swapRow.toLinearMap.comp (P.comp swapRow.toLinearMap), fun x ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact swap_mem _ (hr (swapRow x))
  · exact congrArg (fun z ↦ swapRow z) (hf _ (swap_mem C hx))
  · exact swap_kernel M N (hp _ (swap_kernel N M hx))

/-- **Pair classification.** For nonzero layers, a stack glues for all coupled
exteriors exactly when each layer glues for all exteriors and at least one
has a uniform strict angle. The nonzero assumptions exclude a zero stack
hiding an arbitrary factor. -/
theorem gluesAll_stack_iff (hm : M ≠ 0) (hn : N ≠ 0) :
    GluesAll (stack M N) ↔ GluesAll M ∧ GluesAll N ∧
      ((∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ∨ (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform N ε)) := by
  constructor
  · intro h
    exact ⟨h.left_of_stack M N hn, (h.swap M N).left_of_stack N M hm, robust_or_robust M N h⟩
  · rintro ⟨ha, hb, h | h⟩
    · exact gluesAll_stack M N h hb
    · exact (gluesAll_stack N M h ha).swap N M

end Classification

/-- A single triangular layer glues universally, yet its square fails.
The kernel fibres through 01 and 10 are incomparable. -/
theorem triangle_not_glues_square : ¬GluesAll (stack triangle triangle) := by
  intro h
  let : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ ↦ rfl⟩
  have hn := (glues_all_iff_isNest _).mp h
  let f (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 → ℂ := Pi.single p (1 : ℂ)
  let v (p : Fin 2 × Fin 2) := fun _ : Unit × Unit ↦ f p
  let K := (stack triangle triangle).ker
  have hd (p : Fin 2 × Fin 2) (hp : p.1 = 1 ∨ p.2 = 1) : v p ∈ fibre K (f p) := by
    change stack triangle triangle (productRows (f p) (v p)) = 0
    ext a b
    change f p (b.val.1, a.val.1) * f p (b.val.2, a.val.2) = 0
    unfold f
    by_cases hz : (b.val.1, a.val.1) = p
    · subst p
      have he : (b.val.2, a.val.2) ≠ (b.val.1, a.val.1) := by
        rintro e
        have he₁ := congrArg Prod.fst e
        have he₂ := congrArg Prod.snd e
        have ha := a.property
        have hb := b.property
        dsimp only at hp he₁ he₂
        omega
      rw [Pi.single_eq_of_ne he, mul_zero]
    · rw [Pi.single_eq_of_ne hz, zero_mul]
  let a : Triangle := ⟨(0, 1), by decide⟩
  let b : Triangle := ⟨(1, 0), by decide⟩
  rcases hn.chain (f (0, 1)) (f (1, 0)) with he | he
  · have hz : stack triangle triangle (productRows (f (1, 0)) (v (0, 1))) = 0 :=
      he (hd (0, 1) (.inr rfl))
    have h' := congrArg (fun z ↦ z a b) hz
    change f (1, 0) (1, 0) * f (0, 1) (0, 1) = 0 at h'
    simp [f] at h'
  · have hz : stack triangle triangle (productRows (f (0, 1)) (v (1, 0))) = 0 :=
      he (hd (1, 0) (.inl rfl))
    have h' := congrArg (fun z ↦ z b a) hz
    change f (0, 1) (0, 1) * f (1, 0) (1, 0) = 0 at h'
    simp [f] at h'

end TNLean.PEPS.Overlap.Robust
