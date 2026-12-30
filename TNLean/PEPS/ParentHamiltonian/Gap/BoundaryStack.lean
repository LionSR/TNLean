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
intersection into ordinary exact gluing of the stack. In fact this
one layer tests whether exact gluing persists when stacking with any
other universally gluing separator.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

section Stack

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

end Stack

section Second

variable {I F J τ V γ U α : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [Fintype I] [Fintype F] [Fintype J]

variable (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

/-- One output of the second tensor acting on vector-valued inputs. -/
private def evaluate (k : τ) : (I → F → J → V) →ₗ[ℂ] V := by
  classical
  let c (t : I × F × J) := N (fun i f j ↦ if (i, f, j) = t then 1 else 0) k
  exact
    { toFun x := ∑ t, c t • x t.1 t.2.1 t.2.2
      map_add' x y := by simp [smul_add, sum_add_distrib]
      map_smul' z x := by simp only [Pi.smul_apply, smul_comm _ z, smul_sum, RingHom.id_apply] }

private lemma evaluate_map (k : τ) (x : I → F → J → V) (a : V →ₗ[ℂ] U) :
    a (evaluate N k x) = evaluate N k (fun i f j ↦ a (x i f j)) := by
  classical
  simp only [evaluate, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]

private lemma evaluate_scalar (k : τ) (x : I → F → J → ℂ) :
    evaluate N k x = N x k := by
  classical
  let z (t : I × F × J) := fun i f j ↦ if (i, f, j) = t then (1 : ℂ) else 0
  have hx : ∑ t : I × F × J, x t.1 t.2.1 t.2.2 • z t = x := by
    funext i f j
    simp [z]
  conv_rhs => rw [← hx, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private def silentRows (γ V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (I → F × J × γ → V) where
  carrier := {x | ∀ k q, evaluate N k (fun i f j ↦ x i (f, j, q)) = 0}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy k q :=
    (map_add (evaluate N k) (fun i f j ↦ x i (f, j, q)) (fun i f j ↦ y i (f, j, q))).trans
      (by rw [hx k q, hy k q, add_zero])
  smul_mem' z x hx k q :=
    (map_smul (evaluate N k) z (fun i f j ↦ x i (f, j, q))).trans (by rw [hx k q, smul_zero])

private lemma silentRows.preserve (a : End ℂ V) :
    PreservesRows (silentRows N γ V) (a.compLeft (F × J × γ)) := by
  intro x hx k q
  exact (evaluate_map N k (fun i f j ↦ x i (f, j, q)) a).symm.trans
    (by rw [hx k q, map_zero])

variable [Fintype τ]

section Coordinates

variable {n : ℕ} (b : V ≃ₗ[ℂ] (α → ℂ)) (e : Fin n ≃ γ × α)

private def flatten : (F × J × γ → V) ≃ₗ[ℂ] (F → J → Fin n → ℂ) where
  toFun x f j u := b (x (f, j, (e u).1)) (e u).2
  invFun y t := b.symm (fun a ↦ y t.1 t.2.1 (e.symm (t.2.2, a)))
  left_inv x := by
    funext ⟨f, j, q⟩
    simp
  right_inv y := by
    funext f j u
    simp
  map_add' x y := by
    funext f j u
    exact congrFun (b.map_add _ _) _
  map_smul' z x := by
    funext f j u
    exact congrFun (b.map_smul _ _) _

private lemma flatten_kernel (x : I → F × J × γ → V) :
    flatten b e ∘ x ∈ spectatorKernel (Fin n) N ↔ x ∈ silentRows N γ V := by
  have he (u : Fin n) (k : τ) :
      N (fun i f j ↦ flatten b e (x i) f j u) k =
        b (evaluate N k (fun i f j ↦ x i (f, j, (e u).1))) (e u).2 := by
    let a := (LinearMap.proj (e u).2).comp b.toLinearMap
    rw [← evaluate_scalar]
    exact (evaluate_map N k (fun i f j ↦ x i (f, j, (e u).1)) a).symm
  constructor
  · intro h k q
    apply b.injective
    rw [map_zero]
    ext a
    have hh := (he (e.symm (q, a)) k).symm.trans
      (congrArg (fun w ↦ w k) (h (e.symm (q, a))))
    rw [e.apply_symm_apply] at hh
    exact hh
  · intro h u
    ext k
    exact (he u k).trans (by rw [h k _, map_zero]; rfl)

end Coordinates

private def Free (Y : Submodule ℂ (F × J × γ → V)) : Prop :=
  ∀ (a : End ℂ (F → ℂ)) (x), x ∈ Y → ∃ y ∈ Y, ∀ f j q (φ : Dual ℂ V),
    φ (y (f, j, q)) = a (fun i ↦ φ (x (i, j, q))) f

private lemma free_split [FiniteDimensional ℂ V] [Finite γ] (hN : GluesAll N)
    {Y : Submodule ℂ (F × J × γ → V)} (hf : Free Y) :
    SplitsRows (silentRows N γ V) Y := by
  classical
  let := Fintype.ofFinite γ
  let b := (finBasis ℂ V).equivFun
  let e := (Fintype.equivFin (γ × Fin (finrank ℂ V))).symm
  let f := flatten (F := F) (J := J) b e
  let Z := Y.map f.toLinearMap
  let g := regroup (Fin (Fintype.card (γ × Fin (finrank ℂ V)))) F J
  have hs : Stable (Z.map g.toLinearMap) := by
    rintro a _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := hf a x hx
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    funext u r j
    exact he r j (e u).1 ((LinearMap.proj (e u).2).comp b.toLinearMap)
  obtain ⟨k, A, _, hA⟩ := hs.realize
  have hZ : rightSpace A = Z := by
    exact Submodule.map_injective_of_injective (show Function.Injective g.toLinearMap from
      g.injective) hA
  have hh := (glues_testLeft_iff N A).mp (hN _ _ _ _ _ _)
  rw [hZ] at hh
  obtain ⟨P, hr, hp, hk⟩ := hh
  refine ⟨f.symm.toLinearMap.comp (P.comp f.toLinearMap),
    fun x ↦ Y.mem_map_equiv.mp (hr (f x)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (congrArg f.symm (hp _ (Submodule.mem_map_of_mem hx))).trans (f.symm_apply_apply x)
  · apply (flatten_kernel N b e _).mp
    have he : f ∘ (f.symm.toLinearMap.comp (P.comp f.toLinearMap)) ∘ x = P ∘ f ∘ x :=
      funext fun i ↦ f.apply_symm_apply _
    rw [show flatten b e = f from rfl, he]
    exact hk _ ((flatten_kernel N b e x).mpr hx)

end Second

section Average

variable {V S β : Type*} [AddCommGroup V] [Module ℂ V]

/-- Average a splitting inside an additional system of row constraints.
The additional kernel and target only have to be stable under the factors
of the average. No compatibility of the two kernels is required. -/
theorem HasAverage.split {C B : Subalgebra ℂ (End ℂ V)}
    (h : HasAverage C B) {K : Submodule ℂ (S → β → V)} {Y : Submodule ℂ (β → V)}
    (hs : SplitsRows K Y) (hK : ∀ a ∈ C, PreservesRows K (a.compLeft β))
    (hY : ∀ a ∈ C, ∀ x ∈ Y, a ∘ x ∈ Y) :
    ∃ T : End ℂ (β → V), (∀ x, T x ∈ Y) ∧ (∀ x ∈ Y, T x = x) ∧
      PreservesRows K T ∧ Blocks B T := by
  obtain ⟨P, hr, hp, hk⟩ := hs
  obtain ⟨n, a, b, ha, hb, he, hx⟩ := h
  let T := ∑ i, (a i).compLeft β * P * (b i).compLeft β
  have hT (x) : T x = ∑ i, a i ∘ P (b i ∘ x) := by
    dsimp only [T]
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨T, fun x ↦ ?_, fun x hy ↦ ?_, fun x hxy ↦ ?_, fun f j ↦ ?_⟩
  · rw [hT]
    exact Y.sum_mem fun i _ ↦ hY _ (ha i) _ (hr _)
  · have hfix (i) : P (b i ∘ x) = b i ∘ x := hp _ (hY _ (hb i) _ hy)
    simp only [hT, hfix]
    funext j
    rw [Finset.sum_apply]
    have hh := LinearMap.congr_fun he (x j)
    rw [LinearMap.sum_apply, one_apply_eq_self] at hh
    exact hh
  · have ht : T ∘ x = ∑ i, (a i).compLeft β ∘ P ∘ (b i).compLeft β ∘ x := by
      funext j
      rw [Function.comp_apply, hT, Finset.sum_apply]
      rfl
    rw [ht]
    exact K.sum_mem fun i _ ↦ hK _ (ha i) _ (hk _ (hK _ (hb i) _ hxy))
  · have hf : block T f j = ∑ i, a i * block P f j * b i := by
      ext1 v
      change T (fun k ↦ f k • v) j = _
      rw [hT, Finset.sum_apply, LinearMap.sum_apply]
      simp only [Function.comp_def, map_smul]
      rfl
    rw [hf]
    exact hx _

/-- Block constraints preserve simultaneous kernel membership in each column. -/
theorem Blocks.columns {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Finite β] {K : Submodule ℂ (S → V)} {T : End ℂ (β → V)}
    (h : Blocks (keep K) T) {x : S → β → V} (hx : ∀ j, (fun i ↦ x i j) ∈ K)
    (r : β) : (fun i ↦ T (x i) r) ∈ K := by
  classical
  let := Fintype.ofFinite β
  let d (j : β) := fun i ↦ if i = j then (1 : ℂ) else 0
  have he : (fun i ↦ T (x i) r) = ∑ j, block T (d j) r ∘ (fun i ↦ x i j) := by
    funext i
    have hsum : (∑ j, fun k ↦ d j k • x i j) = x i := by
      funext k
      simp [d]
    conv_lhs => rw [← hsum, map_sum, Finset.sum_apply]
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact K.sum_mem fun j _ ↦ (h (d j) r : PreservesRows K _) _ (hx j)

end Average

section Joint

variable {L I F J τ V γ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype I] [Fintype F] [Fintype J] (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

private def combine (k : τ) (q : γ) (x : L × I → F × J × γ → V) : L → V :=
  evaluate N k fun i f j l ↦ x (l, i) (f, j, q)

private lemma combine_apply (k : τ) (q : γ) (x : L × I → F × J × γ → V) (l : L) :
    combine N k q x l = evaluate N k (fun i f j ↦ x (l, i) (f, j, q)) :=
  evaluate_map N k (fun i f j l ↦ x (l, i) (f, j, q)) (LinearMap.proj l)

/-- The kernel of a tensor product is the sum of the two separate kernels.
Project the left tuples onto the first kernel. The difference vanishes
under the second tensor, so both parts survive a common correction. -/
private lemma combine_mem [Finite γ] (K : Submodule ℂ (L → V))
    {T : End ℂ (F × J × γ → V)} (ht : PreservesRows (silentRows N γ V) T)
    (hb : Blocks (keep K) T) {x : L × I → F × J × γ → V}
    (hx : ∀ k q, combine N k q x ∈ K) (k : τ) (q : γ) : combine N k q (T ∘ x) ∈ K := by
  classical
  obtain ⟨P, hp⟩ := LinearMap.exists_extend (LinearMap.id : End ℂ K)
  let D := K.subtype.comp P
  let y := fun (t : L × I) u ↦ D (fun l ↦ x (l, t.2) u) t.1
  have he (r j) : combine N r j y = combine N r j x := by
    have h : D (combine N r j x) = combine N r j x :=
      congrArg Subtype.val (LinearMap.congr_fun hp ⟨_, hx r j⟩)
    exact (evaluate_map N r (fun i f s l ↦ x (l, i) (f, s, j)) D).symm.trans h
  have hz (l : L) : (fun i ↦ x (l, i) - y (l, i)) ∈ silentRows N γ V := by
    intro r j
    change evaluate N r ((fun i f s ↦ x (l, i) (f, s, j)) -
      (fun i f s ↦ y (l, i) (f, s, j))) = 0
    rw [map_sub, ← combine_apply, ← combine_apply, he, sub_self]
  have ha : combine N k q (T ∘ x) = combine N k q (T ∘ y) := by
    funext l
    rw [combine_apply, combine_apply, ← sub_eq_zero, ← map_sub]
    have hh := ht _ (hz l) k q
    change evaluate N k (fun i f s ↦ T (x (l, i) - y (l, i)) (f, s, q)) = 0 at hh
    simp only [map_sub] at hh
    exact hh
  rw [ha]
  refine K.sum_mem fun t _ ↦ K.smul_mem _ ?_
  exact hb.columns (x := fun l ↦ y (l, t.1)) (fun u ↦ (P (fun l ↦ x (l, t.1) u)).property) _

end Joint

section Couple

variable {L E R H I F J τ V γ c : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V)

private def pairProject (F J γ : Type*) :
    (E × F → R × J → γ → ℂ) →ₗ[ℂ] (F × J × γ → V) where
  toFun x t := D.π (fun e r ↦ x (e, t.1) (r, t.2.1) t.2.2)
  map_add' x y := by
    funext t
    exact D.π.map_add (fun e r ↦ x (e, t.1) (r, t.2.1) t.2.2)
      (fun e r ↦ y (e, t.1) (r, t.2.1) t.2.2)
  map_smul' z x := by
    funext t
    exact D.π.map_smul z (fun e r ↦ x (e, t.1) (r, t.2.1) t.2.2)

private lemma pair_onto (F J γ : Type*) : Function.Surjective (pairProject D F J γ) := by
  intro y
  choose x hx using fun t ↦ D.onto (y t)
  exact ⟨fun e r q ↦ x (e.2, r.2, q) e.1 r.1, funext fun t ↦ hx t⟩

private lemma rightSpace_act (C : c → R → γ → ℂ) (a : End ℂ (E → ℂ))
    {x : E → R → γ → ℂ} (hx : x ∈ rightSpace C) :
    (fun e r q ↦ a (fun i ↦ x i r q) e) ∈ rightSpace C := by
  have h := rawRight_stable E C a _ (Submodule.mem_map_of_mem hx)
  exact (rightSpace C).mem_map_equiv.mp h

variable (C : c → R × J → γ → ℂ)

private lemma pair_invariant {b : End ℂ V} (hb : b ∈ pencil D.π)
    {x : F × J × γ → V} (hx : x ∈ (rightSpace C).map (pairProject D F J γ)) :
    b ∘ x ∈ (rightSpace C).map (pairProject D F J γ) := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨z, hz, rfl⟩ := hx
  let A : End ℂ (E × F → ℂ) :=
    { toFun w p := a (fun i ↦ w (i, p.2)) p.1
      map_add' x y := funext fun p ↦ congrFun
        (a.map_add (fun i ↦ x (i, p.2)) (fun i ↦ y (i, p.2))) _
      map_smul' t x := funext fun p ↦ congrFun (a.map_smul t (fun i ↦ x (i, p.2))) _ }
  refine ⟨_, rightSpace_act C A hz, ?_⟩
  exact funext fun p ↦ (ha (fun e r ↦ z (e, p.1) (r, p.2.1) p.2.2)).symm

private lemma pair_commute [Finite F] (φ : Dual ℂ (E → R → ℂ)) (a : End ℂ (F → ℂ))
    (x : F → E → R → ℂ) (f : F) :
    φ (fun e r ↦ a (fun i ↦ x i e r) f) = a (fun i ↦ φ (x i)) f := by
  classical
  let := Fintype.ofFinite F
  have he (w : F → ℂ) : a w f = ∑ i, a (Pi.single i 1) f * w i := by
    have hw : ∑ i, w i • (Pi.single i 1 : F → ℂ) = w := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
    conv_lhs => rw [← hw, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hx : (fun e r ↦ a (fun i ↦ x i e r) f) = ∑ i, a (Pi.single i 1) f • x i := by
    funext e r
    rw [Finset.sum_apply, Finset.sum_apply]
    exact he _
  rw [hx, map_sum, he]
  exact sum_congr rfl fun i _ ↦ φ.map_smul _ _

private lemma pair_free [Finite F] : Free ((rightSpace C).map (pairProject D F J γ)) := by
  rintro a _ ⟨x, hx, rfl⟩
  let A : End ℂ (E × F → ℂ) :=
    { toFun w p := a (fun i ↦ w (p.1, i)) p.2
      map_add' x y := funext fun p ↦ congrFun
        (a.map_add (fun i ↦ x (p.1, i)) (fun i ↦ y (p.1, i))) _
      map_smul' t x := funext fun p ↦ congrFun (a.map_smul t (fun i ↦ x (p.1, i))) _ }
  refine ⟨_, ⟨_, rightSpace_act C A hx, rfl⟩, fun f j q φ ↦ ?_⟩
  exact pair_commute (φ.comp D.π) a (fun i e r ↦ x (e, i) (r, j) q) f

section Compose

variable [Fintype I] [Fintype F] [Fintype J] [Fintype τ]
    (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)

omit [Fintype τ] in
private lemma pair_eval (x : L × I → E × F → R × J → γ → ℂ) (k : τ) (q : γ) :
    D.m (combine N k q (pairProject D F J γ ∘ x)) =
      stack M N (fun l e r ↦ x l e r q) k := by
  change _ = M (fun l e r ↦ N (fun i f j ↦ x (l, i) (e, f) (r, j) q) k)
  rw [← D.eval]
  congr 1
  funext l
  rw [combine_apply, Function.comp_apply]
  let z := fun i f j e r ↦ x (l, i) (e, f) (r, j) q
  refine (evaluate_map N k z D.π).symm.trans (congrArg D.π ?_)
  funext e r
  let a := (LinearMap.proj r).comp (LinearMap.proj e : (E → R → ℂ) →ₗ[ℂ] R → ℂ)
  exact (evaluate_map N k z a).trans (evaluate_scalar N k _)

private lemma pair_ker (x : L × I → E × F → R × J → γ → ℂ) :
    x ∈ spectatorKernel γ (stack M N) ↔
      ∀ k q, combine N k q (pairProject D F J γ ∘ x) ∈ D.m.ker := by
  constructor
  · intro h k q
    rw [LinearMap.mem_ker, pair_eval]
    exact congrArg (fun w ↦ w k) (h q)
  · intro h q
    ext k
    rw [← pair_eval D N x k q]
    exact h k q

omit [Fintype I] [Fintype F] [Fintype J] in
private lemma pair_splits [Finite I] [Finite F] [Finite J] [Finite γ] [FiniteDimensional ℂ V]
    (ha : HasAverage (pencil D.π) (keep D.m.ker)) (hN : GluesAll N) :
    SplitsRows (spectatorKernel γ (stack M N)) (rightSpace C) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite F
  let := Fintype.ofFinite J
  let p := pairProject D F J γ
  let Y := (rightSpace C).map p
  obtain ⟨T, hr, hf, ht, hb⟩ := ha.split (free_split N hN (pair_free D C))
    (fun a _ ↦ silentRows.preserve N a) (fun _ ha _ hx ↦ pair_invariant D C ha hx)
  have hr' (y) : y - (1 - T) y ∈ Y := by
    change y - (y - T y) ∈ Y
    rw [sub_sub_cancel]
    exact hr _
  have hf' (y) (hy : y ∈ Y) : (1 - T) y = 0 := sub_eq_zero.mpr (hf _ hy).symm
  obtain ⟨P, hp, hfix, he⟩ := lift_residual (pair_onto D F J γ) (rightSpace C) (1 - T) hr' hf'
  have hP (z) : p (P z) = T (p z) := by
    have eq : p (z - P z) = p z - T (p z) := he z
    rw [map_sub] at eq
    exact sub_right_inj.mp eq
  refine ⟨P, hp, hfix, fun x hx ↦ (pair_ker D N _).mpr ?_⟩
  have hc : pairProject D F J γ ∘ P ∘ x = T ∘ p ∘ x := funext fun l ↦ hP _
  rw [hc]
  exact combine_mem N _ ht hb ((pair_ker D N x).mp hx)

end Compose

end Couple

section Stability

variable {L E R H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Finite L] [Finite E] [Finite R] [FiniteDimensional ℂ H]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H)

/-- **Stacking with a robust separator.** The second layer only needs
exact intersection. The exteriors may couple the layers arbitrarily. -/
theorem gluesAll_stack {I F J τ : Type*} [Finite I] [Finite F] [Finite J] [Fintype τ]
    (N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ)
    (hM : ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) (hN : GluesAll N) :
    GluesAll (stack M N) := by
  classical
  let := Fintype.ofFinite L
  intro i p j q A C
  exact Glues.of_splitsRows _ C (pair_splits (canonical M) C N ((robust_iff M).mp hM) hN) A

/-- **One triangular layer suffices.** A uniform strict angle for the
separator is equivalent to ordinary exact gluing after adding the fixed
three-output tensor. -/
theorem robust_iff_triangle :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔ GluesAll (stack M triangle) :=
  ⟨fun h ↦ gluesAll_stack M triangle h triangle_gluesAll, robust_of_stack_triangle M⟩

/-- **Tensor stability of exact gluing.** Quantitative robustness is
equivalent to qualitative stability with every exact-gluing layer. -/
theorem robust_iff_stable :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      ∀ (I F J τ : Type) [Finite I] [Finite F] [Finite J] [Fintype τ],
        ∀ N : (I → F → J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ τ,
        GluesAll N → GluesAll (stack M N) :=
  ⟨fun h _ _ _ _ _ _ _ _ N ↦ gluesAll_stack M N h, fun h ↦ robust_of_stack_triangle M
    (h _ _ _ _ triangle triangle_gluesAll)⟩

end Stability

end TNLean.PEPS.Overlap.Robust
