/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFlags
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two binary physical projections determine robust PEPS gluing

Use the graph of the exposed-leg pencil and its image with the first
slot deleted. A partial lift for each graph suffices to produce a
trace lift by composition. Thus the two masked tests are algebraic
and the corresponding diagonal orbits use just degrees zero and one.
-/

@[expose] public section

noncomputable section

open Finset Module Filter Topology

namespace TNLean.PEPS.Overlap.Robust

variable {L E R H V N γ c U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup U] [Module ℂ U]

private abbrev Slots (V N : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup N] [Module ℂ N] := ProbeSpace V (N →ₗ[ℂ] V)

section Columns

variable (b : Basis γ ℂ (V × V × N))

/-- Insert a matrix into the middle slot of the graph coordinates. -/
private def middle : End ℂ V →ₗ[ℂ] γ → V :=
  (pack b).toLinearMap.comp ((LinearMap.inr ℂ _ _).comp (LinearMap.inl ℂ _ _))

private lemma middle_apply (X : End ℂ V) : middle b X = pack b (0, X, 0) := rfl

private lemma entries_of_middle (m : (L → V) →ₗ[ℂ] H)
    (F : End ℂ V →ₗ[ℂ] γ → V)
    (hk : ∀ x, columns γ m (middle b ∘ x) = 0 → columns γ m (F ∘ x) = 0) :
    let A := (pack b).symm.toLinearMap.comp F
    HasEntries (keep m.ker) ((LinearMap.fst ℂ _ _).comp A) ∧
      HasEntries (keep m.ker) ((LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp A)) := by
  intro A
  have he (f : Dual ℂ V) (x : L → V) (hx : x ∈ m.ker) :
      ∀ z : V × V × N, m (fun l ↦ (A (f.smulRight (x l))).1 z.1 +
        ((A (f.smulRight (x l))).2.1 z.2.1 + (A (f.smulRight (x l))).2.2 z.2.2)) = 0 := by
    let X := fun l ↦ f.smulRight (x l)
    have hh : columns γ m (middle b ∘ X) = 0 := by
      ext i
      change m (fun l ↦ pack b (0, f.smulRight (x l), 0) i) = 0
      simp only [pack_apply, LinearMap.zero_apply, zero_add, add_zero,
        LinearMap.smulRight_apply]
      exact (m.map_smul _ x).trans (by rw [LinearMap.mem_ker.mp hx, smul_zero])
    let e : (V × V × N) →ₗ[ℂ] L → V :=
      LinearMap.pi fun l ↦ (A (X l)).1.coprod ((A (X l)).2.1.coprod (A (X l)).2.2)
    have hv : m.comp e = 0 := by
      apply b.ext
      intro i
      have h (l) : e (b i) l = F (X l) i :=
        congrFun ((pack b).apply_symm_apply (F (X l))) i
      rw [LinearMap.comp_apply, show e (b i) = _ from funext h]
      exact congrArg (fun z ↦ z i) (hk X hh)
    exact fun z ↦ LinearMap.congr_fun hv z
  constructor
  · intro f w x hx
    have h := he f x hx (w, 0, 0)
    simp only [map_zero, add_zero] at h
    exact h
  · intro f w x hx
    have h := he f x hx (0, w, 0)
    simp only [map_zero, add_zero, zero_add] at h
    exact h

private def FirstSlice (C : Subalgebra ℂ (End ℂ V)) (Y : Submodule ℂ (γ → V)) : Prop :=
  ∀ x y, pack b (x, y, 0) ∈ Y ↔ x ∈ C ∧ y - x ∈ polar C.toSubmodule

private def MiddleSlice (C : Subalgebra ℂ (End ℂ V)) (Z : Submodule ℂ (γ → V)) : Prop :=
  ∀ y, middle b y ∈ Z ↔ y ∈ C.toSubmodule ⊔ polar C.toSubmodule

private def Flags (q r : γ → ℕ) : Prop :=
  (∀ z w : Slots V N, (∀ i, q i = 0 → pack b z i = pack b w i) ↔ z.2 = w.2) ∧
  (∀ z w : Slots V N, (∀ i, r i = 0 → pack b z i = pack b w i) ↔
    z.1 = w.1 ∧ z.2.2 = w.2.2)

private lemma average_of_slices [FiniteDimensional ℂ V]
    (m : (L → V) →ₗ[ℂ] H) (C : Subalgebra ℂ (End ℂ V))
    {Y Z : Submodule ℂ (γ → V)} {q r : γ → ℕ} (hf : Flags b q r)
    (hY : FirstSlice b C Y) (hZ : MiddleSlice b C Z)
    (h₁ : SplitOn m Y q (middle b)) (h₂ : SplitOn m Z r (middle b)) :
    HasAverage C (keep m.ker) := by
  obtain ⟨A, ha, ha', hx, hA⟩ := h₁
  obtain ⟨B, hb, hb', hy, hB⟩ := h₂
  let a := (pack b).symm.toLinearMap.comp A
  let d := (pack b).symm.toLinearMap.comp B
  let T : End ℂ (End ℂ V) := (LinearMap.fst ℂ _ _).comp a
  let R : End ℂ (End ℂ V) := (LinearMap.fst ℂ _ _).comp ((LinearMap.snd ℂ _ _).comp d)
  have hpa (x) : pack b (a x) = A x := (pack b).apply_symm_apply _
  have hpd (x) : pack b (d x) = B x := (pack b).apply_symm_apply _
  have hT (x) (hc : x ∈ C) : T x ∈ C ∧ T x - x ∈ polar C.toSubmodule := by
    have h : pack b (x, x, 0) ∈ Y := (hY x x).mpr ⟨hc, by
      rw [sub_self]
      exact Submodule.zero_mem _⟩
    have he : (a x).2 = (x, 0) := by
      apply (hf.1 (a x) (0, x, 0)).mp
      rw [hpa]
      exact hx x _ h ((hf.1 (0, x, 0) (x, x, 0)).mpr rfl)
    have hy' : pack b (T x, x, 0) ∈ Y := by
      rw [show (T x, x, 0) = a x from Prod.ext rfl he.symm, hpa]
      exact ha _
    obtain ⟨h₃, h₄⟩ := (hY _ _).mp hy'
    exact ⟨h₃, by simpa only [neg_sub] using (polar _).neg_mem h₄⟩
  have hK (x) (hc : x ∈ polar C.toSubmodule) : T x = 0 := by
    have hz : middle b x ∈ Y := (hY 0 x).mpr ⟨C.zero_mem, by rwa [sub_zero]⟩
    have he : a x = (0, x, 0) := (pack b).injective ((hpa x).trans (ha' x hz))
    exact congrArg Prod.fst he
  have hR (x) : R x ∈ C.toSubmodule ⊔ polar C.toSubmodule := by
    have he : (d x).1 = 0 ∧ (d x).2.2 = 0 := by
      apply (hf.2 (d x) (0, x, 0)).mp
      rw [hpd]
      exact hy x 0 Z.zero_mem (by
        intro i hi
        exact ((hf.2 (0, x, 0) 0).mpr ⟨rfl, rfl⟩ i hi).trans (congrFun (map_zero _) i))
    apply (hZ _).mp
    rw [middle_apply, show (0, R x, 0) = d x from Prod.ext he.1.symm
      (Prod.ext rfl he.2.symm), hpd]
    exact hb _
  have hF (x) (hx : x ∈ C.toSubmodule ⊔ polar C.toSubmodule) : R x = x := by
    have h : d x = (0, x, 0) := (pack b).injective ((hpd x).trans (hb' x ((hZ _).mpr hx)))
    exact congrArg (fun z ↦ z.2.1) h
  have hLift : TraceLift C (keep m.ker) (T * R) := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
      HasEntries.mul _ (entries_of_middle b m A hA).1 (entries_of_middle b m B hB).2⟩
    · change T (R x) ∈ C
      obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp (hR x)
      rw [← he, map_add, hK v hv, add_zero]
      exact (hT u hu).1
    · change T (R x) = 0
      rw [hF x (Submodule.mem_sup_right hx), hK x hx]
    · change T (R x) - x ∈ _
      rw [hF x (Submodule.mem_sup_left hx)]
      exact (hT x hx).2
  exact hLift.hasAverage

private def cut (V : Type*) [AddCommGroup V] [Module ℂ V]
    (q : γ → ℕ) : End ℂ (γ → V) where
  toFun x i := (0 : ℂ) ^ q i • x i
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

private lemma cut_eq_iff (q : γ → ℕ) (x y : γ → V) :
    cut V q x = cut V q y ↔ ∀ i, q i = 0 → x i = y i := by
  constructor
  · intro h i hi
    have he : (0 : ℂ) ^ q i • x i = (0 : ℂ) ^ q i • y i := congrFun h i
    simpa [hi] using he
  · intro h
    funext i
    change (0 : ℂ) ^ q i • x i = (0 : ℂ) ^ q i • y i
    by_cases hi : q i = 0
    · rw [h i hi]
    · rw [zero_pow hi, zero_smul, zero_smul]

private lemma exists_flags [FiniteDimensional ℂ V] [FiniteDimensional ℂ N] :
    let l := finrank ℂ (V × V × N)
    ∃ (b : Basis (Fin l) ℂ (V × V × N)) (q r : Fin l → ℕ),
      (∀ i, q i ≤ 1) ∧ (∀ i, r i ≤ 1) ∧ Flags b q r ∧
      ∀ z, cut V q (pack b z) = pack b (0, z.2) := by
  let a := finBasis ℂ V
  let b := a.prod (a.prod (finBasis ℂ N))
  let e := b.indexEquiv (finBasis ℂ (V × V × N))
  let b' := b.reindex e
  let q := fun i ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (e.symm i)
  let r := fun i ↦ Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (e.symm i)
  have hq (z : Slots V N) :
      cut V q (pack b' z) = pack b' (0, z.2) := by
    funext i
    change (0 : ℂ) ^ q i • pack b' z i = _
    simp only [q, b', pack_apply, Basis.reindex_apply]
    rcases e.symm i with _ | _ | _ <;> simp [b]
  have hr (z : Slots V N) :
      cut V r (pack b' z) = pack b' (z.1, 0, z.2.2) := by
    funext i
    change (0 : ℂ) ^ r i • pack b' z i = _
    simp only [r, b', pack_apply, Basis.reindex_apply]
    rcases e.symm i with _ | _ | _ <;> simp [b]
  refine ⟨b', q, r, fun i ↦ ?_, fun i ↦ ?_, ⟨fun z w ↦ ?_, fun z w ↦ ?_⟩, hq⟩
  · rcases h : e.symm i with _ | _ <;> simp [q, h]
  · rcases h : e.symm i with _ | _ | _ <;> simp [r, h]
  · rw [← cut_eq_iff, hq, hq, (pack b').injective.eq_iff]
    simp
  · rw [← cut_eq_iff, hr, hr, (pack b').injective.eq_iff]
    simp

private lemma effective_cut (π : (E → R → ℂ) →ₗ[ℂ] V)
    (q : γ → ℕ) (C : c → R → γ → ℂ) :
    (effective π C).map (cut V q) = effective π (scaleRight q 0 C) := by
  simp only [effective, rawRight, rightSpace, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext ⟨j, t⟩ i
  change (0 : ℂ) ^ q i • π (fun e r ↦ t e * C j r i) =
    π (fun e r ↦ t e * ((0 : ℂ) ^ q i * C j r i))
  rw [← map_smul]
  exact congrArg π (funext fun e ↦ funext fun r ↦ mul_left_comm _ _ _)

private lemma slice_of_graph [FiniteDimensional ℂ V]
    (C : Subalgebra ℂ (End ℂ V)) (Y : Submodule ℂ (γ → V))
    (r : U →ₗ[ℂ] End ℂ V) (g : U →ₗ[ℂ] N →ₗ[ℂ] V)
    (hc : ∀ x, x ∈ C ↔ ∃ u, g u = 0 ∧ r u = x)
    (hy : ∀ w, pack b w ∈ Y ↔ InGraph C r g 1 w) : FirstSlice b C Y := by
  intro x y
  rw [hy]
  simp only [InGraph, one_smul]
  constructor
  · rintro ⟨u, rfl, h, he⟩
    exact ⟨(hc _).mpr ⟨u, he, rfl⟩, h⟩
  · rintro ⟨h, hx⟩
    obtain ⟨u, hu, rfl⟩ := (hc _).mp h
    exact ⟨u, rfl, hx, hu⟩

private lemma middle_of_first {C : Subalgebra ℂ (End ℂ V)}
    {Y : Submodule ℂ (γ → V)} {q : γ → ℕ}
    (hc : ∀ z, cut V q (pack b z) = pack b (0, z.2))
    (hY : FirstSlice b C Y) : MiddleSlice b C (Y.map (cut V q)) := by
  intro y
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨v, rfl⟩ := (pack b).surjective z
    have h : v.2 = (y, 0) := congrArg Prod.snd
      ((pack b).injective ((hc v).symm.trans (he.trans (middle_apply b y))))
    rw [show v = (v.1, y, 0) from Prod.ext rfl h] at hz
    obtain ⟨hx, hd⟩ := (hY _ _).mp hz
    exact Submodule.mem_sup.mpr ⟨_, hx, _, hd, add_sub_cancel _ _⟩
  · intro h
    obtain ⟨x, hx, d, hd, rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨_, (hY x (x + d)).mpr ⟨hx, by rwa [add_sub_cancel_left]⟩, hc _⟩

private lemma first_dim [FiniteDimensional ℂ V] {C : Subalgebra ℂ (End ℂ V)}
    {Y : Submodule ℂ (γ → V)} (hY : FirstSlice b C Y) :
    finrank ℂ ((End ℂ V) ⧸ Y.comap (middle b)) = finrank ℂ C := by
  have he : Y.comap (middle b) = polar C.toSubmodule := by
    ext x
    rw [Submodule.mem_comap, middle_apply, hY, sub_zero]
    exact and_iff_right C.zero_mem
  rw [he, finrank_quotient_polar]
  rfl

private lemma middle_dim [FiniteDimensional ℂ V] {C : Subalgebra ℂ (End ℂ V)}
    {Z : Submodule ℂ (γ → V)} (hZ : MiddleSlice b C Z) :
    finrank ℂ ((End ℂ V) ⧸ Z.comap (middle b)) =
      finrank ℂ ↥(C.toSubmodule ⊓ polar C.toSubmodule) := by
  have he : Z.comap (middle b) = C.toSubmodule ⊔ polar C.toSubmodule :=
    Submodule.ext fun x ↦ hZ x
  rw [he, finrank_quotient_sup_polar]

end Columns

section Probes

variable {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V)
    [Fintype L] [DecidableEq L] [Finite E] [Finite R]
    [FiniteDimensional ℂ V]

/-- The number of external labels for the first test. -/
def Reduction.pencilSize := finrank ℂ (pencil D.π)

/-- Only the trace radical contributes to the second test. -/
def Reduction.radicalSize :=
  let C := (pencil D.π).toSubmodule
  finrank ℂ ↥(C ⊓ polar C)

omit [DecidableEq L] [Fintype L] [Finite E] [Finite R] in
theorem Reduction.radicalSize_le : D.radicalSize ≤ D.pencilSize :=
  Submodule.finrank_mono (show (pencil D.π).toSubmodule ⊓ _ ≤ (pencil D.π).toSubmodule
    from inf_le_left)

variable [FiniteDimensional ℂ H]

omit [DecidableEq L] [Finite E] [Finite R] [Fintype L] in
/-- An average forces every projected intersection. -/
theorem Reduction.gluesThrough_of_average [Finite L] [Finite γ] {a α : Type*} [Finite α]
    (ha : HasAverage (pencil D.π) (keep D.m.ker)) (C : c → R → γ → ℂ)
    (A : a → α → L → ℂ) (p : α → ℕ) (q : γ → ℕ) (d : ℕ) :
    GluesThrough M C A p q d := by
  let := Fintype.ofFinite γ
  let := Fintype.ofFinite α
  obtain ⟨ε, hε, he, h⟩ := D.corrections_of_average ha
  exact gluesThrough_of_bound M C A p q d (fun n ↦ 1 / (n + 1 : ℂ))
    (fun n ↦ one_div_ne_zero (Nat.cast_add_one_ne_zero n))
    tendsto_one_div_add_atTop_nhds_zero_nat hε he fun _ ↦
      (h _ _ _).angle M _ _ hε he

/-- **Two binary tests.** Two fixed joint memberships decide the entire
averaging problem. The second right tensor is obtained from the first
by setting a group of physical coordinates to zero. Only the trace
radical contributes to the left dimensions of that test. -/
theorem Reduction.binary_tests (hn : D.Normalized) :
    ∃ (k : ℕ) (C : Fin k → R → Fin D.rightSize → ℂ) (q r : Fin D.rightSize → ℕ)
      (h l : ℕ) (A : Fin D.pencilSize → Fin h → L → ℂ) (p : Fin h → ℕ)
      (B : Fin D.radicalSize → Fin l → L → ℂ) (t : Fin l → ℕ),
      k ≤ finrank ℂ (R → Fin D.rightSize → ℂ) ∧
      h ≤ Fintype.card L * D.pencilSize ∧ l ≤ Fintype.card L * D.radicalSize ∧
      (∀ i, q i ≤ 1) ∧ (∀ i, r i ≤ 1) ∧ (∀ i, p i ≤ 1) ∧ (∀ i, t i ≤ 1) ∧
      ∃ (u : Common M C A p q) (v : Common M (scaleRight q 0 C) B t r),
        (u.Lifts ∧ v.Lifts ↔ HasAverage (pencil D.π) (keep D.m.ker)) := by
  obtain ⟨σ, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.π
    (LinearMap.range_eq_top.mpr D.onto)
  have hσ (v) : D.π (σ v) = v := LinearMap.congr_fun hs v
  unfold Reduction.rightSize Reduction.pencilSize Reduction.radicalSize
  obtain ⟨b, q, r, hq, hr, hf, hc⟩ := exists_flags (V := V) (N := D.π.ker)
  obtain ⟨k, C, hk, hC⟩ := graph_attachment D.π σ b 1 hσ one_ne_zero
  have hY := slice_of_graph b _ _ _ _ (mem_pencil D.π σ hσ) hC
  have hZ := middle_of_first b hc hY
  rw [effective_cut] at hZ
  have h₁ := D.exists_flag_test hn C q hq (middle b)
  have h₂ := D.exists_flag_test hn (scaleRight q 0 C) r hr (middle b)
  rw [first_dim b hY] at h₁
  rw [middle_dim b hZ] at h₂
  obtain ⟨h, A, p, hh, hp, ha⟩ := h₁
  obtain ⟨l, B, t, hl, ht, hb⟩ := h₂
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨k, C, q, r, h, l, A, p, B, t, hk, hh, hl, hq, hr, hp, ht, u, v,
    fun hx ↦ average_of_slices b D.m _ hf hY hZ (hu hx.1) (hv hx.2), fun h ↦ ?_⟩
  exact ⟨u.lifts_of_gluesThrough (D.gluesThrough_of_average h _ _ _ _ _),
    v.lifts_of_gluesThrough (D.gluesThrough_of_average h _ _ _ _ _)⟩

/-- Testing the triangular mask with these finite sizes suffices. -/
theorem Reduction.binary_iff (hn : D.Normalized) :
    (∀ k ≤ finrank ℂ (R → Fin D.rightSize → ℂ), ∀ n ≤ D.pencilSize,
      ∀ h ≤ Fintype.card L * n,
      ∀ (C : Fin k → R → Fin D.rightSize → ℂ) (A : Fin n → Fin h → L → ℂ)
        (p : Fin h → ℕ) (q : Fin D.rightSize → ℕ),
        (∀ i, p i ≤ 1) → (∀ j, q j ≤ 1) → GluesThrough M C A p q 1) ↔
    HasAverage (pencil D.π) (keep D.m.ker) := by
  refine ⟨fun h ↦ ?_, fun ha _ _ _ _ _ _ C A p q _ _ ↦ D.gluesThrough_of_average ha C A p q _⟩
  obtain ⟨k, C, q, r, a, b, A, p, B, t, hk, ha, hb, hq, hr, hp, ht, u, v, huv⟩ :=
    D.binary_tests hn
  exact huv.mp ⟨u.lifts_of_gluesThrough (h _ hk _ le_rfl _ ha C A p q hp hq),
    v.lifts_of_gluesThrough (h _ hk _ D.radicalSize_le _ hb _ B t r ht hr)⟩

/-- **One fixed diagonal orbit detects robustness.** Check the first
membership from `binary_tests`. On failure retain that pair, otherwise
take the second. Only two powers on each side, 0 and 1, are needed. -/
theorem Reduction.single_scaling (hn : D.Normalized) :
    ∃ (k n h : ℕ) (C : Fin k → R → Fin D.rightSize → ℂ)
      (A : Fin n → Fin h → L → ℂ) (p : Fin h → ℕ) (q : Fin D.rightSize → ℕ),
      k ≤ finrank ℂ (R → Fin D.rightSize → ℂ) ∧
      n ≤ D.pencilSize ∧ h ≤ Fintype.card L * n ∧ (∀ i, p i ≤ 1) ∧ (∀ j, q j ≤ 1) ∧
      ∃ u : Common M C A p q,
        (u.Lifts ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ∧
        ∀ s : ℕ → ℂ, (∀ m, s m ≠ 0) → Tendsto s atTop (𝓝 0) →
          ((∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ m, Angle M (scaleRight q (s m) C)
            (scaleLeft p (s m) A) ε) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) := by
  have orbit (k n h : ℕ) (C : Fin k → R → Fin D.rightSize → ℂ)
      (A : Fin n → Fin h → L → ℂ) (p : Fin h → ℕ) (q : Fin D.rightSize → ℕ)
      (u : Common M C A p q) (hu : u.Lifts ↔ HasAverage (pencil D.π) (keep D.m.ker))
      (s : ℕ → ℂ) (hs : ∀ m, s m ≠ 0) (ht : Tendsto s atTop (𝓝 0)) :
      ((∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ m, Angle M (scaleRight q (s m) C)
        (scaleLeft p (s m) A) ε) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) := by
    constructor
    · rintro ⟨ε, hε, he, h⟩
      exact D.uniform_of_average (hu.mp (u.lifts_of_gluesThrough
        (gluesThrough_of_bound M C A p q 1 s hs ht hε he h)))
    · rintro ⟨ε, hε, he, h⟩
      exact ⟨ε, hε, he, fun _ ↦ h _ _ _ _ _ _⟩
  obtain ⟨k, C, q, r, a, b, A, p, B, t, hk, ha, hb, hq, hr, hp, ht, u, v, huv⟩ :=
    D.binary_tests hn
  by_cases h : u.Lifts
  · have hv : v.Lifts ↔ HasAverage (pencil D.π) (keep D.m.ker) := by
      simpa only [h, true_and] using huv
    exact ⟨_, _, _, _, _, _, _, hk, D.radicalSize_le, hb, ht, hr, v,
      hv.trans (D.criterion hn), orbit _ _ _ _ _ _ _ v hv⟩
  · have hu : u.Lifts ↔ HasAverage (pencil D.π) (keep D.m.ker) :=
      ⟨fun h' ↦ (h h').elim, fun h' ↦ (huv.mpr h').1⟩
    exact ⟨_, _, _, _, _, _, _, hk, le_rfl, ha, hp, hq, u,
      hu.trans (D.criterion hn), orbit _ _ _ _ _ _ _ u hu⟩

end Probes

/-- Every rectangular deletion, with arbitrary finite exterior tensors,
has exactly the projected joint space as intersection. -/
def BinaryGlues (M : (L → E → R → ℂ) →ₗ[ℂ] H) : Prop :=
  ∀ k g n h : ℕ, ∀ (C : Fin k → R → Fin g → ℂ) (A : Fin n → Fin h → L → ℂ)
    (p : Fin h → ℕ) (q : Fin g → ℕ),
    (∀ i, p i ≤ 1) → (∀ j, q j ≤ 1) → GluesThrough M C A p q 1

/-- **Robustness as exact intersection.** A uniform strict angle is
equivalent to exact intersection after arbitrary rectangular deletions
from the two physical spectators. -/
theorem robust_iff_binary [Finite L] [Finite E] [Finite R]
    [FiniteDimensional ℂ H] (M : (L → E → R → ℂ) →ₗ[ℂ] H) :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔ BinaryGlues M := by
  constructor
  · rintro ⟨ε, hε, he, h⟩ k g n l C A p q _ _
    exact gluesThrough_of_bound M C A p q 1 (fun m ↦ 1 / (m + 1 : ℂ))
      (fun m ↦ one_div_ne_zero (Nat.cast_add_one_ne_zero m))
      tendsto_one_div_add_atTop_nhds_zero_nat hε he (fun _ ↦ h _ _ _ _ _ _)
  · intro h
    classical
    let := Fintype.ofFinite L
    refine (canonical M).uniform_of_average
      (((canonical M).binary_iff (canonical_normalized M)).mp ?_)
    exact fun _ _ _ _ _ _ ↦ h _ _ _ _

end TNLean.PEPS.Overlap.Robust
