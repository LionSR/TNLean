/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.RegionOverlap
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Exact gluing for all attachments and nested kernel fibres

If the middle boundary has no exposed bond, its kernel is a subspace
of a bipartite tensor product. Exact gluing for all exterior tensors,
including arbitrary physical spectators, is equivalent to two elementary
properties of this kernel. It must be spanned by its product vectors,
and the fibres of product vectors over the left factor must form a chain.

The forward direction only needs right hyperplanes with no spectator.
The reverse direction first constructs compatible projections by
successively decreasing the dimension of their range. The two conditions
are stable when a physical spectator is adjoined.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap

variable {L W W' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (K : Submodule ℂ (L → W))

/-- Product amplitudes with a fixed left factor. -/
def productRows (f : L → ℂ) : W →ₗ[ℂ] (L → W) where
  toFun v l := f l • v
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

/-- All right factors compatible with a specified left factor. -/
def fibre (f : L → ℂ) : Submodule ℂ W := K.comap (productRows f)

/-- The part of the kernel spanned by product amplitudes in the kernel. -/
def productSpan : Submodule ℂ (L → W) :=
  Submodule.span ℂ {x | x ∈ K ∧ ∃ (f : L → ℂ) (v : W), productRows f v = x}

theorem productSpan_le : productSpan K ≤ K := Submodule.span_le.mpr fun _ h ↦ h.1

/-- A sum of rectangles with nested right factors. -/
structure IsNest (K : Submodule ℂ (L → W)) : Prop where
  /-- Product vectors suffice to generate the subspace. -/
  generated : K ≤ productSpan K
  /-- The right fibres form a totally ordered family. -/
  chain : ∀ f g, fibre K f ≤ fibre K g ∨ fibre K g ≤ fibre K f

/-- Each nonzero functional extends to a rank-one idempotent with
that kernel, acting on the right factor and preserving `K`. -/
def HasRankOne : Prop :=
  ∀ φ : Dual ℂ W, φ ≠ 0 → ∃ v : W, φ v = 1 ∧ PreservesRows K (φ.smulRight v)

theorem hasRankOne_of_hyperplanes
    (hs : ∀ φ : Dual ℂ W, φ ≠ 0 → SplitsRows K (LinearMap.ker φ)) : HasRankOne K := by
  intro φ hφ
  obtain ⟨T, ht, hf, hk⟩ := hs φ hφ
  obtain ⟨w, hw⟩ := LinearMap.surjective_iff_ne_zero.mpr hφ 1
  have hT (x) : φ x • (w - T w) = x - T x := by
    have he := hf (x - φ x • w) (by simp [LinearMap.mem_ker, hw])
    rw [map_sub, map_smul] at he
    rw [smul_sub]
    calc
      _ = x - T x + ((T x - φ x • T w) - (x - φ x • w)) := by abel
      _ = x - T x := by rw [he, sub_self, add_zero]
  refine ⟨w - T w, ?_, fun x hx ↦ ?_⟩
  · rw [map_sub, hw, LinearMap.mem_ker.mp (ht w), sub_zero]
  · have he : (φ.smulRight (w - T w)) ∘ x = x - T ∘ x := funext fun i ↦ hT (x i)
    rw [he]
    exact K.sub_mem hx (hk x hx)

variable {K}

private lemma fibre_of_projection (f : L → ℂ) {φ : Dual ℂ W} {v w : W}
    (hp : PreservesRows K (φ.smulRight v)) (hw : w ∈ fibre K f) (hφ : φ w ≠ 0) :
    v ∈ fibre K f := by
  have he : (φ.smulRight v) ∘ productRows f w = productRows f (φ w • v) := by
    funext l
    exact (φ.smulRight v).map_smul (f l) w
  have h := hp _ hw
  rw [he] at h
  exact ((fibre K f).smul_mem_iff hφ).mp h

/-- Two incomparable fibres obstruct a hyperplane test. -/
theorem HasRankOne.chain (h : HasRankOne K) (f g : L → ℂ) :
    fibre K f ≤ fibre K g ∨ fibre K g ≤ fibre K f := by
  by_contra! hn
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hn.1
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hn.2
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem (p := fibre K g) hx'
  obtain ⟨ψ, hψ, hψ'⟩ := Submodule.exists_le_ker_of_notMem (p := fibre K f) hy'
  have h₁ : (φ + ψ) x ≠ 0 := by
    rw [LinearMap.add_apply, LinearMap.mem_ker.mp (hψ' hx), add_zero]
    exact hφ
  have h₂ : (φ + ψ) y ≠ 0 := by
    rw [LinearMap.add_apply, LinearMap.mem_ker.mp (hφ' hy), zero_add]
    exact hψ
  obtain ⟨v, hv, hp⟩ := h (φ + ψ) (fun he ↦ h₁ (by rw [he]; rfl))
  have hvf := fibre_of_projection f hp hx h₁
  have hvg := fibre_of_projection g hp hy h₂
  rw [LinearMap.add_apply, LinearMap.mem_ker.mp (hφ' hvg), LinearMap.mem_ker.mp (hψ' hvf),
    add_zero] at hv
  exact zero_ne_one hv

variable [FiniteDimensional ℂ W]

private lemma HasRankOne.project (h : HasRankOne K) (Y : Submodule ℂ W) :
    ∃ T : W →ₗ[ℂ] W, (∀ z, T z ∈ Y) ∧ (∀ z ∈ Y, T z = z) ∧ PreservesRows K T ∧
      ∀ x ∈ K, x - T ∘ x ∈ productSpan K := by
  classical
  let Good (T : W →ₗ[ℂ] W) : Prop :=
    (∀ z ∈ Y, T z = z) ∧ PreservesRows K T ∧ ∀ x ∈ K, x - T ∘ x ∈ productSpan K
  have hm : ∃ d : ℕ, ∃ T : W →ₗ[ℂ] W, Good T ∧ finrank ℂ T.range = d := by
    refine ⟨_, LinearMap.id, ⟨fun _ _ ↦ rfl, fun _ hx ↦ hx, fun x _ ↦ ?_⟩, rfl⟩
    change x - x ∈ productSpan K
    simp
  obtain ⟨T, hT, ht⟩ := Nat.find_spec hm
  refine ⟨T, ?_, hT⟩
  intro u
  by_contra hu
  obtain ⟨φ, hφ, hφY⟩ := Submodule.exists_le_ker_of_notMem hu
  let ψ := φ.comp T
  have hψ : ψ ≠ 0 := fun he ↦ hφ (show ψ u = 0 by rw [he]; rfl)
  obtain ⟨v, hv, hp⟩ := h ψ hψ
  let S := T - ψ.smulRight (T v)
  have hs (z) : S z = T (z - ψ z • v) := by
    simp [S]
  have hS : Good S := by
    refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h₀ : ψ z = 0 := by
        change φ (T z) = 0
        rw [hT.1 z hz]
        exact hφY hz
      rw [hs, h₀, zero_smul, sub_zero, hT.1 z hz]
    · have he : S ∘ x = T ∘ (x - (ψ.smulRight v) ∘ x) := funext fun l ↦ hs (x l)
      rw [he]
      exact hT.2.1 _ (K.sub_mem hx (hp _ hx))
    · have hm' : productRows (ψ ∘ x) (T v) ∈ K := by
        have he : productRows (ψ ∘ x) (T v) = T ∘ ((ψ.smulRight v) ∘ x) :=
          funext fun l ↦ (T.map_smul (ψ (x l)) v).symm
        rw [he]
        exact hT.2.1 _ (hp _ hx)
      have he : x - S ∘ x = x - T ∘ x + productRows (ψ ∘ x) (T v) := by
        funext l
        change x l - (T (x l) - ψ (x l) • T v) = x l - T (x l) + ψ (x l) • T v
        abel
      rw [he]
      exact (productSpan K).add_mem (hT.2.2 _ hx)
        (Submodule.subset_span ⟨hm', _, _, rfl⟩)
  have hlt : S.range < T.range := by
    refine lt_of_le_not_ge (by rintro _ ⟨z, rfl⟩; exact ⟨_, (hs z).symm⟩) ?_
    intro hle
    obtain ⟨w, hw⟩ := hle (show T u ∈ T.range from ⟨_, rfl⟩)
    apply hφ
    rw [← hw, hs]
    change ψ (w - ψ w • v) = 0
    simp [hv]
  have hr := Nat.find_min' hm ⟨S, hS, rfl⟩
  rw [← ht] at hr
  exact (not_lt.mpr hr) (Submodule.finrank_lt_finrank_of_lt hlt)

/-- Hyperplane tests suffice for every subspace of the right leg. -/
theorem HasRankOne.splitsRows (h : HasRankOne K) (Y : Submodule ℂ W) : SplitsRows K Y := by
  obtain ⟨T, ht, hf, hp, _⟩ := h.project Y
  exact ⟨T, ht, hf, hp⟩

/-- Removing one rank-one operator at each step of the projection construction
generates the whole space by its product vectors. -/
theorem HasRankOne.isNest (h : HasRankOne K) : IsNest K := by
  obtain ⟨T, ht, _, _, hg⟩ := h.project ⊥
  refine ⟨fun x hx ↦ ?_, h.chain⟩
  have he : T ∘ x = 0 := funext fun l ↦ ht (x l)
  simpa only [he, sub_zero] using hg x hx

private lemma IsNest.minimal (h : IsNest K) {P : W → Prop} (hp : ∃ w, P w) :
    ∃ v, P v ∧ ∀ g w, w ∈ fibre K g → P w → v ∈ fibre K g := by
  classical
  have hm : ∃ d : ℕ, ∃ f : L → ℂ, finrank ℂ (fibre K f) = d ∧
      ∃ v ∈ fibre K f, P v := by
    obtain ⟨w, hw⟩ := hp
    refine ⟨_, 0, rfl, w, ?_, hw⟩
    change productRows 0 w ∈ K
    have he : productRows (0 : L → ℂ) w = 0 := funext fun _ ↦ zero_smul ℂ w
    rw [he]
    exact K.zero_mem
  obtain ⟨f, hf, v, hv, hpv⟩ := Nat.find_spec hm
  refine ⟨v, hpv, fun g w hx hw ↦ ?_⟩
  have hle : fibre K f ≤ fibre K g := by
    by_contra hn
    have hlt := lt_of_le_not_ge ((h.chain f g).resolve_left hn) hn
    have hr := Nat.find_min' hm ⟨g, rfl, w, hx, hw⟩
    rw [← hf] at hr
    exact (not_lt.mpr hr) (Submodule.finrank_lt_finrank_of_lt hlt)
  exact hle hv

omit [FiniteDimensional ℂ W] in
private lemma IsNest.preserves (h : IsNest K) {φ : Dual ℂ W} {u : W}
    (hv : ∀ g w, w ∈ fibre K g → φ w ≠ 0 → u ∈ fibre K g) :
    PreservesRows K (φ.smulRight u) := by
  suffices (productSpan K) ≤ K.comap ((φ.smulRight u).compLeft L) from
    fun _ hx ↦ this (h.generated hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨hx, g, w, rfl⟩
  have he : (φ.smulRight u).compLeft L (productRows g w) = productRows g (φ w • u) :=
    funext fun l ↦ (φ.smulRight u).map_smul (g l) w
  rw [SetLike.mem_coe, Submodule.mem_comap, he]
  change φ w • u ∈ fibre K g
  by_cases hw : φ w = 0
  · simp [hw]
  · exact (fibre K g).smul_mem _ (hv g w hx hw)

/-- For a nonzero functional, take the smallest fibre on which it is nonzero.
One output vector there works simultaneously for all product generators. -/
theorem IsNest.hasRankOne (h : IsNest K) : HasRankOne K := by
  intro φ hφ
  obtain ⟨w, hw⟩ := LinearMap.surjective_iff_ne_zero.mpr hφ 1
  obtain ⟨v, hv, hp⟩ := h.minimal (P := fun z ↦ φ z ≠ 0) ⟨w, by rw [hw]; exact one_ne_zero⟩
  refine ⟨(φ v)⁻¹ • v, by simp [hv], h.preserves (fun g u hu he ↦ ?_)⟩
  exact (fibre K g).smul_mem _ (hp g u hu he)

/-- The projection problem for every right subspace is equivalent to a
nest of product fibres. -/
theorem isNest_iff_splitsRows : IsNest K ↔ ∀ Y, SplitsRows K Y :=
  ⟨fun h ↦ h.hasRankOne.splitsRows,
    fun h ↦ (hasRankOne_of_hyperplanes K fun _ _ ↦ h _).isNest⟩

omit [FiniteDimensional ℂ W] in
private lemma productSpan_map {K' : Submodule ℂ (L → W')} (j : W →ₗ[ℂ] W')
    (hj : ∀ x ∈ K, j ∘ x ∈ K') :
    productSpan K ≤ (productSpan K').comap (j.compLeft L) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨hx, f, v, rfl⟩
  exact Submodule.subset_span ⟨hj _ hx, f, j v, funext fun l ↦ (j.map_smul (f l) v).symm⟩

omit [FiniteDimensional ℂ W] in
/-- Stability under finite direct sums of copies on the right. It suffices
to have a resolution of the identity by the embedding and projection maps. -/
theorem IsNest.amplify (h : IsNest K) {ι : Type*} [Fintype ι]
    {K' : Submodule ℂ (L → W')} (j : ι → W →ₗ[ℂ] W') (p : ι → W' →ₗ[ℂ] W)
    (hp : ∀ x ∈ K', ∀ i, p i ∘ x ∈ K) (hj : ∀ x ∈ K, ∀ i, j i ∘ x ∈ K')
    (hr : ∀ u : W', ∑ i, j i (p i u) = u) : IsNest K' := by
  have he (x : L → W') : x = ∑ i, j i ∘ (p i ∘ x) := by
    funext l
    rw [Finset.sum_apply]
    exact (hr (x l)).symm
  have hc (f g) (hfg : fibre K f ≤ fibre K g) : fibre K' f ≤ fibre K' g := by
    intro v hv
    change productRows g v ∈ K'
    rw [he (productRows g v)]
    refine K'.sum_mem fun i _ ↦ hj _ ?_ i
    have h₁ : p i ∘ productRows f v = productRows f (p i v) :=
      funext fun l ↦ (p i).map_smul (f l) v
    have h₂ : p i ∘ productRows g v = productRows g (p i v) :=
      funext fun l ↦ (p i).map_smul (g l) v
    rw [h₂]
    exact hfg (show productRows f (p i v) ∈ K by rw [← h₁]; exact hp _ hv i)
  refine ⟨fun x hx ↦ ?_, fun f g ↦ (h.chain f g).imp (hc f g) (hc g f)⟩
  rw [he x]
  exact (productSpan K').sum_mem fun i _ ↦
    productSpan_map (K := K) (j i) (fun _ hz ↦ hj _ hz i) (h.generated (hp _ hx i))

section Reduction

variable (K)

/-- The linear equations for a right vector in the common rectangular part.
In a basis of the right space only the coordinate functionals are needed. -/
def FullColumn (v : W) : Prop :=
  ∀ φ : Dual ℂ W, PreservesRows K (φ.smulRight v)

/-- Keep only those arrays with zero value under `φ` in every row. -/
def cut (φ : Dual ℂ W) : Submodule ℂ (L → W) :=
  K ⊓ LinearMap.ker (φ.compLeft L)

/-- The active part of the right factor. -/
def rightSupport : Submodule ℂ W :=
  Submodule.span ℂ {v | ∃ x ∈ K, ∃ l, x l = v}

variable {K} {v : W} {φ : Dual ℂ W}

/-- An unsuccessful search for a nonzero column rules out a nonzero nest. -/
theorem IsNest.exists_fullColumn (h : IsNest K) (hk : K ≠ ⊥) :
    ∃ v ≠ 0, FullColumn K v := by
  obtain ⟨x, _, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx
  obtain ⟨u, hu, hp⟩ := h.minimal (P := fun w ↦ w ≠ 0) ⟨_, hl⟩
  refine ⟨u, hu, fun ψ ↦ h.preserves fun g w hw he ↦ hp g w hw ?_⟩
  exact fun h0 ↦ he (h0 ▸ ψ.map_zero)

omit [FiniteDimensional ℂ W] in
private lemma FullColumn.mem_fibre (h : FullColumn K v) {f : L → ℂ}
    (hf : fibre K f ≠ ⊥) : v ∈ fibre K f := by
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  obtain ⟨ψ, hψ, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℂ W))
    (show w ∉ (⊥ : Submodule ℂ W) from hw')
  exact fibre_of_projection f (h ψ) hw hψ

omit [FiniteDimensional ℂ W] in
private lemma FullColumn.project (h : FullColumn K v) (hv : φ v = 1) :
    ∀ x ∈ K, ((LinearMap.id : W →ₗ[ℂ] W) - φ.smulRight v) ∘ x ∈ cut K φ := by
  intro x hx
  refine ⟨K.sub_mem hx (h φ x hx), LinearMap.mem_ker.mpr ?_⟩
  funext l
  change φ (x l - φ (x l) • v) = 0
  simp [hv]

omit [FiniteDimensional ℂ W] in
private lemma chain_cut (ψ : Dual ℂ W) (f g : L → ℂ)
    (hf : f ≠ 0) (hle : fibre K f ≤ fibre K g) : fibre (cut K ψ) f ≤ fibre (cut K ψ) g := by
  intro w hw
  refine ⟨hle hw.1, LinearMap.mem_ker.mpr ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
  have he : f l * ψ w = 0 := by
    rw [← smul_eq_mul, ← map_smul]
    exact congrFun (LinearMap.mem_ker.mp hw.2) l
  have hw' := (mul_eq_zero.mp he).resolve_left hl
  funext i
  change ψ (g i • w) = 0
  rw [map_smul, hw', smul_zero]

omit [FiniteDimensional ℂ W] in
private lemma FullColumn.chain_of_cut (h : FullColumn K v) (hv : φ v = 1)
    (f g : L → ℂ) (hg : fibre K g ≠ ⊥) (hle : fibre (cut K φ) f ≤ fibre (cut K φ) g) :
    fibre K f ≤ fibre K g := by
  intro w hw
  have hw' : w - φ w • v ∈ fibre (cut K φ) f := by
    change productRows f (w - φ w • v) ∈ cut K φ
    have he : productRows f (w - φ w • v) =
        ((LinearMap.id : W →ₗ[ℂ] W) - φ.smulRight v) ∘ productRows f w :=
      funext fun l ↦ (((LinearMap.id : W →ₗ[ℂ] W) - φ.smulRight v).map_smul (f l) w).symm
    rw [he]
    exact h.project hv _ hw
  exact ((fibre K g).sub_mem_iff_left ((fibre K g).smul_mem (φ w) (h.mem_fibre hg))).mp
    (show w - φ w • v ∈ fibre K g from (hle hw').1)

omit [FiniteDimensional ℂ W] in
/-- **One elimination step.** Every nonzero solution of the column equations
can be used. The choice of complementary hyperplane is immaterial. -/
theorem FullColumn.isNest_cut_iff (h : FullColumn K v) (hv : φ v = 1) :
    IsNest (cut K φ) ↔ IsNest K := by
  constructor
  · intro hn
    constructor
    · intro x hx
      have h₁ := hn.generated (h.project hv x hx)
      have h₂ : productSpan (cut K φ) ≤ productSpan K :=
        Submodule.span_mono fun _ hz ↦ ⟨hz.1.1, hz.2⟩
      have h₃ : (φ.smulRight v) ∘ x ∈ productSpan K :=
        Submodule.subset_span ⟨h φ x hx, φ ∘ x, v, rfl⟩
      exact ((productSpan K).sub_mem_iff_left h₃).mp (h₂ h₁)
    · intro f g
      by_cases hf : fibre K f = ⊥
      · exact Or.inl (hf ▸ bot_le)
      by_cases hg : fibre K g = ⊥
      · exact Or.inr (hg ▸ bot_le)
      exact (hn.chain f g).imp (h.chain_of_cut hv f g hg) (h.chain_of_cut hv g f hf)
  · intro hn
    constructor
    · intro x hx
      have he : ((LinearMap.id : W →ₗ[ℂ] W) - φ.smulRight v).compLeft L x = x := by
        funext l
        have h₀ : φ (x l) = 0 := congrFun (LinearMap.mem_ker.mp hx.2) l
        change x l - φ (x l) • v = x l
        rw [h₀, zero_smul, sub_zero]
      rw [← he]
      exact productSpan_map _ (h.project hv) (hn.generated hx.1)
    · intro f g
      have htop : fibre (cut K φ) 0 = ⊤ := by
        apply eq_top_iff.mpr
        intro w _
        change productRows 0 w ∈ cut K φ
        rw [show productRows (0 : L → ℂ) w = 0 from funext fun _ ↦ zero_smul ℂ w]
        exact (cut K φ).zero_mem
      by_cases hf : f = 0
      · rw [hf, htop]
        exact Or.inr le_top
      by_cases hg : g = 0
      · rw [hg, htop]
        exact Or.inl le_top
      exact (hn.chain f g).imp (chain_cut φ f g hf) (chain_cut φ g f hg)

/-- Each cut of a nonzero array space removes at least one active right
dimension. -/
theorem FullColumn.rank_cut_lt (h : FullColumn K v) (hv : φ v = 1) (hk : K ≠ ⊥) :
    finrank ℂ (rightSupport (cut K φ)) < finrank ℂ (rightSupport K) := by
  have hle : rightSupport (cut K φ) ≤ rightSupport K ⊓ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, l, rfl⟩
    exact ⟨Submodule.subset_span ⟨x, hx.1, l, rfl⟩,
      LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hx.2) l)⟩
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx'
  obtain ⟨ψ, hψ, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℂ W))
    (show x l ∉ (⊥ : Submodule ℂ W) from hl)
  have hmem : v ∈ rightSupport K := by
    apply ((rightSupport K).smul_mem_iff hψ).mp
    exact Submodule.subset_span ⟨_, h ψ x hx, l, rfl⟩
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (hle.trans inf_le_left) fun hge ↦ ?_
  exact one_ne_zero (hv.symm.trans (LinearMap.mem_ker.mp (hle (hge hmem)).2))

/-- Successful elimination in at most `n` steps. At a nonzero space one
must find a nonzero full column. Every choice of such a column and dual
functional is required to work. -/
def passes : ℕ → Submodule ℂ (L → W) → Prop
  | 0, B => B = ⊥
  | n + 1, B => B = ⊥ ∨ (∃ w ≠ 0, FullColumn B w) ∧
      ∀ w, FullColumn B w → ∀ ψ : Dual ℂ W, ψ w = 1 → passes n (cut B ψ)

private lemma zero_nest : IsNest (⊥ : Submodule ℂ (L → W)) :=
  isNest_iff_splitsRows.mpr fun _ ↦ SplitsRows.bot _

private lemma passes_iff {n : ℕ} (h : finrank ℂ (rightSupport K) ≤ n) :
    passes n K ↔ IsNest K := by
  induction n generalizing K with
  | zero =>
    have he : rightSupport K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hk : K = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      funext l
      have ht : x l ∈ rightSupport K := Submodule.subset_span ⟨x, hx, l, rfl⟩
      rwa [he, Submodule.mem_bot] at ht
    rw [hk]
    exact iff_of_true rfl zero_nest
  | succ n ih =>
    by_cases hk : K = ⊥
    · subst K
      exact iff_of_true (Or.inl rfl) zero_nest
    have step (w) (hw : FullColumn K w) (ψ : Dual ℂ W) (hψ : ψ w = 1) :
        passes n (cut K ψ) ↔ IsNest K :=
      (ih (by have := hw.rank_cut_lt hψ hk; omega)).trans (hw.isNest_cut_iff hψ)
    rw [passes, or_iff_right hk]
    constructor
    · rintro ⟨⟨w, hw, hc⟩, hr⟩
      obtain ⟨ψ, hψ, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℂ W))
        (show w ∉ (⊥ : Submodule ℂ W) from hw)
      have hu : ((ψ w)⁻¹ • ψ) w = 1 := by simp [hψ]
      exact (step w hc _ hu).mp (hr w hc _ hu)
    · exact fun hn ↦ ⟨hn.exists_fullColumn hk,
        fun w hw ψ hψ ↦ (step w hw ψ hψ).mpr hn⟩

/-- **Finite recognition of a nested kernel.** Only linear systems are
needed, at most one reduction per right dimension. -/
theorem passes_iff_isNest : passes (finrank ℂ W) K ↔ IsNest K :=
  passes_iff (Submodule.finrank_le _)

end Reduction

section Middle

variable {E R γ α a c H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H)

/-- A physical spectator on the right preserves the nest condition. -/
theorem isNest_spectatorKernel [Finite γ] (h : IsNest M.ker) :
    IsNest (spectatorKernel γ M) := by
  classical
  let := Fintype.ofFinite γ
  let j (q : γ) : (E → R → ℂ) →ₗ[ℂ] (E → R → γ → ℂ) :=
    { toFun x e r t := if t = q then x e r else 0
      map_add' x y := by funext e r t; by_cases h : t = q <;> simp [h]
      map_smul' z x := by funext e r t; by_cases h : t = q <;> simp [h] }
  let p (q : γ) : (E → R → γ → ℂ) →ₗ[ℂ] (E → R → ℂ) :=
    { toFun x e r := x e r q
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply h.amplify (K' := spectatorKernel γ M) j p (fun _ hx i ↦ hx i)
  · intro x hx i q
    change M (fun l e r ↦ if q = i then x l e r else 0) = 0
    by_cases hqi : q = i
    · simpa only [hqi, ite_true] using! LinearMap.mem_ker.mp hx
    · simp only [hqi, ite_false]
      exact M.map_zero
  · intro u
    funext e r t
    simp [j, p, Finset.sum_apply]

/-- Nested kernels suffice with or without exposed legs. There is
no restriction on the physical dimensions of the two attachments. -/
theorem Glues.of_isNest [Finite E] [Finite R] [Finite γ] [Finite α] [Finite L]
    (h : IsNest M.ker) (C : c → R → γ → ℂ) (A : a → α → L → ℂ) : Glues M C A :=
  Glues.of_splitsRows M C ((isNest_iff_splitsRows.mp (isNest_spectatorKernel M h)) _) A

variable [Unique E] [Finite R]

/-- Realize any right subspace as an attachment when the exposed leg is
one dimensional. The right spectator is one dimensional too. -/
def unitRight (Y : Submodule ℂ (E → R → ℂ)) :
    Fin (finrank ℂ Y) → R → Fin 1 → ℂ :=
  fun i r _ ↦ (finBasis ℂ Y i).val default r

private def pad : (E → R → ℂ) →ₗ[ℂ] (E → R → Fin 1 → ℂ) where
  toFun x e r _ := x e r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def get : (E → R → Fin 1 → ℂ) →ₗ[ℂ] (E → R → ℂ) where
  toFun x e r := x e r 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pad_mem {Y : Submodule ℂ (E → R → ℂ)} {x : E → R → ℂ}
    (hx : x ∈ Y) : pad x ∈ rightSpace (unitRight Y) := by
  let b := finBasis ℂ Y
  let u : Y := ⟨x, hx⟩
  let f := pad.comp Y.subtype
  change f u ∈ rightSpace (unitRight Y)
  rw [← b.sum_repr u, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, fun _ ↦ 1), ?_⟩)
  funext e r q
  change 1 * (b i).val default r = (b i).val e r
  rw [one_mul, Subsingleton.elim e default]

private lemma get_mem (Y : Submodule ℂ (E → R → ℂ)) :
    rightSpace (unitRight Y) ≤ Y.comap get := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, z⟩, rfl⟩
  have he : get (fun e r q ↦ z e * unitRight Y i r q) =
      z default • (finBasis ℂ Y i).val := by
    funext e r
    rw [Subsingleton.elim e default]
    rfl
  rw [SetLike.mem_coe, Submodule.mem_comap, he]
  exact Y.smul_mem _ (finBasis ℂ Y i).property

/-- When the exposed leg is trivial, one-dimensional right spectators
can realize every projection test. -/
theorem splitsRows_of_unitRight (Y : Submodule ℂ (E → R → ℂ))
    (hs : SplitsRows (spectatorKernel (Fin 1) M) (rightSpace (unitRight Y))) :
    SplitsRows M.ker Y := by
  obtain ⟨T, hr, hf, hp⟩ := hs
  refine ⟨get.comp (T.comp pad), fun x ↦ get_mem Y (hr (pad x)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · change get (T (pad x)) = x
    rw [hf _ (pad_mem hx)]
    rfl
  · have h : pad ∘ x ∈ spectatorKernel (Fin 1) M := fun _ ↦ hx
    exact hp _ h 0

variable [Finite L]

/-- **It suffices to test right hyperplanes with no physical spectator.**
The left tensor is fixed by the kernel and the right hyperplane. -/
theorem isNest_iff_hyperplane_probes :
    IsNest M.ker ↔ ∀ φ : Dual ℂ (E → R → ℂ), φ ≠ 0 →
      let C := unitRight (LinearMap.ker φ)
      Glues M C (testLeft (spectatorKernel (Fin 1) M) (rightSpace C)) := by
  refine ⟨fun h _ _ ↦ Glues.of_isNest M h _ _, fun h ↦ ?_⟩
  exact (hasRankOne_of_hyperplanes M.ker fun φ hφ ↦
    splitsRows_of_unitRight M _ ((glues_testLeft_iff M _).mp (h φ hφ))).isNest

/-- **Universal exact gluing with no exposed bonds.** This equivalence
allows arbitrary left and right physical dimensions and arbitrary finite
families of boundary vectors. Neither outer tensor need be injective. -/
theorem glues_all_iff_isNest :
    (∀ i p j q : ℕ, ∀ (A : Fin i → Fin p → L → ℂ) (C : Fin j → R → Fin q → ℂ),
      Glues M C A) ↔ IsNest M.ker :=
  ⟨fun h ↦ (isNest_iff_hyperplane_probes M).mpr fun _ _ ↦ h _ _ _ _ _ _,
    fun h _ _ _ _ A C ↦ Glues.of_isNest M h C A⟩

end Middle

section Regions

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {d : ℕ} (g : Triplet V) (A : Tensor Γ d)

/-- The finite kernel test implies the projection criterion on a PEPS
region. Exposed bonds are allowed for this implication. -/
theorem Triplet.splits_of_passes
    (h : passes (finrank ℂ (g.E A → g.R A → ℂ)) (block (g.middleTensor A)).ker) :
    g.Splits A :=
  (isNest_iff_splitsRows.mp
    (isNest_spectatorKernel _ (passes_iff_isNest.mp h))) _

/-- Exact gluing for all attachments from the kernel of the separator. -/
theorem Triplet.intersection_of_passes (hs : g.Separates Γ)
    (h : passes (finrank ℂ (g.E A → g.R A → ℂ)) (block (g.middleTensor A)).ker) :
    ground A (g.X ∪ g.Y ∪ g.Z) = ground A (g.X ∪ g.Y) ⊓ ground A (g.Y ∪ g.Z) :=
  g.intersection_of_splits A hs (g.splits_of_passes A h)

end Regions

end TNLean.PEPS.Overlap
