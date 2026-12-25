/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Normal.RegionGluing
import Mathlib.Tactic.Ring

/-!
# Comparing coefficients at two seams

Let \(M\) be an injective region with two disjoint sets \(p\) and \(q\) of boundary bonds. Suppose
that contracting \(M\) with a coefficient \(X\) along \(p\) gives the same as contracting it with a
coefficient \(Y\) along \(q\), where the labels on the other set are free. For one matrix-valued
index this is the relation \(XE=EY\) for all matrices \(E\), and it forces \(X=Y\) to be a scalar.
The statements below are the same conclusion with further boundary labels: \(X\) vanishes off the
diagonal (`RegionBlockedTensorInjective.seam_offDiagonal`), and its diagonal entries do not depend
on the labels of \(p\) (`RegionBlockedTensorInjective.seam_diagonal`).

Source: CPGSV21, arXiv:2011.12127, Section IV.C, closing of the boundaries, lines 2076--2095.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators

namespace TNLean.PEPS

section Average

variable {E : Type*} {D : E → Type*} [Fintype (∀ e, D e)]

open scoped Classical in
/-- Exchanging the labels on `s` between the averaged configuration and a summation variable. -/
theorem bondAverage_sum_swap (s : Set E) (H : (∀ e, D e) → (∀ e, D e) → ℂ) :
    AverageEq s (fun ζ => ∑ ξ, H (s.piecewise ξ ζ) ζ) fun ζ => ∑ ξ, H ζ (s.piecewise ξ ζ) := by
  funext ζ
  refine congrArg _ ((sum_sum_exchange s fun ω ξ =>
    H (s.piecewise ξ (s.piecewise ω ζ)) (s.piecewise ω ζ)).trans ?_)
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ξ _ => congrArg₂ H ?_ ?_ <;>
    funext e <;> by_cases h : e ∈ s <;> simp [Set.piecewise, h]

/-- Averaged relations may be summed. -/
theorem AverageEq.sum {s : Set E} {ι : Type*} [Fintype ι] {f g : ι → (∀ e, D e) → ℂ}
    (h : ∀ i, AverageEq s (f i) (g i)) :
    AverageEq s (fun ζ => ∑ i, f i ζ) fun ζ => ∑ i, g i ζ := by
  have e : ∀ f : ι → (∀ e, D e) → ℂ,
      bondAverage s (fun ζ => ∑ i, f i ζ) = fun ζ => ∑ i, bondAverage s (f i) ζ := fun f => by
    funext ζ
    unfold bondAverage
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [AverageEq, e, e]
  funext ζ
  exact Finset.sum_congr rfl fun i _ => congrFun (h i) ζ

open scoped Classical in
/-- The number of configurations with prescribed labels on `s`. -/
noncomputable def agreeCount (s : Set E) (κ : ∀ e, D e) : ℂ :=
  ∑ ω : ∀ e, D e, if ∀ e ∈ s, ω e = κ e then 1 else 0

/-- The number of configurations with prescribed labels is not zero. -/
theorem agreeCount_ne_zero (s : Set E) (κ : ∀ e, D e) : agreeCount s κ ≠ 0 := by
  classical
  unfold agreeCount
  rw [Finset.sum_boole]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨κ, by simp⟩)

open scoped Classical in
/-- Only the prescribed labels matter. -/
theorem agreeCount_congr {s : Set E} {κ κ' : ∀ e, D e} (h : ∀ e ∈ s, κ e = κ' e) :
    agreeCount s κ = agreeCount s κ' := by
  unfold agreeCount
  exact Finset.sum_congr rfl fun ω _ => if_congr (forall₂_congr fun e he => by rw [h e he]) rfl rfl

open scoped Classical in
/-- Restricting a sum to prescribed labels. -/
theorem card_mul_sum_agree (s : Set E) (κ : ∀ e, D e) (g : (∀ e, D e) → ℂ) :
    (Fintype.card (∀ e, D e) : ℂ) * ∑ η, (if ∀ e ∈ s, η e = κ e then 1 else 0) * g η =
      agreeCount s κ * ∑ η, g (s.piecewise κ η) := by
  have h := sum_sum_exchange s fun η _ : ∀ e, D e => (if ∀ e ∈ s, η e = κ e then 1 else 0) * g η
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [h, agreeCount, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun η _ => ?_
  have e : (∀ e ∈ s, s.piecewise ω η e = κ e) ↔ ∀ e ∈ s, ω e = κ e :=
    forall₂_congr fun e he => by simp [he]
  by_cases hω : ∀ e ∈ s, ω e = κ e
  · rw [ite_eq_left hω, ite_eq_left (e.mpr hω)]
    refine congrArg _ (congrArg g (funext fun e => ?_))
    by_cases he : e ∈ s <;> simp [he, hω]
  · rw [ite_eq_right hω, ite_eq_right (mt e.mp hω), zero_mul, zero_mul]

open scoped Classical in
/-- One if the labels agree on `s`, zero otherwise. -/
noncomputable def agree (s : Set E) (η κ : ∀ e, D e) : ℂ :=
  if ∀ e ∈ s, η e = κ e then 1 else 0

omit [Fintype (∀ e, D e)] in
/-- Only the labels on `s` matter. -/
theorem agree_congr {s : Set E} {η η' κ : ∀ e, D e} (h : ∀ e ∈ s, η e = η' e) :
    agree s η κ = agree s η' κ := by
  classical
  unfold agree
  exact if_congr (forall₂_congr fun e he => by rw [h e he]) rfl rfl

section Seams

variable {p q J : Set E} (hpJ : ∀ ⦃e⦄, e ∈ p → e ∉ J) (hqJ : ∀ ⦃e⦄, e ∈ q → e ∉ J)
  (hpq : ∀ ⦃e⦄, e ∈ p → e ∉ q)

include hpJ hqJ hpq

open scoped Classical in
private theorem sum_seam_left {X : (∀ e, D e) → (∀ e, D e) → ℂ} {w : (∀ e, D e) → ℂ}
    (hX : ∀ ζ, DependsOn (X ζ) p) (hw : DependsOn w (J ∪ p ∪ q)) (κ : ∀ e, D e) :
    agreeCount q κ * ∑ ω, ∑ ξ, X (J.piecewise ω κ) ξ * w (p.piecewise ξ (J.piecewise ω κ)) =
      (Fintype.card (∀ e, D e) : ℂ) * ((Fintype.card (∀ e, D e) : ℂ) *
        ∑ η, agree q η κ * (X (J.piecewise η κ) η * w η)) := by
  unfold agree
  rw [card_mul_sum_agree q κ fun η => X (J.piecewise η κ) η * w η, sum_sum_exchange p,
    mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_congr rfl fun ξ _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine congrArg₂ _ ((congrArg (X · _) (funext fun e => ?_)).trans (hX _ fun e he => ?_))
    (hw fun e he => ?_)
  all_goals
    have h₁ := @hpJ e; have h₂ := @hqJ e; have h₃ := @hpq e
    simp only [Set.piecewise, Set.mem_union] at *
    grind

open scoped Classical in
private theorem sum_seam_right {Y : (∀ e, D e) → (∀ e, D e) → ℂ} {w : (∀ e, D e) → ℂ}
    (hY : ∀ ζ, DependsOn (Y ζ) q) (hw : DependsOn w (J ∪ p ∪ q)) (κ : ∀ e, D e) :
    agreeCount p κ * ∑ ω, ∑ ξ, Y (q.piecewise ξ (J.piecewise ω κ)) (J.piecewise ω κ) *
        w (q.piecewise ξ (J.piecewise ω κ)) =
      (Fintype.card (∀ e, D e) : ℂ) * ((Fintype.card (∀ e, D e) : ℂ) *
        ∑ η, agree p η κ * (Y ((J ∪ q).piecewise η κ) κ * w η)) := by
  unfold agree
  rw [card_mul_sum_agree p κ fun η => Y ((J ∪ q).piecewise η κ) κ * w η, sum_sum_exchange q,
    mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_congr rfl fun ξ _ => ?_, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine congrArg₂ _ ((congrArg (Y · _) (funext fun e => ?_)).trans (hY _ fun e he => ?_))
    (hw fun e he => ?_)
  all_goals
    have h₁ := @hpJ e; have h₂ := @hqJ e; have h₃ := @hpq e
    simp only [Set.piecewise, Set.mem_union] at *
    grind

end Seams

end Average

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

open scoped Classical in
/-- **Comparison at two seams.** The relation between the two contractions determines the
coefficients entrywise. -/
theorem RegionBlockedTensorInjective.agree_mul_eq {A : Tensor Γ d}
    {M : Finset V} (hM : RegionBlockedTensorInjective A M) (hpos : ∀ e, 0 < A.bondDim e)
    {p q J b : Set (Edge Γ)} {X Y : VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hXb : ∀ ξ σ, DependsOn (fun ζ => X ζ ξ σ) (b ∪ p))
    (hXs : ∀ ζ σ, DependsOn (fun ξ => X ζ ξ σ) p)
    (hXσ : ∀ ζ ξ, DependsOn (X ζ ξ) (M : Set V)ᶜ)
    (hYb : ∀ ξ σ, DependsOn (fun ζ => Y ζ ξ σ) (b ∪ q))
    (hYs : ∀ ζ σ, DependsOn (fun ξ => Y ζ ξ σ) q)
    (hYσ : ∀ ζ ξ, DependsOn (Y ζ ξ) (M : Set V)ᶜ)
    (hJ0 : ∀ ⦃e⦄, e ∈ p → e ∉ J) (hJm : ∀ ⦃e⦄, e ∈ q → e ∉ J) (h0m : ∀ ⦃e⦄, e ∈ p → e ∉ q)
    (hbd : regionBoundaryBonds Γ M ⊆ J ∪ p ∪ q) (hpM : p ⊆ regionBoundaryBonds Γ M)
    (hqM : q ⊆ regionBoundaryBonds Γ M) (hbJ : b ∩ J ⊆ regionBoundaryBonds Γ M)
    (hXY : ∀ σ, AverageEq J
      (fun ζ => ∑ ξ, X ζ ξ σ * regionGlobalWeight A M (p.piecewise ξ ζ) σ)
      fun ζ => ∑ ξ, Y (q.piecewise ξ ζ) ζ σ * regionGlobalWeight A M (q.piecewise ξ ζ) σ)
    (κ η : VirtualConfig A) (σ : V → Fin d) :
    (agreeCount q κ)⁻¹ * agree q η κ * X (J.piecewise η κ) η σ =
      (agreeCount p κ)⁻¹ * agree p η κ * Y ((J ∪ q).piecewise η κ) κ σ := by
  let n : ℂ := Fintype.card (VirtualConfig A)
  have hn : n ≠ 0 := by
    have : Nonempty (VirtualConfig A) := ⟨κ⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let g₁ : VirtualConfig A → (V → Fin d) → ℂ := fun η σ => X (J.piecewise η κ) η σ
  let g₂ : VirtualConfig A → (V → Fin d) → ℂ := fun η σ => Y ((J ∪ q).piecewise η κ) κ σ
  have h₀ := agreeCount_ne_zero p κ
  have hₘ := agreeCount_ne_zero q κ
  refine sub_eq_zero.mp (hM.eq_zero_of_sum_regionGlobalWeight hpos
    (F := fun η σ => (agreeCount q κ)⁻¹ * agree q η κ * g₁ η σ -
      (agreeCount p κ)⁻¹ * agree p η κ * g₂ η σ) (fun σ η η' h => ?_) (fun η σ τ h => ?_)
    (fun σ => ?_) η σ)
  · have hδ : ∀ {s : Set (Edge Γ)}, s ⊆ regionBoundaryBonds Γ M → agree s η κ = agree s η' κ :=
      fun hk => agree_congr fun e he => h e (hk he)
    have h₁ : g₁ η σ = g₁ η' σ := by
      refine (hXb _ σ fun e he => ?_).trans (hXs _ σ fun e he => h e (hpM he))
      by_cases h' : e ∈ J
      · have : e ∈ b := he.resolve_right fun h'' => hJ0 h'' h'
        simp [h', h e (hbJ ⟨this, h'⟩)]
      · simp [h']
    have h₂ : g₂ η σ = g₂ η' σ := by
      refine hYb _ σ fun e he => ?_
      by_cases h' : e ∈ J ∪ q
      · have : η e = η' e := by
          rcases h' with h' | h'
          · exact h e (hbJ ⟨he.resolve_right fun h'' => hJm h'' h', h'⟩)
          · exact h e (hqM h')
        simp only [Set.piecewise_eq_of_mem _ _ _ h', this]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ h']
    simp only [hδ hpM, hδ hqM, h₁, h₂]
  · exact congrArg₂ _ (congrArg _ (hXσ _ _ h)) (congrArg _ (hYσ _ _ h))
  · have h := mul_left_cancel₀ (inv_ne_zero hn) (congrFun (hXY σ) κ)
    have hw := (dependsOn_regionGlobalWeight A M σ).mono hbd
    have e₁ := sum_seam_left hJ0 hJm h0m (fun ζ => hXs ζ σ) hw κ
    have e₂ := sum_seam_right hJ0 hJm h0m (fun ζ => hYs ζ σ) hw κ
    rw [h] at e₁
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine sub_eq_zero.mpr ((inv_mul_eq_iff_eq_mul₀ hₘ).mpr ?_)
    rw [mul_left_comm, eq_inv_mul_iff_mul_eq₀ h₀]
    refine mul_left_cancel₀ hn (mul_left_cancel₀ hn ?_)
    calc _ = agreeCount p κ * (n * (n * ∑ η, agree q η κ * (X (J.piecewise η κ) η σ *
          regionGlobalWeight A M η σ))) := by ring
      _ = _ := by rw [← e₁, mul_left_comm, e₂]; ring

open scoped Classical in
/-- The first coefficient vanishes when the labels on the two sides of its seam differ. -/
theorem RegionBlockedTensorInjective.seam_offDiagonal {A : Tensor Γ d}
    {M : Finset V} (hM : RegionBlockedTensorInjective A M) (hpos : ∀ e, 0 < A.bondDim e)
    {p q J b : Set (Edge Γ)} {X Y : VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hXb : ∀ ξ σ, DependsOn (fun ζ => X ζ ξ σ) (b ∪ p))
    (hXs : ∀ ζ σ, DependsOn (fun ξ => X ζ ξ σ) p)
    (hXσ : ∀ ζ ξ, DependsOn (X ζ ξ) (M : Set V)ᶜ)
    (hYb : ∀ ξ σ, DependsOn (fun ζ => Y ζ ξ σ) (b ∪ q))
    (hYs : ∀ ζ σ, DependsOn (fun ξ => Y ζ ξ σ) q)
    (hYσ : ∀ ζ ξ, DependsOn (Y ζ ξ) (M : Set V)ᶜ)
    (hJ0 : ∀ ⦃e⦄, e ∈ p → e ∉ J) (hJm : ∀ ⦃e⦄, e ∈ q → e ∉ J) (h0m : ∀ ⦃e⦄, e ∈ p → e ∉ q)
    (hbd : regionBoundaryBonds Γ M ⊆ J ∪ p ∪ q) (hpM : p ⊆ regionBoundaryBonds Γ M)
    (hqM : q ⊆ regionBoundaryBonds Γ M) (hbJ : b ∩ J ⊆ regionBoundaryBonds Γ M)
    (hXY : ∀ σ, AverageEq J
      (fun ζ => ∑ ξ, X ζ ξ σ * regionGlobalWeight A M (p.piecewise ξ ζ) σ)
      fun ζ => ∑ ξ, Y (q.piecewise ξ ζ) ζ σ * regionGlobalWeight A M (q.piecewise ξ ζ) σ)
    (ζ ξ : VirtualConfig A) (σ : V → Fin d) (hne : ¬ ∀ e ∈ p, ξ e = ζ e) : X ζ ξ σ = 0 := by
  have h := hM.agree_mul_eq hpos hXb hXs hXσ hYb hYs hYσ hJ0 hJm h0m hbd hpM hqM hbJ hXY
    ζ (p.piecewise ξ ζ) σ
  have h₁ : agree q (p.piecewise ξ ζ) ζ = 1 :=
    ite_eq_left fun e he =>
      Set.piecewise_eq_of_notMem _ _ _ fun h => h0m h he
  have h₀ : agree p (p.piecewise ξ ζ) ζ = 0 :=
    ite_eq_right fun h' => hne fun e he => by simpa [he] using h' e he
  have e₁ : J.piecewise (p.piecewise ξ ζ) ζ = ζ := by
    funext e
    by_cases h : e ∈ J
    · rw [Set.piecewise_eq_of_mem _ _ _ h, Set.piecewise_eq_of_notMem _ _ _ fun h' => hJ0 h' h]
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
  rw [h₁, h₀, e₁, mul_one, mul_zero, zero_mul] at h
  exact (hXs ζ σ fun e (he : e ∈ p) => by simp [he]).trans
    ((mul_eq_zero.mp h).resolve_left (inv_ne_zero (agreeCount_ne_zero _ _)))

open scoped Classical in
/-- The diagonal entries of the first coefficient do not depend on the labels of its seam, up to the
number of configurations with these labels. -/
theorem RegionBlockedTensorInjective.seam_diagonal {A : Tensor Γ d}
    {M : Finset V} (hM : RegionBlockedTensorInjective A M) (hpos : ∀ e, 0 < A.bondDim e)
    {p q J b : Set (Edge Γ)} {X Y : VirtualConfig A → VirtualConfig A → (V → Fin d) → ℂ}
    (hXb : ∀ ξ σ, DependsOn (fun ζ => X ζ ξ σ) (b ∪ p))
    (hXs : ∀ ζ σ, DependsOn (fun ξ => X ζ ξ σ) p)
    (hXσ : ∀ ζ ξ, DependsOn (X ζ ξ) (M : Set V)ᶜ)
    (hYb : ∀ ξ σ, DependsOn (fun ζ => Y ζ ξ σ) (b ∪ q))
    (hYs : ∀ ζ σ, DependsOn (fun ξ => Y ζ ξ σ) q)
    (hYσ : ∀ ζ ξ, DependsOn (Y ζ ξ) (M : Set V)ᶜ)
    (hJ0 : ∀ ⦃e⦄, e ∈ p → e ∉ J) (hJm : ∀ ⦃e⦄, e ∈ q → e ∉ J) (h0m : ∀ ⦃e⦄, e ∈ p → e ∉ q)
    (hbd : regionBoundaryBonds Γ M ⊆ J ∪ p ∪ q) (hpM : p ⊆ regionBoundaryBonds Γ M)
    (hqM : q ⊆ regionBoundaryBonds Γ M) (hbJ : b ∩ J ⊆ regionBoundaryBonds Γ M)
    (hXY : ∀ σ, AverageEq J
      (fun ζ => ∑ ξ, X ζ ξ σ * regionGlobalWeight A M (p.piecewise ξ ζ) σ)
      fun ζ => ∑ ξ, Y (q.piecewise ξ ζ) ζ σ * regionGlobalWeight A M (q.piecewise ξ ζ) σ)
    (hbq : ∀ ⦃e⦄, e ∈ b → e ∉ q)
    (β ζ : VirtualConfig A) (σ : V → Fin d) :
    agreeCount p ζ * X ζ ζ σ = agreeCount q β * Y (q.piecewise β ζ) β σ := by
  have h := hM.agree_mul_eq hpos hXb hXs hXσ hYb hYs hYσ hJ0 hJm h0m hbd hpM hqM hbJ hXY
    (q.piecewise β ζ) (q.piecewise β ζ) σ
  have hδ : ∀ (s : Set (Edge Γ)) (κ : VirtualConfig A), agree s κ κ = 1 := fun s κ =>
    ite_eq_left fun _ _ => rfl
  simp only [hδ] at h
  have hp : ∀ e ∈ p, q.piecewise β ζ e = ζ e := fun e he =>
    Set.piecewise_eq_of_notMem _ _ _ (h0m he)
  have h₁ : X (q.piecewise β ζ) (q.piecewise β ζ) σ = X ζ ζ σ :=
    (hXs (q.piecewise β ζ) σ hp).trans (hXb ζ σ fun e he => he.elim
      (fun h => Set.piecewise_eq_of_notMem _ _ _ (hbq h)) (hp e))
  have h₂ : Y (q.piecewise β ζ) (q.piecewise β ζ) σ = Y (q.piecewise β ζ) β σ :=
    hYs _ σ fun e he => Set.piecewise_eq_of_mem _ _ _ he
  rw [Set.piecewise_same, Set.piecewise_same, mul_one, mul_one, h₁, h₂,
    agreeCount_congr (s := q) (κ' := β) fun e he => Set.piecewise_eq_of_mem _ _ _ he,
    agreeCount_congr (s := p) (κ' := ζ) hp] at h
  have h₀ := agreeCount_ne_zero p ζ
  have hₘ := agreeCount_ne_zero q β
  field_simp at h
  exact (mul_comm _ _).trans h

end TNLean.PEPS
