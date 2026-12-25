/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Logic.Function.DependsOn
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Averages over the labels of a set of bonds

Let every bond \(e\) carry a finite label set. For a set \(s\) of bonds, `bondAverage s f` is the
average of a function \(f\) of all labels over the labels on \(s\), the other labels being kept.
Contracting two tensors along \(s\) is such an average, up to normalization, and the averages
satisfy \(\mathbb E_s\mathbb E_t=\mathbb E_{s\cup t}\). The relation `AverageEq s f g`, equality of
the averages over \(s\), may be multiplied by every function that does not depend on \(s\).

These are the elementary identities behind the arguments that invert an injective region and grow
it back: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2048--2095.
-/

@[expose] public section

open scoped BigOperators

namespace TNLean.PEPS

variable {E : Type*} {D : E → Type*} [Fintype (∀ e, D e)]

open scoped Classical in
/-- Exchanging the labels on a set of bonds between two configurations. -/
theorem sum_sum_exchange (s : Set E) (F : (∀ e, D e) → (∀ e, D e) → ℂ) :
    ∑ ζ, ∑ ξ, F ζ ξ = ∑ ζ, ∑ ξ, F (s.piecewise ξ ζ) (s.piecewise ζ ξ) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let i : ((∀ e, D e) × (∀ e, D e)) → ((∀ e, D e) × (∀ e, D e)) :=
    fun p => (s.piecewise p.2 p.1, s.piecewise p.1 p.2)
  have hi : Function.Involutive i := by
    intro p
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ s <;> simp [i, he]
  exact (Fintype.sum_bijective i hi.bijective _ _ fun _ => rfl).symm

open scoped Classical in
/-- The average of a function of virtual labels over the labels on a set of bonds. -/
noncomputable def bondAverage (s : Set E) (f : (∀ e, D e) → ℂ) (ζ : ∀ e, D e) : ℂ :=
  (Fintype.card (∀ e, D e) : ℂ)⁻¹ * ∑ ω, f (s.piecewise ω ζ)

private theorem card_ne_zero_of_config (ζ : ∀ e, D e) : (Fintype.card (∀ e, D e) : ℂ) ≠ 0 :=
  have : Nonempty (∀ e, D e) := ⟨ζ⟩
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- An average does not change the sum over all labels. -/
theorem sum_bondAverage (s : Set E) (f : (∀ e, D e) → ℂ) :
    ∑ ζ, bondAverage s f ζ = ∑ ζ, f ζ := by
  have h := sum_sum_exchange s fun ζ _ => f ζ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h
  rcases isEmpty_or_nonempty (∀ e, D e) with h' | ⟨⟨ζ⟩⟩
  · simp
  · simp only [bondAverage, ← Finset.mul_sum]
    rw [← h, inv_mul_cancel_left₀ (card_ne_zero_of_config ζ)]

/-- Successive averages combine. -/
theorem bondAverage_bondAverage (s t : Set E) (f : (∀ e, D e) → ℂ) :
    bondAverage s (bondAverage t f) = bondAverage (s ∪ t) f := by
  classical
  funext ζ
  have h : ∀ ω ω' : ∀ e, D e, t.piecewise (t.piecewise ω ω') (s.piecewise (t.piecewise ω' ω) ζ) =
      (s ∪ t).piecewise ω ζ := by
    intro ω ω'
    funext e
    by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp [Set.piecewise, hs, ht]
  unfold bondAverage
  rw [← Finset.mul_sum, sum_sum_exchange t fun ω ω' => f (t.piecewise ω' (s.piecewise ω ζ))]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ (card_ne_zero_of_config ζ)]
  congr! 4

/-- A factor that does not depend on the averaged labels can be taken out. -/
theorem bondAverage_mul {s : Set E} {f : (∀ e, D e) → ℂ} (hf : DependsOn f sᶜ)
    (g : (∀ e, D e) → ℂ) :
    bondAverage s (fun ξ => f ξ * g ξ) = fun ζ => f ζ * bondAverage s g ζ := by
  classical
  funext ζ
  unfold bondAverage
  rw [mul_left_comm, Finset.mul_sum (f := fun ω => g (s.piecewise ω ζ))]
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => ?_)
  exact congrArg (· * _) (hf fun e he => Set.piecewise_eq_of_notMem s ω ζ he)

/-- A function that does not depend on the averaged labels is its own average. -/
theorem bondAverage_eq_self {s : Set E} {f : (∀ e, D e) → ℂ} (hf : DependsOn f sᶜ) :
    bondAverage s f = f := by
  classical
  funext ζ
  unfold bondAverage
  rw [Finset.sum_congr rfl fun ω _ => hf fun e he => Set.piecewise_eq_of_notMem s ω ζ he,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (card_ne_zero_of_config ζ)]

/-- An average does not depend on the averaged labels. -/
theorem dependsOn_bondAverage {s t : Set E} {f : (∀ e, D e) → ℂ} (hf : DependsOn f t) :
    DependsOn (bondAverage s f) (t \ s) := by
  classical
  intro ζ ξ h
  unfold bondAverage
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => hf fun e he => ?_)
  by_cases hs : e ∈ s
  · simp [hs]
  · simpa [hs] using h e ⟨he, hs⟩

/-- Only the averaged labels on which the function depends matter. -/
theorem bondAverage_congr_set {s t u : Set E} {f : (∀ e, D e) → ℂ} (hf : DependsOn f u)
    (h : ∀ e ∈ u, e ∈ s ↔ e ∈ t) : bondAverage s f = bondAverage t f := by
  classical
  funext ζ
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => hf fun e he => ?_)
  by_cases hs : e ∈ s
  · simp [hs, (h e he).mp hs]
  · have ht : e ∉ t := fun ht => hs ((h e he).mpr ht)
    simp [hs, ht]

open scoped Classical in
/-- Prescribing labels outside the averaged bonds commutes with the average. -/
theorem bondAverage_prescribe {s t : Set E} (hst : Disjoint t s) (f : (∀ e, D e) → ℂ)
    (ξ : ∀ e, D e) :
    bondAverage s (fun ζ => f (t.piecewise ξ ζ)) =
      fun ζ => bondAverage s f (t.piecewise ξ ζ) := by
  funext ζ
  refine congrArg _ (Finset.sum_congr rfl fun ω _ => congrArg f (funext fun e => ?_))
  by_cases ht : e ∈ t
  · simp [ht, Set.disjoint_left.mp hst ht]
  · by_cases hs : e ∈ s <;> simp [ht, hs]

omit [Fintype (∀ e, D e)] in
open scoped Classical in
/-- Prescribing labels removes the dependence on them. -/
theorem dependsOn_prescribe {t u : Set E} {f : (∀ e, D e) → ℂ} (hf : DependsOn f u)
    (ξ : ∀ e, D e) : DependsOn (fun ζ => f (t.piecewise ξ ζ)) (u \ t) := by
  intro ζ ζ' h
  refine hf fun e he => ?_
  by_cases ht : e ∈ t
  · simp [ht]
  · simpa [ht] using h e ⟨he, ht⟩

omit [Fintype (∀ e, D e)] in
open scoped Classical in
/-- Prescribing labels on which a function does not depend has no effect. -/
theorem prescribe_eq_self {t u : Set E} {f : (∀ e, D e) → ℂ} (hf : DependsOn f u)
    (h : u ⊆ tᶜ) (ξ ζ : ∀ e, D e) : f (t.piecewise ξ ζ) = f ζ :=
  hf fun _ he => Set.piecewise_eq_of_notMem _ _ _ (h he)

/-! ### Equality after an average -/

/-- Two functions of the virtual labels have the same average over a set of bonds. -/
def AverageEq (s : Set E) (f g : (∀ e, D e) → ℂ) : Prop :=
  bondAverage s f = bondAverage s g

namespace AverageEq

variable {s t u : Set E} {f g h : (∀ e, D e) → ℂ}

/-- Equality of averages is symmetric. -/
theorem symm (hfg : AverageEq s f g) : AverageEq s g f :=
  Eq.symm hfg

/-- Equality of averages is transitive. -/
theorem trans (hfg : AverageEq s f g) (hgh : AverageEq s g h) : AverageEq s f h :=
  Eq.trans hfg hgh

/-- Equal averages over a set of bonds are equal over every larger set. -/
theorem mono (hfg : AverageEq s f g) (hst : s ⊆ t) : AverageEq t f g := by
  have h : ∀ k : (∀ e, D e) → ℂ, bondAverage t k = bondAverage t (bondAverage s k) := fun k => by
    rw [bondAverage_bondAverage, Set.union_eq_self_of_subset_right hst]
  rw [AverageEq, h f, h g, hfg]

/-- Both functions may be rewritten pointwise. -/
theorem congr {f' g' : (∀ e, D e) → ℂ} (hfg : AverageEq s f g) (hf : ∀ ζ, f' ζ = f ζ)
    (hg : ∀ ζ, g' ζ = g ζ) : AverageEq s f' g' := by
  rwa [funext hf, funext hg]

/-- Functions with equal averages have the same sum over all labels. -/
theorem sum_eq (hfg : AverageEq s f g) : ∑ ζ, f ζ = ∑ ζ, g ζ := by
  rw [← sum_bondAverage s f, ← sum_bondAverage s g, hfg]

/-- Both sides may be multiplied by a function that does not depend on the averaged labels. -/
theorem mul_left (hfg : AverageEq s f g) (hh : DependsOn h sᶜ) :
    AverageEq s (fun ζ => h ζ * f ζ) fun ζ => h ζ * g ζ := by
  rw [AverageEq, bondAverage_mul hh, bondAverage_mul hh, hfg]

/-- Averages need be taken only over bonds on which one of the two functions depends. -/
theorem of_dependsOn (hfg : AverageEq s f g) (hf : DependsOn f u) (hg : DependsOn g u)
    (h : ∀ e ∈ u, e ∈ s → e ∈ t) : AverageEq t f g := by
  have h' : ∀ {k : (∀ e, D e) → ℂ}, DependsOn k u → bondAverage (s ∩ t) k = bondAverage s k :=
    fun hk => bondAverage_congr_set hk fun e he => ⟨fun h => h.1, fun hs => ⟨hs, h e he hs⟩⟩
  exact AverageEq.mono (s := s ∩ t) (by rw [AverageEq, h' hf, h' hg, hfg]) Set.inter_subset_right

open scoped Classical in
/-- Labels outside the averaged bonds may be prescribed. -/
theorem prescribe (hfg : AverageEq s f g) (hst : Disjoint t s) (ξ : ∀ e, D e) :
    AverageEq s (fun ζ => f (t.piecewise ξ ζ)) fun ζ => g (t.piecewise ξ ζ) := by
  rw [AverageEq, bondAverage_prescribe hst, bondAverage_prescribe hst, hfg]

end AverageEq

/-! ### Generalized inverses -/

/-- Every finite matrix has a generalized inverse. -/
theorem exists_mul_mul_eq_self {X I : Type*} [Fintype X] [Fintype I] (K : Matrix X I ℂ) :
    ∃ Q : Matrix I X ℂ, K * Q * K = K := by
  classical
  let f := K.mulVecLin
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q, hq⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' q, Matrix.toLin'.injective ?_⟩
  change (K * LinearMap.toMatrix' q * K).mulVecLin = K.mulVecLin
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  refine LinearMap.ext fun x => ?_
  have h1 : q (f x) = g (f.rangeRestrict x) := LinearMap.congr_fun hq (f.rangeRestrict x)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))
  change f (q (f x)) = f x
  rw [h1]
  exact h2

/-! ### Projecting a coefficient onto the range of a factor -/

open scoped Classical in
/-- Suppose that \(Xa\) and \(bY\) have the same average over \(J\), even when the labels on a set
\(c\) of bonds are prescribed separately in the two factors of each product. Then \(X\) differs
from a combination of the functions \(b\), with the labels outside \(q\) as parameters, by a
function whose product with \(a\) averages to zero. Here \(q\) contains the labels that \(X\) and
\(b\) share, and \(S\) is a set of sites on which \(a\) and \(Y\) do not depend. -/
theorem exists_sub_bondAverage_eq_zero {V P : Type*} [Finite (V → P)] {c q J : Set E}
    {S T : Set V} {bX ba bb bY : Set E} {X Y a b : (∀ e, D e) → (V → P) → ℂ}
    (hX : ∀ σ, DependsOn (fun ζ => X ζ σ) bX) (hXs : ∀ ζ, DependsOn (X ζ) T)
    (ha : ∀ σ, DependsOn (fun ζ => a ζ σ) ba) (has : ∀ ζ, DependsOn (a ζ) Sᶜ)
    (hb : ∀ σ, DependsOn (fun ζ => b ζ σ) bb) (hbs : ∀ ζ, DependsOn (b ζ) S)
    (hY : ∀ σ, DependsOn (fun ζ => Y ζ σ) bY) (hYs : ∀ ζ, DependsOn (Y ζ) Sᶜ)
    (locX : ∀ e ∈ bX, (e ∈ c → e ∈ q) ∧ (e ∈ q → e ∉ c → e ∉ J))
    (loca : ∀ e ∈ ba, (e ∈ c ↔ e ∈ q))
    (locb : ∀ e ∈ bb, (e ∈ c → e ∈ q) ∧ (e ∈ q → e ∉ c → e ∉ J) ∧ (e ∉ q → e ∈ J))
    (locY : ∀ e ∈ bY, (e ∈ c ↔ e ∈ q))
    (h : ∀ ζ₀ ξ σ, AverageEq J (fun ζ => X (c.piecewise ζ₀ ζ) σ * a (c.piecewise ξ ζ) σ)
      fun ζ => b (c.piecewise ζ₀ ζ) σ * Y (c.piecewise ξ ζ) σ) :
    ∃ Z : (∀ e, D e) → (∀ e, D e) → (V → P) → ℂ,
      (∀ ω σ, DependsOn (fun ζ => Z ω ζ σ) (bX \ q)) ∧ (∀ ω ζ, DependsOn (Z ω ζ) (T \ S)) ∧
      ∀ ζ₀ ξ σ, bondAverage J (fun ζ => (X (c.piecewise ζ₀ ζ) σ -
        ∑ ω, b (q.piecewise (c.piecewise ζ₀ ζ) ω) σ * Z ω (c.piecewise ζ₀ ζ) σ) *
          a (c.piecewise ξ ζ) σ) = 0 := by
  have := Fintype.ofFinite (V → P)
  let K : Matrix ((∀ e, D e) × (V → P)) (∀ e, D e) ℂ := fun p ω => b (q.piecewise p.1 ω) p.2
  obtain ⟨Q, hQ⟩ := exists_mul_mul_eq_self K
  let Z : (∀ e, D e) → (∀ e, D e) → (V → P) → ℂ := fun ω ζ σ =>
    ∑ p, Q ω p * X (q.piecewise p.1 ζ) (S.piecewise p.2 σ)
  refine ⟨Z, fun ω σ ζ ξ hζ => ?_, fun ω ζ σ τ hσ => ?_, fun ζ₀ ξ σ => funext fun ζ => ?_⟩
  · refine Finset.sum_congr rfl fun p _ => congrArg _ (hX _ fun e he => ?_)
    by_cases hq : e ∈ q
    · simp [hq]
    · simpa [hq] using hζ e ⟨he, hq⟩
  · refine Finset.sum_congr rfl fun p _ => congrArg _ (hXs _ fun v hv => ?_)
    by_cases hS : v ∈ S
    · simp [hS]
    · simpa [hS] using hσ v ⟨hv, hS⟩
  let L : (∀ e, D e) × (V → P) → ℂ := fun p => (Fintype.card (∀ e, D e) : ℂ)⁻¹ * ∑ ω,
    X (q.piecewise p.1 (c.piecewise ζ₀ (J.piecewise ω ζ))) (S.piecewise p.2 σ) *
      a (c.piecewise ξ (J.piecewise ω ζ)) σ
  let y : (∀ e, D e) → ℂ := fun ω => (Fintype.card (∀ e, D e) : ℂ)⁻¹ *
    Y (c.piecewise ξ (J.piecewise ω ζ)) σ
  let p₀ : (∀ e, D e) × (V → P) := (c.piecewise ζ₀ ζ, σ)
  -- the averages of `X a` lie in the range of `K`
  have hL : ∀ p, L p = ∑ ω, K p ω * y ω := by
    intro p
    have h' := congrFun (h p.1 ξ (S.piecewise p.2 σ)) (q.piecewise p.1 ζ)
    unfold bondAverage at h'
    refine Eq.trans ?_ (h'.trans ?_)
    · refine congrArg _ (Finset.sum_congr rfl fun ω _ => congrArg₂ _ (hX _ fun e he => ?_)
        ((ha _ fun e he => ?_).trans (has _ fun v hv => ?_)))
      · have := locX e he
        by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ q <;> by_cases h₃ : e ∈ J <;>
          first
          | (simp [Set.piecewise, h₁, h₂, h₃]; done)
          | (exfalso; revert this; simp [h₁, h₂, h₃])
      · have := loca e he
        by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ q <;> by_cases h₃ : e ∈ J <;>
          first
          | (simp [Set.piecewise, h₁, h₂, h₃]; done)
          | (exfalso; revert this; simp [h₁, h₂])
      · exact (Set.piecewise_eq_of_notMem _ _ _ hv).symm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_left_comm]
      refine congrArg₂ _ ((hb _ fun e he => ?_).trans (hbs _ fun v hv => ?_))
        (congrArg _ ((hY _ fun e he => ?_).trans (hYs _ fun v hv => ?_)))
      · have := locb e he
        by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ q <;> by_cases h₃ : e ∈ J <;>
          first
          | (simp [Set.piecewise, h₁, h₂, h₃]; done)
          | (exfalso; revert this; simp [h₁, h₂, h₃])
      · exact Set.piecewise_eq_of_mem _ _ _ hv
      · have := locY e he
        by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ q <;> by_cases h₃ : e ∈ J <;>
          first
          | (simp [Set.piecewise, h₁, h₂, h₃]; done)
          | (exfalso; revert this; simp [h₁, h₂])
      · exact Set.piecewise_eq_of_notMem _ _ _ hv
  have hp₀ : ∑ ω, K p₀ ω * ∑ p, Q ω p * L p = L p₀ := by
    have h₁ : Matrix.mulVec K y = L := funext fun p => (hL p).symm
    change Matrix.mulVec K (Matrix.mulVec Q L) p₀ = L p₀
    rw [← h₁, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ]
  have hXL : (Fintype.card (∀ e, D e) : ℂ)⁻¹ * ∑ ω, X (c.piecewise ζ₀ (J.piecewise ω ζ)) σ *
      a (c.piecewise ξ (J.piecewise ω ζ)) σ = L p₀ := by
    refine congrArg _ (Finset.sum_congr rfl fun ω _ => congrArg (· * _)
      ((hX _ fun e he => ?_).trans (congrArg _ (Set.piecewise_same _ _).symm)))
    have := locX e he
    by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ q <;> by_cases h₃ : e ∈ J <;>
      first
      | (simp [Set.piecewise, h₁, h₂, h₃, p₀]; done)
      | (exfalso; revert this; simp [h₁, h₂, h₃])
  have hK : ∀ ω ω', b (q.piecewise (c.piecewise ζ₀ (J.piecewise ω ζ)) ω') σ = K p₀ ω' := by
    intro ω ω'
    refine hb _ fun e he => ?_
    have := locb e he
    by_cases h₁ : e ∈ c <;> by_cases h₂ : e ∈ q <;> by_cases h₃ : e ∈ J <;>
      first
      | (simp [Set.piecewise, h₁, h₂, h₃, p₀]; done)
      | (exfalso; revert this; simp [h₁, h₂, h₃])
  have hZL : ∀ ω', (Fintype.card (∀ e, D e) : ℂ)⁻¹ * ∑ ω,
      Z ω' (c.piecewise ζ₀ (J.piecewise ω ζ)) σ * a (c.piecewise ξ (J.piecewise ω ζ)) σ =
        ∑ p, Q ω' p * L p := by
    intro ω'
    simp only [Z, L, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ω _ => ?_
    ring
  unfold bondAverage
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, hK]
  rw [hXL, ← hp₀, Pi.zero_apply, sub_eq_zero]
  simp only [← hZL, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  ring

end TNLean.PEPS
