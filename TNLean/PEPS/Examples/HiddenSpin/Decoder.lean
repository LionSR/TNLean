/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.Tensor
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.Ring

/-!
# Local recovery of the hidden spin distribution

After a physical basis measurement, each vertex independently samples its spin from the
conditional law given its incident labels. Averaging a function through this channel preserves
its support and its supremum bound. For functions of disjoint regions it preserves products.
This allows bounded nonlinear tests of block magnetizations in the underlying classical model.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
  {q d : ℕ} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

/-- The product distribution of the hidden spins given a physical configuration.
This also gives a local sampling rule on configurations of zero PEPS amplitude. -/
def posterior (σ : V → Fin d) (s : V → α) : ℝ :=
  ∏ v, w v ((L v).symm (σ v)) (s v) / ∑ a, w v ((L v).symm (σ v)) a

/-- Average a hidden observable by locally sampling spins at fixed physical letters. -/
def decode (f : (V → α) → ℝ) (σ : V → Fin d) : ℝ :=
  ∑ s, posterior L w σ s * f s

variable [Nonempty α] {w} (hw : ∀ v t a, 0 < w v t a)

include hw

/-- The conditional distribution has mass one at every physical configuration. -/
lemma sum_posterior (σ : V → Fin d) : (∑ s, posterior L w σ s) = 1 := by
  let p (v : V) := w v ((L v).symm (σ v))
  unfold posterior
  rw [← Fintype.prod_sum (fun v a ↦ p v a / ∑ b, p v b)]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (Finset.sum_pos (fun a _ ↦ hw v _ a) Finset.univ_nonempty).ne'

lemma abs_decode_le_one {f : (V → α) → ℝ} (hf : ∀ s, |f s| ≤ 1) (σ : V → Fin d) :
    |decode L w f σ| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_posterior L hw σ).le)
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hp : 0 ≤ posterior L w σ s := Finset.prod_nonneg fun v _ ↦
    div_nonneg (hw _ _ _).le (Finset.sum_nonneg fun a _ ↦ (hw _ _ _).le)
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (hf _)

/-- The decoded law is exactly the hidden marginal. -/
theorem decode_moment [DecidableRel G.Adj] (f : (V → α) → ℝ) :
    (∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 * decode L w f σ) =
      ∑ s, hiddenWeight w s * f s := by
  rw [diagonal_moment L hw, sum_hiddenWeight_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [decode, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, posterior, ← Finset.prod_mul_distrib]
  refine congrArg (· * f s) (Finset.prod_congr rfl fun v _ ↦ ?_)
  simp only [matched, Equiv.symm_apply_apply]
  exact mul_div_cancel₀ _ (Finset.sum_pos (fun a _ ↦ hw v _ a) Finset.univ_nonempty).ne'

variable {A B : Finset V} {f g : (V → α) → ℝ}

/-- Exchange the spins in `A` between two independent samples. -/
private lemma decode_swap (hA : DependsOn f A) (hB : DependsOn g B) (hab : Disjoint A B)
    {σ τ : V → Fin d} (he : ∀ v ∈ A, σ v = τ v) :
    decode L w (fun s ↦ f s * g s) σ = decode L w g σ * decode L w f τ := by
  let swap (z : (V → α) × (V → α)) :=
    (fun v ↦ if v ∈ A then z.2 v else z.1 v, fun v ↦ if v ∈ A then z.1 v else z.2 v)
  have hi : Function.Involutive swap := by
    intro z
    ext v <;> by_cases hv : v ∈ A <;> simp [swap, hv]
  let p := Function.Involutive.toPerm swap hi
  let P := posterior L w
  have hp (s t) : P σ s * P τ t = P σ (swap (s, t)).1 * P τ (swap (s, t)).2 := by
    simp only [P, posterior, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ A
    · simp only [swap, ite_eq_left hv, he v hv, mul_comm]
    · simp only [swap, ite_eq_right hv]
  rw [← mul_one (decode _ _ _ σ), ← sum_posterior L hw τ]
  unfold decode
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv p _ _ fun ⟨s, t⟩ ↦ ?_
  have hf : f (swap (s, t)).2 = f s :=
    hA fun v hv ↦ ite_eq_left (show v ∈ A from hv)
  have hg : g (swap (s, t)).1 = g s :=
    hB fun v hv ↦ ite_eq_right (Finset.disjoint_right.mp hab hv)
  change P σ s * (f s * g s) * P τ t =
    P σ (swap (s, t)).1 * g (swap (s, t)).1 * (P τ (swap (s, t)).2 * f (swap (s, t)).2)
  rw [hf, hg, mul_right_comm (P σ s), hp]
  ring

/-- A hidden observable on a region gives a physical observable on the same region. -/
theorem decode_dependsOn (hf : DependsOn f A) : DependsOn (decode L w f) A := by
  intro σ τ h
  have h1 : decode L w (fun _ ↦ 1) σ = 1 := by simpa [decode] using sum_posterior L hw σ
  have hg : DependsOn (fun _ : V → α ↦ (1 : ℝ)) (↑(∅ : Finset V) : Set V) :=
    fun _ _ _ ↦ rfl
  simpa only [h1, mul_one, one_mul] using
    decode_swap L hw hf hg (Finset.disjoint_empty_right _) (σ := σ) (τ := τ) h

/-- Independent sampling commutes with products on disjoint supports. -/
theorem decode_mul (hf : DependsOn f A) (hg : DependsOn g B) (hab : Disjoint A B)
    (σ : V → Fin d) : decode L w (fun s ↦ f s * g s) σ = decode L w f σ * decode L w g σ :=
  (decode_swap L hw hf hg hab (σ := σ) (τ := σ) fun _ _ ↦ rfl).trans (mul_comm _ _)

end TNLean.PEPS.HiddenSpin
