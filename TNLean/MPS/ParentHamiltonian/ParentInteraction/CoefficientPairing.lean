/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.Ring
public import QICLean.Analysis.Order.PosSemidefCommute

/-!
# The \(\ell^2\) pairing of coefficient vectors

A vector of the \(N\)-site space is a function on configurations. Transported to the
\(\ell^2\) space of the same functions, the inner product of two vectors is the sum
over configurations of \(\overline{f(\sigma)}\,g(\sigma)\). Precomposing
configurations with a transposition of two sites permutes the configurations, so it
leaves such sums unchanged and moves from one argument of the pairing to the other.

An operator on the coefficient vectors whose transport to the \(\ell^2\) space is
positive has only nonnegative eigenvalues.

Also includes the elementary coefficient-minor obstruction for incompatible
overlapping one-dimensional windows (`eq_zero_of_overlapping_one_dimensional_sections`).

## Main results
* `MPSTensor.sum_cfg_comp_swap`
* `MPSTensor.inner_withLpLinearEquiv_symm`
* `MPSTensor.sum_conj_mul_comp_swap`
* `LinearMap.IsPositive.nonneg_of_apply_eq_smul`
* `MPSTensor.nonneg_of_hasEigenvalue_of_isPositive_conj`
* `MPSTensor.eq_zero_of_overlapping_one_dimensional_sections`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace MPSTensor

section

variable {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}

omit [DecidableEq α] in
/-- Precomposing configurations with a transposition of two sites permutes the
configurations, so it leaves sums over all configurations unchanged. -/
theorem sum_cfg_comp_swap {M : Type*} [AddCommMonoid M] (f : (Fin L → α) → M) (a b : Fin L) :
    ∑ σ : (Fin L → α), f (σ ∘ Equiv.swap a b) = ∑ σ, f σ :=
  Fintype.sum_equiv ((Equiv.swap a b).arrowCongr (Equiv.refl _)) _ _ fun _ => rfl

omit [DecidableEq α] in
/-- The inner product of two coefficient vectors transported to the \(\ell^2\) space
is the sum over configurations of \(\overline{f(\sigma)}\,g(\sigma)\). -/
theorem inner_withLpLinearEquiv_symm (f g : NSiteSpace α L) :
    ⟪(WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm f,
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm g⟫_ℂ =
      ∑ σ, conj (f σ) * g σ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq α] in
/-- Moving one transposition of sites from the right to the left argument of the
\(\ell^2\) pairing of coefficient vectors. -/
theorem sum_conj_mul_comp_swap (f g : NSiteSpace α L) (a b : Fin L) :
    ∑ σ, conj (f σ) * g (σ ∘ Equiv.swap a b) =
      ∑ σ, conj (f (σ ∘ Equiv.swap a b)) * g σ := by
  classical
  rw [← sum_cfg_comp_swap (fun σ => conj (f σ) * g (σ ∘ Equiv.swap a b)) a b]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Function.comp_def, Equiv.swap_apply_self]

omit [DecidableEq α] in
/-- An operator on coefficient vectors whose transport to the \(\ell^2\) space is
positive has only nonnegative eigenvalues. -/
theorem nonneg_of_hasEigenvalue_of_isPositive_conj {T : NSiteSpace α L →ₗ[ℂ] NSiteSpace α L}
    (hT : ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.toLinearMap ∘ₗ T ∘ₗ
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).toLinearMap).IsPositive)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue T μ) : 0 ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  set e := WithLp.linearEquiv 2 ℂ (NSiteSpace α L)
  refine hT.nonneg_of_apply_eq_smul (v := e.symm v) (by simpa using hv.2) ?_
  simp [Module.End.mem_eigenspace_iff.1 hv.1]

end

/-- Two overlapping one-dimensional coefficient sections are incompatible
when the left window has a nonzero two-by-two minor. No global state,
rank equality or purity conclusion is supplied.
This is elementary finite tensor-product algebra underlying the
short-volume investigation of SPWC10, Theorem 5, lines 850--880. -/
theorem eq_zero_of_overlapping_one_dimensional_sections
    {α β γ : Type*} (W : α → β → ℂ) (V : β → γ → ℂ)
    (a₀ a₁ : α) (b₀ b₁ : β)
    (hminor : W a₀ b₀ * W a₁ b₁ - W a₀ b₁ * W a₁ b₀ ≠ 0)
    (ψ : α → β → γ → ℂ)
    (hleft : ∀ c, ∃ f : ℂ, ∀ a b, ψ a b c = f * W a b)
    (hright : ∀ a, ∃ g : ℂ, ∀ b c, ψ a b c = g * V b c) :
    ∀ a b c, ψ a b c = 0 := by
  classical
  let f : γ → ℂ := fun c ↦ Classical.choose (hleft c)
  let g : α → ℂ := fun a ↦ Classical.choose (hright a)
  have hL (a b c) : ψ a b c = f c * W a b := Classical.choose_spec (hleft c) a b
  have hR (a b c) : ψ a b c = g a * V b c := Classical.choose_spec (hright a) b c
  have hmatch (a b c) : f c * W a b = g a * V b c := (hL a b c).symm.trans (hR a b c)
  have hf (c : γ) : f c = 0 := by
    have hprod : (W a₀ b₀ * W a₁ b₁ - W a₀ b₁ * W a₁ b₀) * (f c) ^ 2 = 0 := by
      calc
        _ = (f c * W a₀ b₀) * (f c * W a₁ b₁) -
            (f c * W a₀ b₁) * (f c * W a₁ b₀) := by ring
        _ = (g a₀ * V b₀ c) * (g a₁ * V b₁ c) -
            (g a₀ * V b₁ c) * (g a₁ * V b₀ c) := by rw [hmatch, hmatch, hmatch, hmatch]
        _ = 0 := by ring
    have hpow := (mul_eq_zero.mp hprod).resolve_left hminor
    rw [pow_two] at hpow
    exact (mul_eq_zero.mp hpow).elim id id
  intro a b c
  rw [hL, hf, zero_mul]

end MPSTensor
