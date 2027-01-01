/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Localize

/-!
# Cutting the intertwiner off both cores

For a site in the first core use the swap of its complement.
For a site in the second core use the swap of the first region.
Both estimates concern exactly the same operator.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

open GaussianFilter
open scoped NNReal

/-- An inhomogeneous collar. Points of either core may have
different clearances from the outside of their own region. -/
structure Collar (d : V → V → ℝ) (A C X Y : Finset V) (r : V → ℝ) : Prop where
  disjoint : Disjoint A C
  left : X ⊆ A
  right : Y ⊆ C
  left_clear : ∀ x ∈ X, ∀ y ∉ A, r x ≤ d x y
  right_clear : ∀ x ∈ Y, ∀ y ∉ C, r x ≤ d x y

variable {H : Matrix (V → Fin q) (V → Fin q) ℂ} {v : ℝ} {d : V → V → ℝ}
  {A C X Y : Finset V} {r : V → ℝ}

theorem Collar.filter (hc : Collar d A C X Y r) (hH : H.IsHermitian)
    (hp : Propagates (reindex (pack V q) (pack V q) (doubledHamiltonian H)) d v)
    (hv : 0 ≤ v) (η : ℝ≥0) (T : ℝ)
    {W : Matrix (V → Fin (q * q)) (V → Fin (q * q)) ℂ}
    (hW : W ∈ supportedOperators (fun _ ↦ Fin (q * q)) (A ∪ C)ᶜ) :
    let H₂ := reindex (pack V q) (pack V q) (doubledHamiltonian H)
    let F := exchange q A
    ∃ M ∈ supportedOperators (fun _ ↦ Fin (q * q)) (X ∪ Y)ᶜ, ‖M‖ ≤ ‖W‖ ∧
      ‖M - gaussianIntertwinerTruncated η T (F * H₂ * Fᴴ) H₂ W‖ ≤
        ‖W‖ * 4 * Real.exp (v * T) * ∑ x ∈ X ∪ Y, Real.exp (-r x) := by
  intro H₂ F
  have hh : H₂.IsHermitian := (PlaneInteraction.doubledHamiltonian_isHermitian hH).reindex _
  have hk : (F * H₂ * Fᴴ).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hh.eq, mul_assoc]
  apply hp.localize hv hh hk
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨Aᶜ, exchange q Aᶜ, by simpa using hc.left hx,
      supportedOperators_mono (compl_le_compl Finset.subset_union_left) hW,
      exchange_unitary _ _, exchange_supported _ _, (exchange_twist H A).symm,
      fun y hy ↦ hc.left_clear x hx y (Finset.mem_compl.mp hy)⟩
  · exact ⟨Cᶜ, F, by simpa using hc.right hx,
      supportedOperators_mono (compl_le_compl Finset.subset_union_right) hW,
      exchange_unitary _ _, supportedOperators_mono (show A ⊆ Cᶜ from
        fun _ ha ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hc.disjoint ha))
        (exchange_supported q A), rfl,
      fun y hy ↦ hc.right_clear x hx y (Finset.mem_compl.mp hy)⟩

end TNLean.PEPS.Approximation.Tips
