/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.StripTransition
public import TNLean.PEPS.Approximation.Cover.PositiveEvolution

/-!
# Local estimates away from one seam

Marginal agreement controls the squared norm of any supported
operator applied to either vector. A contraction on the opposite side
of the cut can be left in place. This applies both to the original
surgery and to an enlarged space carrying all auxiliary systems.
-/

@[expose] public section

open ManyBody Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {J : Finset V}
    {Q R p w : EuclideanSpace ℂ (Config X)}
    {A C G P : Matrix (Config X) (Config X) ℂ} {μ α d δ η T : ℝ} {s : ℝ≥0}

variable {M K : Matrix (Config X) (Config X) ℂ}

theorem AgreesOn.scaled (h : AgreesOn J p w μ) (hK : K ∈ supportedOperators X J) :
    ‖amplitude p p K - amplitude w w K‖ ≤ μ * ‖K‖ := by
  by_cases hn : K = 0
  · simp [hn]
  have hk := norm_pos_iff.mpr hn
  let c := (‖K‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖K‖⁻¹ := by simp [c]
  have ht := h _ ((supportedOperators X J).smul_mem hK c)
    (by rw [norm_smul, hc, inv_mul_cancel₀ hk.ne'])
  rw [map_smul, map_smul, ← smul_sub, norm_smul, hc, inv_mul_le_iff₀ hk, mul_comm] at ht
  exact ht

theorem AgreesOn.squared_action (h : AgreesOn J p w μ) (hK : K ∈ supportedOperators X J) :
    ‖toEuclideanLin K w‖ ^ 2 ≤ ‖toEuclideanLin K p‖ ^ 2 + μ * ‖K‖ ^ 2 := by
  have hk : Kᴴ ∈ supportedOperators X J := star_mem hK
  have he := h.scaled (mul_mem hk hK)
  rw [norm_sub_rev, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self,
    star_eq_conjTranspose] at he
  have ht := (re_le_norm _).trans he
  rw [sub_re] at ht
  rw [← energy_gram, ← energy_gram, energy, energy, sq ‖K‖]
  linarith

/-- Only the comparison test K needs exact support. -/
theorem AgreesOn.local_action (h : AgreesOn J p w μ)
    (hw : ‖w‖ ≤ 1) (hK : K ∈ supportedOperators X J)
    (hc : C ∈ supportedOperators X Jᶜ) (hn : ‖C‖ ≤ 1)
    (hm : ‖M - K‖ ≤ α) (hk : ‖toEuclideanLin K p‖ ≤ η) :
    ‖toEuclideanLin M (toEuclideanLin C w)‖ ≤
      α + Real.sqrt (η ^ 2 + μ * ‖K‖ ^ 2) := by
  have hcw := (norm_toEuclideanLin_apply_le_of_norm_le_one hn w).trans hw
  have h₁ : ‖toEuclideanLin M (toEuclideanLin C w) -
      toEuclideanLin K (toEuclideanLin C w)‖ ≤ α := by
    rw [← LinearMap.sub_apply, ← map_sub]
    exact (norm_toEuclideanLin_apply_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hcw).trans hm)
  have h₂ : ‖toEuclideanLin K (toEuclideanLin C w)‖ ≤
      Real.sqrt (η ^ 2 + μ * ‖K‖ ^ 2) := by
    rw [← toEuclideanLin_mul_apply,
      (commute_of_mem_supportedOperators_of_disjoint hK hc disjoint_compl_right).eq,
      toEuclideanLin_mul_apply]
    exact (norm_toEuclideanLin_apply_le_of_norm_le_one hn _).trans (Real.le_sqrt_of_sq_le
      ((h.squared_action hK).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hk _) le_rfl)))
  rw [norm_sub_rev] at h₁
  exact (norm_le_norm_add_norm_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (add_comm _ _))

end TNLean.PEPS.TorusCover
