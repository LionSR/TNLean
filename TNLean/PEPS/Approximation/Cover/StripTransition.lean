/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.SplitEvolution
public import QICLean.ManyBody.Sites.NearbyUnitary

/-!
# Suppressing transitions off a retained strip

An approximate fixed vector orthogonal to the reference state is
distinguishable on any strip whose exterior passes the filtered test.
If it is lifted by a contraction away from that strip, it therefore
has small overlap with every vector with the reference strip marginal.
The latter step uses the supported form of Uhlmann's theorem.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {p v : EuclideanSpace ℂ n} {s : ℝ≥0} {T δ : ℝ}

/-- A scalar test of the filtered observable, only on the reference vector.
Its use requires no spectral assumption on A. -/
theorem small_transition (hA : A.IsHermitian) (hp : ‖p‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ho : ⟪v, p⟫_ℂ = 0) (hB : ‖B‖ ≤ 1) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hinv : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (hermitianUnitaryPath A t) v - v‖ ≤ δ)
    {α : ℝ} {x : ℂ}
    (ht : ‖toEuclideanLin (window A s * B) p - x • p‖ ≤ α) :
    ‖amplitude v p B‖ ≤ α + δ + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2 := by
  let w := toEuclideanLin B p
  have hw : ‖w‖ ≤ 1 := (norm_toEuclideanLin_apply_le_of_norm_le_one hB p).trans hp
  have hb : ‖amplitude v w (window A s)‖ ≤ α := by
    have hz : ⟪v, x • p⟫_ℂ = 0 := by rw [inner_smul_right, ho, mul_zero]
    rw [toEuclideanLin_mul_apply] at ht
    rw [amplitude_apply, ← sub_zero ⟪v, _⟫_ℂ, ← hz, ← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hv).trans ht)
  have he : ‖amplitude v w (window A s) - ⟪v, w⟫_ℂ‖ ≤
      δ + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2 := by
    apply window_preserved hA hv hw hT hδ
    intro t ht'
    rw [amplitude_apply, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hermitianUnitaryPath_conjTranspose hA,
      ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      (hinv (-t) (by rwa [abs_neg])))
  change ‖⟪v, w⟫_ℂ‖ ≤ _
  rw [add_assoc]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hb he)

open ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {J : Finset V}

/-- Uniform comparison against operators on J, allowing subunit states. -/
def AgreesOn (J : Finset V) (u w : EuclideanSpace ℂ (Config X)) (μ : ℝ) : Prop :=
  ∀ Z ∈ supportedOperators X J, ‖Z‖ ≤ 1 → ‖amplitude u u Z - amplitude w w Z‖ ≤ μ

variable {ξ w u : EuclideanSpace ℂ (Config X)}
    {C : Matrix (Config X) (Config X) ℂ} {μ b : ℝ}

/-- A transition bound on the complement controls every lift by a
contraction on that complement. All other copies and environments
can be included in the same complement. -/
theorem AgreesOn.lift_bound (h : AgreesOn J ((‖ξ‖ : ℂ) • u) ξ μ)
    (hξ : ‖ξ‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hc : C ∈ supportedOperators X Jᶜ) (hn : ‖C‖ ≤ 1)
    (ht : ∀ O ∈ supportedOperators X Jᶜ, ‖O‖ ≤ 1 → ‖amplitude w u O‖ ≤ b) :
    ‖amplitude ξ w C‖ ≤ b + Real.sqrt μ := by
  obtain ⟨U, hU, hJ, he⟩ := exists_supported_unitary_norm_sub_sq_le h
  have hnorm : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU
  have hCJ : Cᴴ ∈ supportedOperators X Jᶜ := star_mem hc
  have hCU : ‖Cᴴ * U‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hnorm).trans
      ((l2_opNorm_conjTranspose C).le.trans hn))
  have hb := ht _ (mul_mem hCJ hJ) hCU
  let y := toEuclideanLin C w
  let z := toEuclideanLin U ((‖ξ‖ : ℂ) • u)
  have h₁ : ‖⟪y, z⟫_ℂ‖ ≤ b := by
    unfold y z
    rw [map_smul, inner_smul_right, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply, norm_mul,
      norm_real, Real.norm_eq_abs, abs_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hξ).trans hb
  have h₂ : ‖⟪y, z⟫_ℂ - ⟪y, ξ⟫_ℂ‖ ≤ Real.sqrt μ := by
    rw [← inner_sub_right]
    have hy := (norm_toEuclideanLin_apply_le_of_norm_le_one hn w).trans hw
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hy).trans (Real.le_sqrt_of_sq_le he))
  rw [amplitude_apply, norm_inner_symm]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add h₁ h₂)

end TNLean.PEPS.TorusCover
