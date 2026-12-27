/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Analysis.TraceInequality.TraceHolder

/-!
# Measuring the regional basis

The entropy of the reduced state is bounded by the entropy of a complete
measurement on the region. Grouping the measurement outcomes by any one
of their labels gives an orthogonal decomposition of the pure state.
See §§1–3 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix Entropy
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace WordRecord

variable {X Y U : Type*} [Fintype X] [Fintype Y]

/-- Jensen's inequality for the doubly stochastic matrix of squared overlaps
between the given basis and the eigenbasis. -/
theorem entropy_le_diagonal [DecidableEq X] {ρ : Matrix X X ℂ} (h : ρ.PosSemidef) :
    vonNeumannEntropy ρ h.isHermitian ≤ probabilityEntropy (fun x ↦ (ρ x x).re) := by
  let V := h.isHermitian.eigenvectorUnitary
  let d := h.isHermitian.eigenvalues
  let a (x i : X) := Complex.normSq (V.val x i)
  have he (x : X) : (ρ x x).re = ∑ i, a x i * d i := by
    have e : ρ = V.val * diagonal (fun i ↦ (d i : ℂ)) * V.valᴴ :=
      h.isHermitian.spectral_theorem
    rw [e, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc
    _ = ∑ x, ∑ i, a x i * Real.negMulLog (d i) := by
      have ha (i : X) : ∑ x, a x i = 1 :=
        sum_normSq_col_of_conjTranspose_mul (UnitaryGroup.star_mul_self V) i
      rw [sum_comm]
      simp_rw [← sum_mul, ha, one_mul]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun x _ ↦ ?_
      dsimp only
      rw [he]
      have hrow : ∑ i, a x i = 1 :=
        sum_normSq_row_of_mul_conjTranspose (mem_unitaryGroup_iff.mp V.property) x
      exact Real.concaveOn_negMulLog.le_map_sum
        (fun i _ ↦ Complex.normSq_nonneg _) hrow (fun i _ ↦ h.eigenvalues_nonneg i)

/-- Probability of the regional basis vector indexed by `x`. -/
def mass (Ω : EuclideanSpace ℂ (X × Y)) (x : X) : ℝ := ∑ y, ‖Ω (x, y)‖ ^ 2

omit [Fintype X] in
theorem mass_nonneg (Ω : EuclideanSpace ℂ (X × Y)) (x : X) : 0 ≤ mass Ω x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem mass_sum {Ω : EuclideanSpace ℂ (X × Y)} (hΩ : ‖Ω‖ = 1) :
    ∑ x, mass Ω x = 1 := by
  simpa only [mass, Fintype.sum_prod_type, hΩ, one_pow] using (EuclideanSpace.norm_sq_eq Ω).symm

/-- Measuring the region in any orthonormal basis bounds its entanglement entropy. -/
theorem entropy_le_mass [DecidableEq X] (Ω : EuclideanSpace ℂ (X × Y)) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      probabilityEntropy (mass Ω) := by
  refine (entropy_le_diagonal (posSemidef_vecMulVec_self_star _).partialTraceRight).trans_eq ?_
  congr 1
  funext x
  simp only [mass, partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

variable [DecidableEq U]

/-- The component of the state with regional label `u`. -/
def component (Ω : EuclideanSpace ℂ (X × Y)) (g : X → U) (u : U) :
    EuclideanSpace ℂ (X × Y) :=
  WithLp.toLp 2 fun z ↦ if g z.1 = u then Ω z else 0

theorem component_orthogonal (Ω : EuclideanSpace ℂ (X × Y)) (g : X → U) :
    Pairwise fun u v ↦ ⟪component Ω g u, component Ω g v⟫_ℂ = 0 := by
  intro u v huv
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun z _ ↦ ?_
  by_cases h : g z.1 = u
  · simp [component, h, huv]
  · simp [component, h]

omit [Fintype X] [Fintype Y] in
theorem component_sum [Fintype U] (Ω : EuclideanSpace ℂ (X × Y)) (g : X → U) :
    ∑ u, component Ω g u = Ω := by
  ext z
  simp [component]

/-- Expectation of an observable of the label. -/
theorem component_expectation [Fintype U] (Ω : EuclideanSpace ℂ (X × Y))
    (g : X → U) (f : U → ℝ) :
    ∑ u, ‖component Ω g u‖ ^ 2 * f u = ∑ x, mass Ω x * f (g x) := by
  rw [← sum_fiberwise univ g (fun x ↦ mass Ω x * f (g x))]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_mul, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : g x = u <;> simp [component, hx, mass]

end WordRecord
