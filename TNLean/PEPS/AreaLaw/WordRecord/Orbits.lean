/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.AreaLaw
public import TNLean.PEPS.AreaLaw.WordRecord.Components
import QICLean.Entropy.VonNeumann.Bipartite

/-!
# Entropy in the configuration basis

The regional basis may label individual placements, many giving the same
record. The weighted move equations imply that all coefficient rows in a
record are parallel. Keeping just one row per record, with its correct
weight, preserves the exterior reduced state and hence the entropy.
See §6 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix Entropy ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace WordRecord

variable {X Y U : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype U] [DecidableEq U] {Ω : EuclideanSpace ℂ (X × Y)}

omit [DecidableEq Y] in
/-- The probability of a whole record suffices when its rows are proportional.
The factors need not be normalized and may vanish. -/
theorem entropy_le_of_factorization (f : X → U) (w : X → ℂ) (c : U → Y → ℂ)
    (hc : ∀ x y, Ω (x, y) = w x * c (f x) y) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      probabilityEntropy (fun u ↦ ‖component Ω f u‖ ^ 2) := by
  classical
  let a (u) := ∑ x with f x = u, ‖w x‖ ^ 2
  let V : EuclideanSpace ℂ (U × Y) :=
    WithLp.toLp 2 fun z ↦ (Real.sqrt (a z.1) : ℂ) * c z.1 z.2
  have he (u : U) (y z : Y) : V (u, y) * star (V (u, z)) =
      ∑ x with f x = u, Ω (x, y) * star (Ω (x, z)) := by
    change (Real.sqrt (a u) : ℂ) * c u y * star ((Real.sqrt (a u) : ℂ) * c u z) = _
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, ← sq,
      ← Complex.ofReal_pow,
      Real.sq_sqrt (by unfold a; positivity)]
    unfold a
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [hc, hc, (mem_filter.mp hx).2, star_mul', mul_mul_mul_comm (w x), Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hρ : partialTraceLeft (vecMulVec Ω.ofLp (star Ω.ofLp)) =
      partialTraceLeft (vecMulVec V.ofLp (star V.ofLp)) := by
    ext y z
    simp only [partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, he]
    exact (sum_fiberwise univ f _).symm
  have hm : mass V = fun u ↦ ‖component Ω f u‖ ^ 2 := by
    funext u
    have hu (y : Y) : ‖V (u, y)‖ ^ 2 = ∑ x with f x = u, ‖Ω (x, y)‖ ^ 2 := by
      simpa only [Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq] using congrArg Complex.re (he u y y)
    rw [mass, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [hu]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : f x = u <;> simp [component, h]
  rw [← hm, pure_marginal_entropy_eq, vonNeumannEntropy_congr hρ _
    (posSemidef_vecMulVec_self_star V.ofLp).partialTraceLeft.isHermitian,
    ← pure_marginal_entropy_eq]
  exact entropy_le_mass V


variable {I J α : Type*} [Fintype I] [Fintype J] [Fintype α] [DecidableEq α]
  {H : Matrix (X × Y) (X × Y) ℂ} {E Δ : ℝ} {F : ℕ}

/-- An area estimate from local weighted equations on configurations.
Each connected component counts once towards the multiplicity, regardless
of the number of placements in it. Include the bulk terms among the
summands with zero edit radius. -/
theorem entropy_le_of_moves (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1)
    (hg : IsGapped H E Δ) (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (G : SimpleGraph X) (f : X → U) (hf : ∀ x y, G.Reachable x y ↔ f x = f y)
    (a : X → ℂ) (ha : ∀ x, a x ≠ 0)
    (hmove : ∀ x z, G.Adj x z → ∀ y, Ω (x, y) * a z = Ω (z, y) * a x)
    (w : U → I → List α) (hF : 0 < F)
    (hmul : ∀ v, (univ.filter fun u ↦ 0 < ‖component Ω f u‖ ^ 2 ∧ w u = v).card ≤ F)
    (A : J → Matrix (X × Y) (X × Y) ℂ) (hs : H = ∑ j, A j)
    (r : I → J → ℕ)
    (hm : ∀ i j x z, r i j < dist (w (f x) i) (w (f z) i) →
      (⟪component Ω id x, toEuclideanLin (A j) (component Ω id z)⟫_ℂ).re = 0) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      Real.log F + Fintype.card I * Real.log 2 +
        Real.log (4 * (Fintype.card α + 1 : ℝ)) * (9 *
          ((∑ j, ‖A j‖ * ∑ i, (r i j : ℝ) * (2 * (Fintype.card α + 1 : ℝ)) ^ r i j) /
            (2 * Δ))) := by
  choose b hb using fun y ↦ (move_equations_iff_factorization f hf a (fun x ↦ Ω (x, y)) ha).mp
    (fun x z h ↦ hmove x z h y)
  choose c hc using fun i ↦ exists_center_of_gap hH hΩ hg hl hΔ (fun x ↦ w (f x) i)
  refine (entropy_le_of_factorization f a (fun u y ↦ b y u) (fun x y ↦ hb y x)).trans ?_
  refine (probabilityEntropy_le_of_dist _ (fun _ ↦ sq_nonneg _)
    (component_norm_sum hΩ f) w hF hmul c).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_editCost_le (H := H) hΩ hΔ (w ∘ f) (A := A) (by simp [hs]) r hm)
    (by norm_num : (0 : ℝ) ≤ 9))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [component_expectation Ω f (fun u ↦ (dist (c i) (w u i) : ℝ))]
  exact hc i

end WordRecord
