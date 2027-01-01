/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.InsertionCompactness
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# A simultaneous recovery inequality for a pure target

Start from the exact product of the two kept marginals. One
trace-preserving map on each disjoint shoulder inserts the missing
sites. The squared fidelity is at least the exponential of the negative
entropy cost. This also applies when the complementary strips or one
of their shoulders have singular density matrices.
-/

@[expose] public section

open ManyBody ManyBody.GlobalMarkov Matrix Filter
open scoped InnerProductSpace Topology Matrix.Norms.Frobenius

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Ω : EuclideanSpace ℂ (Config X)} {A C : Finset V} {l : List (Piece V)}

private theorem continuous_score (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (l : List (Piece V)) :
    Continuous (fun p : Insertions X × ℝ ↦
      (⟪Ω, toEuclideanLin (preparation p.1 A C l (noisy Ω p.2 A) (noisy Ω p.2 C)) Ω⟫_ℂ).re) := by
  have hj : Continuous (fun p : Insertions X × ℝ ↦ joint p.1 l) :=
    (continuous_joint X l).comp continuous_fst
  have hp (R : Finset V) : Continuous (fun p : Insertions X × ℝ ↦ place R (noisy Ω p.2 R)) := by
    have h : Continuous (place (X := X) R) :=
      (placeHom (X := X) R).toLinearMap.continuous_of_finiteDimensional
    apply h.comp (f := fun p : Insertions X × ℝ ↦ noisy Ω p.2 R)
    unfold noisy regularizedState
    fun_prop
  have ha : Continuous (fun M : Matrix (Config X) (Config X) ℂ ↦ toEuclideanLin M Ω) :=
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.applyₗ Ω).comp (toEuclideanLin (𝕜 := ℂ)).toLinearMap)
  exact ((continuous_const (y := Ω)).inner (𝕜 := ℂ) (ha.comp ((hj.mul ((hp A).mul (hp C))).mul
    hj.matrix_conjTranspose))).re

variable [∀ v, Nonempty (X v)]

/-- **Independent insertions with exact product input.** The family K
depends on the target and geometry, with no inverse of a singular
marginal in the statement. -/
theorem Split.exists_preparation (h : Split A C l) (hΩ : ‖Ω‖ = 1) :
    ∃ K : Insertions X, (∀ i, IsInsertion i.separate (K i)) ∧
      Real.exp (-recoveryCost Ω A C l) ≤
        (⟪Ω, toEuclideanLin (preparation K A C l (regionState Ω A) (regionState Ω C)) Ω⟫_ℂ).re := by
  let b := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have bpos (n : ℕ) : 0 < b n := by unfold b; positivity
  have blim : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ε hε hεb K ht hf using fun n ↦ h.noisy_preparation hΩ (bpos n) (bpos n)
  have hlim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε n).le) (fun n ↦ (hεb n).le) blim
  let : Finite (Piece V) :=
    Finite.of_injective (fun i : Piece V ↦ (i.S, i.B)) (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)
  let : Countable (Piece V) := inferInstance
  let : ∀ i : Piece V, FirstCountableTopology
      (Matrix (RegionConfig X i.support) (RegionConfig X i.support) ℂ) :=
    fun i ↦ by
      let : Countable (RegionConfig X i.support) := inferInstance
      unfold Matrix
      exact inferInstanceAs (FirstCountableTopology
        (RegionConfig X i.support → RegionConfig X i.support → ℂ))
  have : FirstCountableTopology (Insertions X) := by unfold Insertions; infer_instance
  obtain ⟨L, hL, φ, hφ, hsub⟩ := (isCompact_insertions X).tendsto_subseq (x := K) ht
  refine ⟨L, hL, ?_⟩
  have hr := (continuous_score Ω A C l).continuousAt.tendsto.comp
    (hsub.prodMk_nhds (hlim.comp hφ.tendsto_atTop))
  have hl := Real.continuous_exp.continuousAt.tendsto.comp
    ((blim.comp hφ.tendsto_atTop).const_add (recoveryCost Ω A C l)).neg
  have he := le_of_tendsto_of_tendsto' hl hr (fun j ↦ (hf (φ j)).le)
  simpa only [noisy, regularizedState_zero, add_zero] using he

end TNLean.PEPS.TorusCover
