/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.RecoveryInterpolation
public import TNLean.PEPS.Approximation.Cover.RecoveryCost
public import TNLean.PEPS.Approximation.Cover.RegularizedLog

/-!
# Interpolating the factors for independent recovery

Each insertion contributes two powers and the product input another two.
The logarithmic derivative is evaluated using the *original*
marginals even when the factors carry a little noise.
-/

@[expose] public section

open ManyBody ManyBody.GlobalMarkov Matrix Filter Complex
open scoped InnerProductSpace Topology Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Ω : EuclideanSpace ℂ (Config X)} {A C : Finset V} {l : List (Piece V)}

/-- Add a fraction ε of white noise to one marginal. -/
noncomputable def noisy (Ω : EuclideanSpace ℂ (Config X)) (ε : ℝ) (R : Finset V) :=
  regularizedState (regionState Ω R) ε

theorem noisy_isHermitian (Ω : EuclideanSpace ℂ (Config X)) (ε : ℝ) (R : Finset V) :
    (noisy Ω ε R).IsHermitian :=
  regularizedState_isHermitian (regionState_isHermitian R Ω) ε

/-- A pair of factors for each insertion, then two input factors. -/
noncomputable def factors (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (ε : ℝ) : List (Piece V) → List (Matrix (Config X) (Config X) ℂ × ℝ)
  | [] => [(place A (noisy Ω ε A), 1 / 2), (place C (noisy Ω ε C), 1 / 2)]
  | i :: l => (place i.support (noisy Ω ε i.support), 1 / 2) ::
      (place i.S (noisy Ω ε i.S), -(1 / 2)) :: factors Ω A C ε l

private noncomputable def moment (Ω : EuclideanSpace ℂ (Config X)) (R : Finset V) (ε : ℝ) :=
  (regionState Ω R * CFC.log (noisy Ω ε R)).trace.re

private theorem moment_eq (Ω : EuclideanSpace ℂ (Config X)) (R : Finset V) (ε a : ℝ) :
    (⟪Ω, toEuclideanLin ((a : ℂ) • CFC.log (place R (noisy Ω ε R))) Ω⟫_ℂ).re =
      a * moment Ω R ε := by
  rw [← place_cfc_log R (noisy_isHermitian Ω ε R), map_smul,
    LinearMap.smul_apply, inner_smul_right, inner_place]
  simp [moment]

private noncomputable def slope (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (l : List (Piece V)) (ε : ℝ) :=
  (⟪Ω, toEuclideanLin (logSum (factors Ω A C ε l)) Ω⟫_ℂ).re

private theorem slope_cons (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (i : Piece V) (l : List (Piece V)) (ε : ℝ) :
    slope Ω A C (i :: l) ε =
      (moment Ω i.support ε - moment Ω i.S ε) / 2 + slope Ω A C l ε := by
  simp only [slope, factors, logSum, List.map_cons, List.sum_cons, map_add, LinearMap.add_apply,
    inner_add_right, add_re, moment_eq]
  ring

theorem tendsto_logSum_factors (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (l : List (Piece V)) :
    Tendsto (fun ε ↦ (⟪Ω, toEuclideanLin (logSum (factors Ω A C ε l)) Ω⟫_ℂ).re)
      (𝓝 0) (𝓝 (-(recoveryCost Ω A C l) / 2)) := by
  have hm (R : Finset V) : Tendsto (moment Ω R) (𝓝 0) (𝓝 (-regionEntropy Ω R)) :=
    tendsto_regularized_log (regionState_posSemidef R Ω)
  change Tendsto (slope Ω A C l) (𝓝 0) _
  induction l with
  | nil =>
    have h : slope Ω A C [] = fun ε ↦ (moment Ω A ε + moment Ω C ε) / 2 := by
      funext ε
      simp only [slope, factors, logSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, map_add, LinearMap.add_apply, inner_add_right, add_re, moment_eq]
      ring
    rw [h]
    convert ((hm A).add (hm C)).div_const 2 using 2
    simp only [recoveryCost, List.map_nil, List.sum_nil]
    ring
  | cons i l ih =>
    rw [funext (slope_cons Ω A C i l)]
    convert (((hm i.support).sub (hm i.S)).div_const 2).add ih using 2
    simp only [recoveryCost, List.map_cons, List.sum_cons]
    ring

theorem exists_good_factors (hΩ : ‖Ω‖ = 1) (A C : Finset V) (l : List (Piece V))
    {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < min 1 b ∧ ∃ z : ℂ, z.re = 1 ∧
      Real.exp (-(recoveryCost Ω A C l + η) / 2) <
        ‖⟪Ω, toEuclideanLin (powerProduct (factors Ω A C ε l) z) Ω⟫_ℂ‖ := by
  have h : -(recoveryCost Ω A C l + η) / 2 < -recoveryCost Ω A C l / 2 := by
    linarith
  have ht := ((tendsto_logSum_factors Ω A C l).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, h0, h1⟩ := (ht.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min one_pos hb)))).exists
  exact ⟨ε, h0, h1, exists_large_powerProduct _ hΩ hε⟩

end TNLean.PEPS.TorusCover
