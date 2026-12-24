/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeClass
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousRateObstruction
public import QICLean.Channel.Choi.Rectangular
import QICLean.Analysis.Real.GeometricOrderPolynomialBound
import TNLean.MPS.Preparation.Inhomogeneous.WindowMixing
import TNLean.Algebra.InstanceShortcuts
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Kraus.Transfer

/-!
# Local fixed-window criterion and concrete witness for inhomogeneous long-range MPS

This module provides a concrete local `s`-window criterion
(`MPSPreparation.IsInhomogeneousLongRangeWindowClass`) that derives the global multi-sector
ordered-mixing hypotheses of `IsInhomogeneousLongRangeSectorMixing` from local data on
nonwrapping windows of width `s ≥ 1`:
1. each sector site tensor has a trace-preserving transfer map;
2. each sector satisfies a uniform `s`-window Choi minorization with strength `η ∈ (0, 1]`;
3. each inter-sector mixed transfer map on every `s`-site window has operator norm at most
   `1 - η`.

Window domination (`WindowMixing.exists_norm_transferMatrix_interval_sub_le_of_window_domination`)
produces the site-dependent compatible density references and intra-sector exponential decay,
while peeling `s`-site windows with the trace-preserving single-site bound yields inter-sector
exponential decay at the same rate `r = -log(1 - η / 2) / s`.

To certify that the class is non-vacuous and genuinely inhomogeneous, we instantiate the local
window criterion (with `s = 1`, `η = 1`, `c₀ = 1`) on `skewedGHZChainTensor N (s N)` for every
sequence `s : ℕ → ℝ` with `0 ≤ s N ≤ 1`. In particular, the exact sequence `s N = 1 / (N + 3)`
that `InhomogeneousRateObstruction` proves cannot be prepared by unitary circuits of depth
`O(log(N / ε))` belongs to this class and is therefore prepared with measurements in
double-logarithmic depth `O(log(log(N / ε) + 1))`.

**Scope restriction (local multi-sector window criterion):** these local fixed-window
conditions are explicit quantitative sufficient hypotheses specifying a concrete subclass of
inhomogeneous long-range correlated MPS, not consequences of the single concluding remark of
arXiv:2307.01696. See `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.

## References

* arXiv:2307.01696v2, eq. (19) and concluding remark of "Long-range MPS using measurements".
* Wolf, *Quantum Channels & Operations*, Theorem 8.17 and eq. (8.86).
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Kronecker
  Matrix.Norms.L2Operator

namespace MPSPreparation

/-! ### Ordered mixed-transfer peeling on nonwrapping intervals -/

section MixedIntervalPeeling

/-- Blocking two inhomogeneous chains composes their mixed transfer maps in chain order. -/
private theorem mixedMapLM_eval {d D₁ D₂ : ℕ} :
    ∀ {n : ℕ} (X : MPSChainTensor (Fin d) (Fin D₁) n)
      (Y : MPSChainTensor (Fin d) (Fin D₂) n),
      Kraus.mixedMapLM (MPSChainTensor.eval X) (MPSChainTensor.eval Y) =
        (List.ofFn fun i => Kraus.mixedMapLM (X i) (Y i)).prod
  | 0, X, Y => by
    ext Z : 1
    rw [Kraus.mixedMapLM_apply, List.ofFn_zero, List.prod_nil, one_apply_eq_self,
      Fintype.sum_subsingleton _ Fin.elim0]
    simp
  | n + 1, X, Y => by
    have ih := mixedMapLM_eval (fun k : Fin n => X k.succ) (fun k : Fin n => Y k.succ)
    ext Z : 1
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ← ih,
      Kraus.mixedMapLM_apply, Kraus.mixedMapLM_apply, Kraus.mixedMapLM_apply]
    let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun k => f k.succ)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hX : MPSChainTensor.eval X (e (a, τ)) =
        X 0 a * MPSChainTensor.eval (fun k : Fin n => X k.succ) τ := by
      simp only [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.prod_cons, e,
        Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    have hY : MPSChainTensor.eval Y (e (a, τ)) =
        Y 0 a * MPSChainTensor.eval (fun k : Fin n => Y k.succ) τ := by
      simp only [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.prod_cons, e,
        Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    rw [hX, hY, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The mixed transfer map of a nonwrapping interval is the corresponding contiguous subproduct
selected by list drop and take. -/
private theorem mixedMapLM_interval {d D₁ D₂ N : ℕ}
    (X : MPSChainTensor (Fin d) (Fin D₁) N) (Y : MPSChainTensor (Fin d) (Fin D₂) N)
    (a n : ℕ) (h : a + n ≤ N) :
    Kraus.mixedMapLM (MPSChainTensor.eval (X.interval a n h))
        (MPSChainTensor.eval (Y.interval a n h)) =
      (((List.ofFn fun i => Kraus.mixedMapLM (X i) (Y i)).drop a).take n).prod := by
  rw [mixedMapLM_eval]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    rfl

/-- Every Kraus matrix of a trace-preserving tensor has `L²` operator norm at most one. -/
private theorem l2_opNorm_le_one_of_isTracePreservingMap {d D₁ : ℕ}
    (A : MPSTensor d D₁) (htp : IsTracePreservingMap (Kraus.mapLM A)) (x : Fin d) :
    ‖A x‖ ≤ 1 := by
  have hsum : ∑ a : Fin d, (A a)ᴴ * A a = 1 :=
    kraus_sum_conjTranspose_mul_of_tp A (Kraus.mapLM A) (fun _ => rfl) htp
  let V : Matrix (Fin d × Fin D₁) (Fin D₁) ℂ := Matrix.of fun p j => A p.1 p.2 j
  have hV : Vᴴ * V = 1 := by
    rw [← hsum]
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.sum_apply]
  let P : Matrix (Fin D₁) (Fin d × Fin D₁) ℂ :=
    Matrix.of fun i p => if p = (x, i) then 1 else 0
  have hP : P * Pᴴ = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hk; simp [hk]
      · simp
    · intro y _ hy
      exact Finset.sum_eq_zero fun k _ => by simp [hy]
    · simp
  have hPV : P * V = A x := by
    ext i j
    simp only [P, V, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    · intro y _ hy
      exact Finset.sum_eq_zero fun k _ => by simp [hy]
    · simp
  have hVn : ‖V‖ ≤ 1 := Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hV
  have hPn : ‖P‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose]
    exact Matrix.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hP)
  calc ‖A x‖ = ‖P * V‖ := by rw [hPV]
    _ ≤ ‖P‖ * ‖V‖ := Matrix.l2_opNorm_mul P V
    _ ≤ 1 * 1 := mul_le_mul hPn hVn (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The mixed transfer map of two trace-preserving tensors has operator norm at most the
physical dimension `d`. -/
private theorem norm_mixedMapLM_le_card_of_isTracePreservingMap {d D₁ D₂ : ℕ}
    (X : MPSTensor d D₁) (Y : MPSTensor d D₂)
    (hX : IsTracePreservingMap (Kraus.mapLM X))
    (hY : IsTracePreservingMap (Kraus.mapLM Y)) :
    ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM X Y)‖ ≤ (d : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun Z => ?_
  change ‖Kraus.mixedMapLM X Y Z‖ ≤ (d : ℝ) * ‖Z‖
  rw [Kraus.mixedMapLM_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x : Fin d, ‖X x * Z * (Y x)ᴴ‖
      ≤ ∑ _x : Fin d, ‖Z‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hXn : ‖X x‖ ≤ 1 := l2_opNorm_le_one_of_isTracePreservingMap X hX x
        have hYn : ‖(Y x)ᴴ‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact l2_opNorm_le_one_of_isTracePreservingMap Y hY x
        calc ‖X x * Z * (Y x)ᴴ‖ ≤ ‖X x‖ * ‖Z‖ * ‖(Y x)ᴴ‖ :=
              (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ 1 * ‖Z‖ * 1 := by gcongr
          _ = ‖Z‖ := by ring
    _ = (d : ℝ) * ‖Z‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Peeling `s`-site windows converts a uniform `s`-window contraction bound `ρ` on inter-sector
mixed transfer maps into exponential decay `max(d, 1)^s * ρ^(n / s)` on every nonwrapping
interval `[a, a + n)`. -/
private theorem norm_mixedMapLM_interval_le_of_window_contraction {d D₁ D₂ N : ℕ}
    (X : MPSChainTensor (Fin d) (Fin D₁) N) (Y : MPSChainTensor (Fin d) (Fin D₂) N)
    (s : ℕ) (hs : 0 < s) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hX : ∀ i, IsTracePreservingMap (Kraus.mapLM (X i)))
    (hY : ∀ i, IsTracePreservingMap (Kraus.mapLM (Y i)))
    (hwin : ∀ a (ha : a + s ≤ N),
      ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM
          (MPSChainTensor.eval (X.interval a s ha))
          (MPSChainTensor.eval (Y.interval a s ha)))‖ ≤ ρ) :
    ∀ n a (h : a + n ≤ N),
      ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM
          (MPSChainTensor.eval (X.interval a n h))
          (MPSChainTensor.eval (Y.interval a n h)))‖ ≤
        (max (d : ℝ) 1) ^ s * ρ ^ (n / s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a h
    set M := max (d : ℝ) 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := by linarith
    by_cases hlt : n < s
    · have hdiv : n / s = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, pow_zero, mul_one, mixedMapLM_eval]
      have hprod : ∀ (L : List (Module.End ℂ (Matrix (Fin D₁) (Fin D₂) ℂ))),
          (∀ T ∈ L, ‖LinearMap.toContinuousLinearMap T‖ ≤ M) →
          ‖LinearMap.toContinuousLinearMap L.prod‖ ≤ M ^ L.length := by
        intro L
        induction L with
        | nil =>
          intro _
          simp only [List.prod_nil, List.length_nil, pow_zero]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z => by simp
        | cons T Ts ihL =>
          intro hT
          simp only [List.prod_cons, List.length_cons, pow_succ']
          have hcomp : LinearMap.toContinuousLinearMap (T * Ts.prod) =
              (LinearMap.toContinuousLinearMap T).comp (LinearMap.toContinuousLinearMap Ts.prod) :=
            rfl
          rw [hcomp]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul (hT T (by simp)) (ihL fun S hS => hT S (by simp [hS]))
            (norm_nonneg _) hM0
      have hlen := hprod (List.ofFn fun i : Fin n =>
          Kraus.mixedMapLM (X.interval a n h i) (Y.interval a n h i))
        (fun T hT => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
          exact (norm_mixedMapLM_le_card_of_isTracePreservingMap _ _ (hX _) (hY _)).trans
            (le_max_left _ _))
      rw [List.length_ofFn] at hlen
      exact hlen.trans (pow_le_pow_right₀ hM1 hlt.le)
    · have hge : s ≤ n := not_lt.mp hlt
      have hsub_lt : n - s < n := Nat.sub_lt (hs.trans_le hge) hs
      have hsplit : Kraus.mixedMapLM (MPSChainTensor.eval (X.interval a n h))
            (MPSChainTensor.eval (Y.interval a n h)) =
          Kraus.mixedMapLM (MPSChainTensor.eval (X.interval a s (by omega)))
            (MPSChainTensor.eval (Y.interval a s (by omega))) *
          Kraus.mixedMapLM (MPSChainTensor.eval (X.interval (a + s) (n - s) (by omega)))
            (MPSChainTensor.eval (Y.interval (a + s) (n - s) (by omega))) := by
        rw [mixedMapLM_interval, mixedMapLM_interval, mixedMapLM_interval, ← List.prod_append]
        congr 1
        let Es := List.ofFn fun i => Kraus.mixedMapLM (X i) (Y i)
        have hlen : a + s ≤ Es.length := by simp [Es]; omega
        have heq : (Es.drop a).take n =
            (Es.drop a).take s ++ (Es.drop (a + s)).take (n - s) := by
          rw [← List.drop_drop, ← List.take_add (l := Es.drop a) (i := s) (j := n - s),
            Nat.add_sub_of_le hge]
        exact heq
      rw [hsplit]
      have hcomp : LinearMap.toContinuousLinearMap
            (Kraus.mixedMapLM (MPSChainTensor.eval (X.interval a s (by omega)))
                (MPSChainTensor.eval (Y.interval a s (by omega))) *
              Kraus.mixedMapLM (MPSChainTensor.eval (X.interval (a + s) (n - s) (by omega)))
                (MPSChainTensor.eval (Y.interval (a + s) (n - s) (by omega)))) =
          (LinearMap.toContinuousLinearMap
              (Kraus.mixedMapLM (MPSChainTensor.eval (X.interval a s (by omega)))
                (MPSChainTensor.eval (Y.interval a s (by omega))))).comp
            (LinearMap.toContinuousLinearMap
              (Kraus.mixedMapLM (MPSChainTensor.eval (X.interval (a + s) (n - s) (by omega)))
                (MPSChainTensor.eval (Y.interval (a + s) (n - s) (by omega))))) := rfl
      rw [hcomp]
      have hdiv : n / s = (n - s) / s + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        exact Nat.add_div_right (n - s) hs
      rw [hdiv, pow_succ']
      calc ‖(LinearMap.toContinuousLinearMap _).comp (LinearMap.toContinuousLinearMap _)‖
          ≤ ‖LinearMap.toContinuousLinearMap
                (Kraus.mixedMapLM (MPSChainTensor.eval (X.interval a s (by omega)))
                  (MPSChainTensor.eval (Y.interval a s (by omega))))‖ *
            ‖LinearMap.toContinuousLinearMap
                (Kraus.mixedMapLM (MPSChainTensor.eval (X.interval (a + s) (n - s) (by omega)))
                  (MPSChainTensor.eval (Y.interval (a + s) (n - s) (by omega))))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ρ * (M ^ s * ρ ^ ((n - s) / s)) :=
            mul_le_mul (hwin a (by omega)) (ih (n - s) hsub_lt (a + s) (by omega))
              (ContinuousLinearMap.opNorm_nonneg _) hρ0
        _ = M ^ s * (ρ * ρ ^ ((n - s) / s)) := by ring

end MixedIntervalPeeling

/-! ### Local fixed-window multi-sector class -/

section LocalWindowClass

/-- Concrete local fixed-window criterion specifying an inhomogeneous long-range MPS class on
`N` sites with window width `s`, contraction strength `η`, and total-weight lower bound `c₀`:
`A` decomposes as a site-dependent multi-sector direct sum whose sectors are trace-preserving
at every site, satisfy a uniform `s`-window Choi minorization of strength `η` internally, and
contract inter-sector mixed transfer maps on every `s`-site window by at most `1 - η`.
Source: local sufficient criterion for the concluding inhomogeneous remark of
arXiv:2307.01696v2, combining Wolf Theorem 8.17 with inter-sector window contraction. -/
def IsInhomogeneousLongRangeWindowClass {d D N : ℕ}
    (A : MPSChainTensor (Fin d) (Fin D) N) (s : ℕ) (η c₀ : ℝ) : Prop :=
  ∃ (b : ℕ) (Dj : Fin b → ℕ)
    (Aj : (j : Fin b) → MPSChainTensor (Fin d) (Fin (Dj j)) N)
    (ι : (j : Fin b) → Fin (Dj j) → Fin D)
    (μ : Fin b → Fin N → ℂ),
    A = inhomogeneousBlockSum Aj ι μ ∧
    (∀ j, 0 < Dj j) ∧
    (∀ j, Function.Injective (ι j)) ∧
    (∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a') ∧
    (∀ j i, ‖μ j i‖ ≤ 1) ∧
    c₀ ≤ ∑ j, ‖∏ i, μ j i‖ ^ 2 ∧
    (∀ j i, IsTracePreservingMap (Kraus.mapLM (Aj j i))) ∧
    (∀ j a (ha : a + s ≤ N), ∃ τ : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ,
      τ.PosSemidef ∧ τ.trace = 1 ∧
      ChoiRectangular.choiMatrix (Kraus.mapLM
        (MPSChainTensor.eval ((Aj j).interval a s ha))) ≥
          ((η : ℂ) / (Dj j)) • (τ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ))) ∧
    (∀ j j', j ≠ j' → ∀ a (ha : a + s ≤ N),
      ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM
          (MPSChainTensor.eval ((Aj j).interval a s ha))
          (MPSChainTensor.eval ((Aj j').interval a s ha)))‖ ≤ 1 - η)

/-- Uniform intra-sector window-mixing constant valid across every sector bond dimension
`1 ≤ D' ≤ D`. -/
private theorem exists_uniform_window_domination_const (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D' : ℕ) [NeZero D'], D' ≤ D →
      ∀ {d N : ℕ} (A : MPSChainTensor (Fin d) (Fin D') N)
        (s : ℕ), 0 < s → ∀ δ : ℝ,
        (∀ i, IsTracePreservingMap (Kraus.mapLM (A i))) →
        (∀ a (ha : a + s ≤ N), ∃ τ : Matrix (Fin D') (Fin D') ℂ,
          τ.PosSemidef ∧ τ.trace = 1 ∧
          ChoiRectangular.choiMatrix (Kraus.mapLM
            (MPSChainTensor.eval (A.interval a s ha))) ≥
              ((δ : ℂ) / D') • (τ ⊗ₖ (1 : Matrix (Fin D') (Fin D') ℂ))) →
        ∃ σ : ℕ → Matrix (Fin D') (Fin D') ℂ,
          (∀ i, (σ i).PosSemidef ∧ (σ i).trace = 1) ∧ σ N = σ 0 ∧
          ∀ a n (h : a + n ≤ N),
            ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval (A.interval a n h))) -
              transferMatrix (Kraus.mapLM (fixedPointTensor (σ a)))‖ ≤
              K * (1 - δ) ^ (n / s) := by
  classical
  have hex (k : Fin (D + 1)) : ∃ K : ℝ, 0 < K ∧
      ∀ (hk : k.val ≠ 0),
        letI : NeZero k.val := ⟨hk⟩
        ∀ {d N : ℕ} (A : MPSChainTensor (Fin d) (Fin k.val) N)
          (s : ℕ), 0 < s → ∀ δ : ℝ,
          (∀ i, IsTracePreservingMap (Kraus.mapLM (A i))) →
          (∀ a (ha : a + s ≤ N), ∃ τ : Matrix (Fin k.val) (Fin k.val) ℂ,
            τ.PosSemidef ∧ τ.trace = 1 ∧
            ChoiRectangular.choiMatrix (Kraus.mapLM
              (MPSChainTensor.eval (A.interval a s ha))) ≥
                ((δ : ℂ) / k.val) • (τ ⊗ₖ (1 : Matrix (Fin k.val) (Fin k.val) ℂ))) →
          ∃ σ : ℕ → Matrix (Fin k.val) (Fin k.val) ℂ,
            (∀ i, (σ i).PosSemidef ∧ (σ i).trace = 1) ∧ σ N = σ 0 ∧
            ∀ a n (h : a + n ≤ N),
              ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval (A.interval a n h))) -
                transferMatrix (Kraus.mapLM (fixedPointTensor (σ a)))‖ ≤
                K * (1 - δ) ^ (n / s) := by
    by_cases hk : k.val = 0
    · exact ⟨1, zero_lt_one, fun hne => absurd hk hne⟩
    · have : NeZero k.val := ⟨hk⟩
      obtain ⟨K, hK, hdom⟩ := exists_norm_transferMatrix_interval_sub_le_of_window_domination k.val
      exact ⟨K, hK, fun _ => hdom⟩
  choose K hKpos hK using hex
  let Ksum : ℝ := ∑ k : Fin (D + 1), K k
  have hKsum_pos : 0 < Ksum :=
    Finset.sum_pos (fun k _ => hKpos k) ⟨0, Finset.mem_univ 0⟩
  refine ⟨Ksum, hKsum_pos, fun D' _ hD' {d N} A s hs δ htp hwin => ?_⟩
  let idx : Fin (D + 1) := ⟨D', Nat.lt_succ_of_le hD'⟩
  obtain ⟨σ, hσ, hcyc, hbound⟩ := hK idx (NeZero.ne D') A s hs δ htp hwin
  refine ⟨σ, hσ, hcyc, fun a n h => (hbound a n h).trans ?_⟩
  have hle : K idx ≤ Ksum :=
    Finset.single_le_sum (fun k _ => (hKpos k).le) (Finset.mem_univ idx)
  have hpow_nonneg : 0 ≤ (1 - δ) ^ (n / s) := by
    have h0 := (norm_nonneg _).trans (hbound a n h)
    exact nonneg_of_mul_nonneg_right h0 (hKpos idx)
  exact mul_le_mul_of_nonneg_right hle hpow_nonneg

/-- **Local fixed-window criterion implies the global multi-sector ordered-mixing class.**
Given `d`, `D`, `s ≥ 1`, and `η ∈ (0, 1]`, there exist uniform `K > 0` and `r > 0` independent
of `N`, `A`, the sector count, and sector bond dimensions such that every chain satisfying
`IsInhomogeneousLongRangeWindowClass A s η c₀` belongs to
`IsInhomogeneousLongRangeSectorMixing A K r c₀`. -/
theorem exists_isInhomogeneousLongRangeSectorMixing_of_windowClass
    (d D s : ℕ) (hs : 0 < s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ {N : ℕ} (A : MPSChainTensor (Fin d) (Fin D) N) (c₀ : ℝ),
      IsInhomogeneousLongRangeWindowClass A s η c₀ →
      IsInhomogeneousLongRangeSectorMixing A K r c₀ := by
  classical
  have hρhalf : 1 / 2 ≤ 1 - η / 2 := by linarith
  have hρ0 : 0 < 1 - η / 2 := by linarith
  have hρ1 : 1 - η / 2 < 1 := by linarith
  let r : ℝ := -Real.log (1 - η / 2) / s
  have hr : 0 < r := div_pos (neg_pos.mpr (Real.log_neg hρ0 hρ1)) (Nat.cast_pos.mpr hs)
  obtain ⟨Kw, hKw, hdom⟩ := exists_uniform_window_domination_const D
  let K : ℝ := 2 * max Kw ((max (d : ℝ) 1) ^ s)
  have hK : 0 < K := by
    dsimp [K]
    have : 0 < max Kw ((max (d : ℝ) 1) ^ s) := lt_of_lt_of_le hKw (le_max_left _ _)
    linarith
  refine ⟨K, r, hK, hr, fun {N} A c₀ hclass => ?_⟩
  obtain ⟨b, Dj, Aj, ι, μ, rfl, hDj, hι, hdisj, hμ, hc₀, htp, hwin, hmix_win⟩ := hclass
  have hweak : ∀ (j : Fin b) (a : ℕ) (ha : a + s ≤ N),
      ∃ τ : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
        ChoiRectangular.choiMatrix (Kraus.mapLM
          (MPSChainTensor.eval ((Aj j).interval a s ha))) ≥
            (((η / 2 : ℝ) : ℂ) / (Dj j)) •
              (τ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) := by
    intro j a ha
    obtain ⟨τ, hτ, htr, hc⟩ := hwin j a ha
    refine ⟨τ, hτ, htr, le_trans ?_ hc⟩
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    apply (hτ.kronecker Matrix.PosSemidef.one).smul
    have heq : (η : ℂ) / (Dj j) - ((η / 2 : ℝ) : ℂ) / (Dj j) =
        ((η / (2 * (Dj j : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    have hDj_pos : (0 : ℝ) < Dj j := Nat.cast_pos.mpr (hDj j)
    exact Complex.zero_le_real.mpr (by positivity)
  have hsect_dom : ∀ j : Fin b, ∃ σ : ℕ → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ,
      (∀ i, (σ i).PosSemidef ∧ (σ i).trace = 1) ∧ σ N = σ 0 ∧
      ∀ a n (h : a + n ≤ N),
        ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval ((Aj j).interval a n h))) -
          transferMatrix (Kraus.mapLM (fixedPointTensor (σ a)))‖ ≤
          Kw * (1 - η / 2) ^ (n / s) := fun j => by
    have : NeZero (Dj j) := ⟨(hDj j).ne'⟩
    have hDjD : Dj j ≤ D := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (ι j) (hι j)
    exact hdom (Dj j) hDjD (Aj j) s hs (η / 2) (htp j) (hweak j)
  choose σ hσ _ hdiag_raw using hsect_dom
  refine ⟨b, Dj, Aj, ι, μ, fun j i => σ j i.val, rfl, hι, hdisj, hμ, hc₀,
    fun j i => (hσ j i.val).1, fun j i => (hσ j i.val).2, ?_, ?_⟩
  · intro j a n h _
    have hg := Real.pow_nat_div_le_two_mul_exp s n hs (1 - η / 2) hρhalf hρ1
    calc ‖transferMatrix (Kraus.mapLM (MPSChainTensor.eval ((Aj j).interval a n h))) -
            transferMatrix (Kraus.mapLM (fixedPointTensor (σ j a)))‖
        ≤ Kw * (1 - η / 2) ^ (n / s) := hdiag_raw j a n h
      _ ≤ Kw * (2 * Real.exp (-(r * n))) := mul_le_mul_of_nonneg_left hg hKw.le
      _ ≤ K * Real.exp (-(r * n)) := by
          dsimp [K]
          have h1 : Kw ≤ max Kw ((max (d : ℝ) 1) ^ s) := le_max_left _ _
          have hexp : 0 ≤ Real.exp (-(r * n)) := (Real.exp_pos _).le
          nlinarith only [h1, hexp]
  · intro j j' hjj' a n h _
    have hpeel := norm_mixedMapLM_interval_le_of_window_contraction
      (Aj j) (Aj j') s hs hρ0.le (htp j) (htp j')
      (fun b hb => (hmix_win j j' hjj' b hb).trans (by linarith)) n a h
    have hg := Real.pow_nat_div_le_two_mul_exp s n hs (1 - η / 2) hρhalf hρ1
    calc ‖LinearMap.toContinuousLinearMap (Kraus.mixedMapLM
            (MPSChainTensor.eval ((Aj j).interval a n h))
            (MPSChainTensor.eval ((Aj j').interval a n h)))‖
        ≤ (max (d : ℝ) 1) ^ s * (1 - η / 2) ^ (n / s) := hpeel
      _ ≤ (max (d : ℝ) 1) ^ s * (2 * Real.exp (-(r * n))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ K * Real.exp (-(r * n)) := by
          dsimp [K]
          have h1 : (max (d : ℝ) 1) ^ s ≤ max Kw ((max (d : ℝ) 1) ^ s) := le_max_right _ _
          have hexp : 0 ≤ Real.exp (-(r * n)) := (Real.exp_pos _).le
          nlinarith only [h1, hexp]

/-- **Double-logarithmic `O(log(log(N / ε) + 1))` measurement-tree preparation from the local
fixed-window multi-sector criterion** (all `N ≥ 1`, given nonvanishing chain states). -/
theorem exists_inhomogeneousLongRange_depth_le_log_log_of_windowClass
    (d D s : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (hs : 0 < s)
    (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {η c₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hc₀ : 0 < c₀)
    (hne : ∀ (N : ℕ) [NeZero N], chainState (A N) ≠ 0)
    (hwin : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeWindowClass (A N) s η c₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨K, r, hK, hr, hmix⟩ :=
    exists_isInhomogeneousLongRangeSectorMixing_of_windowClass d D s hs hη hη1
  exact exists_inhomogeneousLongRange_depth_le_log_log_of_sectorMixing
    d D hd hD A hK hr hc₀ hne (fun N _ => hmix (A N) c₀ (hwin N))

/-- **Eventual double-logarithmic `O(log(log(N / ε) + 1))` measurement-tree preparation from
the local fixed-window multi-sector criterion** with no short-ring nonvanishing premise. -/
theorem exists_inhomogeneousLongRange_depth_le_log_log_eventually_of_windowClass
    (d D s : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (hs : 0 < s)
    (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    {η c₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hc₀ : 0 < c₀)
    (hwin : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeWindowClass (A N) s η c₀) :
    ∃ N₀ : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), N₀ ≤ N → 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨K, r, hK, hr, hmix⟩ :=
    exists_isInhomogeneousLongRangeSectorMixing_of_windowClass d D s hs hη hη1
  exact exists_inhomogeneousLongRange_depth_le_log_log_eventually_of_sectorMixing
    d D hd hD A hK hr hc₀ (fun N _ => hmix (A N) c₀ (hwin N))

end LocalWindowClass

/-! ### Concrete inhomogeneous multi-sector witness: skewed GHZ chains -/

section SkewedGHZWitness

private lemma norm_toContinuousLinearMap_eq_zero {D₁ D₂ : ℕ}
    {T : Matrix (Fin D₁) (Fin D₂) ℂ →ₗ[ℂ] Matrix (Fin D₁) (Fin D₂) ℂ} (hT : T = 0) :
    ‖LinearMap.toContinuousLinearMap T‖ = 0 := by
  rw [hT, map_zero, norm_zero]

/-- Every skewed GHZ inhomogeneous chain `skewedGHZChainTensor N s` with `0 ≤ s ≤ 1` belongs
to the concrete local window class with `s_win = 1`, `η = 1`, and `c₀ = 1`. -/
theorem isInhomogeneousLongRangeWindowClass_skewedGHZChainTensor
    (N : ℕ) [NeZero N] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsInhomogeneousLongRangeWindowClass (skewedGHZChainTensor N s) 1 1 1 := by
  let Aj : (j : Fin 2) → MPSChainTensor (Fin 2) (Fin 1) N := fun j _ a =>
    if a = j then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0
  let ι : (j : Fin 2) → Fin 1 → Fin 2 := fun j _ => j
  let μ : Fin 2 → Fin N → ℂ := fun j k => (skewedGHZWeight N s k j : ℂ)
  have heq : skewedGHZChainTensor N s = inhomogeneousBlockSum Aj ι μ := by
    funext k a x y
    simp only [skewedGHZChainTensor, inhomogeneousBlockSum, MPSTensor.blockSum, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, coordEmbedding,
      Matrix.of_apply, Aj, ι, μ, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases a <;> fin_cases x <;> fin_cases y <;> simp
  have hμ_le : ∀ j k, ‖μ j k‖ ≤ 1 := fun j k => by
    dsimp [μ, skewedGHZWeight]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by nlinarith only [])
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hs1
    · simp
  have hprod_eq : ∀ j : Fin 2, ∏ k : Fin N, μ j k =
      if j = 0 then (Real.sqrt (1 - s ^ 2) : ℂ) else (s : ℂ) := fun j => by
    rw [Finset.prod_eq_single (0 : Fin N)]
    · dsimp [μ, skewedGHZWeight]
      fin_cases j <;> simp
    · intro k _ hk
      simp [μ, skewedGHZWeight, hk]
    · simp
  have hsum_w : (1 : ℝ) ≤ ∑ j : Fin 2, ‖∏ k : Fin N, μ j k‖ ^ 2 := by
    rw [Fin.sum_univ_two, hprod_eq 0, hprod_eq 1]
    simp only [↓reduceIte, one_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by nlinarith only [hs0, hs1])]
    linarith
  have htp : ∀ j k, IsTracePreservingMap (Kraus.mapLM (Aj j k)) := fun j k X => by
    rw [Kraus.transferMap_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [Aj]
  have hwin : ∀ j a (ha : a + 1 ≤ N), ∃ τ : Matrix (Fin 1) (Fin 1) ℂ,
      τ.PosSemidef ∧ τ.trace = 1 ∧
      ChoiRectangular.choiMatrix (Kraus.mapLM
        (MPSChainTensor.eval ((Aj j).interval a 1 ha))) ≥
          (((1 : ℝ) : ℂ) / (((fun _ : Fin 2 => (1 : ℕ)) j : ℕ) : ℂ)) •
            (τ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro j a ha
    refine ⟨1, Matrix.PosSemidef.one, by simp, ?_⟩
    have hT : Kraus.mapLM (MPSChainTensor.eval ((Aj j).interval a 1 ha)) =
        LinearMap.id := by
      ext X : 1
      rw [Kraus.transferMap_apply, LinearMap.id_apply]
      let e : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
      rw [← e.sum_comp, Fin.sum_univ_two]
      have heval : ∀ b : Fin 2,
          MPSChainTensor.eval ((Aj j).interval a 1 ha) (e b) =
            if b = j then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0 := fun b => by
        rw [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, Matrix.mul_one]
        simp [MPSChainTensor.interval, Aj, e]
      rw [heval 0, heval 1]
      fin_cases j <;> simp
    rw [hT]
    simp only [Complex.ofReal_one, Nat.cast_one, div_one, one_smul]
    apply Matrix.le_iff.mpr
    have hchoi : ChoiRectangular.choiMatrix
        (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁; fin_cases b₁; fin_cases a₂; fin_cases b₂
      simp [ChoiRectangular.choiMatrix, Matrix.omegaProj_apply, Matrix.omegaVec_apply,
        Matrix.kroneckerMap_apply]
    rw [hchoi, sub_self]
    exact Matrix.PosSemidef.zero
  have hzero : ∀ j j', j ≠ j' → ∀ a (ha : a + 1 ≤ N),
      Kraus.mixedMapLM (MPSChainTensor.eval ((Aj j).interval a 1 ha))
        (MPSChainTensor.eval ((Aj j').interval a 1 ha)) = 0 := by
    intro j j' hjj' a ha
    ext X : 1
    rw [Kraus.mixedMapLM_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have heval : ∀ r : Fin 2,
        MPSChainTensor.eval ((Aj r).interval a 1 ha) σ =
          if σ 0 = r then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0 := fun r => by
      rw [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, Matrix.mul_one]
      simp [MPSChainTensor.interval, Aj]
    rw [heval j, heval j']
    by_cases h0 : σ 0 = j
    · simp [h0, hjj']
    · simp [h0]
  refine ⟨2, fun _ => 1, Aj, ι, μ, heq, fun _ => Nat.zero_lt_one,
    fun _ _ _ _ => Subsingleton.elim _ _, fun j j' h _ _ => h, hμ_le, hsum_w, htp, hwin,
    fun j j' h a ha => ?_⟩
  rw [sub_self]
  exact (norm_toContinuousLinearMap_eq_zero (hzero j j' h a ha)).le

/-- **Double-logarithmic measurement preparation for every skewed GHZ family.**
For any sequence of amplitudes `s : ℕ → ℝ` with `0 ≤ s N ≤ 1` (in particular
`s N = 1 / (N + 3)`, where `InhomogeneousRateObstruction` proves that `O(log(N / ε))` unitary
depth is impossible), the inhomogeneous chains `skewedGHZChainTensor N (s N)` are prepared
with measurements in double-logarithmic depth `O(log(log(N / ε) + 1))` for every `N ≥ 1` and
`0 < ε ≤ 1`. -/
theorem exists_skewedGHZChain_measurement_depth_le_log_log
    (s : ℕ → ℝ) (hs0 : ∀ N, 0 ≤ s N) (hs1 : ∀ N, s N ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin 2) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin 2 → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState (skewedGHZChainTensor N (s N))‖ : ℂ)⁻¹ •
          chainState (skewedGHZChainTensor N (s N))⟫_ℂ‖ ≤ ε := by
  let A : ∀ N, MPSChainTensor (Fin 2) (Fin 2) N := fun N =>
    if h : N = 0 then fun i => (h ▸ i).elim0
    else
      have : NeZero N := ⟨h⟩
      skewedGHZChainTensor N (s N)
  have hA : ∀ (N : ℕ) [NeZero N], A N = skewedGHZChainTensor N (s N) := fun N _ => by
    dsimp [A]; rw [dite_eq_right (NeZero.ne N)]
  have hne : ∀ (N : ℕ) [NeZero N], chainState (A N) ≠ 0 := fun N _ => by
    rw [hA N]
    have hnorm : ‖chainState (skewedGHZChainTensor N (s N))‖ = 1 := by
      have h := norm_state_skewedGHZChain N (hs0 N) (hs1 N)
      have hst : (skewedGHZChain N (s N)).state = chainState (skewedGHZChainTensor N (s N)) := by
        ext σ
        rw [skewedGHZChain, VaryingBondChain.state_eq_chainState_zeroPad,
          VaryingBondChain.zeroPad_ofChain]
        rfl
      rwa [hst] at h
    intro hz
    rw [hz, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hwin : ∀ (N : ℕ) [NeZero N], IsInhomogeneousLongRangeWindowClass (A N) 1 1 1 :=
    fun N _ => by
      rw [hA N]
      exact isInhomogeneousLongRangeWindowClass_skewedGHZChainTensor N (hs0 N) (hs1 N)
  obtain ⟨c, hc, hprep⟩ := exists_inhomogeneousLongRange_depth_le_log_log_of_windowClass
    2 2 1 le_rfl (by omega) Nat.zero_lt_one A zero_lt_one le_rfl zero_lt_one hne hwin
  refine ⟨c, hc, fun N _ ε hε hε1 => ?_⟩
  simpa only [hA N] using hprep N ε hε hε1

end SkewedGHZWitness

end MPSPreparation
