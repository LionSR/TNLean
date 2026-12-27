/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.Gap
public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import TNLean.PEPS.AreaLaw.Ferromagnet.Interaction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Injective PEPS at the critical Ising and Potts points

A two-state spin sits on every bond. Each endpoint contributes `1 + r s t` for its hidden
spin `s` and the bond spin `t`. Summing the bond spins gives the ferromagnetic Ising measure
with `tanh K = r²`. Summing the hidden spins gives the squared amplitudes of a PEPS with
bond dimension two and physical dimension sixteen on the square torus.

`criticalIsing_gap_le` gives the finite-volume implication from a classical lower bound on
separated two-point functions. The asymptotic correlation estimate of Bayraktaroglu and Izyurov,
[arXiv:2506.11324v1](https://arxiv.org/abs/2506.11324v1), Theorem 13, is external.
The Potts specialization identifies the critical weight for arbitrary positive integral q.
See `docs/new-results/hidden-spin-peps.md` for the applications to both models.
-/

@[expose] public section

noncomputable section

open ManyBody
open ManyBody.Ferromagnet.SpinModel (isingSpin)
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {q : ℕ}

/-- The product of incidence factors at one vertex. -/
def siteWeight (b : α → Fin q → ℝ) (v : V) (t : IncidentEdge G v → Fin q) (s : α) : ℝ :=
  ∏ e, b s (t e)

/-- Summation over the virtual bonds replaces the incidence matrix `b` by its Gram matrix
as the two-spin interaction. -/
theorem hiddenWeight_siteWeight (b : α → Fin q → ℝ) (s : V → α) :
    hiddenWeight (siteWeight G b) s =
      ∏ e : Edge G, ∑ t, b (s e.val.1) t * b (s e.val.2) t := by
  rw [Fintype.prod_sum, hiddenWeight]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact prod_incident_eq_prod_edge (G := G) (fun v e ↦ b (s v) (t e.val))

/-- The factor on an incidence between an Ising vertex and an edge. -/
def isingFactor (r : ℝ) (s t : Fin 2) : ℝ := 1 + r * isingSpin s * isingSpin t

/-- The zero-field Ising weights, up to a configuration-independent factor, at `tanh K = u`. -/
def isingWeight (u : ℝ) (s : V → Fin 2) : ℝ :=
  ∏ e : Edge G, 2 * (1 + u * isingSpin (s e.val.1) * isingSpin (s e.val.2))

private lemma spin_apply (i : Fin 2) : isingSpin i = 2 * (i.val : ℝ) - 1 := rfl

private lemma spin_rev (a : Fin 2) : isingSpin a.rev = -isingSpin a := by
  fin_cases a <;> norm_num [spin_apply, Fin.rev]

private lemma spin_abs (a : Fin 2) : |isingSpin a| ≤ 1 := by
  fin_cases a <;> norm_num [spin_apply]

/-- The hidden vertex-spin marginal on an arbitrary finite simple graph. -/
theorem hiddenWeight_ising (r : ℝ) (s : V → Fin 2) :
    hiddenWeight (siteWeight G (isingFactor r)) s = isingWeight G (r ^ 2) s := by
  rw [hiddenWeight_siteWeight, isingWeight]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [isingFactor, show isingSpin 0 = -1 by norm_num [spin_apply],
    show isingSpin 1 = 1 by norm_num [spin_apply]]
  ring

/-- Odd functions of a zero-field spin sum are centered, by global spin reversal. -/
theorem ising_odd (u : ℝ) (D : Finset V) (f : ℝ → ℝ) (hodd : ∀ a, f (-a) = -f a) :
    (∑ s, isingWeight G u s * f (∑ v ∈ D, isingSpin (s v))) = 0 := by
  let flip : Equiv.Perm (V → Fin 2) := Equiv.piCongrRight fun _ ↦ Fin.revPerm
  let F (s : V → Fin 2) := isingWeight G u s * f (∑ v ∈ D, isingSpin (s v))
  have he (s) : F (flip s) = -F s := by
    have hf (v) : flip s v = (s v).rev := rfl
    simp only [F, isingWeight, hf, spin_rev, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib,
      hodd]
  have h := Equiv.sum_comp flip F
  simp only [he, Finset.sum_neg_distrib] at h
  change (∑ s, F s) = 0
  linarith

/-- The coupling on each half of a subdivided critical Ising edge. -/
def criticalR : ℝ := √(√2 - 1)

lemma criticalR_sq : criticalR ^ 2 = √2 - 1 :=
  Real.sq_sqrt (sub_nonneg.mpr (le_of_lt ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))))

lemma critical_siteWeight_pos (v : V) (t : IncidentEdge G v → Fin 2) (s : Fin 2) :
    0 < siteWeight G (isingFactor criticalR) v t s := by
  have hr : criticalR < 1 := by
    rw [criticalR, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    have h : √(2 : ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  refine Finset.prod_pos fun e _ ↦ ?_
  have h : |criticalR * isingSpin s * isingSpin (t e)| < 1 := by
    have hr0 : 0 ≤ criticalR := Real.sqrt_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg hr0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (spin_abs _))
      (lt_of_le_of_lt (mul_le_of_le_one_right hr0 (spin_abs _)) hr)
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp h).1

variable (n : ℕ) [NeZero n] [Fact (2 < n)]

/-- Read the four virtual letters in top, right, down, left order. -/
def torusLetters (q : ℕ) (v : TorusVertex n n) :
    (IncidentEdge (torusGraph n n) v → Fin q) ≃ Fin (q ^ 4) :=
  ((torusIncidentLegEquiv v).symm.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv

/-- Unnormalized critical PEPS. A common positive site rescaling leaves its line unchanged. -/
def criticalIsing : Tensor (torusGraph n n) 16 :=
  tensor (torusLetters n 2) (siteWeight _ (isingFactor criticalR))

/-- Every site has full rank at the critical point. -/
theorem criticalIsing_isInjective : (criticalIsing n).IsInjective :=
  tensor_isInjective _ (critical_siteWeight_pos _) (by decide)

variable {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex n n)}
  (Φ : Interaction (fun _ : TorusVertex n n ↦ Fin 16) S) {E δ a c C : ℝ}

/-- **Critical gap obstruction.** If the Ising two-point function between two disjoint
regions of density at least `a` is at least `c n^(-1/4)`, and the interaction cost per site
is at most `C`, any Hermitian Hamiltonian with this unique ground state has gap at most
`C n^(-7/4) / (4 a² c)`. The classical estimate is a hypothesis in unnormalized finite sums. -/
theorem criticalIsing_gap_le (A B : Finset (TorusVertex n n)) (hab : Disjoint A B)
    (ha : 0 < a) (hc : 0 < c)
    (hA : a * (n : ℝ) ^ 2 ≤ A.card) (hB : a * (n : ℝ) ^ 2 ≤ B.card)
    (hIsing : ∀ i ∈ A, ∀ j ∈ B, c / (n : ℝ) ^ (1 / 4 : ℝ) *
        (∑ s, isingWeight (torusGraph n n) (√2 - 1) s) ≤
      ∑ s, isingWeight (torusGraph n n) (√2 - 1) s * (isingSpin (s i) * isingSpin (s j)))
    (hcost : (∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖) ≤ C * (n : ℝ) ^ 2)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hline : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (criticalIsing n))}) :
    δ ≤ C / (4 * a ^ 2 * c * (n : ℝ) ^ (7 / 4 : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ) ^ 2)
  have hp : (n : ℝ) ^ (7 / 4 : ℝ) = (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = (2 : ℕ) - (1 / 4 : ℝ) by norm_num,
      Real.rpow_sub hn, Real.rpow_natCast]
  rw [hp]
  calc
    _ = δ * (4 * (a * (n : ℝ) ^ 2) * (a * (n : ℝ) ^ 2) *
        (c / (n : ℝ) ^ (1 / 4 : ℝ))) := by ring
    _ ≤ δ * (4 * (A.card : ℝ) * B.card * (c / (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
    _ ≤ _ := by
      refine le_trans (gap_mul_cross_le (torusLetters n 2) (critical_siteWeight_pos _)
        (fun _ ↦ isingSpin) (fun _ ↦ spin_abs) Φ A B hab ?_ ?_ hH hgap hδ hline) hcost
      · simp only [hiddenWeight_ising, criticalR_sq]
        exact ising_odd _ _ _ id fun _ ↦ rfl
      · simpa only [hiddenWeight_ising, criticalR_sq] using hIsing

/-- Critical half-edge coupling for a Potts model with q colors. -/
def pottsA (q : ℕ) : ℝ := √q + √(q + q * √q)

lemma pottsA_sq (q : ℕ) : pottsA q ^ 2 = ((q : ℝ) + 2 * pottsA q) * √q := by
  unfold pottsA
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q),
    Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ) + q * √q)]

/-- Critical Potts incidence weights. -/
def pottsFactor (q : ℕ) (s t : Fin q) : ℝ := 1 + if s = t then pottsA q else 0

/-- Summing over the bond color gives the critical interaction with equal-color
weight ratio 1 + √q. -/
theorem pottsFactor_gram (i j : Fin q) :
    ∑ t, pottsFactor q i t * pottsFactor q j t =
      ((q : ℝ) + 2 * pottsA q) * (1 + if i = j then √q else 0) := by
  simp only [pottsFactor, add_mul, one_mul, mul_add, mul_one, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Fintype.sum_ite_eq, ite_mul, zero_mul]
  by_cases h : i = j <;> simp only [h, eq_comm (a := j) (b := i), ↓reduceIte] <;>
    nlinarith only [pottsA_sq q]

/-- At nine colors the bond sum is 108 on the diagonal and 27 off it. -/
theorem pottsFactor_nine (i j : Fin 9) :
    ∑ t, pottsFactor 9 i t * pottsFactor 9 j t = if i = j then 108 else 27 := by
  rw [pottsFactor_gram, pottsA]
  have h9 : √(9 : ℝ) = 3 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h36 : √(36 : ℝ) = 6 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  split <;> norm_num [h9, h36]

/-- The Potts family has bond dimension q and physical dimension q⁴. -/
def criticalPotts (q : ℕ) : Tensor (torusGraph n n) (q ^ 4) :=
  tensor (torusLetters n q) (siteWeight _ (pottsFactor q))

theorem criticalPotts_isInjective (q : ℕ) [NeZero q] : (criticalPotts n q).IsInjective := by
  refine tensor_isInjective _ (fun v t s ↦ Finset.prod_pos fun e _ ↦ ?_) (NeZero.pos q)
  unfold pottsFactor pottsA
  split <;> positivity

end TNLean.PEPS.HiddenSpin
