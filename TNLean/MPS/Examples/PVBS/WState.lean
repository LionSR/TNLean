/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.OpenBoundary
public import TNLean.MPS.Tensor.Overlap
public import TNLean.Algebra.QubitBasics
public import QICLean.Algebra.Kronecker.JordanWigner

/-!
# W state: the open-boundary Matrix Product State

**Source.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A,
"The W state", `Papers/2011.12127/TN-Review-main.tex` lines 2348–2361: the W state
`|W⟩ = |10⋯0⟩ + |010⋯0⟩ + ⋯ + |0⋯01⟩` is an MPS with open boundary conditions and `D = 2`,
with `A^0 = I`, `A^1 = !![0,1;0,0]`, and boundary vectors `(l| = (0|` and `|r) = |1)`.
Review: arXiv:2011.12127, Appendix A, "The W state".

**Formalized here.** The open-boundary contraction `(0| A^{σ_1} ⋯ A^{σ_N} |1)` is `1`
exactly when `σ` has a single excitation, so it reproduces the unnormalized W state for
every `N`. The review's remark that this representation is not translationally invariant
(line 2362) is illustrated by the trace-closure computations in
`TNLean.MPS.Examples.PVBS.WStatePeriodic`.

## Main definitions

* `wTensor` — the open-boundary W tensor `A^0 = I`, `A^1 = Matrix.qubitLowering`.
* `wLeftBoundary`, `wRightBoundary` — the covectors `(0|` and `|1)`.
* `weightIndicator` — the indicator of a fixed number of excitations.
* `wIndicator` — the configuration amplitude of `\ket{W_N}`: `1` on
  single-excitation configurations, `0` elsewhere.

## Main results

* `evalWord_wTensor` — the word product is `1`, `Matrix.qubitLowering`, or `0` according to the
  number of excitations.
* `wTensor_openState_eq_wIndicator` — the open-boundary contraction of `wTensor`
  reproduces the W state: `openState wLeftBoundary wRightBoundary wTensor N`
  equals `wIndicator N`, for every `N`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García, Schuch,
  Verstraete, *Matrix product states and projected entangled pair states: Concepts,
  symmetries, theorems*
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

/-! ### The W tensor and its boundary vectors -/

/-- The W MPS tensor with `d = D = 2`:
`A^0 = I` and `A^1 = !![0,1;0,0]` (the single raising operator).
Source: arXiv:2011.12127, lines 2353–2356. -/
def wTensor : MPSTensor 2 2 :=
  fun i => if i = 0 then 1 else !![(0 : ℂ), 1; 0, 0]

@[simp] lemma wTensor_zero : wTensor 0 = 1 := rfl

@[simp] lemma wTensor_one : wTensor 1 = !![(0 : ℂ), 1; 0, 0] := rfl

/-- The left boundary covector `(l| = (0|`. Source: arXiv:2011.12127, line 2357. -/
def wLeftBoundary : Fin 2 → ℂ := Pi.single 0 1

/-- The right boundary vector `|r) = |1)`. Source: arXiv:2011.12127, line 2357. -/
def wRightBoundary : Fin 2 → ℂ := Pi.single 1 1

/-- `A^1` squares to zero: two excitations annihilate the chain. -/
lemma wRaising_mul_wRaising : Matrix.qubitLowering * Matrix.qubitLowering = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.qubitLowering, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The W-state amplitude

We classify the ordered product `Kraus.evalWord wTensor w` by the number of excitations
(`1` letters) in the word `w`: it is the identity with no excitations, the raising
matrix with one excitation, and zero with two or more.  Reading off the `(0,1)`
entry against the boundary covectors gives the W-state amplitude. -/

/-- The word product of `wTensor` is governed by the excitation count:
* no excitations give the identity;
* exactly one excitation gives the raising matrix `A^1`;
* two or more excitations annihilate, giving the zero matrix. -/
lemma evalWord_wTensor (w : List (Fin 2)) :
    Kraus.evalWord wTensor w =
      match w.count 1 with
      | 0 => 1
      | 1 => Matrix.qubitLowering
      | _ => 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [Kraus.evalWord_cons, ih, List.count_cons]
    match i with
    | 0 =>
      -- head is `0`: `A^0 = I`, the count is unchanged.
      simp
    | 1 =>
      -- head is `1`: `A^1 = raising`, the count increases by one.
      rw [show wTensor 1 = Matrix.qubitLowering from rfl]
      simp only [Fin.isValue, beq_self_eq_true, ite_true]
      rcases hc : w.count 1 with _ | _ | k
      · exact mul_one Matrix.qubitLowering
      · exact wRaising_mul_wRaising
      · exact mul_zero Matrix.qubitLowering

/-- The boundary contraction reads off the `(0,1)` entry: identity gives `0`,
the raising matrix gives `1`, and the zero matrix gives `0`. -/
private lemma openCoeff_wTensor_entry (w : List (Fin 2)) :
    openCoeff wLeftBoundary wRightBoundary wTensor w = (Kraus.evalWord wTensor w) 0 1 := by
  simp only [openCoeff, wLeftBoundary, wRightBoundary]
  rw [single_dotProduct]
  simp [Matrix.mulVec]

/-- The open-boundary contraction of `wTensor` against `(0|·|1)` is `1` exactly
when the word has a single excitation, and `0` otherwise. -/
lemma openCoeff_wTensor (w : List (Fin 2)) :
    openCoeff wLeftBoundary wRightBoundary wTensor w =
      if w.count 1 = 1 then 1 else 0 := by
  rw [openCoeff_wTensor_entry, evalWord_wTensor]
  rcases hc : w.count 1 with _ | _ | k
  · simp
  · simp [Matrix.qubitLowering]
  · simp

/-! ### The W-state identification -/

/-- The indicator of the configurations of `N` sites with exactly `m` excitations; the W
amplitude is `weightIndicator N 1`. -/
def weightIndicator (N m : ℕ) : Cfg 2 N → ℂ :=
  fun σ => if (List.ofFn σ).count 1 = m then 1 else 0

/-- The amplitude of the (unnormalized) W state `\ket{W_N}` in the computational
basis: `1` on configurations with exactly one excitation, `0` otherwise.
Source: arXiv:2011.12127, line 2350. -/
def wIndicator (N : ℕ) : Cfg 2 N → ℂ := weightIndicator N 1

@[simp] lemma wIndicator_apply (N : ℕ) (σ : Cfg 2 N) :
    wIndicator N σ = if (List.ofFn σ).count 1 = 1 then 1 else 0 := rfl

/-- **Central identification.** The open-boundary contraction of the W tensor with
boundary covectors `(0|` and `|1)` reproduces the W state on every number of
sites `N`:
\[
    \ket{W_N}
    = \sum_{\sigma} (0|\, A^{\sigma_1} \cdots A^{\sigma_N}\, |1)\, \ket{\sigma}.
\]
Source: arXiv:2011.12127, lines 2350--2361. -/
theorem wTensor_openState_eq_wIndicator (N : ℕ) :
    openState wLeftBoundary wRightBoundary wTensor N = wIndicator N := by
  funext σ
  rw [openState_apply, openCoeff_wTensor, wIndicator_apply]

/-! ### A concrete three-site witness

The three single-excitation configurations of `\ket{W_3}` each receive amplitude
`1`, and any configuration with a different number of excitations receives
amplitude `0`.  These are direct instances of the identification above. -/

/-- The configuration with the single excitation at site `k`, among `N` sites. -/
def excitedAt (N : ℕ) (k : Fin N) : Cfg 2 N := fun j => if j = k then 1 else 0

/-- A single-excitation configuration has exactly one `1`, so its W-state
amplitude is `1`. -/
theorem wState_three_excitedAt (k : Fin 3) :
    openState wLeftBoundary wRightBoundary wTensor 3 (excitedAt 3 k) = 1 := by
  rw [wTensor_openState_eq_wIndicator, wIndicator_apply, ite_eq_left]
  fin_cases k <;> decide

/-- The all-zero configuration has no excitation, so its W-state amplitude is
`0`: the W state has no vacuum component. -/
theorem wState_three_vacuum :
    openState wLeftBoundary wRightBoundary wTensor 3 (fun _ => 0) = 0 := by
  rw [wTensor_openState_eq_wIndicator, wIndicator_apply, ite_eq_right]
  decide

/-- A two-excitation configuration receives amplitude `0`: the W state has no
multiply-excited component. -/
theorem wState_three_double :
    openState wLeftBoundary wRightBoundary wTensor 3
        (fun j => if j = 0 then 1 else if j = 1 then 1 else 0) = 0 := by
  rw [wTensor_openState_eq_wIndicator, wIndicator_apply, ite_eq_right]
  decide

end MPSTensor
