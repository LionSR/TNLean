/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.CZX.CZX
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Literal printed bond orientation of the CZX PEPS fails to produce the plaquette state

**Source.** Section "MPS and PEPS" of arXiv:2011.12127 (`Papers/2011.12127/TN-Review-main.tex`,
lines 271–276) contracts every PEPS bond with the maximally entangled pair `∑_n |n) ⊗ |n)`, so
the two ends of each bond carry equal labels. Appendix A ("Two dimensions: PEPS", line 2415;
"The CZX model", lines 2502–2514; cf. Chen–Liu–Wen, arXiv:1106.4752,
`References/1106.4752/source/dDSPTmodel.tex`, lines 317–321) orders the four virtual legs
top, right, down, left and prints the CZX site tensor
`∑_{i,j,k,l=0}^1 |ijkl⟩((i,j),(j,k),(k,l),(l,i)|`, claiming that it generates the product over
plaquettes of the four-qubit GHZ states `|0000⟩ + |1111⟩`.

**False source result:** Contracting `czxSiteTensor` literally with equal labels on every bond
(`czxLiteralPrintedPEPS`) does not produce the CZX plaquette state on any torus of width and
height at least three — not even up to a global scalar. Instead, the nonzero coefficients satisfy
`j_v = l_{v+e₁} = l_{v+e₂}`, `k_v = i_{v+e₁}`, and `i_v = k_{v+e₂}` at every site `v`, which
chains `(j, l)` along antidiagonal loops `v ↦ v + e₁ - e₂` and `(i, k)` along main-diagonal loops
`v ↦ v + e₁ + e₂`. Documented in `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`.

**Scope restriction (torus size):** Both torus periods are at least three so that the simple
torus graph has four distinct incident edges at every site; documented in
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.

## Main definitions

* `TNLean.PEPS.czxLiteralPrintedPEPS`: literal equal-label contraction of `czxSiteTensor` on the
  torus, without reversing the down and left bond pairs.
* `TNLean.PEPS.czxZeroConfig`: the all-zero physical configuration.
* `TNLean.PEPS.czxSinglePlaquetteConfig`: the configuration setting the four qubits of the
  plaquette at `(0, 0)` to `1` and all other qubits to `0`.
* `TNLean.PEPS.czxAntiDiagonalLoopConfig`: a single antidiagonal-loop configuration on a square
  `n × n` torus.

## Main results

* `TNLean.PEPS.stateCoeff_czxLiteralPrintedPEPS`: exact contraction formula of the literal
  equal-label CZX PEPS on every torus of width and height at least three.
* `TNLean.PEPS.czxLiteral_constraints_iff_diagonal` and
  `TNLean.PEPS.czxLiteral_constraints_diagonal_iter`: equivalence of the literal bond constraints
  to diagonal-loop chaining along `v ↦ v + e₁ - e₂` and `v ↦ v + e₁ + e₂`.
* `TNLean.PEPS.stateCoeff_czxLiteralPrintedPEPS_ne_smul_czxPEPS`: for all `width, height ≥ 3`,
  the literal contraction is not even projectively equal to `czxPEPS`.
* `TNLean.PEPS.stateCoeff_czxLiteralPrintedPEPS_three_ne_smul`: concrete unconditional refutation
  on the `3 × 3` torus via `czxSinglePlaquetteConfig 3 3` and `czxZeroConfig 3 3`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems* (lines 271–276, 2415, 2502–2514)
- [arXiv:1106.4752](https://arxiv.org/abs/1106.4752) -- X. Chen, Z.-X. Liu, X.-G. Wen,
  *Two-dimensional symmetry-protected topological orders and their protected gapless edge
  excitations* (lines 317–321)
-/

@[expose] public section

open scoped BigOperators

namespace TNLean
namespace PEPS

/-! ### Literal equal-label CZX PEPS and its contraction formula -/

/-- Source: arXiv:2011.12127, Section "MPS and PEPS" (`Papers/2011.12127/TN-Review-main.tex`,
lines 271–276) and Appendix A ("Two dimensions: PEPS", line 2415; "The CZX model",
lines 2502–2514).

The literal printed CZX PEPS on the `width × height` torus, placing `czxSiteTensor` directly at
every site with equal bond labels on both ends of every edge (without the `czxBondSwap` reversal
used by `czxPEPS`). -/
def czxLiteralPrintedPEPS (width height : ℕ) [NeZero width] [NeZero height]
    [Fact (1 < width)] [Fact (1 < height)] : Tensor (torusGraph width height) 16 :=
  torusSiteTensor czxSiteTensor

/-- Source: arXiv:2011.12127, Appendix A, lines 2502–2514;
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, eq. (2).

The site-by-site equal-label bond constraints of `czxLiteralPrintedPEPS` are equivalent to the
shifted neighbor constraints `j v = l (v + e₁) = l (v + e₂)`, `k v = i (v + e₁)`, and
`i v = k (v + e₂)` at every site `v`. -/
theorem czxLiteral_bond_iff_constraints {width height : ℕ} {α : Type*}
    (i j k l : TorusVertex width height → α) :
    (∀ v : TorusVertex width height,
        (i (v.1, v.2 - 1) = k v ∧ j (v.1, v.2 - 1) = l v) ∧
          (j (v.1 - 1, v.2) = l v ∧ k (v.1 - 1, v.2) = i v)) ↔
      ∀ v : TorusVertex width height,
        j v = l (v.1 + 1, v.2) ∧ j v = l (v.1, v.2 + 1) ∧
        k v = i (v.1 + 1, v.2) ∧ i v = k (v.1, v.2 + 1) := by
  constructor
  · intro H v
    have h1 := H (v.1 + 1, v.2)
    have h2 := H (v.1, v.2 + 1)
    simp only [add_sub_cancel_right] at h1 h2
    exact ⟨h1.2.1, h2.1.2, h1.2.2, h2.1.1⟩
  · intro H v
    have h1 := H (v.1, v.2 - 1)
    have h2 := H (v.1 - 1, v.2)
    simp only [sub_add_cancel] at h1 h2
    exact ⟨⟨h1.2.2.2, h1.2.1⟩, ⟨h2.1, h2.2.2.1⟩⟩

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

The literal CZX constraints are equivalent to pairing `j v = l (v + e₁)` and `k v = i (v + e₁)`
while chaining `j` along the antidiagonal step `v ↦ v + e₁ - e₂` and `i` along the main-diagonal
step `v ↦ v + e₁ + e₂`. -/
theorem czxLiteral_constraints_iff_diagonal {width height : ℕ} {α : Type*}
    (i j k l : TorusVertex width height → α) :
    (∀ v : TorusVertex width height,
        j v = l (v.1 + 1, v.2) ∧ j v = l (v.1, v.2 + 1) ∧
        k v = i (v.1 + 1, v.2) ∧ i v = k (v.1, v.2 + 1)) ↔
      ∀ v : TorusVertex width height,
        j v = l (v.1 + 1, v.2) ∧ j (v.1 + 1, v.2 - 1) = j v ∧
        k v = i (v.1 + 1, v.2) ∧ i (v.1 + 1, v.2 + 1) = i v := by
  constructor
  · intro H v
    have hv := H v
    have hdiag := H (v.1 + 1, v.2 - 1)
    have hup := H (v.1, v.2 + 1)
    simp only [sub_add_cancel] at hdiag
    exact ⟨hv.1, hdiag.2.1.trans hv.1.symm, hv.2.2.1, (hv.2.2.2.trans hup.2.2.1).symm⟩
  · intro H v
    have hv := H v
    have hleft := H (v.1 - 1, v.2 + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at hleft
    have hup := H (v.1, v.2 + 1)
    exact ⟨hv.1, hleft.2.1.trans hleft.1, hv.2.2.1, hv.2.2.2.symm.trans hup.2.2.1.symm⟩

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

Iterating the diagonal constraints: any solution to the literal CZX bond equations is constant in
`j` and `l` along every antidiagonal orbit `v ↦ v + n (e₁ - e₂)` and constant in `i` and `k`
along every main-diagonal orbit `v ↦ v + n (e₁ + e₂)`. -/
theorem czxLiteral_constraints_diagonal_iter {width height : ℕ} {α : Type*}
    (i j k l : TorusVertex width height → α)
    (H : ∀ v : TorusVertex width height,
        j v = l (v.1 + 1, v.2) ∧ j v = l (v.1, v.2 + 1) ∧
        k v = i (v.1 + 1, v.2) ∧ i v = k (v.1, v.2 + 1))
    (v : TorusVertex width height) (n : ℕ) :
    j (v.1 + n, v.2 - n) = j v ∧ l (v.1 + n, v.2 - n) = l v ∧
    i (v.1 + n, v.2 + n) = i v ∧ k (v.1 + n, v.2 + n) = k v := by
  have hD := (czxLiteral_constraints_iff_diagonal i j k l).mp H
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    have hadd : v.1 + (↑m + 1) = v.1 + ↑m + 1 := by ring
    have hsub : v.2 - (↑m + 1) = v.2 - ↑m - 1 := by ring
    have hadd2 : v.2 + (↑m + 1) = v.2 + ↑m + 1 := by ring
    have hjStep := (hD (v.1 + m, v.2 - m)).2.1
    have hlStep : l (v.1 + m + 1, v.2 - m - 1) = l (v.1 + m, v.2 - m) := by
      have ha := (hD (v.1 + m - 1, v.2 - m)).1
      have hb := (hD (v.1 + m, v.2 - m - 1)).1
      have hc := (hD (v.1 + m - 1, v.2 - m)).2.1
      simp only [sub_add_cancel] at ha hb hc
      rw [← hb, hc, ha]
    have hiStep := (hD (v.1 + m, v.2 + m)).2.2.2
    have hkStep : k (v.1 + m + 1, v.2 + m + 1) = k (v.1 + m, v.2 + m) := by
      have ha := (hD (v.1 + m, v.2 + m)).2.2.1
      have hb := (hD (v.1 + m + 1, v.2 + m + 1)).2.2.1
      have hc := (hD (v.1 + m + 1, v.2 + m)).2.2.2
      rw [hb, hc, ← ha]
    rw [hadd, hsub, hadd2]
    exact ⟨hjStep.trans ih.1, hlStep.trans ih.2.1, hiStep.trans ih.2.2.1, hkStep.trans ih.2.2.2⟩

section GeneralTorus

variable {width height : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]

/-- Source: arXiv:2011.12127, Section "MPS and PEPS" (`Papers/2011.12127/TN-Review-main.tex`,
lines 271–276) and Appendix A (lines 2415, 2502–2514);
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, eq. (2).

On every torus of width and height at least three, the coefficient of the literal equal-label
CZX PEPS at configuration `σ` is the product over sites `v` of the indicator that
`j_v = l_{v+e₁} = l_{v+e₂}`, `k_v = i_{v+e₁}`, and `i_v = k_{v+e₂}`. -/
theorem stateCoeff_czxLiteralPrintedPEPS (σ : TorusVertex width height → Fin 16) :
    stateCoeff (czxLiteralPrintedPEPS width height) σ =
      ∏ v, if czxTopRight (σ v) = czxBottomLeft (σ (v.1 + 1, v.2)) ∧
          czxTopRight (σ v) = czxBottomLeft (σ (v.1, v.2 + 1)) ∧
          czxBottomRight (σ v) = czxTopLeft (σ (v.1 + 1, v.2)) ∧
          czxTopLeft (σ v) = czxBottomRight (σ (v.1, v.2 + 1)) then 1 else 0 := by
  rw [czxLiteralPrintedPEPS, stateCoeff_torusSiteTensor,
    Fintype.sum_eq_single (fun v => czxBond (czxTopRight (σ v), czxBottomRight (σ v))),
    Fintype.sum_eq_single (fun v => czxBond (czxTopLeft (σ v), czxTopRight (σ v)))]
  · simp only [czxSiteTensor, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      true_and, Finset.prod_boole, Finset.mem_univ, forall_const]
    have key := czxLiteral_bond_iff_constraints
      (fun v => czxTopLeft (σ v)) (fun v => czxTopRight (σ v))
      (fun v => czxBottomRight (σ v)) (fun v => czxBottomLeft (σ v))
    exact if_congr key rfl rfl
  · intro vb hvb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hvb
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h => hv h.1)
  · intro hb hhb
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hhb
    exact Finset.sum_eq_zero fun vb _ =>
      Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h => hv h.2.1)

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, eq. (2).

Indicator form of `stateCoeff_czxLiteralPrintedPEPS`: the coefficient is `1` if the literal
neighbor constraints hold at every site, and `0` otherwise. -/
theorem stateCoeff_czxLiteralPrintedPEPS_eq_ite (σ : TorusVertex width height → Fin 16) :
    stateCoeff (czxLiteralPrintedPEPS width height) σ =
      if ∀ v : TorusVertex width height,
          czxTopRight (σ v) = czxBottomLeft (σ (v.1 + 1, v.2)) ∧
          czxTopRight (σ v) = czxBottomLeft (σ (v.1, v.2 + 1)) ∧
          czxBottomRight (σ v) = czxTopLeft (σ (v.1 + 1, v.2)) ∧
          czxTopLeft (σ v) = czxBottomRight (σ (v.1, v.2 + 1)) then 1 else 0 := by
  rw [stateCoeff_czxLiteralPrintedPEPS, Finset.prod_boole]
  simp

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

Diagonal-loop indicator form of `stateCoeff_czxLiteralPrintedPEPS`: the coefficient is `1`
exactly when `(j_v, l_{v+e₁})` is constant along antidiagonals `v ↦ v + e₁ - e₂` and
`(k_v, i_{v+e₁})` is constant along main diagonals `v ↦ v + e₁ + e₂`, and `0` otherwise. -/
theorem stateCoeff_czxLiteralPrintedPEPS_eq_diagonal_ite (σ : TorusVertex width height → Fin 16) :
    stateCoeff (czxLiteralPrintedPEPS width height) σ =
      if ∀ v : TorusVertex width height,
          czxTopRight (σ v) = czxBottomLeft (σ (v.1 + 1, v.2)) ∧
          czxTopRight (σ (v.1 + 1, v.2 - 1)) = czxTopRight (σ v) ∧
          czxBottomRight (σ v) = czxTopLeft (σ (v.1 + 1, v.2)) ∧
          czxTopLeft (σ (v.1 + 1, v.2 + 1)) = czxTopLeft (σ v) then 1 else 0 := by
  rw [stateCoeff_czxLiteralPrintedPEPS_eq_ite]
  have key := czxLiteral_constraints_iff_diagonal
    (fun v => czxTopLeft (σ v)) (fun v => czxTopRight (σ v))
    (fun v => czxBottomRight (σ v)) (fun v => czxBottomLeft (σ v))
  exact if_congr key rfl rfl

end GeneralTorus

/-! ### Counterexample configurations and general separation -/

/-- The all-zero physical configuration on the `width × height` torus, setting every corner qubit
of every site to `0`. -/
def czxZeroConfig (width height : ℕ) : TorusVertex width height → Fin 16 :=
  fun _ => czxQubits ((0, 0), (0, 0))

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

The single-plaquette physical configuration on the `width × height` torus setting the four corner
qubits around the upper-right plaquette of `(0, 0)` — namely `j (0, 0)`, `i (1, 0)`, `k (0, 1)`,
and `l (1, 1)` — to `1`, and every other qubit to `0`. -/
def czxSinglePlaquetteConfig (width height : ℕ) : TorusVertex width height → Fin 16 :=
  fun v => czxQubits
    ((if v = (1, 0) then 1 else 0, if v = (0, 0) then 1 else 0),
     (if v = (0, 1) then 1 else 0, if v = (1, 1) then 1 else 0))

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On a square `n × n` torus, the single antidiagonal-loop configuration setting `j (x, y) = 1`
along `x + y = 0`, `l (x, y) = 1` along `x + y = 1`, and all `i, k` qubits to `0`. -/
def czxAntiDiagonalLoopConfig (n : ℕ) : TorusVertex n n → Fin 16 :=
  fun v => czxQubits
    ((0, if v.1 + v.2 = 0 then 1 else 0),
     (0, if v.1 + v.2 = 1 then 1 else 0))

section GeneralSeparation

variable {width height : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]

/-- The all-zero configuration has coefficient `1` in the corrected CZX plaquette PEPS. -/
theorem stateCoeff_czxPEPS_zeroConfig :
    stateCoeff (czxPEPS width height) (czxZeroConfig width height) = 1 := by
  rw [stateCoeff_czxPEPS]
  exact Finset.prod_eq_one fun _ _ => by
    simp [czxZeroConfig, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft]

/-- The all-zero configuration has coefficient `1` in the literal equal-label CZX PEPS. -/
theorem stateCoeff_czxLiteralPrintedPEPS_zeroConfig :
    stateCoeff (czxLiteralPrintedPEPS width height) (czxZeroConfig width height) = 1 := by
  rw [stateCoeff_czxLiteralPrintedPEPS]
  exact Finset.prod_eq_one fun _ _ => by
    simp [czxZeroConfig, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft]

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

The single-plaquette configuration has coefficient `1` in the corrected CZX plaquette PEPS on
every torus of width and height at least three. -/
theorem stateCoeff_czxPEPS_singlePlaquetteConfig :
    stateCoeff (czxPEPS width height) (czxSinglePlaquetteConfig width height) = 1 := by
  rw [stateCoeff_czxPEPS]
  refine Finset.prod_eq_one fun v _ => ?_
  have h1 : ((v.1 + 1, v.2) : TorusVertex width height) = (1, 0) ↔ v = (0, 0) := by
    simp [Prod.ext_iff]
  have h2 : ((v.1, v.2 + 1) : TorusVertex width height) = (0, 1) ↔ v = (0, 0) := by
    simp [Prod.ext_iff]
  have h3 : ((v.1 + 1, v.2 + 1) : TorusVertex width height) = (1, 1) ↔ v = (0, 0) := by
    simp [Prod.ext_iff]
  simp [czxSinglePlaquetteConfig, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft,
    h1, h2, h3]

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

The single-plaquette configuration has coefficient `0` in the literal equal-label CZX PEPS on
every torus of width and height at least three, because `j (0, 0) = 1 ≠ 0 = l (0, 1)`. -/
theorem stateCoeff_czxLiteralPrintedPEPS_singlePlaquetteConfig :
    stateCoeff (czxLiteralPrintedPEPS width height)
      (czxSinglePlaquetteConfig width height) = 0 := by
  rw [stateCoeff_czxLiteralPrintedPEPS]
  refine Finset.prod_eq_zero (Finset.mem_univ ((0, 0) : TorusVertex width height)) ?_
  have h01 : ((0, 1) : TorusVertex width height) ≠ (1, 1) := by
    intro h
    exact (zero_ne_one : (0 : ZMod width) ≠ 1) (congrArg Prod.fst h)
  simp [czxSinglePlaquetteConfig, czxTopRight, czxBottomLeft, h01]

/-- Source: arXiv:2011.12127, Section "MPS and PEPS" (`Papers/2011.12127/TN-Review-main.tex`,
lines 271–276) and Appendix A (lines 2415, 2502–2514);
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On every torus of width and height at least three, the literal equal-label contraction of the
printed CZX tensor is not even a scalar multiple of the CZX plaquette state: both assign
coefficient `1` to `czxZeroConfig`, whereas on `czxSinglePlaquetteConfig` the literal contraction
gives `0` and `czxPEPS` gives `1`. -/
theorem stateCoeff_czxLiteralPrintedPEPS_ne_smul_czxPEPS (c : ℂ) :
    stateCoeff (czxLiteralPrintedPEPS width height) ≠ c • stateCoeff (czxPEPS width height) := by
  intro h
  have h0 := congrFun h (czxZeroConfig width height)
  have h1 := congrFun h (czxSinglePlaquetteConfig width height)
  simp only [Pi.smul_apply, smul_eq_mul, stateCoeff_czxLiteralPrintedPEPS_zeroConfig,
    stateCoeff_czxPEPS_zeroConfig, stateCoeff_czxLiteralPrintedPEPS_singlePlaquetteConfig,
    stateCoeff_czxPEPS_singlePlaquetteConfig, mul_one] at h0 h1
  exact zero_ne_one (h1.trans h0.symm)

/-- Source: arXiv:2011.12127, Appendix A (`Papers/2011.12127/TN-Review-main.tex`,
lines 2502–2514); `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On every torus of width and height at least three, the literal equal-label contraction of the
printed CZX tensor does not equal the CZX plaquette state. -/
theorem stateCoeff_czxLiteralPrintedPEPS_ne_czxPEPS :
    stateCoeff (czxLiteralPrintedPEPS width height) ≠ stateCoeff (czxPEPS width height) := by
  simpa using
    stateCoeff_czxLiteralPrintedPEPS_ne_smul_czxPEPS (width := width) (height := height) 1

end GeneralSeparation

section SquareDiagonalLoop

variable {n : ℕ} [NeZero n] [Fact (1 < n)] [Fact (2 < n)]

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On every square `n × n` torus (`3 ≤ n`), the single antidiagonal-loop configuration has
coefficient `1` in the literal equal-label CZX PEPS. -/
theorem stateCoeff_czxLiteralPrintedPEPS_antiDiagonalLoopConfig :
    stateCoeff (czxLiteralPrintedPEPS n n) (czxAntiDiagonalLoopConfig n) = 1 := by
  rw [stateCoeff_czxLiteralPrintedPEPS]
  refine Finset.prod_eq_one fun v _ => ?_
  have h1 : v.1 + 1 + v.2 = 1 ↔ v.1 + v.2 = 0 := by
    rw [add_right_comm, add_eq_right]
  have h2 : v.1 + (v.2 + 1) = 1 ↔ v.1 + v.2 = 0 := by
    rw [← add_assoc, add_eq_right]
  simp [czxAntiDiagonalLoopConfig, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft, h1, h2]

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On every square `n × n` torus (`3 ≤ n`), the single antidiagonal-loop configuration has
coefficient `0` in the corrected CZX plaquette PEPS, because `j (0, 0) = 1 ≠ 0 = i (1, 0)`. -/
theorem stateCoeff_czxPEPS_antiDiagonalLoopConfig :
    stateCoeff (czxPEPS n n) (czxAntiDiagonalLoopConfig n) = 0 := by
  rw [stateCoeff_czxPEPS]
  refine Finset.prod_eq_zero (Finset.mem_univ ((0, 0) : TorusVertex n n)) ?_
  simp [czxAntiDiagonalLoopConfig, czxTopLeft, czxTopRight]

end SquareDiagonalLoop

/-! ### Explicit 3 × 3 torus counterexample -/

section ThreeByThree

/-- Local instance recording `1 < 3` for the `3 × 3` torus counterexample. -/
local instance czxThreeGtOne : Fact (1 < 3) := ⟨by decide⟩

/-- Local instance recording `2 < 3` for the `3 × 3` torus counterexample. -/
local instance czxThreeGtTwo : Fact (2 < 3) := ⟨by decide⟩

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On the `3 × 3` torus, the single-plaquette configuration has coefficient `1` in `czxPEPS 3 3`. -/
theorem stateCoeff_czxPEPS_three_singlePlaquette :
    stateCoeff (czxPEPS 3 3) (czxSinglePlaquetteConfig 3 3) = 1 :=
  stateCoeff_czxPEPS_singlePlaquetteConfig

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On the `3 × 3` torus, the single-plaquette configuration has coefficient `0` in the literal
equal-label contraction `czxLiteralPrintedPEPS 3 3`. -/
theorem stateCoeff_czxLiteralPrintedPEPS_three_singlePlaquette :
    stateCoeff (czxLiteralPrintedPEPS 3 3) (czxSinglePlaquetteConfig 3 3) = 0 :=
  stateCoeff_czxLiteralPrintedPEPS_singlePlaquetteConfig

/-- Source: `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

On the `3 × 3` torus, the single antidiagonal-loop configuration has coefficient `1` in
`czxLiteralPrintedPEPS 3 3` and `0` in `czxPEPS 3 3`. -/
theorem stateCoeff_czxLiteralPrintedPEPS_three_antiDiagonalLoop :
    stateCoeff (czxLiteralPrintedPEPS 3 3) (czxAntiDiagonalLoopConfig 3) = 1 ∧
      stateCoeff (czxPEPS 3 3) (czxAntiDiagonalLoopConfig 3) = 0 :=
  ⟨stateCoeff_czxLiteralPrintedPEPS_antiDiagonalLoopConfig,
    stateCoeff_czxPEPS_antiDiagonalLoopConfig⟩

/-- Source: arXiv:2011.12127, Section "MPS and PEPS" (`Papers/2011.12127/TN-Review-main.tex`,
lines 271–276) and Appendix A (lines 2415, 2502–2514);
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

Concrete `3 × 3` torus refutation: `czxLiteralPrintedPEPS 3 3` is not even a scalar multiple of
`czxPEPS 3 3`. -/
theorem stateCoeff_czxLiteralPrintedPEPS_three_ne_smul :
    ∀ c : ℂ, stateCoeff (czxLiteralPrintedPEPS 3 3) ≠ c • stateCoeff (czxPEPS 3 3) :=
  stateCoeff_czxLiteralPrintedPEPS_ne_smul_czxPEPS

/-- Source: arXiv:2011.12127, Appendix A (`Papers/2011.12127/TN-Review-main.tex`,
lines 2502–2514); `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`, Section 2.

Concrete `3 × 3` torus refutation showing
`stateCoeff (czxLiteralPrintedPEPS 3 3) ≠ stateCoeff (czxPEPS 3 3)`. -/
theorem stateCoeff_czxLiteralPrintedPEPS_three_ne_czxPEPS :
    stateCoeff (czxLiteralPrintedPEPS 3 3) ≠ stateCoeff (czxPEPS 3 3) :=
  stateCoeff_czxLiteralPrintedPEPS_ne_czxPEPS

end ThreeByThree

end PEPS
end TNLean
