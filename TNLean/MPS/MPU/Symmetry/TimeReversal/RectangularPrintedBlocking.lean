/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormCircuit
public import TNLean.MPS.MPU.Symmetry.TimeReversal.SequentialBlockingUnwinding
public import TNLean.MPS.MPU.StandardForm.StandardFormDoubling
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalBlockingParity
import QICLean.Algebra.Matrix.MatrixCyclicPathSum
import TNLean.MPS.MPU.StandardForm.StandardFormCanonicalRepresentative
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Analysis.Isometry.UnitaryKronecker
import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalLocalNecessity

/-!
# Rectangular printed blocking and unconditional time-reversal rank reduction

This module generalizes the printed arbitrary-length blocking construction of
`arXiv:1703.09188`, `prop:sigma1-and-sigma2-equal` (lines 1643--1733), from square
supplied gates `ℓ = r = d` to arbitrary rectangular supplied two-site standard forms
with intermediate dimensions `(ℓ, r)` satisfying `ℓ * r = |α|²`.

For any `k > 0`, `W.blockOp k` (in half-word coordinates) carries an explicit two-site
standard form with blocked intermediate dimensions `ℓ_k = ℓ * |α|^(k - 1)` and
`r_k = r * |α|^(k - 1)`, blocked unitaries `(I_ℓ ⊗ v^{⊗(k - 1)} ⊗ I_r) u^{⊗k}` and
`I_{|α|^(k - 1)} ⊗ v ⊗ I_{|α|^(k - 1)}`, spectator-extended half factors
`X₂ ⊗ I_{|α|^(k - 1)}` and `I_{|α|^(k - 1)} ⊗ X₁`, and the original bond space `Fin D`.

When `ℓ = r = d` on `α = Fin d`, these blocked gates coincide entrywise with the finite-spin
circuits `printedInputCircuit` and `printedOutputCircuit`. For any rectangular supplied
standard form with self-adjoint even-length periodic operators, passing to a
canonical-form-II representative with the same gates derives `ℓ = |α| ∧ r = |α|`
unconditionally, yielding both square printed blocking and sequential unwinding without
square-gate or canonical-ambient hypotheses.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

section RectangularCoordinates

/-- Concatenate two length-`k` half-words of spins into a chain of `2k` spins.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1698. -/
def rectangularHalfWordEquiv (α : Type*) (k : ℕ) :
    ((Fin k → α) × (Fin k → α)) ≃ (Fin (2 * k) → α) :=
  (Fin.appendEquiv k k).trans
    (Equiv.arrowCongr (finCongr (by omega : k + k = 2 * k)) (Equiv.refl α))

private theorem rectangularHalfWord_left {α : Type*} {k : ℕ} (a b : Fin k → α) (p : Fin k) :
    rectangularHalfWordEquiv α k (a, b) ⟨p.val, by have := p.isLt; omega⟩ = a p := by
  change Fin.append a b (Fin.castAdd k p) = _; exact Fin.addCases_left p

private theorem rectangularHalfWord_right {α : Type*} {k : ℕ} (a b : Fin k → α) (p : Fin k) :
    rectangularHalfWordEquiv α k (a, b) ⟨k + p.val, by have := p.isLt; omega⟩ = b p := by
  change Fin.append a b (Fin.natAdd k p) = _; exact Fin.addCases_right p

/-- A chain of `k` pairs of labels as a chain of `2k` labels. -/
noncomputable abbrev pairChainEquiv (α : Type*) (k : ℕ) :
    (Fin k → α × α) ≃ (Fin (2 * k) → α) :=
  (twoSiteChainConfigEquiv α k).trans
    (Equiv.arrowCongr (finCongr (Nat.mul_comm k 2)) (Equiv.refl α))

private theorem pairChainEquiv_apply {α : Type*} {k : ℕ} (z : Fin k → α × α)
    (a : Fin k) (b : Fin 2) :
    pairChainEquiv α k z ⟨2 * a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩ =
      (finTwoArrowEquiv α).symm (z a) b := by
  have hr : finProdFinEquiv.symm
      (⟨2 * a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩ : Fin (k * 2)) = (a, b) :=
    finProdFinEquiv.injective (by
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext (by change 2 * a.val + b.val = b.val + 2 * a.val; omega))
  simp [pairChainEquiv, twoSiteChainConfigEquiv, twoSitePairConfigEquiv, Equiv.arrowCongr,
    Kraus.blockConfigEquiv_apply, Function.comp_apply, hr]

private theorem pairChain_even {α : Type*} {k : ℕ} (z : Fin k → α × α) (a : Fin k) :
    pairChainEquiv α k z ⟨2 * a.val, by have := a.isLt; omega⟩ = (z a).1 := by
  simpa [finTwoArrowEquiv] using pairChainEquiv_apply z a 0

private theorem pairChain_odd {α : Type*} {k : ℕ} (z : Fin k → α × α) (a : Fin k) :
    pairChainEquiv α k z ⟨2 * a.val + 1, by have := a.isLt; omega⟩ = (z a).2 := by
  simpa [finTwoArrowEquiv] using pairChainEquiv_apply z a 1

/-- Relabel the `k`-blocked physical alphabet by its first and last `k` original spins.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1698. -/
noncomputable def rectangularPrintedBlockedPhysicalEquiv (α : Type*) (k : ℕ) :
    (Fin 2 → Fin k → α) ≃ (Fin k → Fin 2 → α) :=
  (finTwoArrowEquiv (Fin k → α)).trans (rectangularHalfWordEquiv α k) |>.trans
    (pairChainEquiv α k).symm |>.trans (twoSitePairConfigEquiv α k)

/-- A nonempty word as its first letter and the remaining ones. -/
def headTailEquiv (α : Type*) (k : ℕ) (hk : 0 < k) :
    (Fin k → α) ≃ α × (Fin (k - 1) → α) :=
  (Equiv.arrowCongr (finCongr (Nat.succ_pred_eq_of_pos hk).symm) (Equiv.refl α)).trans
    (Fin.consEquiv (fun _ : Fin (k - 1 + 1) ↦ α)).symm

/-- A nonempty word as its initial letters and the last one. -/
def initLastEquiv (α : Type*) (k : ℕ) (hk : 0 < k) :
    (Fin k → α) ≃ (Fin (k - 1) → α) × α :=
  (Equiv.arrowCongr (finCongr (Nat.succ_pred_eq_of_pos hk).symm) (Equiv.refl α)).trans
    (Fin.succFunEquiv α (k - 1))

/-- The bond labels of `k` gates as the outer left label, the inner bonds, and the outer right
label. -/
def rectangularMidEquiv (ℓ r k : ℕ) (hk : 0 < k) :
    (Fin k → Fin ℓ × Fin r) ≃ Fin ℓ × ((Fin (k - 1) → Fin r × Fin ℓ) × Fin r) where
  toFun h :=
    ((h ⟨0, hk⟩).1,
      (fun p ↦ ((h ⟨p.val, by have := p.isLt; omega⟩).2,
          (h ⟨p.val + 1, by have := p.isLt; omega⟩).1),
        (h ⟨k - 1, by omega⟩).2))
  invFun y q :=
    (if h0 : q.val = 0 then y.1 else (y.2.1 ⟨q.val - 1, by have := q.isLt; omega⟩).2,
      if hl : q.val + 1 = k then y.2.2 else (y.2.1 ⟨q.val, by have := q.isLt; omega⟩).1)
  left_inv h := funext fun q ↦ Prod.ext
    (by dsimp only; split_ifs <;> exact congrArg (fun i ↦ (h i).1) (Fin.ext (by dsimp; omega)))
    (by
      dsimp only; split_ifs
      · exact congrArg (fun i ↦ (h i).2) (Fin.ext (by dsimp; omega))
      · rfl)
  right_inv y := Prod.ext (by simp) (Prod.ext
    (funext fun p ↦ Prod.ext
      (by dsimp only; rw [dite_eq_right (by have := p.isLt; omega)])
      (by dsimp only; rw [dite_eq_right (by omega)]; rfl))
    (by dsimp only; rw [dite_eq_left (by omega)]))

/-- A bond label and a physical word enumerated together, with the bond on the left. -/
noncomputable def leftRankEquiv (α : Type*) [Fintype α] (ℓ m : ℕ) :
    Fin ℓ × (Fin m → α) ≃ Fin (ℓ * Fintype.card α ^ m) :=
  (Equiv.prodCongr (Equiv.refl (Fin ℓ))
    ((Fintype.equivFin (Fin m → α)).trans (finCongr (by simp)))).trans finProdFinEquiv

/-- A physical word and a bond label enumerated together, with the bond on the right. -/
noncomputable def rightRankEquiv (α : Type*) [Fintype α] (r m : ℕ) :
    (Fin m → α) × Fin r ≃ Fin (r * Fintype.card α ^ m) :=
  (Equiv.prodComm (Fin m → α) (Fin r)).trans (leftRankEquiv α r m)

private theorem leftRankEquiv_symm_succ {α : Type*} [Fintype α] {ℓ m : ℕ}
    (lt : Fin ℓ × (Fin m → α)) :
    (leftRankEquiv α ℓ (m + 1 - 1)).symm (leftRankEquiv α ℓ m lt) = lt :=
  Equiv.symm_apply_apply _ _

private theorem rightRankEquiv_symm_succ {α : Type*} [Fintype α] {r m : ℕ}
    (rs : (Fin m → α) × Fin r) :
    (rightRankEquiv α r (m + 1 - 1)).symm (rightRankEquiv α r m rs) = rs :=
  Equiv.symm_apply_apply _ _

/-- Two words of length `m` as a word of `m` pairs, in chain order. -/
noncomputable def interiorPairEquiv (α : Type*) (m : ℕ) :
    ((Fin m → α) × (Fin m → α)) ≃ (Fin m → α × α) :=
  (rectangularHalfWordEquiv α m).trans (pairChainEquiv α m).symm

private theorem interiorPairEquiv_tail_init {α : Type*} {m : ℕ} (a b : Fin (m + 1) → α) :
    let i := (pairChainEquiv α (m + 1)).symm (rectangularHalfWordEquiv α (m + 1) (a, b))
    (i 0).1 = a 0 ∧ (i (Fin.last m)).2 = b (Fin.last m) ∧
      interiorPairEquiv α m
        ((headTailEquiv α (m + 1) (by omega) a).2, (initLastEquiv α (m + 1) (by omega) b).1) =
        fun p : Fin m ↦ ((i p.castSucc).2, (i p.succ).1) := by
  intro i
  have hi : pairChainEquiv α (m + 1) i = rectangularHalfWordEquiv α (m + 1) (a, b) :=
    Equiv.apply_symm_apply _ _
  refine ⟨?_, ?_, (pairChainEquiv α m).injective ?_⟩
  · have hl : pairChainEquiv α (m + 1) i ⟨0, by omega⟩ = (i 0).1 := by
      simpa only [Fin.val_zero, Nat.mul_zero] using pairChain_even i 0
    have hr : rectangularHalfWordEquiv α (m + 1) (a, b) ⟨0, by omega⟩ = a 0 := by
      simpa only [Fin.val_zero] using rectangularHalfWord_left a b 0
    exact hl.symm.trans ((congrFun hi ⟨0, by omega⟩).trans hr)
  · exact (pairChain_odd i (Fin.last m)).symm.trans ((congrFun hi ⟨2 * m + 1, by omega⟩).trans
      (by simpa only [Fin.val_last, show m + 1 + m = 2 * m + 1 from by omega] using
        rectangularHalfWord_right a b (Fin.last m)))
  · simp only [interiorPairEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    funext q
    have hL : rectangularHalfWordEquiv α m
        ((headTailEquiv α (m + 1) (by omega) a).2, (initLastEquiv α (m + 1) (by omega) b).1) q =
        rectangularHalfWordEquiv α (m + 1) (a, b) ⟨q.val + 1, by have := q.isLt; omega⟩ := by
      by_cases hqm : q.val < m
      · exact (rectangularHalfWord_left _ _ ⟨q.val, hqm⟩).trans
          (rectangularHalfWord_left a b ⟨q.val + 1, by omega⟩).symm
      · let p : Fin m := ⟨q.val - m, by have := q.isLt; omega⟩
        rw [show q = ⟨m + p.val, by have := p.isLt; omega⟩ from Fin.ext (by dsimp [p]; omega),
          rectangularHalfWord_right]
        exact (rectangularHalfWord_right a b ⟨p.val, by have := p.isLt; omega⟩).symm.trans
          (congrArg (rectangularHalfWordEquiv α (m + 1) (a, b)) (Fin.ext (by dsimp; omega)))
    have hR : pairChainEquiv α m (fun p : Fin m ↦ ((i p.castSucc).2, (i p.succ).1)) q =
        rectangularHalfWordEquiv α (m + 1) (a, b) ⟨q.val + 1, by have := q.isLt; omega⟩ := by
      let p : Fin m := ⟨q.val / 2, by have := q.isLt; omega⟩
      by_cases heven : q.val % 2 = 0
      · rw [show q = ⟨2 * p.val, by have := p.isLt; omega⟩ from Fin.ext (by dsimp [p]; omega),
          pairChain_even]
        exact (pairChain_odd i p.castSucc).symm.trans
          (congrFun hi ⟨2 * p.val + 1, by have := p.isLt; omega⟩)
      · rw [show q = ⟨2 * p.val + 1, by have := p.isLt; omega⟩ from Fin.ext (by dsimp [p]; omega),
          pairChain_odd]
        exact (pairChain_even i p.succ).symm.trans
          ((congrArg (pairChainEquiv α (m + 1) i) (Fin.ext (by dsimp; omega))).trans
            (congrFun hi ⟨(2 * p.val + 1) + 1, by have := p.isLt; omega⟩))
    exact hL.trans hR.symm

end RectangularCoordinates

section RectangularPrintedBlock

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}

/-- The outer bonds and the interior pairs, split into the left and the right cut index. -/
noncomputable def rectangularOutEquiv (α : Type*) [Fintype α] (ℓ r m : ℕ) :
    Fin ℓ × ((Fin m → α × α) × Fin r) ≃
      Fin (ℓ * Fintype.card α ^ m) × Fin (r * Fintype.card α ^ m) where
  toFun x := (leftRankEquiv α ℓ m (x.1, ((interiorPairEquiv α m).symm x.2.1).1),
    rightRankEquiv α r m (((interiorPairEquiv α m).symm x.2.1).2, x.2.2))
  invFun y := (((leftRankEquiv α ℓ m).symm y.1).1,
    (interiorPairEquiv α m (((leftRankEquiv α ℓ m).symm y.1).2,
      ((rightRankEquiv α r m).symm y.2).1), ((rightRankEquiv α r m).symm y.2).2))
  left_inv x := by simp
  right_inv y := Prod.ext (by simp) (by simp)

/-- A word of `k` pairs as the words on the left and right halves of the chain. -/
noncomputable def rectangularInEquiv (α : Type*) (k : ℕ) :
    (Fin k → α × α) ≃ (Fin k → α) × (Fin k → α) :=
  (pairChainEquiv α k).trans (rectangularHalfWordEquiv α k).symm

/-- The two halves of an output word, split into the central pair and the remaining letters. -/
def rectangularShiftOutEquiv (α : Type*) (k : ℕ) (hk : 0 < k) :
    (Fin (k - 1) → α) × ((α × α) × (Fin (k - 1) → α)) ≃ (Fin k → α) × (Fin k → α) where
  toFun x :=
    ((initLastEquiv α k hk).symm (x.1, x.2.1.1), (headTailEquiv α k hk).symm (x.2.1.2, x.2.2))
  invFun y := ((initLastEquiv α k hk y.1).1,
    (((initLastEquiv α k hk y.1).2, (headTailEquiv α k hk y.2).1),
      (headTailEquiv α k hk y.2).2))
  left_inv x := by simp
  right_inv y := Prod.ext (by simp) (by simp)

/-- The two shifted cut indices, split into the central bond pair and the remaining letters. -/
noncomputable def rectangularShiftInEquiv (α : Type*) [Fintype α] (ℓ r m : ℕ) :
    (Fin m → α) × ((Fin r × Fin ℓ) × (Fin m → α)) ≃
      Fin (r * Fintype.card α ^ m) × Fin (ℓ * Fintype.card α ^ m) where
  toFun x := (rightRankEquiv α r m (x.1, x.2.1.1), leftRankEquiv α ℓ m (x.2.1.2, x.2.2))
  invFun y := (((rightRankEquiv α r m).symm y.1).1,
    ((((rightRankEquiv α r m).symm y.1).2, ((leftRankEquiv α ℓ m).symm y.2).1),
      ((leftRankEquiv α ℓ m).symm y.2).2))
  left_inv x := by simp
  right_inv y := Prod.ext (by simp) (by simp)

/-- The rectangular printed blocked input gate
`u^(k) = (I_ℓ ⊗ v^{⊗(k - 1)} ⊗ I_r) u^{⊗k}` on half-word coordinates, with blocked
intermediate dimensions `ℓ_k = ℓ * |α|^(k - 1)` and `r_k = r * |α|^(k - 1)`.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1694. -/
noncomputable def rectangularPrintedBlockedInputGate (k : ℕ) (hk : 0 < k)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix (Fin (ℓ * Fintype.card α ^ (k - 1)) × Fin (r * Fintype.card α ^ (k - 1)))
      ((Fin k → α) × (Fin k → α)) ℂ :=
  Matrix.reindex (rectangularOutEquiv α ℓ r (k - 1)) (rectangularInEquiv α k)
    (((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ
        (Matrix.piKronecker (fun _ : Fin (k - 1) ↦ v) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) *
      Matrix.reindex (rectangularMidEquiv ℓ r k hk) (Equiv.refl _)
        (twoSiteUnshiftedLayer (N := k) u))

/-- The rectangular printed blocked output gate
`v^(k) = I_{|α|^(k - 1)} ⊗ v ⊗ I_{|α|^(k - 1)}` on half-word coordinates, with blocked
intermediate dimensions `r_k = r * |α|^(k - 1)` and `ℓ_k = ℓ * |α|^(k - 1)`.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1695--1698. -/
noncomputable def rectangularPrintedBlockedOutputGate (k : ℕ) (hk : 0 < k)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix ((Fin k → α) × (Fin k → α))
      (Fin (r * Fintype.card α ^ (k - 1)) × Fin (ℓ * Fintype.card α ^ (k - 1))) ℂ :=
  Matrix.reindex (rectangularShiftOutEquiv α k hk) (rectangularShiftInEquiv α ℓ r (k - 1))
    ((1 : Matrix (Fin (k - 1) → α) (Fin (k - 1) → α) ℂ) ⊗ₖ
      (v ⊗ₖ (1 : Matrix (Fin (k - 1) → α) (Fin (k - 1) → α) ℂ)))

/-- Extend the supplied left half factor `X₂` by the identity on the `k - 1` spectator
spins (`X₂ ⊗ I_{|α|^(k - 1)}`).
Source: arXiv:1703.09188, `StandardForm` and `prop:sigma1-and-sigma2-equal`,
lines 603--617 and 1689--1698. -/
noncomputable def rectangularPrintedBlockedHalfLeft
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k) :
    Matrix (Fin D × (Fin k → α)) (Fin (ℓ * Fintype.card α ^ (k - 1))) ℂ :=
  fun p t ↦
    let lt := (leftRankEquiv α ℓ (k - 1)).symm t
    if (headTailEquiv α k hk p.2).2 = lt.2 then S.X₂ (p.1, (headTailEquiv α k hk p.2).1) lt.1
    else 0

/-- Extend the supplied right half factor `X₁` by the identity on the `k - 1` spectator
spins (`I_{|α|^(k - 1)} ⊗ X₁`).
Source: arXiv:1703.09188, `StandardForm` and `prop:sigma1-and-sigma2-equal`,
lines 603--617 and 1689--1698. -/
noncomputable def rectangularPrintedBlockedHalfRight
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k) :
    Matrix ((Fin k → α) × Fin D) (Fin (r * Fintype.card α ^ (k - 1))) ℂ :=
  fun p s ↦
    let rs := (rightRankEquiv α r (k - 1)).symm s
    if (initLastEquiv α k hk p.1).1 = rs.1 then S.X₁ ((initLastEquiv α k hk p.1).2, p.2) rs.2
    else 0

/-- Both rectangular printed blocked gates are unitary whenever `u` and `v` are unitary.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1698. -/
theorem rectangularPrintedBlockedGates_isUnitaryBetween (k : ℕ) (hk : 0 < k)
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    (rectangularPrintedBlockedInputGate k hk u v).IsUnitaryBetween ∧
      (rectangularPrintedBlockedOutputGate k hk v).IsUnitaryBetween := by
  have h1ℓ : (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ).IsUnitaryBetween :=
    Matrix.isUnitaryBetween_one
  have h1r : (1 : Matrix (Fin r) (Fin r) ℂ).IsUnitaryBetween :=
    Matrix.isUnitaryBetween_one
  have h1w : (1 : Matrix (Fin (k - 1) → α) (Fin (k - 1) → α) ℂ).IsUnitaryBetween :=
    Matrix.isUnitaryBetween_one
  have hmid := h1ℓ.kronecker _ _
    ((Matrix.IsUnitaryBetween.piKronecker (fun _ : Fin (k - 1) ↦ hv)).kronecker _ _ h1r)
  have hU := (twoSiteUnshiftedLayer_isUnitaryBetween (N := k) u hu).reindex _
    (rectangularMidEquiv ℓ r k hk) (Equiv.refl _)
  exact ⟨(hmid.mul _ _ hU).reindex _ _ _,
    (h1w.kronecker _ _ (hv.kronecker _ _ h1w)).reindex _ _ _⟩

/-- Entrywise formula for the rectangular printed blocked output gate.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1695--1698. -/
theorem rectangularPrintedBlockedOutputGate_apply (k : ℕ) (hk : 0 < k)
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) (a b : Fin k → α)
    (s : Fin (r * Fintype.card α ^ (k - 1))) (t : Fin (ℓ * Fintype.card α ^ (k - 1))) :
    let rs := (rightRankEquiv α r (k - 1)).symm s
    let lt := (leftRankEquiv α ℓ (k - 1)).symm t
    rectangularPrintedBlockedOutputGate k hk v (a, b) (s, t) =
      if (initLastEquiv α k hk a).1 = rs.1 ∧ (headTailEquiv α k hk b).2 = lt.2 then
        v ((initLastEquiv α k hk a).2, (headTailEquiv α k hk b).1) (rs.2, lt.1)
      else 0 := by
  dsimp only [rectangularPrintedBlockedOutputGate, rectangularShiftOutEquiv,
    rectangularShiftInEquiv]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Contracting the rectangular spectator-extended half factors reproduces the blocked
output gate `I_{|α|^(k - 1)} ⊗ v ⊗ I_{|α|^(k - 1)}` at every positive blocking length.
Source: arXiv:1703.09188, `StandardForm` and `prop:sigma1-and-sigma2-equal`,
lines 603--617 and 1695--1698. -/
theorem TwoSiteStandardFormData.rectangularPrintedBlocked_output_contraction
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k)
    (a b : Fin k → α) (s : Fin (r * Fintype.card α ^ (k - 1)))
    (t : Fin (ℓ * Fintype.card α ^ (k - 1))) :
    rectangularPrintedBlockedOutputGate k hk v (a, b) (s, t) =
      ∑ β : Fin D, rectangularPrintedBlockedHalfRight S k hk (a, β) s *
        rectangularPrintedBlockedHalfLeft S k hk (β, b) t := by
  rw [rectangularPrintedBlockedOutputGate_apply]
  let rs := (rightRankEquiv α r (k - 1)).symm s
  let lt := (leftRankEquiv α ℓ (k - 1)).symm t
  by_cases hL : (initLastEquiv α k hk a).1 = rs.1 <;>
    by_cases hR : (headTailEquiv α k hk b).2 = lt.2 <;>
    simp only [rectangularPrintedBlockedHalfRight, rectangularPrintedBlockedHalfLeft, rs, lt,
      hL, hR, ite_true, ite_false, and_self, false_and, and_false, mul_zero, zero_mul,
      Finset.sum_const_zero, S.v_apply]

private noncomputable def rectangularOpenGateContraction {m : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i j : Fin (m + 1) → α × α) :
    Matrix (Fin D) (Fin D) ℂ :=
  fun a c ↦ ∑ h : Fin (m + 1) → Fin ℓ × Fin r,
    S.X₂ (a, (i 0).1) (h 0).1 *
      (∏ p : Fin m, v ((i p.castSucc).2, (i p.succ).1) ((h p.castSucc).2, (h p.succ).1)) *
      (∏ p : Fin (m + 1), u (h p) (j p)) *
      S.X₁ ((i (Fin.last m)).2, c) (h (Fin.last m)).2

private theorem rectangularOpenGateContraction_succ {m : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i j : Fin (m + 1 + 1) → α × α) :
    rectangularOpenGateContraction S i j =
      W ((finTwoArrowEquiv α).symm (i 0), (finTwoArrowEquiv α).symm (j 0)) *
        rectangularOpenGateContraction S (i ∘ Fin.succ) (j ∘ Fin.succ) := by
  ext a c; symm
  simp only [Matrix.mul_apply, S.W_apply, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.eta,
    rectangularOpenGateContraction]
  conv_rhs =>
    rw [Matrix.sum_fin_cons]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc, ← Fin.succ_last, Function.comp_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_last_two_first_four]
  refine Finset.sum_congr₂ fun t _ s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [S.v_apply]; simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Function.comp_apply, Fin.prod_univ_succ]; ring

private theorem evalWord_eq_rectangularOpenGateContraction {m : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (i j : Fin (m + 1) → α × α) :
    evalWord W (List.ofFn fun p ↦ (finTwoArrowEquiv α).symm (i p))
        (List.ofFn fun p ↦ (finTwoArrowEquiv α).symm (j p)) =
      rectangularOpenGateContraction S i j := by
  induction m with
  | zero =>
    ext a c
    simp [rectangularOpenGateContraction, Matrix.sum_fin_cons, List.ofFn_succ,
      evalWord_cons, evalWord_nil, Fintype.sum_prod_type, S.W_apply, finTwoArrowEquiv_symm_apply,
      Finset.univ_eq_empty]
  | succ m ih =>
    have hi : (List.ofFn fun p ↦ (finTwoArrowEquiv α).symm (i p)) =
        (finTwoArrowEquiv α).symm (i 0) ::
          List.ofFn (fun p : Fin (m + 1) ↦ (finTwoArrowEquiv α).symm (i p.succ)) := List.ofFn_succ
    have hj : (List.ofFn fun p ↦ (finTwoArrowEquiv α).symm (j p)) =
        (finTwoArrowEquiv α).symm (j 0) ::
          List.ofFn (fun p : Fin (m + 1) ↦ (finTwoArrowEquiv α).symm (j p.succ)) := List.ofFn_succ
    rw [hi, hj, evalWord_cons]
    exact (congrArg
      (W ((finTwoArrowEquiv α).symm (i 0), (finTwoArrowEquiv α).symm (j 0)) * ·)
      (ih (i ∘ Fin.succ) (j ∘ Fin.succ))).trans (rectangularOpenGateContraction_succ S i j).symm

omit [DecidableEq α] in
private theorem rectangularPrintedBlockedInputGate_apply_succ {m : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (lt : Fin ℓ × (Fin m → α)) (rs : (Fin m → α) × Fin r) (c e : Fin (m + 1) → α) :
    rectangularPrintedBlockedInputGate (m + 1) (by omega) u v
        (leftRankEquiv α ℓ m lt, rightRankEquiv α r m rs) (c, e) =
      ∑ h : Fin (m + 1) → Fin ℓ × Fin r,
        (if lt.1 = (h 0).1 then (1 : ℂ) else 0) *
          ((∏ p : Fin m, v (interiorPairEquiv α m (lt.2, rs.1) p)
              ((h p.castSucc).2, (h p.succ).1)) *
            (if rs.2 = (h (Fin.last m)).2 then 1 else 0)) *
          ∏ p : Fin (m + 1), u (h p) ((rectangularInEquiv α (m + 1)).symm (c, e) p) := by
  unfold rectangularPrintedBlockedInputGate
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    rectangularOutEquiv, Equiv.coe_fn_symm_mk]
  rw [← (rectangularMidEquiv ℓ r (m + 1) (by omega)).sum_comp]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hmid := (rectangularMidEquiv ℓ r (m + 1) (by omega)).symm_apply_apply h
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.piKronecker_apply,
    Equiv.refl_symm, Equiv.refl_apply, hmid, twoSiteUnshiftedLayer,
    leftRankEquiv_symm_succ, rightRankEquiv_symm_succ]
  rfl

/-- Contracting the rectangular spectator-extended half factors with the blocked input gate
`(I_ℓ ⊗ v^{⊗(k - 1)} ⊗ I_r) u^{⊗k}` reproduces `W.blockOp k` in half-word physical
coordinates, with both virtual endpoints free.
Source: arXiv:1703.09188, `StandardForm` and `prop:sigma1-and-sigma2-equal`,
lines 603--617 and 1689--1698. -/
theorem TwoSiteStandardFormData.rectangularPrintedBlocked_input_contraction
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k)
    (I J : Fin 2 → Fin k → α) (a c : Fin D) :
    reindexPhysical (rectangularPrintedBlockedPhysicalEquiv α k) (W.blockOp k) (I, J) a c =
      ∑ t : Fin (ℓ * Fintype.card α ^ (k - 1)), ∑ s : Fin (r * Fintype.card α ^ (k - 1)),
        rectangularPrintedBlockedHalfLeft S k hk (a, I 0) t *
          rectangularPrintedBlockedInputGate k hk u v (t, s) (J 0, J 1) *
            rectangularPrintedBlockedHalfRight S k hk (I 1, c) s := by
  cases k with
  | zero => omega
  | succ m =>
    let i := (pairChainEquiv α (m + 1)).symm (rectangularHalfWordEquiv α (m + 1) (I 0, I 1))
    let j := (pairChainEquiv α (m + 1)).symm (rectangularHalfWordEquiv α (m + 1) (J 0, J 1))
    have hLhs : reindexPhysical (rectangularPrintedBlockedPhysicalEquiv α (m + 1))
        (W.blockOp (m + 1)) (I, J) a c = rectangularOpenGateContraction S i j a c := by
      have hp (K : Fin 2 → Fin (m + 1) → α) :
          rectangularPrintedBlockedPhysicalEquiv α (m + 1) K = fun p ↦ (finTwoArrowEquiv α).symm
            ((pairChainEquiv α (m + 1)).symm (rectangularHalfWordEquiv α (m + 1) (K 0, K 1)) p) :=
        rfl
      rw [reindexPhysical, blockOp_apply_eq_evalWord, hp I, hp J,
        evalWord_eq_rectangularOpenGateContraction S i j]
    rw [hLhs]
    obtain ⟨hfirst, hlast, hint⟩ := interiorPairEquiv_tail_init (I 0) (I 1)
    change rectangularOpenGateContraction S i j a c =
      ∑ t : Fin (ℓ * Fintype.card α ^ m), ∑ s : Fin (r * Fintype.card α ^ m),
        rectangularPrintedBlockedHalfLeft S (m + 1) hk (a, I 0) t *
          rectangularPrintedBlockedInputGate (m + 1) hk u v (t, s) (J 0, J 1) *
            rectangularPrintedBlockedHalfRight S (m + 1) hk (I 1, c) s
    conv_rhs =>
      rw [← (leftRankEquiv α ℓ m).sum_comp]; arg 2; ext lt
      rw [← (rightRankEquiv α r m).sum_comp]
      simp only [rectangularPrintedBlockedHalfLeft, rectangularPrintedBlockedHalfRight,
        leftRankEquiv_symm_succ, rightRankEquiv_symm_succ]
    conv_rhs =>
      simp only [Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [rectangularPrintedBlockedInputGate_apply_succ, hint, Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_reverse_three]
    unfold rectangularOpenGateContraction
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (headTailEquiv α (m + 1) hk (I 0)).1 = (i 0).1 from hfirst.symm,
      show (initLastEquiv α (m + 1) hk (I 1)).2 = (i (Fin.last m)).2 from hlast.symm]
    change _ = S.X₂ (a, (i 0).1) (h 0).1 *
      ((∏ p : Fin m, v ((i p.castSucc).2, (i p.succ).1) ((h p.castSucc).2, (h p.succ).1)) *
        ∏ p : Fin (m + 1), u (h p) (j p)) * S.X₁ ((i (Fin.last m)).2, c) (h (Fin.last m)).2
    ring

/-- **Rectangular printed arbitrary-blocking standard form.** For any supplied two-site
standard form with arbitrary intermediate dimensions `(ℓ, r)` and any `k > 0`, `W.blockOp k`
(in half-word physical coordinates) has two-site standard form with blocked gates
`(I_ℓ ⊗ v^{⊗(k - 1)} ⊗ I_r) u^{⊗k}` and `I_{|α|^(k - 1)} ⊗ v ⊗ I_{|α|^(k - 1)}`, blocked
intermediate dimensions `ℓ * |α|^(k - 1)` and `r * |α|^(k - 1)`, spectator-extended half
factors, and the original bond space `Fin D`.
Source: arXiv:1703.09188, `StandardForm` and `prop:sigma1-and-sigma2-equal`,
lines 603--617 and 1689--1698. -/
noncomputable def TwoSiteStandardFormData.rectangularPrintedBlock
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k) :
    TwoSiteStandardFormData
      (reindexPhysical (rectangularPrintedBlockedPhysicalEquiv α k) (W.blockOp k))
      (rectangularPrintedBlockedInputGate k hk u v)
      (rectangularPrintedBlockedOutputGate k hk v) := by
  have hne : Nonempty (Fin k → α) := ⟨fun _ ↦ Classical.choice S.phys_nonempty⟩
  have hcard : 0 < Fintype.card α ^ (k - 1) :=
    Nat.pow_pos (Fintype.card_pos_iff.mpr S.phys_nonempty)
  obtain ⟨hu, hv⟩ := rectangularPrintedBlockedGates_isUnitaryBetween k hk S.u_unitary S.v_unitary
  exact {
    phys_nonempty := hne, bond_pos := S.bond_pos,
    left_pos := Nat.mul_pos S.left_pos hcard, right_pos := Nat.mul_pos S.right_pos hcard,
    X₁ := rectangularPrintedBlockedHalfRight S k hk,
    X₂ := rectangularPrintedBlockedHalfLeft S k hk,
    u_unitary := hu, v_unitary := hv,
    v_apply := S.rectangularPrintedBlocked_output_contraction k hk,
    W_apply := S.rectangularPrintedBlocked_input_contraction k hk }

end RectangularPrintedBlock

section RectangularTraceAndSquareComparison

variable {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}

/-- The normalized trace of the rectangular printed `k`-block gates equals the intrinsic
time-reversal trace of `W.blockOp k`, for arbitrary `(ℓ, r)` and `k > 0`, with no
canonical-presentation or symmetry hypothesis.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1705. -/
theorem TwoSiteStandardFormData.rectangularPrintedBlocking_trace_eq_intrinsic
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k) :
    timeReversalSign (rectangularPrintedBlockedInputGate k hk u v)
        (rectangularPrintedBlockedOutputGate k hk v) =
      intrinsicTimeReversalSign (W.blockOp k) := by
  rw [(S.rectangularPrintedBlock k hk).timeReversalSign_eq_intrinsic]
  exact intrinsicTimeReversalSign_reindexPhysical _ _

/-- **Rectangular printed blocking trace parity.** For any supplied rectangular two-site
standard form whose even-length periodic operators are self-adjoint, the normalized trace
of the rectangular printed `k`-block gates equals `timeReversalSign u v` for odd `k` and
`timeReversalSign (doubledU u v) (doubledV v)` for even `k`, for every `k > 0`.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1643--1733. -/
theorem TwoSiteStandardFormData.rectangularPrintedBlocking_trace_parity
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ)
    (k : ℕ) (hk : 0 < k) :
    (Odd k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u v)
        (rectangularPrintedBlockedOutputGate k hk v) = timeReversalSign u v) ∧
    (Even k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u v)
        (rectangularPrintedBlockedOutputGate k hk v) =
          timeReversalSign (doubledU u v) (doubledV v)) := by
  have : Nonempty (Fin 2 → α) := ⟨fun _ ↦ Classical.choice S.phys_nonempty⟩
  have : NeZero D := ⟨S.bond_pos.ne'⟩
  obtain ⟨ho, he⟩ := (TwoSiteStandardFormData.isMPU W u v S).intrinsic_blocking_trace_parity
    hTR k hk
  rw [S.rectangularPrintedBlocking_trace_eq_intrinsic k hk]
  exact ⟨fun hodd ↦ (ho hodd).trans S.timeReversalSign_eq_intrinsic.symm,
    fun heven ↦ (he heven).trans S.doubled.timeReversalSign_eq_intrinsic.symm⟩

/-- The left cut index of a square gate as a word of length `k`. -/
noncomputable def squareLeftWordEquiv (d k : ℕ) (hk : 0 < k) :
    Fin (d * Fintype.card (Fin d) ^ (k - 1)) ≃ (Fin k → Fin d) :=
  (leftRankEquiv (Fin d) d (k - 1)).symm.trans (headTailEquiv (Fin d) k hk).symm

/-- The right cut index of a square gate as a word of length `k`. -/
noncomputable def squareRightWordEquiv (d k : ℕ) (hk : 0 < k) :
    Fin (d * Fintype.card (Fin d) ^ (k - 1)) ≃ (Fin k → Fin d) :=
  (rightRankEquiv (Fin d) d (k - 1)).symm.trans (initLastEquiv (Fin d) k hk).symm

private theorem rectangularHalfWord_exterior_iff {d m : ℕ}
    (a b ws wt : Fin (m + 1) → Fin d) :
    (∀ p : Fin (2 * (m + 1)), p.val < m ∨ m + 2 ≤ p.val →
        rectangularHalfWordEquiv (Fin d) (m + 1) (a, b) p =
          rectangularHalfWordEquiv (Fin d) (m + 1) (ws, wt) p) ↔
      Fin.init a = Fin.init ws ∧ Fin.tail b = Fin.tail wt := by
  constructor
  · intro h
    refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
    · have hh := h ⟨p.val, by have := p.isLt; omega⟩ (Or.inl p.isLt)
      exact (rectangularHalfWord_left a b p.castSucc).symm.trans
        (hh.trans (rectangularHalfWord_left ws wt p.castSucc))
    · have hh := h ⟨m + 1 + p.succ.val, by have := p.isLt; omega⟩
        (Or.inr (by change m + 2 ≤ m + 1 + p.succ.val; simp; omega))
      exact (rectangularHalfWord_right a b p.succ).symm.trans
        (hh.trans (rectangularHalfWord_right ws wt p.succ))
  · rintro ⟨hleft, hright⟩ p hp
    have := p.isLt
    by_cases hi : p.val < m + 1
    · let q : Fin m := ⟨p.val, by rcases hp with hp | hp <;> omega⟩
      have he : p = ⟨q.castSucc.val, by have := q.isLt; omega⟩ := rfl
      rw [he, rectangularHalfWord_left, rectangularHalfWord_left]
      exact congrFun hleft q
    · let q : Fin m := ⟨p.val - (m + 2), by omega⟩
      have he : p = ⟨m + 1 + q.succ.val, by have := q.isLt; omega⟩ :=
        Fin.ext (by dsimp only [q, Fin.val_succ]; rcases hp with hp | hp <;> omega)
      rw [he, rectangularHalfWord_right, rectangularHalfWord_right]
      exact congrFun hright q

/-- In the square case `ℓ = r = d` on `α = Fin d`, the rectangular printed blocked gates
coincide entrywise with `printedInputCircuit` and `printedOutputCircuit` after the canonical
intermediate-leg and half-word reindexing.
Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1689--1698. -/
theorem rectangularPrintedBlockedGates_eq_printedCircuits {d : ℕ} (k : ℕ) (hk : 0 < k)
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix.reindex
        (((squareLeftWordEquiv d k hk).prodCongr (squareRightWordEquiv d k hk)).trans
          (rectangularHalfWordEquiv (Fin d) k))
        (rectangularHalfWordEquiv (Fin d) k)
        (rectangularPrintedBlockedInputGate k hk u v) =
      printedInputCircuit k hk u v ∧
    Matrix.reindex
        (rectangularHalfWordEquiv (Fin d) k)
        (((squareRightWordEquiv d k hk).prodCongr (squareLeftWordEquiv d k hk)).trans
          (rectangularHalfWordEquiv (Fin d) k))
        (rectangularPrintedBlockedOutputGate k hk v) =
      printedOutputCircuit k hk v := by
  cases k with
  | zero => omega
  | succ m =>
    constructor
    · ext x y
      obtain ⟨⟨a, b⟩, rfl⟩ := (rectangularHalfWordEquiv (Fin d) (m + 1)).surjective x
      obtain ⟨⟨c, e⟩, rfl⟩ := (rectangularHalfWordEquiv (Fin d) (m + 1)).surjective y
      let i := (pairChainEquiv (Fin d) (m + 1)).symm
        (rectangularHalfWordEquiv (Fin d) (m + 1) (a, b))
      let j := (pairChainEquiv (Fin d) (m + 1)).symm
        (rectangularHalfWordEquiv (Fin d) (m + 1) (c, e))
      obtain ⟨hfirst, hlast, hint⟩ := interiorPairEquiv_tail_init a b
      have hL : (squareLeftWordEquiv d (m + 1) hk).symm a =
          leftRankEquiv (Fin d) d m (headTailEquiv (Fin d) (m + 1) hk a) := by
        simp [squareLeftWordEquiv]
      have hR : (squareRightWordEquiv d (m + 1) hk).symm b =
          rightRankEquiv (Fin d) d m (initLastEquiv (Fin d) (m + 1) hk b) := by
        simp [squareRightWordEquiv]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        printedInputCircuit]
      rw [hL, hR, rectangularPrintedBlockedInputGate_apply_succ, hint]
      conv_rhs =>
        rw [show printedLinkLayer (m + 1) 0 (m + 1 - 1) (by omega) v =
              printedLinkLayer (m + 1) 0 m (by omega) v from by congr 1,
          Matrix.mul_apply, ← (pairChainEquiv (Fin d) (m + 1)).sum_comp,
          show rectangularHalfWordEquiv (Fin d) (m + 1) (a, b) =
            pairChainEquiv (Fin d) (m + 1) i from (Equiv.apply_symm_apply _ _).symm,
          show rectangularHalfWordEquiv (Fin d) (m + 1) (c, e) =
            pairChainEquiv (Fin d) (m + 1) j from (Equiv.apply_symm_apply _ _).symm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [printedLinkLayer_full_apply, printedCellLayer_full_apply]
      have h0 (z : Fin (m + 1) → Fin d × Fin d) :
          pairChainEquiv (Fin d) (m + 1) z ⟨0, by omega⟩ = (z 0).fst := by
        simpa only [Fin.val_zero, Nat.mul_zero] using pairChain_even z 0
      have h2 (p : Fin m) (z : Fin (m + 1) → Fin d × Fin d) :
          pairChainEquiv (Fin d) (m + 1) z ⟨2 * p.val + 2, by have := p.isLt; omega⟩ =
            (z p.succ).fst := by
        simpa only [Fin.val_succ, Nat.mul_add, Nat.mul_one] using pairChain_even z p.succ
      have hprodV : (∏ p : Fin m,
            v (pairChainEquiv (Fin d) (m + 1) i ⟨2 * p.val + 1, by have := p.isLt; omega⟩,
                pairChainEquiv (Fin d) (m + 1) i ⟨2 * p.val + 2, by have := p.isLt; omega⟩)
              (pairChainEquiv (Fin d) (m + 1) h ⟨2 * p.val + 1, by have := p.isLt; omega⟩,
                pairChainEquiv (Fin d) (m + 1) h ⟨2 * p.val + 2, by have := p.isLt; omega⟩)) =
          ∏ p : Fin m, v ((i p.castSucc).snd, (i p.succ).fst)
            ((h p.castSucc).snd, (h p.succ).fst) :=
        Finset.prod_congr rfl fun p _ ↦ by
          have h1 (z : Fin (m + 1) → Fin d × Fin d) :
              pairChainEquiv (Fin d) (m + 1) z ⟨2 * p.val + 1, by have := p.isLt; omega⟩ =
                (z p.castSucc).snd := pairChain_odd z p.castSucc
          rw [h1, h2, h1, h2]
      have hprodU : (∏ p : Fin (m + 1),
            u (pairChainEquiv (Fin d) (m + 1) h ⟨2 * p.val, by have := p.isLt; omega⟩,
                pairChainEquiv (Fin d) (m + 1) h ⟨2 * p.val + 1, by have := p.isLt; omega⟩)
              (pairChainEquiv (Fin d) (m + 1) j ⟨2 * p.val, by have := p.isLt; omega⟩,
                pairChainEquiv (Fin d) (m + 1) j ⟨2 * p.val + 1, by have := p.isLt; omega⟩)) =
          ∏ p : Fin (m + 1), u (h p) (j p) :=
        Finset.prod_congr rfl fun p _ ↦ by simp only [pairChain_even, pairChain_odd, Prod.eta]
      have hl (z : Fin (m + 1) → Fin d × Fin d) :
          pairChainEquiv (Fin d) (m + 1) z ⟨2 * m + 1, by omega⟩ = (z (Fin.last m)).snd :=
        pairChain_odd z (Fin.last m)
      rw [h0, h0, hl, hl, hprodV, hprodU,
        show (headTailEquiv (Fin d) (m + 1) hk a).fst = (i 0).fst from hfirst.symm,
        show (initLastEquiv (Fin d) (m + 1) hk b).snd = (i (Fin.last m)).snd from hlast.symm]
      change (if (i 0).fst = (h 0).fst then (1 : ℂ) else 0) *
          ((∏ p : Fin m, v ((i p.castSucc).snd, (i p.succ).fst)
              ((h p.castSucc).snd, (h p.succ).fst)) *
            (if (i (Fin.last m)).snd = (h (Fin.last m)).snd then 1 else 0)) *
          (∏ p : Fin (m + 1), u (h p) (j p)) = _
      by_cases hc1 : (i 0).fst = (h 0).fst <;>
        by_cases hc2 : (i (Fin.last m)).snd = (h (Fin.last m)).snd <;> simp [hc1, hc2]
    · ext x y
      obtain ⟨⟨a, b⟩, rfl⟩ := (rectangularHalfWordEquiv (Fin d) (m + 1)).surjective x
      obtain ⟨⟨ws, wt⟩, rfl⟩ := (rectangularHalfWordEquiv (Fin d) (m + 1)).surjective y
      have hR : (squareRightWordEquiv d (m + 1) hk).symm ws =
          rightRankEquiv (Fin d) d m (initLastEquiv (Fin d) (m + 1) hk ws) := by
        simp [squareRightWordEquiv]
      have hL : (squareLeftWordEquiv d (m + 1) hk).symm wt =
          leftRankEquiv (Fin d) d m (headTailEquiv (Fin d) (m + 1) hk wt) := by
        simp [squareLeftWordEquiv]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
        printedOutputCircuit]
      rw [hR, hL, rectangularPrintedBlockedOutputGate_apply, printedPairGate_apply]
      have hfirst (u₁ u₂ : Fin (m + 1) → Fin d) :
          rectangularHalfWordEquiv (Fin d) (m + 1) (u₁, u₂) ⟨m, by omega⟩ = u₁ (Fin.last m) :=
        rectangularHalfWord_left u₁ u₂ (Fin.last m)
      have hlast (u₁ u₂ : Fin (m + 1) → Fin d) :
          rectangularHalfWordEquiv (Fin d) (m + 1) (u₁, u₂) ⟨m + 1, by omega⟩ = u₂ 0 := by
        simpa only [Fin.val_zero, Nat.add_zero] using rectangularHalfWord_right u₁ u₂ 0
      simp only [Nat.add_sub_cancel, leftRankEquiv_symm_succ, rightRankEquiv_symm_succ,
        rectangularHalfWord_exterior_iff, hfirst, hlast]
      rfl

end RectangularTraceAndSquareComparison

section TimeReversalRankReduction

private theorem exists_cfii_same_gates_even_adjoint
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (K : ℕ) (W' : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin K)),
      Nonempty (IsMPUCanonicalFormII W') ∧ Nonempty (TwoSiteStandardFormData W' u v) ∧
        ∀ N : ℕ, 1 < N → Even N → mpo W' N = (mpo W' N)ᴴ := by
  have : Nonempty α := S.phys_nonempty
  have : NeZero ℓ := ⟨S.left_pos.ne'⟩
  have : NeZero r := ⟨S.right_pos.ne'⟩
  obtain ⟨K, W', hW', ⟨S'⟩, _⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData u v S.u_unitary S.v_unitary
  refine ⟨K, W', hW', ⟨S'⟩, fun N hN he ↦ ?_⟩
  have hE := S'.mpo_eq_of_same_gates S N (by omega)
  exact hE.trans ((hTR N hN he).trans (congrArg Matrix.conjTranspose hE.symm))

/-- **Unconditional time-reversal rank reduction.** Any rectangular supplied two-site
standard form whose even-length periodic operators are self-adjoint automatically has
square intermediate dimensions `ℓ = |α|` and `r = |α|`, without assuming a canonical
ambient presentation of `W`.
Source: arXiv:1703.09188, `PropChiral` and `prop:sigma1-and-sigma2-equal`,
lines 1201--1252 and 1643--1733. -/
theorem TwoSiteStandardFormData.ranks_eq_card_of_even_mpo_eq_adjoint
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ℓ = Fintype.card α ∧ r = Fintype.card α := by
  obtain ⟨_, _, ⟨hW'⟩, ⟨S'⟩, hTR'⟩ := exists_cfii_same_gates_even_adjoint S hTR
  exact (S'.intermediateRanks_eq_phys_of_even_mpo_eq_adjoint hW' hTR').symm

/-- **Unconditional square printed blocking and sequential unwinding.** For any rectangular
supplied two-site standard form on `Fin d` whose even-length periodic operators are
self-adjoint, `ℓ = d` and `r = d` are derived automatically, yielding for every `k > 0`
the square printed blocked standard form on `W.blockOp k`, its trace equality and odd/even
trace parity matching the original rectangular gates, and a single unitary `x` satisfying
the finite-spin sequential unwinding relation, with no square-gate or canonical-ambient
hypothesis.
Source: arXiv:1703.09188, `PropChiral` and `prop:sigma1-and-sigma2-equal`,
lines 1201--1252 and 1643--1733. -/
theorem TwoSiteStandardFormData.exists_square_printedBlocking_of_even_mpo_eq_adjoint
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (hl : ℓ = d) (hr : r = d),
      let u₀ := Matrix.reindex ((finCongr hl).prodCongr (finCongr hr)) (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _) ((finCongr hr).prodCongr (finCongr hl)) v
      (∀ k (hk : 0 < k),
        Nonempty (TwoSiteStandardFormData
          (reindexPhysical (rectangularPrintedBlockedPhysicalEquiv (Fin d) k) (W.blockOp k))
          (rectangularPrintedBlockedInputGate k hk u₀ v₀)
          (rectangularPrintedBlockedOutputGate k hk v₀)) ∧
        timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀) =
          intrinsicTimeReversalSign (W.blockOp k) ∧
        (Odd k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀) = timeReversalSign u v) ∧
        (Even k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀) =
              timeReversalSign (doubledU u v) (doubledV v))) ∧
      (∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ, ∀ k (hk : 0 < k),
        timeReversalSign u₀ v₀ •
          (printedLinkLayer k 0 (k - 1) (by omega) v₀ *
            printedPairGate (2 * k) 0 (by omega) (x : Matrix _ _ ℂ)ᴴ *
            printedCellLayer k 1 (k - 1) (by omega) u₀) =
          (timeReversalSign u₀ v₀ *
            (timeReversalSign u₀ v₀ *
              timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) ^ (k - 1)) •
            (printedUnwindingFactor k hk u₀ v₀ (x : Matrix _ _ ℂ))ᴴ) := by
  obtain ⟨_, _, ⟨hW'⟩, ⟨S'⟩, hTR'⟩ := exists_cfii_same_gates_even_adjoint S hTR
  obtain ⟨hr, hl⟩ := S'.intermediateRanks_eq_phys_of_even_mpo_eq_adjoint hW' hTR'
  simp only [Fintype.card_fin] at hr hl
  let S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
  let S'₀ := S'.reindexRanks (finCongr hl) (finCongr hr)
  have hsign1 : timeReversalSign _ _ = timeReversalSign u v :=
    S₀.timeReversalSign_eq_intrinsic.trans S.timeReversalSign_eq_intrinsic.symm
  have hsign2 : timeReversalSign (doubledU _ _) (doubledV _) =
      timeReversalSign (doubledU u v) (doubledV v) :=
    S₀.doubled.timeReversalSign_eq_intrinsic.trans S.doubled.timeReversalSign_eq_intrinsic.symm
  refine ⟨hl, hr, fun k hk ↦ ?_, S'₀.exists_printed_sequential_unwinding hW' hTR'⟩
  obtain ⟨ho, he⟩ := S₀.rectangularPrintedBlocking_trace_parity hTR k hk
  exact ⟨⟨S₀.rectangularPrintedBlock k hk⟩,
    S₀.rectangularPrintedBlocking_trace_eq_intrinsic k hk,
    fun hodd ↦ (ho hodd).trans hsign1, fun heven ↦ (he heven).trans hsign2⟩

/-- **Printed blocking and sequential unwinding for a canonical-form-II simple MPU.**
Integrates `TimeReversalLocalNecessity` with the printed blocking construction: for any
simple canonical-form-II single-site tensor `U` whose two-site block is self-adjoint on
even rings, `ℓ[U] = d` and `r[U] = d`, the source-cut gates admit a local four-spin
time-reversal certificate, and every positive blocking `k` admits the square printed
blocked standard form, trace parity, and finite-spin sequential unwinding identity.
Source: arXiv:1703.09188, `PropChiral` and `prop:sigma1-and-sigma2-equal`,
lines 1201--1252 and 1643--1733. -/
theorem IsMPUCanonicalFormII.exists_printedBlocking_of_even_mpo_eq_adjoint
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ (hl : ℓ[U] = d) (hr : r[U] = d),
      let u₀ := Matrix.reindex ((finCongr hl).prodCongr (finCongr hr)) (Equiv.refl _)
        (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _) ((finCongr hr).prodCongr (finCongr hl))
        (sourceV U hU.ρ hU.ρ_posDef)
      (∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v₀)ᴴ) ∧
      (∀ k (hk : 0 < k),
        Nonempty (TwoSiteStandardFormData
          (MPOTensor.reindexPhysical (rectangularPrintedBlockedPhysicalEquiv (Fin d) k)
            ((U.blockOp 2).blockOp k))
          (rectangularPrintedBlockedInputGate k hk u₀ v₀)
          (rectangularPrintedBlockedOutputGate k hk v₀)) ∧
        timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀) =
          intrinsicTimeReversalSign ((U.blockOp 2).blockOp k) ∧
        (Odd k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀) =
              timeReversalSign (sourceU U hU.ρ hU.ρ_posDef) (sourceV U hU.ρ hU.ρ_posDef)) ∧
        (Even k → timeReversalSign (rectangularPrintedBlockedInputGate k hk u₀ v₀)
            (rectangularPrintedBlockedOutputGate k hk v₀) =
              timeReversalSign
                (doubledU (sourceU U hU.ρ hU.ρ_posDef) (sourceV U hU.ρ hU.ρ_posDef))
                (doubledV (sourceV U hU.ρ hU.ρ_posDef)))) ∧
      (∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ, ∀ k (hk : 0 < k),
        timeReversalSign u₀ v₀ •
          (printedLinkLayer k 0 (k - 1) (by omega) v₀ *
            printedPairGate (2 * k) 0 (by omega) (x : Matrix _ _ ℂ)ᴴ *
            printedCellLayer k 1 (k - 1) (by omega) u₀) =
          (timeReversalSign u₀ v₀ *
            (timeReversalSign u₀ v₀ *
              timeReversalSign (twoBlockInputGate u₀ v₀) (twoBlockOutputGate v₀)) ^ (k - 1)) •
            (printedUnwindingFactor k hk u₀ v₀ (x : Matrix _ _ ℂ))ᴴ) := by
  obtain ⟨hrU, hlU, σ, x₀, hσ, hcert⟩ := hU.exists_local_timeReversal_certificate hsimple hTR
  obtain ⟨_, _, hblock, hunwind⟩ :=
    (hU.twoSiteStandardFormData hsimple).exists_square_printedBlocking_of_even_mpo_eq_adjoint hTR
  exact ⟨hlU, hrU, ⟨σ, x₀, hσ, hcert⟩, hblock, hunwind⟩

end TimeReversalRankReduction

end MPOTensor
