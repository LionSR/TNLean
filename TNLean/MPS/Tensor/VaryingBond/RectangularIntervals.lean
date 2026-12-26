/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.VaryingBondChain
public import TNLean.MPS.Tensor.Chain.Interval
import QICLean.Channel.FixedPoint.Stationary.WindowMinorization

/-!
# Actual rectangular intervals of a varying-bond ring

Natural-number cuts carry the actual cyclic bond dimensions. Site matrices retain their
original physical alphabet and are relabeled only through equality of the cut dimensions.
Their interval channels are ordered products of these actual rectangular site maps.

This module also contains the square-grid snake truncation window bound
(`TNLean.MPS.AreaLaw.snakeGrid_window_le_linear`) used when applying sequential truncation
along a snake ordering.

## References

* arXiv:2307.01696v2, paragraph "Inhomogeneous short-range correlated MPS".
* `part2a_mps_information.tex`, `sec:shortcut`, proof of `thm:Bshort`, lines 73–92.
-/

@[expose] public section

section

open Matrix Fin.NatCast
open scoped ComplexOrder

namespace VaryingBondChain

variable {d D N : ℕ} [NeZero N]

/-- The actual bond dimension at a natural-number cut, with the ring closure identified. -/
def bondDimAt (A : VaryingBondChain d D N) (i : ℕ) : ℕ := A.bondDim (i : Fin N)

@[simp] theorem bondDimAt_val (A : VaryingBondChain d D N) (i : Fin N) :
    bondDimAt A i.val = A.bondDim i := by simp [bondDimAt]

@[simp] theorem bondDimAt_length (A : VaryingBondChain d D N) :
    bondDimAt A N = bondDimAt A 0 := by simp [bondDimAt]

theorem bondDimAt_le (A : VaryingBondChain d D N) (i : ℕ) : bondDimAt A i ≤ D :=
  A.bondDim_le _

/-- The next natural-number cut is the outgoing cyclic bond of the original site. -/
theorem bondDimAt_succ (A : VaryingBondChain d D N) (i : ℕ) :
    bondDimAt A (i + 1) = A.bondDim (finRotate N (i : Fin N)) := by
  apply congrArg A.bondDim
  simp [finRotate_apply]

/-- The original site matrices on their actual successive cut spaces. -/
def siteTensorAt (A : VaryingBondChain d D N) (i : ℕ) (s : Fin d) :
    Matrix (Fin (bondDimAt A i)) (Fin (bondDimAt A (i + 1))) ℂ :=
  (A.tensor (i : Fin N) s).submatrix id (Fin.cast (bondDimAt_succ A i))

/-- The actual site transfer, with no zero padding or complementary Kraus operators. -/
noncomputable def siteTransferAt (A : VaryingBondChain d D N) (i : ℕ) :=
  Kraus.mapLM (siteTensorAt A i)

theorem siteTransferAt_isChannel (A : VaryingBondChain d D N)
    (hA : ∀ i, IsChannel (Kraus.mapLM (A.tensor i))) (i : ℕ) :
    IsChannel (siteTransferAt A i) :=
  Kraus.isChannel_mapLM_finCast rfl (bondDimAt_succ A i)
    (A.tensor (i : Fin N)) (hA _)

/-- Compatible cut densities are derived from a fixed density of the actual full cycle.
Every nonwrapping interval transports its right reference to its left reference. -/
theorem exists_compatible_actual_densities (A : VaryingBondChain d D N)
    (hD : ∀ i, 0 < A.bondDim i)
    (hA : ∀ i, IsChannel (Kraus.mapLM (A.tensor i))) :
    ∃ σ : ∀ a, a ≤ N → Matrix (Fin (bondDimAt A a)) (Fin (bondDimAt A a)) ℂ,
      (∀ a ha, (σ a ha).PosSemidef ∧ (σ a ha).trace = 1) ∧
      σ N le_rfl = Matrix.equivReindexMap (finCongr (bondDimAt_length A).symm)
        (σ 0 (Nat.zero_le N)) ∧
      ∀ a b (hab : a ≤ b) (hb : b ≤ N),
        Matrix.channelInterval (siteTransferAt A) a b hab (σ b hb) = σ a (hab.trans hb) :=
  Matrix.exists_compatible_channelInterval_densities (siteTransferAt A) N
    (hD 0) (bondDimAt_length A) (fun i _ => siteTransferAt_isChannel A hA i)

/-- On a chain with a constant bond space, the actual interval channel is the transfer map of
the corresponding interval of the chain. -/
theorem channelInterval_siteTransferAt_ofChain (A : MPSChainTensor (Fin d) (Fin D) N)
    (a n : ℕ) (h : a + n ≤ N) :
    Matrix.channelInterval (siteTransferAt (ofChain A)) a (a + n) (Nat.le_add_right a n) =
      Kraus.mapLM (MPSChainTensor.eval (A.interval a n h)) := by
  rw [MPSChainTensor.transferMap_interval_eq_channelInterval]
  refine Matrix.channelInterval_congr _ fun i _ hi => ?_
  have hcast : ((i : ℕ) : Fin N) = ⟨i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [dite_eq_left (by omega : i < N)]
  unfold siteTransferAt
  congr 1
  funext s
  ext x y
  change A (i : Fin N) s x (Fin.cast rfl y) = _
  rw [hcast]
  rfl

end VaryingBondChain

end

namespace TNLean.MPS.AreaLaw

/-! ## Absorbing the snake truncation window -/

/-- The square-grid concentration window grows at most linearly with the side
length, uniformly for `L ≥ 2`. The constants `a` and `b` are independent of `L`.
Source: the threshold argument in `part2a_mps_information.tex`, `thm:Bshort`. -/
theorem snakeGrid_window_le_linear {a b l : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hl : 2 ≤ l) :
    Real.sqrt (a * (l + 2)) * Real.log (2 * l ^ 3 * b) ≤
      Real.sqrt (2 * a) * (Real.log (2 * b) + 6) * l := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : Real.log l ≤ 2 * Real.sqrt l := by
    have h := Real.log_le_rpow_div hl0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hlogb : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hsqrt : Real.sqrt (a * (l + 2)) ≤ Real.sqrt (2 * a) * Real.sqrt l := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hlogs : Real.log (2 * l ^ 3 * b) = Real.log (2 * b) + 3 * Real.log l := by
    rw [show 2 * l ^ 3 * b = (2 * b) * l ^ 3 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [hlogs]
  have hlogl : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hlroot : Real.sqrt l ≤ l := (Real.sqrt_le_left hl0.le).mpr (by nlinarith)
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl0.le
  calc
    Real.sqrt (a * (l + 2)) * (Real.log (2 * b) + 3 * Real.log l)
        ≤ (Real.sqrt (2 * a) * Real.sqrt l) *
            (Real.log (2 * b) + 6 * Real.sqrt l) := by
          exact mul_le_mul hsqrt (by linarith) (by positivity) (by positivity)
    _ = Real.sqrt (2 * a) * (Real.log (2 * b) * Real.sqrt l + 6 * l) := by
      rw [← hsq]
      rw [Real.sqrt_sq (Real.sqrt_nonneg l)]
      ring
    _ ≤ Real.sqrt (2 * a) * (Real.log (2 * b) + 6) * l := by
      have ht := mul_le_mul_of_nonneg_left hlroot hlogb
      calc
        _ ≤ Real.sqrt (2 * a) * (Real.log (2 * b) * l + 6 * l) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = _ := by ring

end TNLean.MPS.AreaLaw
