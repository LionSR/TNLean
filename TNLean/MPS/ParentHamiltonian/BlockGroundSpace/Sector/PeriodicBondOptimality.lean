/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.BlockMatching
public import TNLean.MPS.CanonicalForm.Periodic.ActiveBlocks
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.VaryingBond.PeriodicBondPadding
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exact minimum periodic bond dimension at a single length

At one sufficiently long compatible length a nonzero weighted sum of
inequivalent periodic blocks cannot be represented using a smaller bond
than the sum of their dimensions, even by an arbitrary, length-dependent
tensor. No assumptions on canonical form, period or injectivity are made
on the competing tensor.

The active decomposition discards blocks whose periods do not divide the
chosen length, collects gauge classes, and discards cancellations. The
resulting summands are determined by the physical vector at that length.
These are project results building on the periodic decomposition in
PGVWC07 (arXiv:quant-ph/0608197, Theorem 5, lines 849–880).
-/

@[expose] public section

open MPTensor
open scoped BigOperators

namespace MPSTensor

variable {α ι κ : Type*} {D K m N : ℕ}

/-- Any nonempty-length weighted sum is realized at its total bond dimension
and at every larger dimension. The scalar roots may depend on the length. -/
theorem exists_mpv_eq_sum_of_sum_le {b : ℕ} {dim : Fin b → ℕ}
    (A : (j : Fin b) → MPTensor α (Fin (dim j))) (c : Fin b → ℂ)
    (hN : 0 < N) (hD : ∑ j, dim j ≤ D) :
    ∃ B : MPTensor α (Fin D), mpv B (N := N) = ∑ j, c j • mpv (A j) (N := N) := by
  choose μ hμ using fun j ↦ IsAlgClosed.exists_pow_nat_eq (c j) hN
  refine ⟨padBond (toTensorFromBlocks μ A) D, ?_⟩
  funext σ
  rw [mpv_padBond _ hD hN, mpv_toTensorFromBlocks_eq_sum, Finset.sum_apply]
  simp only [hμ, Pi.smul_apply]

variable [Fintype α]

/-- For a long enough periodic tensor the state is nonzero precisely at the
multiples of its period. The upper bound depends only on the bond dimension. -/
theorem IsPeriodic.mpv_ne_zero_iff_dvd {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) (hD : D ≤ K) (hN : periodicWordSpanBound K ≤ N) :
    mpv A (N := N) ≠ 0 ↔ m ∣ N := by
  refine ⟨fun h ↦ by_contra fun hn ↦
    h (funext (pgvwc07_stateVector_eq_zero_of_not_dvd A hA hn)), fun h ↦ ?_⟩
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  have : NeZero m := ⟨hA.period_pos.ne'⟩
  obtain ⟨C⟩ := (exists_cyclic_wordSpan_eq_of_isPeriodic A hA hD).2
  apply mpv_ne_zero_of_one_mem_wordSpan
  rw [C.wordSpan_eq N hN]
  intro u
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, add_zero, Matrix.one_mul, Matrix.mul_one]

variable [Fintype ι] [Fintype κ] {d : ι → ℕ} {d' : κ → ℕ} {p : ι → ℕ} {q : κ → ℕ}
  (A : (i : ι) → MPTensor α (Fin (d i))) (c : ι → ℂ)
  (B : (j : κ) → MPTensor α (Fin (d' j))) (w : κ → ℂ)

private theorem weighted_mpv_ne_zero
    (hA : ∀ i, IsPeriodic (p i) (A i)) (hdvd : ∀ i, p i ∣ N)
    (hc : ∀ i, c i ≠ 0) (hK : ∑ i, d i ≤ K) (hN : periodicWordSpanBound K ≤ N) :
    ∀ i, c i • mpv (A i) (N := N) ≠ 0 := by
  intro i
  have hd : d i ≤ K :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hK
  exact smul_ne_zero (hc i) (((hA i).mpv_ne_zero_iff_dvd hd hN).mpr (hdvd i))

/-- A fixed-length fundamental theorem for active periodic blocks. The
matches preserve the weighted physical vectors exactly, even when the
two decompositions use different coefficients and periods. -/
theorem exists_equiv_of_periodic_mpv_sum_eq
    (hA : ∀ i, IsPeriodic (p i) (A i)) (hB : ∀ j, IsPeriodic (q j) (B j))
    (hp : ∀ i, p i ∣ N) (hq : ∀ j, q j ∣ N)
    (hsepA : BlocksNotGaugePhaseEquiv A) (hsepB : BlocksNotGaugePhaseEquiv B)
    (hc : ∀ i, c i ≠ 0) (hw : ∀ j, w j ≠ 0)
    (hK : (∑ i, d i) + ∑ j, d' j ≤ K) (hN : periodicWordSpanBound K ≤ N)
    (hsum : (∑ i, c i • mpv (A i) (N := N)) = ∑ j, w j • mpv (B j) (N := N)) :
    ∃ e : ι ≃ κ, ∀ i, c i • mpv (A i) (N := N) = w (e i) • mpv (B (e i)) (N := N) ∧
      ∃ h : d i = d' (e i),
        GaugePhaseEquiv (cast (congrArg (fun n ↦ MPTensor α (Fin n)) h) (A i)) (B (e i)) :=
  exists_equiv_of_periodic_groundSpace_sum_eq A B hA hB hN hsepA hsepB hK
    (fun i ↦ Submodule.smul_mem _ _ (mpv_mem_groundSpace (A i) N))
    (fun j ↦ Submodule.smul_mem _ _ (mpv_mem_groundSpace (B j) N))
    (weighted_mpv_ne_zero A c hA hp hc (by omega) hN)
    (weighted_mpv_ne_zero B w hB hq hw (by omega) hN) hsum

/-- Any competing tensor needs at least the total dimension of the active
blocks as soon as the joint dimension satisfies the quadratic length test. -/
theorem sum_dim_le_of_mpv_eq_periodic_sum
    (hA : ∀ i, IsPeriodic (p i) (A i)) (hp : ∀ i, p i ∣ N)
    (hsep : BlocksNotGaugePhaseEquiv A) (hc : ∀ i, c i ≠ 0)
    {T : MPTensor α (Fin D)} (hN : 0 < N) (hK : (∑ i, d i) + D ≤ K)
    (hL : periodicWordSpanBound K ≤ N)
    (hT : mpv T (N := N) = ∑ i, c i • mpv (A i) (N := N)) :
    ∑ i, d i ≤ D := by
  obtain ⟨b, dim, period, C, μ, hC, hdvd, hμ, hsepC, hdim, hsum⟩ :=
    exists_active_periodic_blocks T hN
  have hsum' : (∑ i, c i • mpv (A i) (N := N)) = ∑ j, μ j • mpv (C j) (N := N) := by
    rw [← hT]
    funext σ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hsum σ).symm
  obtain ⟨e, he⟩ := exists_equiv_of_periodic_mpv_sum_eq A c C μ hA hC hp hdvd hsep hsepC
    hc hμ (by omega) hL hsum'
  apply le_trans _ hdim
  rw [← e.sum_comp dim]
  exact Finset.sum_le_sum fun i _ ↦ (he i).2.choose.le

/-- The exact minimum at every sufficiently long compatible length. For a
candidate of smaller dimension the combined dimension is at most `2D - 1`,
where `D` is the sum of the active dimensions. Larger bonds follow by padding.
The statement includes the empty sum and zero-dimensional virtual space. -/
theorem exists_mpv_eq_periodic_sum_iff {b : ℕ} {dim period : Fin b → ℕ}
    (C : (j : Fin b) → MPTensor α (Fin (dim j))) (μ : Fin b → ℂ)
    (hC : ∀ j, IsPeriodic (period j) (C j)) (hdvd : ∀ j, period j ∣ N)
    (hsep : BlocksNotGaugePhaseEquiv C) (hμ : ∀ j, μ j ≠ 0) (hN : 0 < N)
    (hL : periodicWordSpanBound (2 * (∑ j, dim j) - 1) ≤ N) :
    (∃ T : MPTensor α (Fin D), mpv T (N := N) = ∑ j, μ j • mpv (C j) (N := N)) ↔
      ∑ j, dim j ≤ D := by
  refine ⟨?_, exists_mpv_eq_sum_of_sum_le C μ hN⟩
  rintro ⟨T, hT⟩
  by_contra! hlt
  exact hlt.not_ge (sum_dim_le_of_mpv_eq_periodic_sum C μ hC hdvd hsep hμ hN
    (by omega) hL hT)

/-- At a fixed length the active decomposition of any tensor attains the
minimum periodic bond dimension. The uniform threshold uses the input
dimension, so it does not require the active decomposition in advance. -/
theorem exists_optimal_active_periodic_blocks (T : MPTensor α (Fin D))
    (hN : 0 < N) (hL : periodicWordSpanBound (2 * D - 1) ≤ N) :
    ∃ (b : ℕ) (dim : Fin b → ℕ) (C : (j : Fin b) → MPTensor α (Fin (dim j)))
      (period : Fin b → ℕ) (μ : Fin b → ℂ), (∑ j, dim j) ≤ D ∧
      (∀ j, IsPeriodic (period j) (C j)) ∧ (∀ j, period j ∣ N) ∧
      BlocksNotGaugePhaseEquiv C ∧ (∀ j, μ j ≠ 0) ∧
      mpv T (N := N) = (∑ j, μ j • mpv (C j) (N := N)) ∧
      ∀ E, (∃ U : MPTensor α (Fin E), mpv U (N := N) = mpv T (N := N)) ↔
        ∑ j, dim j ≤ E := by
  obtain ⟨b, dim, period, C, μ, hC, hdvd, hμ, hsep, hdim, hsum⟩ :=
    exists_active_periodic_blocks T hN
  have he : mpv T (N := N) = ∑ j, μ j • mpv (C j) (N := N) := by
    funext σ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hsum σ).symm
  refine ⟨b, dim, C, period, μ, hdim, hC, hdvd, hsep, hμ, he, fun E ↦ ?_⟩
  rw [he]
  apply exists_mpv_eq_periodic_sum_iff C μ hC hdvd hsep hμ hN
  apply le_trans _ hL
  exact blockInjectivityBound_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hdim) 1)

end MPSTensor
