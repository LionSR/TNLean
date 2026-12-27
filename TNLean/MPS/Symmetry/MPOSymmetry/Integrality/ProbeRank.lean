/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.CutDefect

import TNLean.MPS.Tensor.Words.TracePairing
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Kraus.NormalCommutant

/-!
# The cut defect from two marked letters

A spanning probe family gives a table of periodic traces with two marked letters.
Restrict its empty-word matrix to the left and right common kernels of the
length-`k` tables. The rank of the restriction is bond dimension times cut defect.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix

namespace MPOTensor

variable {d D k n : ℕ} {A : MPOTensor d D}

/-- Each diagonal entry of a trace pairs one row of `M` with one column of `N`.
Its contribution to a family of pairings has rank at most the cut defect. -/
private theorem pairing_bound (M N : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (hM : ∀ i w, k ≤ List.length w → M i * Kraus.evalWord A w = 0)
    (hN : ∀ i w, k ≤ List.length w → Kraus.evalWord A w * N i = 0)
    (he : ∀ i j, (M i * N j).trace = (1 : Matrix (Fin n) (Fin n) ℂ) i j) :
    n ≤ D * cutDefect A k := by
  let E (a : Fin D) : Matrix (Fin n) (Fin n) ℂ := fun i j => (M i * N j) a a
  have hr (a : Fin D) : (E a).rank ≤ cutDefect A k := by
    rw [← cutDefect_factorization]
    refine ⟨fun i b => M i a b, fun b j => N j b a, ?_, ?_, rfl⟩
    · intro w hw
      ext i b
      exact congrArg (fun X => X a b) (hM i w hw)
    · intro w hw
      ext b j
      exact congrArg (fun X => X b a) (hN j w hw)
  have hs (S : Finset (Fin D)) : (∑ a ∈ S, E a).rank ≤ S.card * cutDefect A k := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add (hr a) ih)
  have h : ∑ a, E a = 1 := by
    ext i j
    rw [Matrix.sum_apply]
    exact he i j
  simpa only [h, Matrix.rank_one, Finset.card_univ, Fintype.card_fin] using hs Finset.univ

/-- Each row and column gives an independent copy of the full defect pairing. -/
private theorem pairing_attained (h : n ≤ D * cutDefect A k) :
    ∃ M N : Fin n → Matrix (Fin D) (Fin D) ℂ,
      (∀ i w, k ≤ List.length w → M i * Kraus.evalWord A w = 0) ∧
      (∀ i w, k ≤ List.length w → Kraus.evalWord A w * N i = 0) ∧
      ∀ i j, (M i * N j).trace = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  let t := cutDefect A k
  let e : Fin n ↪ Fin D × Fin t :=
    (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  obtain ⟨F, G, hF, hG, he⟩ :=
    (cutDefect_factorization (A := A) (k := k) (1 : Matrix (Fin t) (Fin t) ℂ)).mpr
      (by simp [t])
  refine ⟨fun i => single (e i).1 (e i).2 (1 : ℂ) * F,
    fun j => G * single (e j).2 (e j).1 (1 : ℂ), ?_, ?_, ?_⟩
  · intro i w hw
    rw [Matrix.mul_assoc, hF w hw, Matrix.mul_zero]
  · intro i w hw
    rw [← Matrix.mul_assoc, hG w hw, Matrix.zero_mul]
  · intro i j
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, he, Matrix.one_mul]
    by_cases hh : (e i).2 = (e j).2
    · have ht : (e i).1 = (e j).1 ↔ i = j :=
        ⟨fun hn => e.injective (Prod.ext hn hh), by rintro rfl; rfl⟩
      by_cases hi : i = j
      · subst j
        simp [trace]
      · simp [hh, hi, trace, ht.not.mpr hi]
    · have hn : i ≠ j := by rintro rfl; exact hh rfl
      rw [single_mul_single_of_ne _ _ _ _ hh, trace_zero, Matrix.one_apply_ne hn]

variable {ι : Type*} [Fintype ι]

/-- Rank at least `n` after restricting the empty-word pairing to the common
left and right kernels of the length-`k` matrices. Uses only the observed tables. -/
def HasProbeRank (T : List (Fin d × Fin d) → Matrix ι ι ℂ) (k n : ℕ) : Prop :=
  ∃ (X : Matrix (Fin n) ι ℂ) (Y : Matrix ι (Fin n) ℂ),
    (∀ w, List.length w = k → X * T w = 0) ∧
    (∀ w, List.length w = k → T w * Y = 0) ∧ X * T [] * Y = 1

/-- Two adjacent marked sites, read on a ring with unmarked word `w`. -/
def probeTable (A : MPOTensor d D) (P : ι → Matrix (Fin D) (Fin D) ℂ)
    (w : List (Fin d × Fin d)) : Matrix ι ι ℂ :=
  fun i j => (P i * Kraus.evalWord A w * P j).trace

variable (A) (P : ι → Matrix (Fin D) (Fin D) ℂ)

private theorem left_probe (X : Matrix (Fin n) ι ℂ) (w : List (Fin d × Fin d))
    (a : Fin n) (j : ι) :
    (X * probeTable A P w) a j =
      ((∑ i, X a i • P i) * Kraus.evalWord A w * P j).trace := by
  simp only [Matrix.mul_apply, probeTable, Matrix.sum_mul, Matrix.smul_mul, trace_sum,
    trace_smul, smul_eq_mul]

private theorem right_probe (Y : Matrix ι (Fin n) ℂ) (w : List (Fin d × Fin d))
    (i : ι) (b : Fin n) :
    (probeTable A P w * Y) i b =
      (P i * (Kraus.evalWord A w * ∑ j, Y j b • P j)).trace := by
  simp only [Matrix.mul_apply, probeTable, Matrix.mul_sum, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul, Matrix.mul_assoc, mul_comm]

private theorem both_probes (X : Matrix (Fin n) ι ℂ) (Y : Matrix ι (Fin n) ℂ)
    (a b : Fin n) :
    (X * probeTable A P [] * Y) a b =
      ((∑ i, X a i • P i) * ∑ j, Y j b • P j).trace := by
  rw [Matrix.mul_apply]
  simp only [left_probe, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_sum, Matrix.mul_smul,
    trace_sum, trace_smul, smul_eq_mul, mul_comm]

/-- The largest identity subpairing is exactly the bond dimension times
the cut defect. There is no assumption about zippers or canonical forms. -/
theorem hasProbeRank_iff (hP : Kraus.IsInjective P) :
    HasProbeRank (probeTable A P) k n ↔ n ≤ D * cutDefect A k := by
  constructor
  · rintro ⟨X, Y, hX, hY, he⟩
    refine pairing_bound (fun a => ∑ i, X a i • P i) (fun b => ∑ j, Y j b • P j) ?_ ?_ ?_
    · intro a w hw
      have h : (w.take k).length = k := by simp [hw]
      rw [← List.take_append_drop k w, Kraus.evalWord_append, ← Matrix.mul_assoc]
      suffices (∑ i, X a i • P i) * Kraus.evalWord A (w.take k) = 0 by rw [this, Matrix.zero_mul]
      exact hP.eq_zero_of_forall_trace_mul_eq_zero fun j => by rw [← left_probe, hX _ h]; rfl
    · intro b w hw
      have h : (w.drop (w.length - k)).length = k := by simp; lia
      rw [← List.take_append_drop (w.length - k) w, Kraus.evalWord_append, Matrix.mul_assoc]
      suffices Kraus.evalWord A (w.drop (w.length - k)) * (∑ j, Y j b • P j) = 0 by
        rw [this, Matrix.mul_zero]
      exact hP.eq_zero_of_forall_trace_mul_eq_zero fun i => by
        rw [trace_mul_comm, ← right_probe, hY _ h]; rfl
    · intro a b
      rw [← both_probes A, he]
  · intro h
    obtain ⟨M, N, hM, hN, he⟩ := pairing_attained h
    choose X hX using fun a => hP.exists_decomposition (M a)
    choose Y hY using fun b => hP.exists_decomposition (N b)
    refine ⟨Matrix.of X, Matrix.of fun i b => Y b i, ?_, ?_, ?_⟩
    · intro w hw
      ext a j
      simp only [left_probe, of_apply, ← hX a, hM a w hw.ge, Matrix.zero_mul,
        trace_zero, Matrix.zero_apply]
    · intro w hw
      ext i b
      simp only [right_probe, of_apply, ← hY b, hN b w hw.ge, Matrix.mul_zero,
        trace_zero, Matrix.zero_apply]
    · ext a b
      simp only [both_probes, of_apply, ← hX a, ← hY b, he]

omit [Fintype ι] in
/-- The two-site table already determines the bond dimension. -/
theorem rank_probeTable_nil [Finite ι] (hP : Kraus.IsInjective P) :
    (probeTable A P []).rank = D * D := by
  let := Fintype.ofFinite ι
  have he (v : ι → ℂ) : (probeTable A P []) *ᵥ v =
      traceMulRightPi P (∑ i, v i • P i) := by
    funext i
    rw [traceMulRightPi_apply, trace_mul_comm]
    simp only [Matrix.mulVec, dotProduct, probeTable, Kraus.evalWord_nil, Matrix.mul_one,
      Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_comm]
  have hr : (probeTable A P []).mulVecLin.range = (traceMulRightPi P).range := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, (he v).symm⟩
    · rintro _ ⟨M, rfl⟩
      obtain ⟨v, rfl⟩ := hP.exists_decomposition M
      exact ⟨v, he v⟩
  rw [← Matrix.finrank_range_mulVecLin, hr,
    LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp (traceMulRightPi_ker_eq_bot hP))]
  simp [Module.finrank_matrix]

end MPOTensor
