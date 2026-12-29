/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.LowerBound
public import TNLean.MPS.Examples.Dicke.TangentUpper
public import QICLean.Spectral.Jordan.BlockPower

/-!
# Bounded excitation sectors as homogeneous tangent vectors

Let \(S\) be the nilpotent shift of size \(r\). The background letters \(I,S\) count
excitations. Insert a column matrix at one site. At each of the \(k>0\) excited sites
that column reads out the coefficient \(f(k)/k\) from \(S^{k-1}\). A separate column
at unexcited sites supplies the vacuum. A single W clock therefore suffices for all
the amplitudes, including their relative phases.
-/

@[expose] public section

noncomputable section

open MPTensor

namespace MPSTensor

variable {N r R k : ℕ}

namespace Dicke

/-- The nilpotent shift counts excitations between insertions. -/
def counter (r : ℕ) : MPSTensor 2 r :=
  fun i ↦ if i = 0 then 1 else Matrix.nilpotentShift r

private lemma eval_counter (w : List (Fin 2)) :
    Kraus.evalWord (counter r) w = Matrix.nilpotentShift r ^ w.count 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [Kraus.evalWord_cons, ih]
    match a with
    | 0 => simp [counter]
    | 1 => simp [counter, pow_succ']

private lemma trace_derivative (B : MPSTensor 2 r) (w : List (Fin 2)) (j : ℕ) :
    (wordDerivative (counter r) B w * Matrix.nilpotentShift r ^ j).trace =
      ((w.length : ℂ) - (w.count 1 : ℂ)) *
        (B 0 * Matrix.nilpotentShift r ^ (w.count 1 + j)).trace +
      (w.count 1 : ℂ) * (B 1 * Matrix.nilpotentShift r ^ (w.count 1 + j - 1)).trace := by
  induction w generalizing j with
  | nil => simp [wordDerivative]
  | cons a w ih =>
    rw [wordDerivative, eval_counter, add_mul, Matrix.trace_add, mul_assoc, ← pow_add,
      mul_assoc, Matrix.trace_mul_comm (counter r a), mul_assoc, List.length_cons]
    match a with
    | 0 =>
      rw [show counter r 0 = 1 by simp [counter], mul_one, ih]
      simp only [List.count_cons, beq_iff_eq, zero_ne_one, ite_false, add_zero, Nat.cast_add,
        Nat.cast_one]
      ring
    | 1 =>
      rw [show counter r 1 = Matrix.nilpotentShift r by simp [counter], ← pow_succ, ih,
        List.count_cons_self, show w.count 1 + 1 + j = w.count 1 + (j + 1) by omega,
        show w.count 1 + (j + 1) - 1 = w.count 1 + j by omega]
      push_cast
      ring

variable [NeZero r]

/-- Multiplying this column by \(S^n\) and taking a trace reads entry \(n\) of \(f\). -/
def column (r : ℕ) [NeZero r] (f : ℕ → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  ∑ i : Fin r, Matrix.single i 0 (f i.val)

private lemma trace_column (f : ℕ → ℂ) (n : ℕ) :
    (column r f * Matrix.nilpotentShift r ^ n).trace = if n < r then f n else 0 := by
  split_ifs with h
  · rw [column, Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_eq_single_of_mem ⟨n, h⟩ (Finset.mem_univ _)]
    · simp [Matrix.trace_single_mul, Matrix.nilpotentShift_pow_apply]
    · intro i _ hi
      have he : i.val ≠ n := fun hh ↦ hi (Fin.ext hh)
      simp [Matrix.trace_single_mul, Matrix.nilpotentShift_pow_apply, he]
  · rw [Matrix.nilpotentShift_pow_eq_zero_of_ge_D r (by omega), mul_zero, Matrix.trace_zero]

/-- The two columns of the insertion encode all requested amplitudes. -/
def readout (r : ℕ) [NeZero r] (N : ℕ) (f : ℕ → ℂ) : MPSTensor 2 r :=
  fun i ↦ if i = 0 then column r (fun n ↦ if n = 0 then f 0 / (N : ℂ) else 0)
    else column r (fun n ↦ f (n + 1) / ((n : ℂ) + 1))

/-- An arbitrary symmetric amplitude supported on at most \(r\) excitations
is a tangent vector at a single background of bond dimension \(r\). -/
theorem tangentMap_counter (hN : 0 < N) (f : ℕ → ℂ) (hf : ∀ i, r < i → i ≤ N → f i = 0)
    (σ : Cfg 2 N) :
    tangentMap (counter r) N (readout r N f) σ = f ((List.ofFn σ).count 1) := by
  have ht := trace_derivative (readout r N f) (List.ofFn σ) 0
  rw [pow_zero, mul_one, List.length_ofFn, Nat.add_zero] at ht
  rw [tangentMap_apply, ht]
  simp only [readout, one_ne_zero, ite_false, ite_true, trace_column]
  have hk : (List.ofFn σ).count 1 ≤ N := by
    simpa using List.count_le_length (a := 1) (l := List.ofFn σ)
  have hr := NeZero.pos r
  cases he : (List.ofFn σ).count 1 with
  | zero =>
    simp [hr, mul_div_cancel₀ _ (show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne')]
  | succ k =>
    rw [he] at hk
    by_cases hl : k < r
    · simp [hl, mul_div_cancel₀ _ (show (k : ℂ) + 1 ≠ 0 by exact_mod_cast (Nat.succ_ne_zero k))]
    · simp [hl, hf _ (by omega) hk]

end Dicke

/-- A single W auxiliary tensor handles all amplitudes up to an excitation cutoff.
Its cost is multiplied by the cutoff, regardless of the positions of any internal zeros. -/
theorem mpv_insertionTensor_counter [NeZero r] {W : MPSTensor 2 R}
    (hW : IsPeriodicWState W N) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : ∀ i, r < i → i ≤ N → f i = 0) (σ : Cfg 2 N) :
    mpv (insertionTensor W (Dicke.counter r) (Dicke.readout r N f)) σ =
      f ((List.ofFn σ).count 1) := by
  rw [mpv_insertionTensor hW, Dicke.tangentMap_counter hN f hf]

/-- The periodic bond cost of a symmetric state with excitation cutoff \(r\)
is less than \(6r\lfloor\sqrt N\rfloor\). -/
theorem exists_mpv_eq_of_excitation_cutoff (hN : 0 < N) (hr : 0 < r)
    (f : ℕ → ℂ) (hf : ∀ i, r < i → i ≤ N → f i = 0) :
    ∃ D < 6 * N.sqrt * r, ∃ T : MPSTensor 2 D,
      ∀ σ : Cfg 2 N, mpv T σ = f ((List.ofFn σ).count 1) := by
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨R, hR, c, hc⟩ := exists_isPeriodicWState_lt_six_mul_sqrt hN
  exact ⟨R * r, Nat.mul_lt_mul_of_pos_right hR hr, _, mpv_insertionTensor_counter hc hN f hf⟩

private lemma exists_dicke (hk : 0 < k) (hkN : k < N) (c : ℂ) :
    ∃ D < 6 * N.sqrt * k, ∃ T : MPSTensor 2 D,
      ∀ σ : Cfg 2 N, mpv T σ = c * dickeIndicator N k σ :=
  exists_mpv_eq_of_excitation_cutoff (hk.trans hkN) hk
    (fun i ↦ c * if i = k then 1 else 0) (fun i hi _ ↦ by simp [hi.ne'])

/-- For fixed positive excitation number or fixed positive hole number, the periodic
bond cost of a Dicke state is of order \(\sqrt N\), allowing arbitrary normalization. -/
theorem exists_mpv_eq_smul_dickeIndicator (hk : 0 < k) (hkN : k < N) (c : ℂ) :
    ∃ D < 6 * N.sqrt * min k (N - k), ∃ T : MPSTensor 2 D,
      ∀ σ : Cfg 2 N, mpv T σ = c * dickeIndicator N k σ := by
  rcases le_total k (N - k) with h | h
  · rw [min_eq_left h]
    exact exists_dicke hk hkN c
  · rw [min_eq_right h]
    obtain ⟨D, hD, T, hT⟩ := exists_dicke (k := N - k) (N := N) (by omega) (by omega) c
    refine ⟨D, hD, Kraus.reindexPhysical Fin.rev T, fun σ ↦ ?_⟩
    rw [mpv_reindexPhysical, hT, ← Function.comp_def Fin.rev σ,
      dickeIndicator_complement (Nat.sub_le _ _), Nat.sub_sub_self hkN.le]

end MPSTensor
