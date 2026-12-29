/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.AlternatingCut
import Mathlib.Data.Nat.Log

/-!
# Exact MPS under permutations

An exact MPS under permutations of bond at most \(K\) has Schmidt rank at most
\(K\) across every cut (Florido-Llinàs et al., arXiv:2410.19541, Definition 1).
Once a long periodic description exists, its minimum bond is at most \(K\).
A higher-dimensional sector would then give an alternating cut with more than
\(K\) independent Schmidt vectors. The remaining one-dimensional sectors yield
a sum of product states, with at most one term per bond coordinate.

This gives a finite-size square-root lower bound in the setting of Corollary 4
of that paper. All statements here concern exact representations.
-/

@[expose] public section

noncomputable section

open MPTensor ManyBody Module

namespace MPSTensor

variable {d D N m L₀ b q K : ℕ}

/-- Ordinary tensor rank at most \(K\), expressed as an exact sum of product states.
No relation between the local factors at different sites is required. -/
def HasTensorRankLE (ψ : (Fin N → Fin d) → ℂ) (K : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (v : I → Fin N → Fin d → ℂ),
    Fintype.card I ≤ K ∧ ∀ σ, ψ σ = ∑ i, c i * ∏ t, v i t (σ t)

/-- A periodic block with rank-one sectors gives the translated copies of a
single product. The same local factors work at every compatible length. -/
theorem PeriodicCyclicSpanData.exists_product_coefficients [NeZero m]
    {A : MPSTensor d D} (C : PeriodicCyclicSpanData A m L₀)
    (hr : ∀ u, finrank ℂ (projRange (C.Q u)) = 1) :
    ∃ v : ZMod m → Fin d → ℂ, ∀ n : ℕ, m ∣ n → ∀ σ : Fin n → Fin d,
      mpv A σ = ∑ u : ZMod m, ∏ t, v (u + (t.val : ZMod m)) (σ t) := by
  choose L R hLR hRL using fun u ↦ exists_factorization_of_finrank_projRange
    (C.proj u).2 (hr u)
  let v := fun u i ↦ (R u * A i * L (u + 1)) 0 0
  have hv (u) (i) : R u * A i = v u i • R (u + 1) := by
    have hQ : R u * C.Q u = R u := by
      rw [← hLR, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
    have h1 : R u * A i * L (u + 1) = v u i • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp [v]
    calc
      _ = R u * C.Q u * A i := by rw [hQ]
      _ = R u * A i * L (u + 1) * R (u + 1) := by
        rw [Matrix.mul_assoc, C.shift, ← hLR, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.smul_mul, Matrix.one_mul]
  have hw (n : ℕ) (σ : Fin n → Fin d) (u : ZMod m) :
      R u * Kraus.evalWord A (List.ofFn σ) =
        (∏ t, v (u + (t.val : ZMod m)) (σ t)) • R (u + (n : ZMod m)) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, Kraus.evalWord_cons, ← Matrix.mul_assoc, hv, Matrix.smul_mul,
        ih, smul_smul, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_succ,
        add_assoc, add_comm (1 : ZMod m)]
  refine ⟨v, fun n hn σ ↦ ?_⟩
  rw [mpv_eq, coeff_eq]
  calc
    _ = (Kraus.evalWord A (List.ofFn σ) * ∑ u, C.Q u).trace := by
      rw [C.sum_eq_one, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hLR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hw,
        (ZMod.natCast_eq_zero_iff _ _).mpr hn, add_zero, Matrix.smul_mul, hRL,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]

/-- **Product structure or a large alternating cut.** For every \(q\) fitting on
the ring, either there are at most \(D\) product terms or some physical cut has
rank at least \(4^q\). The tensor need not be in canonical form. -/
theorem hasTensorRankLE_or_exists_cutRank_ge (T : MPSTensor d D)
    (hN : 0 < N) (hn : 2 * q * (6 * D ^ 2 + D) + 6 * D ^ 2 ≤ N) :
    HasTensorRankLE (mpv T (N := N)) D ∨
      ∃ S : Finset (Fin N), 4 ^ q ≤ cutRank S (mpv T (N := N)) := by
  classical
  obtain ⟨b, dim, p, B, c, hp, hdvd, hc, hne, hD, he⟩ := exists_active_periodic_blocks T hN
  let : ∀ j, NeZero (p j) := fun j ↦ ⟨(hp j).period_pos.ne'⟩
  have hex := fun j ↦ exists_cyclic_wordSpan_eq_of_isPeriodic (B j) (hp j) (le_refl (dim j))
  let C := fun j ↦ Classical.choice (hex j).2
  by_cases h : ∀ j u, finrank ℂ (projRange ((C j).Q u)) = 1
  · left
    choose v hv using fun j ↦ (C j).exists_product_coefficients (h j)
    refine ⟨(Σ j, ZMod (p j)), inferInstance, fun i ↦ c i.1,
      fun i t ↦ v i.1 (i.2 + (t.val : ZMod (p i.1))), ?_, fun σ ↦ ?_⟩
    · simp only [Fintype.card_sigma, ZMod.card]
      exact (Finset.sum_le_sum fun j _ ↦ (hex j).1).trans hD
    · rw [← he σ, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hv j N (hdvd j), Finset.mul_sum]
  · right
    push Not at h
    obtain ⟨j, u, hu⟩ := h
    obtain ⟨S, hS⟩ := exists_cutRank_ge_sector_pow hp C hne hD j u (hdvd j) (hc j) hn
    have hpos := finrank_projRange_pos ((C j).ne_zero u)
    rw [← funext he]
    refine ⟨S, le_trans ?_ hS⟩
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_left (by omega) _

/-- **Square-root obstruction for exact MPS under permutations.** Suppose every
bipartition has Schmidt rank at most \(K\), but more than \(K\) product states
are needed. Beyond a threshold depending only on \(K\), any homogeneous periodic
representation has \(N < 12D^2\). One can take \(q=1+\lfloor\log_4 K\rfloor\). -/
theorem length_lt_twelve_mul_sq_of_not_tensorRankLE (T : MPSTensor d D)
    (hN : 0 < N) (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hrank : ¬ HasTensorRankLE (mpv T (N := N)) K) (hq : K < 4 ^ q)
    (hn : 2 * q * (6 * K ^ 2 + K) + 6 * K ^ 2 ≤ N) : N < 12 * D ^ 2 := by
  by_contra! hl
  obtain ⟨E, A, hE, he⟩ := exists_mpv_eq_le_middle_cutRank T hN hl
  have hEK := hE.trans (hcuts _)
  have hsq := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hEK 2)
  have hfit := (Nat.add_le_add (Nat.mul_le_mul_left (2 * q) (Nat.add_le_add hsq hEK)) hsq).trans hn
  rcases hasTensorRankLE_or_exists_cutRank_ge A hN hfit with hp | ⟨S, hS⟩
  · rw [funext he] at hp
    obtain ⟨I, inst, c, v, hcard, hh⟩ := hp
    exact hrank ⟨I, inst, c, v, hcard.trans hEK, hh⟩
  · rw [funext he] at hS
    exact hq.not_ge (hS.trans (hcuts S))

open Filter in
/-- In particular, if the exact Schmidt ranks of a family are uniformly bounded by
\(K\) and its tensor ranks eventually exceed \(K\), every choice of periodic
descriptions has bond \(\Omega(\sqrt N)\). Both the letters and the physical
dimension may vary with the length. -/
theorem eventually_length_lt_twelve_mul_sq {d D : ℕ → ℕ}
    (T : ∀ N, MPSTensor (d N) (D N))
    (hcuts : ∀ᶠ N in atTop, ∀ S : Finset (Fin N), cutRank S (mpv (T N) (N := N)) ≤ K)
    (hrank : ∀ᶠ N in atTop, ¬ HasTensorRankLE (mpv (T N) (N := N)) K) :
    ∀ᶠ N in atTop, N < 12 * D N ^ 2 := by
  let q := Nat.log 4 K + 1
  filter_upwards [hcuts, hrank, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * q * (6 * K ^ 2 + K) + 6 * K ^ 2)] with N hc hr hN hn
  exact length_lt_twelve_mul_sq_of_not_tensorRankLE (T N) hN hc hr
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) K) hn

end MPSTensor
