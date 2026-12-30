/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.Minimum
public import TNLean.MPS.Examples.Dicke.TangentUpper
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicProducts
public import TNLean.MPS.Tensor.UniformBoundary.Physical

/-!
# A square-root law for homogeneous periodic representations

At one positive length \(N\), even a site-dependent open chain of bond \(K\)
with translation-invariant amplitudes has a homogeneous periodic realization
of bond at most \((2K^3+K^2)D_W(N)\), where \(D_W(N)/\sqrt N\to1\).
This improves the dependence on \(N\) for fixed \(K\) in the construction of
Pérez-García, Verstraete, Wolf and Cirac, arXiv:quant-ph/0608197, Theorem 3.

More generally, if the middle Schmidt rank is \(R\), the least periodic bond
\(D\) satisfies
\[
  D\le R\quad\text{or}\quad
  \sqrt{N/2}<D\le (2R^6+R^4)D_W(N).
\]
No uniformity across lengths is assumed. All statements concern exact equality.
-/

@[expose] public section

noncomputable section

open MPTensor
open ManyBody (cutRank interval)

namespace MPSTensor

open UniformBoundary

variable {d N K : ℕ} {ψ : (Fin N → Fin d) → ℂ}

private lemma minimum_of_boundary (hN : 0 < N)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    {D : ℕ} (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ)
    (he : ∀ σ, (C * Kraus.evalWord A (List.ofFn σ)).trace = ψ σ) :
    ∃ E ≤ periodicWBond N * D, ∃ T : MPSTensor d E,
      IsBondMinimalAt T N ∧ (∀ σ, mpv T σ = ψ σ) ∧
      (E ≤ cutRank (interval N 0 (N / 2)) ψ ∨ N < 2 * periodicWordSpanBound E) := by
  obtain ⟨W, hW⟩ := exists_isPeriodicWState_periodicWBond hN
  have h (w : List (Fin d)) (hw : w.length = N) :
      (C * Kraus.evalWord A w).trace = ofState ψ w := by
    have hw' : ∃ σ : Fin N → Fin d, List.ofFn σ = w := by
      rw [← hw]; exact ⟨w.get, List.ofFn_get _⟩
    obtain ⟨σ, rfl⟩ := hw'
    rw [he, ofState_apply]
  obtain ⟨S, hS⟩ := exists_mpv_eq_cyclic_boundary hW hN A C _ (ofState_cyclic hti) h
  obtain ⟨E, T, hE, hT, heq⟩ := exists_bondMinimalAt S N
  have hψ (σ) : mpv T σ = ψ σ := (heq σ).trans ((hS σ).trans (ofState_apply _ _))
  refine ⟨E, hE, T, hT, hψ, ?_⟩
  rw [← funext hψ]
  exact hT.le_cutRank_or_length_lt hN

/-- The upper bound uses only the short-interval Schmidt ranks. -/
theorem exists_minimal_mpv_of_short_cuts (hN : 0 < N)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hr : ∀ k ≤ N, k ≤ K ^ 2 + 2 * K → cutRank (interval N 0 k) ψ ≤ K) :
    ∃ D ≤ periodicWBond N * (2 * K ^ 3 + K ^ 2), ∃ T : MPSTensor d D,
      IsBondMinimalAt T N ∧ (∀ σ, mpv T σ = ψ σ) ∧
      (D ≤ cutRank (interval N 0 (N / 2)) ψ ∨ N < 2 * periodicWordSpanBound D) := by
  obtain ⟨R, hr, A, C, _, he⟩ := exists_boundary_of_short_cuts hti hr
  obtain ⟨D, hd, h⟩ := minimum_of_boundary hN hti A C he
  exact ⟨D, hd.trans (Nat.mul_le_mul_left _ hr), h⟩

/-- **Periodic cost from one cut.** At bounded middle Schmidt rank the minimum
is either bounded by that rank or of square-root order. -/
theorem exists_minimal_mpv_of_middle_cut (hN : 0 < N)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hr : cutRank (interval N 0 (N / 2)) ψ ≤ K) :
    ∃ D ≤ periodicWBond N * (2 * K ^ 6 + K ^ 4), ∃ T : MPSTensor d D,
      IsBondMinimalAt T N ∧ (∀ σ, mpv T σ = ψ σ) ∧
      (D ≤ cutRank (interval N 0 (N / 2)) ψ ∨ N < 2 * periodicWordSpanBound D) := by
  obtain ⟨R, hr, A, C, _, he⟩ := exists_boundary_of_middle_cut hti hr
  obtain ⟨D, hd, h⟩ := minimum_of_boundary hN hti A C he
  exact ⟨D, hd.trans (Nat.mul_le_mul_left _ hr), h⟩

/-- **Exact MPS under permutations.** If all bipartitions have Schmidt rank
at most \(K\), then for \(N\ge 2(K(K-1)+1)\) the three ranks coincide at a value
at most \(K\), or the tensor rank exceeds \(K\) and the periodic bond has
square-root order. -/
theorem exists_minimal_mpv_of_all_cuts (hN : 0 < N)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hr : ∀ S, cutRank S ψ ≤ K) (hn : 2 * periodicWordSpanBound K ≤ N) :
    ∃ D ≤ periodicWBond N * (2 * K ^ 3 + K ^ 2), ∃ T : MPSTensor d D,
      IsBondMinimalAt T N ∧ (∀ σ, mpv T σ = ψ σ) ∧
      ((D ≤ K ∧ cutRank (interval N 0 (N / 2)) ψ = D ∧
        ∀ r, HasTensorRankLE ψ r ↔ D ≤ r) ∨
        (¬ HasTensorRankLE ψ K ∧ N < 2 * periodicWordSpanBound D)) := by
  obtain ⟨D, hd, T, hT, he, ha⟩ := exists_minimal_mpv_of_short_cuts (K := K) hN hti
    (fun _ _ _ ↦ hr _)
  refine ⟨D, hd, T, hT, he, ?_⟩
  by_cases hDK : D ≤ K
  · refine Or.inl ⟨hDK, ?_⟩
    rw [← funext he] at hr ⊢
    exact hT.ranks_eq_of_all_cuts hN hr ((rankRigidityLength_le hDK).trans hn)
  · refine Or.inr ⟨fun h ↦ ?_, ha.resolve_left (fun h ↦ hDK (h.trans (hr _)))⟩
    have := pred_sq_lt_periodicWordSpanBound K
    obtain ⟨E, hE, B, hB⟩ := h.exists_mpv_eq hti (by omega)
    exact hDK ((hT B (fun σ ↦ (hB σ).trans (he σ).symm)).trans hE)

end MPSTensor

open MPSTensor in
/-- **Open to periodic.** Convert arbitrary rectangular, site-dependent
letters on one translation-invariant ring to a minimum homogeneous periodic
representation of bond \(O_K(\sqrt N)\). -/
theorem OBCChainTensor.exists_periodic_mpv_sqrt {d K N : ℕ} (B : OBCChainTensor d K N)
    (hN : 0 < N) (hti : B.IsTranslationInvariantState) :
    ∃ D ≤ periodicWBond N * (2 * K ^ 3 + K ^ 2), ∃ T : MPSTensor d D,
      IsBondMinimalAt T N ∧ (∀ σ, mpv T σ = B.coeff σ) ∧
      (D ≤ B.bondDim ⟨N / 2, by omega⟩ ∨ N < 2 * periodicWordSpanBound D) := by
  obtain ⟨D, hd, T, hT, he, ha⟩ :=
    exists_minimal_mpv_of_short_cuts (K := K) (ψ := B.coeff) hN hti
    (fun k hk _ ↦ (B.cutRank_coeff_le ⟨k, by omega⟩).trans (B.bondDim_le _))
  exact ⟨D, hd, T, hT, he, ha.imp_left (fun h ↦
    h.trans (B.cutRank_coeff_le ⟨N / 2, by omega⟩))⟩
