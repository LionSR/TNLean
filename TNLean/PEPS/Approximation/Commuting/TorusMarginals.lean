/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.SquareDescent

/-!
# Exact stabilization on every fixed test region

A single rank-one family gives identical reduced density matrices on every pair
of sufficiently large rectangles. The test can be disconnected and sit across
either periodic seam. Only a bounding square and a collar of one interaction
range enter the threshold.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {m n m' n' r d B : ℕ} [NeZero m] [NeZero n] [NeZero m'] [NeZero n']
    {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}

private theorem expectation_ring (hm : r ≤ m) (hn : r ≤ n)
    (P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (hd : d ≤ m) (hd' : d ≤ n)
    (A : Matrix (Fin d × Fin d → α) (Fin d × Fin d → α) ℂ) :
    expectation hm hn P hd hd' A =
      trace (joint (ringTests hm (stripTests hn P)) *
        placeAlong (X := fun _ ↦ α) (columns hd 0) (stripTests hd' A 0)) := by
  rw [expectation, translates_eq_ring, translates_eq_ring]
  rfl

private theorem SimpleTori.stable_width (h : SimpleTori B P)
    (hm : B ≤ m) (hm' : B ≤ m') (hn : B ≤ n)
    (hmd : d + 2 * r ≤ m) (hmd' : d + 2 * r ≤ m') (hdn : d ≤ n)
    (A : Matrix (Fin d × Fin d → α) (Fin d × Fin d → α) ℂ) :
    expectation (show r ≤ m by omega) (show r ≤ n by have := h.large; omega) P
        (show d ≤ m by omega) hdn A =
      expectation (show r ≤ m' by omega) (show r ≤ n by have := h.large; omega) P
        (show d ≤ m' by omega) hdn A := by
  have hl := h.large
  have hc (k : ℕ) [NeZero k] (hk : B ≤ k) := h.compatible k n hk hn
  have hr (k : ℕ) [NeZero k] (hk : B ≤ k) := h.rank k n hk hn
  simp only [translates_eq_ring] at hc hr
  rw [expectation_ring, expectation_ring]
  exact stable_columns (P := stripTests (show r ≤ n by omega) P) hl hc hr hm hm' hmd hmd'
    (stripTests hdn A 0)

/-- Expectation of every matrix on a fixed square, with no approximation error. -/
theorem SimpleTori.expectation_eq (h : SimpleTori B P)
    (hm : B ≤ m) (hn : B ≤ n) (hm' : B ≤ m') (hn' : B ≤ n')
    (hmd : d + 2 * r ≤ m) (hnd : d + 2 * r ≤ n)
    (hmd' : d + 2 * r ≤ m') (hnd' : d + 2 * r ≤ n')
    (A : Matrix (Fin d × Fin d → α) (Fin d × Fin d → α) ℂ) :
    expectation (show r ≤ m by omega) (show r ≤ n by omega) P
        (show d ≤ m by omega) (show d ≤ n by omega) A =
      expectation (show r ≤ m' by omega) (show r ≤ n' by omega) P
        (show d ≤ m' by omega) (show d ≤ n' by omega) A := by
  refine (h.stable_width hm hm' hn hmd hmd' (by omega) A).trans ?_
  rw [← expectation_swapAxes (h.compatible _ _ hm' hn),
    ← expectation_swapAxes (h.compatible _ _ hm' hn')]
  exact h.swapAxes.stable_width hn hn' hm' hnd hnd' (by omega) (CommutingTorus.swapAxes A)

omit [NeZero m] [NeZero n] in
theorem window_translate (hm : r ≤ m) (hn : r ≤ n) (v w : TorusVertex m n) :
    (window hm hn v).trans (Equiv.addLeft w).toEmbedding = window hm hn (w + v) := by
  ext1 i
  change w + window hm hn v i = _
  rw [window_apply, window_apply, add_assoc]

theorem translate_joint {hm : r ≤ m} {hn : r ≤ n} (h : Compatible (translates hm hn P))
    (v : TorusVertex m n) :
    placeAlong (X := fun _ ↦ α) (Equiv.addLeft v).toEmbedding (joint (translates hm hn P)) =
      joint (translates hm hn P) := by
  rw [← joint_place]
  apply (h.place _).joint_eq h
  · exact fun x ↦ ⟨v + x, by
      rw [translates, translates, placeAlong_placeAlong, window_translate]⟩
  · exact fun x ↦ ⟨-v + x, by
      rw [translates, translates, placeAlong_placeAlong, window_translate, add_neg_cancel_left]⟩

theorem trace_at_anchor {hm : r ≤ m} {hn : r ≤ n} (h : Compatible (translates hm hn P))
    (hd : d ≤ m) (hd' : d ≤ n) (A : Matrix (Fin d × Fin d → α) (Fin d × Fin d → α) ℂ)
    (v : TorusVertex m n) :
    trace (joint (translates hm hn P) * translates hd hd' A v) =
      expectation hm hn P hd hd' A := by
  let M := joint (translates hm hn P) * placeAlong (X := fun _ ↦ α) (window hd hd' 0) A
  have he : trace (placeAlong (X := fun _ ↦ α) (Equiv.addLeft v).toEmbedding M) = trace M := by
    rw [placeAlong_equiv, reindex_apply, trace_submatrix_equiv]
  unfold M at he
  rw [placeAlong_mul, translate_joint h, placeAlong_placeAlong,
    window_translate, add_zero] at he
  exact he

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- Reduce to the sites of an embedding, in the labelled coordinates of its domain. -/
noncomputable def reducedAlong (e : W ↪ V) (R : Matrix (V → α) (V → α) ℂ) :
    Matrix (W → α) (W → α) ℂ :=
  let f := windowConfigEquiv (X := fun _ ↦ α) e
  (regionMatrix (β := fun _ ↦ α) R (univ.map e)).submatrix f f

theorem trace_reducedAlong_mul (e : W ↪ V) (R : Matrix (V → α) (V → α) ℂ)
    (A : Matrix (W → α) (W → α) ℂ) :
    trace (reducedAlong e R * A) = trace (R * placeAlong (X := fun _ ↦ α) e A) := by
  let f := windowConfigEquiv (X := fun _ ↦ α) e
  rw [trace_mul_comm R, placeAlong, trace_place_mul, trace_mul_comm (reindex _ _ _),
    ← trace_submatrix_equiv f (regionMatrix R _ * _), reindex_apply,
    ← submatrix_mul_equiv _ _ _ f, submatrix_submatrix]
  simp [reducedAlong, f]

omit [DecidableEq W] in
/-- The same labelled marginal on all rectangles and at every anchor. -/
theorem SimpleTori.stable_marginal (h : SimpleTori B P)
    (hm : B ≤ m) (hn : B ≤ n) (hm' : B ≤ m') (hn' : B ≤ n')
    (hmd : d + 2 * r ≤ m) (hnd : d + 2 * r ≤ n)
    (hmd' : d + 2 * r ≤ m') (hnd' : d + 2 * r ≤ n')
    (p : W ↪ Fin d × Fin d) (v : TorusVertex m n) (v' : TorusVertex m' n') :
    reducedAlong (p.trans (window (show d ≤ m by omega) (show d ≤ n by omega) v))
        (joint (translates (show r ≤ m by omega) (show r ≤ n by omega) P)) =
      reducedAlong (p.trans (window (show d ≤ m' by omega) (show d ≤ n' by omega) v'))
        (joint (translates (show r ≤ m' by omega) (show r ≤ n' by omega) P)) := by
  classical
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  let K := placeAlong (X := fun _ ↦ α) p A
  rw [trace_reducedAlong_mul, trace_reducedAlong_mul, ← placeAlong_placeAlong,
    ← placeAlong_placeAlong]
  exact (trace_at_anchor (h.compatible _ _ hm hn) _ _ K v).trans
    ((h.expectation_eq hm hn hm' hn' hmd hnd hmd' hnd' K).trans
      (trace_at_anchor (h.compatible _ _ hm' hn') _ _ K v').symm)

end TNLean.PEPS.CommutingTorus
