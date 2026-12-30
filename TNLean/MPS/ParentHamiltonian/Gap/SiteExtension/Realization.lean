/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Gap

/-!
# Realizing a unique ground state by positive contractions

A realization can be carried through arbitrary configuration
relabelings that respect the prescribed supports, or through local
isometries. Isometric enlargement uses unit penalties and the
rank-one case of exact spectral transfer. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody.Interaction

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {ψ : Config X → ℂ} {E Δ : ℝ}

/-- A family of positive contractions having precisely the line of
`ψ` at energy `E` with a certified gap `Δ`. -/
structure RealizesGap (Φ : Interaction X T) (ψ : Config X → ℂ) (E Δ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ Φ.term i
  le_one : ∀ i, Φ.term i ≤ 1
  gap : IsGapped Φ.hamiltonian E Δ
  ground : groundSpace Φ.hamiltonian E = Submodule.span ℂ {WithLp.toLp 2 ψ}

namespace RealizesGap

theorem isHermitian (h : Φ.RealizesGap ψ E Δ) (i : ι) : (Φ.term i).IsHermitian :=
  (IsSelfAdjoint.of_nonneg (h.nonneg i)).isHermitian

theorem finrank (h : Φ.RealizesGap ψ E Δ) :
    Module.finrank ℂ (groundSpace Φ.hamiltonian E) = 1 := by
  have hg := h.gap.1
  rw [h.ground, ne_eq, Submodule.span_singleton_eq_bot] at hg
  rw [h.ground, finrank_span_singleton hg]

/-- A nonzero common factor on amplitudes does not change a realization. -/
theorem smul_iff {c : ℂ} (hc : c ≠ 0) :
    Φ.RealizesGap (c • ψ) E Δ ↔ Φ.RealizesGap ψ E Δ := by
  have hs : WithLp.toLp 2 (c • ψ) = c • WithLp.toLp 2 ψ := rfl
  constructor <;> intro h <;> refine ⟨h.nonneg, h.le_one, h.gap, ?_⟩ <;>
    simpa only [hs, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc)] using h.ground

/-- A change of configuration labels transports both the state and
the gap whenever it transforms each interaction term as indicated. -/
theorem reindex {Y : W → Type*} [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
    {S : ι → Finset W} {Ψ : Interaction Y S} (h : Φ.RealizesGap ψ E Δ)
    (e : Config X ≃ Config Y)
    (he : ∀ i, Ψ.term i = Matrix.reindex e e (Φ.term i)) :
    Ψ.RealizesGap (ψ ∘ e.symm) E Δ := by
  have hH : Ψ.hamiltonian = Matrix.reindex e e Φ.hamiltonian := by
    ext i j
    simp only [LocalInteraction.hamiltonian, he, reindex_apply, submatrix_apply, Matrix.sum_apply]
  constructor
  · intro i
    rw [he]
    exact ((nonneg_iff_posSemidef.mp (h.nonneg i)).submatrix e.symm).nonneg
  · intro i
    rw [he, reindex_apply, ← submatrix_one_equiv (α := ℂ) e.symm]
    exact Matrix.le_iff.mpr ((Matrix.le_iff.mp (h.le_one i)).submatrix _)
  · rw [hH, isGapped_reindex_iff]
    exact h.gap
  · rw [hH, groundSpace_reindex_eq_span e h.ground]
    rfl

/-- Positive contractions retain their gap after local isometries
when each strictly enlarged site originally had at least two states. -/
theorem extendSites {Y : V → Type*} [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
    [∀ v, Nonempty (X v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
    (h : Φ.RealizesGap ψ E Δ) (hΔ : 0 < Δ) (hU : ∀ v, (U v).IsIsometry)
    (hd : ∀ v, Fintype.card (X v) < Fintype.card (Y v) → 1 < Fintype.card (X v)) :
    (Φ.extendSites U (fun _ ↦ 1)).RealizesGap (piKronecker U *ᵥ ψ) E Δ := by
  have hu (i) : Φ.term i ≤ (((1 : ℝ) : ℂ) • 1) := by simpa using h.le_one i
  have hr (v) (hv : Fintype.card (X v) < Fintype.card (Y v)) :
      Module.finrank ℂ (groundSpace Φ.hamiltonian E) < Fintype.card (X v) := by
    rw [h.finrank]
    exact hd v hv
  refine ⟨extendSites_term_nonneg hU h.nonneg (fun _ ↦ zero_le_one), ?_,
    (isGapped_extendSites_iff hU h.isHermitian (c := fun _ ↦ 1) hu hr hΔ).mpr h.gap, ?_⟩
  · intro i
    simpa only [Complex.ofReal_one, one_smul] using
      extendSites_term_le (c := fun _ ↦ 1) hu U i
  · have hH := isHermitian_hamiltonian h.isHermitian
    have hcount := h.gap.countLE_le hH (show E < E + Δ by linarith)
    rw [groundSpace_extendSites_eq_map hU h.isHermitian hu
      (fun v hv ↦ hcount.trans_lt (hr v hv)), h.ground, Submodule.map_span, Set.image_singleton]
    rfl

end RealizesGap

end ManyBody.Interaction
