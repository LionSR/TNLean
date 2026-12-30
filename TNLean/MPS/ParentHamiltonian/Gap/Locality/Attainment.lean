/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Intervals
import QICLean.ManyBody.Hamiltonian.KroneckerSum

/-!
# Optimal gap for prescribed interval supports and widths

The exact maximum over all Hamiltonians with the indicated widths
is the largest weighted site degree. The maximizing interaction has
commuting positive terms. It may have a large ground space, as is
necessary already for unit bonds on an open chain. We distinguish
this optimization from one with a prescribed ground vector.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {T : ι → Finset V} {w : ι → ℝ} {v : V} {b : ℝ}

/-- The existence of any genuine spectral gap of at least `δ` with
prescribed supports and independent width budgets. Only the sum
is assumed Hermitian. -/
def AdmitsSpectralGap (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (T : ι → Finset V) (w : ι → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∃ (Φ : Interaction X T) (c : ι → ℂ) (E : ℝ) (hH : Φ.hamiltonian.IsHermitian),
    (∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i) ∧ hH.SpectralCut E δ

theorem AdmitsSpectralGap.le {δ : ℝ} (h : AdmitsSpectralGap X T w δ)
    (hb : 0 ≤ b) (ht : HasTreeLayout T w b univ) : δ ≤ b := by
  obtain ⟨-, Φ, c, E, hH, hw, hc⟩ := h
  exact Interaction.spectralCut_le_of_centered_treeLayout hc hb hw ht

/-- A system with two distinguishable configurations at a site attains
the full incident weight there. Every term meeting that site is a
multiple of the same onsite projection. -/
theorem exists_gap_eq_incident (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
    (T : ι → Finset V) (v : V) [Nontrivial (X v)] (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < ∑ i with v ∈ T i, w i) :
    ∃ Φ : Interaction X T, (∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ w i • 1) ∧
      (∀ i j, Commute (Φ.term i) (Φ.term j)) ∧
      groundSpace Φ.hamiltonian 0 ≠ ⊤ ∧
      ∀ δ : ℝ, IsGapped Φ.hamiltonian 0 δ ↔ δ ≤ ∑ i with v ∈ T i, w i := by
  let x : Config X := Classical.choice inferInstance
  obtain ⟨y, hy⟩ := exists_ne (x v)
  let z : Config X := Function.update x v y
  let p (σ : Config X) : ℂ := if σ v = x v then 0 else 1
  let P := diagonal p
  have hp : 0 ≤ P := Matrix.nonneg_iff_posSemidef.mpr <| PosSemidef.diagonal fun σ ↦ by
    change (0 : ℂ) ≤ p σ
    unfold p
    split <;> simp
  have hq : P ≤ 1 := by
    apply Matrix.le_iff.mpr
    rw [← diagonal_one, show P = diagonal p from rfl, diagonal_sub]
    exact PosSemidef.diagonal fun σ ↦ by
      change (0 : ℂ) ≤ 1 - p σ
      unfold p
      split <;> simp
  have hP : P ∈ supportedOperators X {v} := diagonal_mem_supportedOperators fun σ τ he ↦ by
    simp only [p, he v (mem_singleton_self _)]
  let Φ : Interaction X T := {
    term := fun i ↦ if v ∈ T i then w i • P else 0
    mem := fun i ↦ by
      split
      · rename_i h
        rw [← Complex.coe_smul]
        exact SMulMemClass.smul_mem _ (supportedOperators_mono (singleton_subset_iff.mpr h) hP)
      · exact zero_mem _ }
  let W := ∑ i with v ∈ T i, w i
  let d (σ : Config X) : ℝ := if σ v = x v then 0 else W
  have he : Φ.hamiltonian = diagonal (fun σ ↦ (d σ : ℂ)) := by
    change (∑ i, if v ∈ T i then w i • P else 0) = _
    rw [← sum_filter, ← sum_smul, show P = diagonal p from rfl, ← diagonal_smul]
    congr 1
    ext σ
    by_cases h : σ v = x v <;> simp [h, d, W, p, Complex.real_smul]
  have hz : d z = W := by simp [d, z, hy]
  refine ⟨Φ, fun i ↦ ?_, fun i j ↦ ?_, ?_, fun δ ↦ ?_⟩
  · simp only [Φ]
    split
    · exact ⟨smul_nonneg (hw i) hp, smul_le_smul_of_nonneg_left hq (hw i)⟩
    · exact ⟨le_rfl, smul_nonneg (hw i) zero_le_one⟩
  · simp only [Φ]
    split_ifs <;> first | exact Commute.zero_left _ | exact Commute.zero_right _ |
      exact ((Commute.refl P).smul_left _).smul_right _
  · rw [he]
    intro htop
    have hm : (WithLp.toLp 2 (fun _ : Config X ↦ (1 : ℂ))) ∈
        groundSpace (diagonal fun σ ↦ (d σ : ℂ)) 0 := htop.symm ▸ Submodule.mem_top
    have hn : (d z : ℂ) ≠ ((0 : ℝ) : ℂ) := by exact_mod_cast hz.trans_ne hb.ne'
    exact one_ne_zero ((mem_groundSpace_diagonal_iff _ _ _).mp hm z hn)
  · rw [he, isGapped_diagonal_iff]
    constructor
    · rintro ⟨-, hh⟩
      simpa [hz, hb.ne'] using (hh z).resolve_left (hz.trans_ne hb.ne')
    · intro hδ
      refine ⟨⟨x, by simp [d]⟩, fun σ ↦ ?_⟩
      by_cases h : σ v = x v <;> simp [d, h, W, hδ]

/-- Any site's total width is attainable at that site, with arbitrary
spectator dimensions. -/
theorem admitsSpectralGap_incident (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (T : ι → Finset V)
    (v : V) [Nontrivial (X v)] (hw : ∀ i, 0 ≤ w i)
    (hb : 0 < ∑ i with v ∈ T i, w i) :
    AdmitsSpectralGap X T w (∑ i with v ∈ T i, w i) := by
  obtain ⟨Φ, hΦ, -, ht, hg⟩ := exists_gap_eq_incident X T v hw hb
  have hH := Interaction.isHermitian_hamiltonian (Φ := Φ)
    (fun i ↦ (IsSelfAdjoint.of_nonneg (hΦ i).1).isHermitian)
  refine ⟨hb, Φ, (fun i ↦ ((w i / 2 : ℝ) : ℂ)), 0, hH, fun i ↦ ?_,
    ((hg _).mpr le_rfl).spectralCut hH hb ht⟩
  simpa only [zero_add, sub_zero, Complex.coe_smul] using
    norm_sub_midpoint_le (H := Φ.term i) (hw i) (by simpa using (hΦ i).1) (hΦ i).2

/-- Optimality for any tree layout whose upper bound is met at a site. -/
theorem isGreatest_admitsSpectralGap_of_treeLayout (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (hw : ∀ i, 0 ≤ w i)
    (ht : HasTreeLayout T w b univ) (v : V) [Nontrivial (X v)]
    (hb : 0 < b) (he : ∑ i with v ∈ T i, w i = b) :
    IsGreatest {δ | AdmitsSpectralGap X T w δ} b := by
  refine ⟨?_, fun _ h ↦ AdmitsSpectralGap.le h hb.le ht⟩
  rw [← he]
  exact admitsSpectralGap_incident X T v hw (he.trans_gt hb)

/-- For interval hypergraphs the maximum incident width is *exact*.
It is attained by a commuting Hamiltonian and bounds the gap anywhere
in the spectrum of an arbitrary Hermitian sum. -/
theorem isGreatest_admitsSpectralGap_of_intervals {N : ℕ}
    (X : Fin N → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] {S : ι → Finset (Fin N)}
    (hs : ∀ i, Set.OrdConnected (S i : Set (Fin N))) (hw : ∀ i, 0 ≤ w i)
    (v : Fin N) [Nontrivial (X v)] (hb : 0 < ∑ i with v ∈ S i, w i)
    (hv : ∀ u, ∑ i with u ∈ S i, w i ≤ ∑ i with v ∈ S i, w i) :
    IsGreatest {δ | AdmitsSpectralGap X S w δ} (∑ i with v ∈ S i, w i) :=
  isGreatest_admitsSpectralGap_of_treeLayout X hw (.of_intervals hs hw hv) v hb rfl

end ManyBody
