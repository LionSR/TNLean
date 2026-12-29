/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Tree
public import TNLean.MPS.ParentHamiltonian.Gap.Centering

/-!
# Width of an interval ordering

For intervals on a line the largest sum of incident widths is an
upper bound on every gap, with no factor depending on range, rank,
local dimension, system size or ground degeneracy. For arbitrary
supports replace each by its interval hull in any chosen ordering.
These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix.IsHermitian

variable {m : Type*} [Fintype m] [DecidableEq m] {H K : Matrix m m ℂ}
  {E δ : ℝ}

/-- A scalar shift translates the cutoff and preserves the gap. -/
theorem SpectralCut.shift {hH : H.IsHermitian} (h : hH.SpectralCut E δ)
    (hK : K.IsHermitian) {r : ℝ} (he : K = H + r • 1) :
    hK.SpectralCut (E + r) δ := by
  have hk : H ≤ K + (-r) • 1 := by rw [he, add_assoc, ← add_smul]; simp
  have hr (i) : hK.eigenvalues i = hH.eigenvalues i + r :=
    (hK.eigenvalues_le_add hH he.le i).antisymm (by linarith [hH.eigenvalues_le_add hK hk i])
  obtain ⟨i, hi⟩ := h.below
  obtain ⟨j, hj⟩ := h.above
  refine ⟨⟨i, by rw [hr]; linarith⟩, ⟨j, by rw [hr]; linarith⟩, fun k h' ↦ ?_⟩
  linarith [hr k, h.separated k (by linarith [hr k])]

end Matrix.IsHermitian

namespace ManyBody

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {T : ι → Finset V} {w : ι → ℝ} {b E δ : ℝ}

/-- A tree width bound only requires the sum to be Hermitian.
Each term is centred independently, with any complex scalar. -/
theorem Interaction.spectralCut_le_of_centered_treeLayout
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Φ : Interaction X T}
    {hH : Φ.hamiltonian.IsHermitian} (h : hH.SpectralCut E δ) (hb : 0 ≤ b)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i)
    (ht : HasTreeLayout T w b univ) : δ ≤ b := by
  obtain ⟨Ψ, r, he, hΨ⟩ := Φ.exists_nonneg_of_centered_norm hH c
  have hh := isHermitian_hamiltonian (Φ := Ψ)
    (fun i ↦ (IsSelfAdjoint.of_nonneg (hΨ i).1).isHermitian)
  exact spectralCut_le_of_treeLayout (h.shift hh he) hb (fun i ↦ (hΨ i).1)
    (fun i ↦ (hΨ i).2.trans (smul_le_smul_of_nonneg_right (hw i) zero_le_one)) ht

omit [Fintype V] [DecidableEq V] in
/-- The terms whose closed interval of positions contains `j`. -/
def positionTerms {N : ℕ} (T : ι → Finset V) (f : V → Fin N) (j : Fin N) : Finset ι :=
  univ.filter fun i ↦ (∃ u ∈ T i, f u ≤ j) ∧ ∃ v ∈ T i, j ≤ f v

omit [Fintype V] [DecidableEq V] in
theorem mem_positionTerms {N : ℕ} {f : V → Fin N} {j : Fin N} {i : ι} :
    i ∈ positionTerms T f j ↔ (∃ u ∈ T i, f u ≤ j) ∧ ∃ v ∈ T i, j ≤ f v := by
  simp [positionTerms]

/-- A sufficient condition in terms of the loads on the interval hulls
of the supports. Any number of sites can have the same position. -/
theorem HasTreeLayout.of_positions {N : ℕ} (f : V → Fin N)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ j, ∑ i ∈ positionTerms T f j, w i ≤ b) :
    HasTreeLayout T w b univ := by
  let P (n : ℕ) := univ.filter fun v ↦ (f v).val < n
  have hP (n : ℕ) (hn : n ≤ N) : HasTreeLayout T w b (P n) := by
    induction n with
    | zero => simpa [P] using (HasTreeLayout.empty (T := T) (w := w) (b := b))
    | succ n ih =>
      let j : Fin N := ⟨n, hn⟩
      refine (ih (by omega)).extend (fun x hx ↦ mem_filter.mpr
        ⟨mem_univ x, Nat.lt_succ_of_lt (mem_filter.mp hx).2⟩) ?_
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ hw i) (h j)
      intro i hi
      obtain ⟨hl, -, hr⟩ := mem_nodeTerms.mp hi
      obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.mp hr
      obtain ⟨v, hv, hv'⟩ := not_subset.mp hl
      simp only [P, mem_filter, mem_univ, true_and, Nat.lt_succ_iff, not_lt] at hu' hv'
      exact mem_positionTerms.mpr ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩
  have he : P N = univ := by ext v; simp [P]
  exact he ▸ hP N le_rfl

variable {N : ℕ} {S : ι → Finset (Fin N)}

/-- For interval supports the load of the natural ordering is
exactly the sum of the incident term widths. -/
theorem HasTreeLayout.of_intervals
    (hs : ∀ i, Set.OrdConnected (S i : Set (Fin N))) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ v, ∑ i with v ∈ S i, w i ≤ b) :
    HasTreeLayout S w b univ := by
  refine of_positions id hw fun v ↦ le_trans
    (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ hw i) (h v)
  intro i hi
  obtain ⟨⟨u, hu, hu'⟩, x, hx, hx'⟩ := mem_positionTerms.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (hs i).out hu hx ⟨hu', hx'⟩⟩

/-- Sharp upper bound for interval interactions, at every spectral cut. -/
theorem Interaction.spectralCut_le_of_intervals {X : Fin N → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {Φ : Interaction X S}
    {hH : Φ.hamiltonian.IsHermitian} (h : hH.SpectralCut E δ) (hb : 0 ≤ b)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i)
    (hs : ∀ i, Set.OrdConnected (S i : Set (Fin N))) (hle : ∀ v, ∑ i with v ∈ S i, w i ≤ b) :
    δ ≤ b :=
  spectralCut_le_of_centered_treeLayout h hb hw
    (.of_intervals hs (fun i ↦ le_trans (by positivity) (hw i)) hle)

end ManyBody
