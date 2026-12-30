/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Join
public import QICLean.ManyBody.Dynamics.LocalInteractionOperations

/-!
# Spectral gaps from weighted tree layouts

Place the sites at nodes of a binary tree. At each node count each
interaction whose spanning subtree passes through that node, with
its own width as weight. Any layout bounds *every* spectral gap by
its maximum load, independently of degeneracy. A path layout gives
the maximum weighted interval depth in any ordering of the sites.

This is a project result for arbitrary finite interactions.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [DecidableEq V] [Fintype ι]
  {T : ι → Finset V} {w : ι → ℝ} {D S U : Finset V} {b : ℝ}

/-- The terms whose connecting subtree passes through a node with
child subtrees `D` and `S` and full subtree `U`. Any sites of `U` in
neither child are assigned to this node itself. -/
def nodeTerms (T : ι → Finset V) (D S U : Finset V) : Finset ι :=
  univ.filter fun i ↦ ¬T i ⊆ D ∧ ¬T i ⊆ S ∧ ¬Disjoint (T i) U

theorem mem_nodeTerms {i : ι} :
    i ∈ nodeTerms T D S U ↔ ¬T i ⊆ D ∧ ¬T i ⊆ S ∧ ¬Disjoint (T i) U := by
  simp [nodeTerms]

/-- A binary tree layout of the sites of a region with load at most `b`
at every node, including its leaves. The empty subtree is allowed. -/
inductive HasTreeLayout (T : ι → Finset V) (w : ι → ℝ) (b : ℝ) : Finset V → Prop
  | empty : HasTreeLayout T w b ∅
  | merge {D S U : Finset V} (left : HasTreeLayout T w b D) (right : HasTreeLayout T w b S)
      (hd : Disjoint D S) (hU : D ∪ S ⊆ U)
      (cost : ∑ i ∈ nodeTerms T D S U, w i ≤ b) : HasTreeLayout T w b U

/-- A path step placing any new group of sites above a single child. -/
theorem HasTreeLayout.extend (hD : HasTreeLayout T w b D) (hU : D ⊆ U)
    (cost : ∑ i ∈ nodeTerms T D ∅ U, w i ≤ b) :
    HasTreeLayout T w b U :=
  hD.merge .empty (by simp) (by simpa using hU) cost

variable [Fintype V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Φ : Interaction X T} {E δ : ℝ}

namespace Interaction

/-- Deleting the terms at a node leaves three independent regions.
The error is one-sided and only charges the node load once. -/
theorem exists_decoupled_of_nodeTerms (h₀ : ∀ i, 0 ≤ Φ.term i)
    (hw : ∀ i, Φ.term i ≤ w i • 1) (D S U : Finset V) :
    ∃ A B C : Matrix (Config X) (Config X) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧
      A ∈ supportedOperators X D ∧ B ∈ supportedOperators X S ∧
      C ∈ supportedOperators X Uᶜ ∧
      A + B + C ≤ Φ.hamiltonian ∧
      Φ.hamiltonian ≤ A + B + C + (∑ i ∈ nodeTerms T D S U, w i) • 1 := by
  let L := univ.filter (fun i ↦ T i ⊆ D)
  let R := univ.filter (fun i ↦ ¬T i ⊆ D ∧ T i ⊆ S)
  let O := univ.filter (fun i ↦ ¬T i ⊆ D ∧ ¬T i ⊆ S ∧ Disjoint (T i) U)
  have hh (I : Finset ι) : (Φ.partialHamiltonian I).IsHermitian :=
    (IsSelfAdjoint.of_nonneg (sum_nonneg fun i _ ↦ h₀ i)).isHermitian
  refine ⟨Φ.partialHamiltonian L, Φ.partialHamiltonian R, Φ.partialHamiltonian O,
    hh _, hh _, hh _, Φ.partialHamiltonian_mem (fun i hi ↦ (mem_filter.mp hi).2),
    Φ.partialHamiltonian_mem (fun i hi ↦ (mem_filter.mp hi).2.2),
    Φ.partialHamiltonian_mem (fun i hi ↦
      subset_compl_iff_disjoint_right.mpr (mem_filter.mp hi).2.2.2), ?_⟩
  have he : Φ.partialHamiltonian L + Φ.partialHamiltonian R + Φ.partialHamiltonian O +
      Φ.partialHamiltonian (nodeTerms T D S U) = Φ.hamiltonian := by
    unfold LocalInteraction.partialHamiltonian LocalInteraction.hamiltonian
    simp only [L, R, O, nodeTerms, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h₁ : T i ⊆ D
    · simp [h₁]
    by_cases h₂ : T i ⊆ S
    · simp [h₁, h₂]
    by_cases h₃ : Disjoint (T i) U <;> simp [h₁, h₂, h₃]
  rw [← he]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ ↦ h₀ i), ?_⟩
  rw [sum_smul]
  exact add_le_add_right (sum_le_sum fun i _ ↦ hw i) _

/-- If the gap exceeded the layout width, each subtree, including
the entire system, would be invisible to the cutoff. -/
theorem isFreeCut_of_treeLayout {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut E δ) (hb : b < δ) (hb₀ : 0 ≤ b)
    (h₀ : ∀ i, 0 ≤ Φ.term i) (hw : ∀ i, Φ.term i ≤ w i • 1)
    (ht : HasTreeLayout T w b U) : IsFreeCut Φ.hamiltonian E b U := by
  obtain ⟨i, -⟩ := h.below
  have : Nonempty (Config X) := ⟨i⟩
  induction ht with
  | empty => exact IsFreeCut.empty h hb hb₀
  | @merge D S U _ _ hd hU cost ih₁ ih₂ =>
    obtain ⟨A, B, C, ha, hb', hc, hA, hB, hC, hl, hu⟩ :=
      exists_decoupled_of_nodeTerms h₀ hw D S U
    exact ih₁.merge ih₂ h hb hd hU ha hb' hc hA hB hC hl
      (hu.trans (add_le_add_right (smul_le_smul_of_nonneg_right cost zero_le_one) _))

/-- Every spectral gap is bounded by the maximum load of any layout. -/
theorem spectralCut_le_of_treeLayout {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut E δ) (hb₀ : 0 ≤ b)
    (h₀ : ∀ i, 0 ≤ Φ.term i) (hw : ∀ i, Φ.term i ≤ w i • 1)
    (ht : HasTreeLayout T w b univ) : δ ≤ b := by
  obtain ⟨i, -⟩ := h.below
  have : Nonempty (Config X) := ⟨i⟩
  exact le_of_not_gt fun hb ↦ IsFreeCut.not_univ h hb₀
    (isFreeCut_of_treeLayout h hb hb₀ h₀ hw ht)

/-- The ground gap version, requiring an actual excited level. -/
theorem gap_le_of_treeLayout (hg : IsGapped Φ.hamiltonian E δ)
    (hne : groundSpace Φ.hamiltonian E ≠ ⊤) (hb₀ : 0 ≤ b)
    (h₀ : ∀ i, 0 ≤ Φ.term i) (hw : ∀ i, Φ.term i ≤ w i • 1)
    (ht : HasTreeLayout T w b univ) : δ ≤ b := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact hδ.trans hb₀
  have hh := isHermitian_hamiltonian (Φ := Φ)
    (fun i ↦ (IsSelfAdjoint.of_nonneg (h₀ i)).isHermitian)
  exact spectralCut_le_of_treeLayout (hg.spectralCut hh hδ hne) hb₀ h₀ hw ht

end Interaction

end ManyBody
