/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.RegionStrongSubadditivity

/-!
# Entropy accounting for independent insertions

Keep two regions and reconstruct arbitrarily many missing pieces. Each
channel sees only its own shoulder. The entropy cost is a sum of ordinary
mutual informations less the total correlation of the missing pieces.
An extra purifying register can be kept with the second input.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.TorusCover

/-- Read S and adjoin B. -/
structure Piece (V : Type*) where
  S : Finset V
  B : Finset V
  separate : Disjoint S B

variable {V : Type*} [DecidableEq V]

/-- The support of the output of this insertion. -/
def Piece.support (i : Piece V) := i.S ∪ i.B

/-- The union of all sites to be inserted. -/
def missing (l : List (Piece V)) : Finset V := l.foldr (fun i R ↦ i.B ∪ R) ∅

/-- A product input on A and C and disjoint channels filling its complement. -/
structure Split [Fintype V] (A C : Finset V) (l : List (Piece V)) : Prop where
  kept : Disjoint A C
  partition : missing l = (A ∪ C)ᶜ
  shoulders : ∀ i ∈ l, i.S ⊆ A ∪ C
  independent : l.Pairwise (fun i j ↦ Disjoint i.support j.support)

private theorem disjoint_missing {i : Piece V} {l : List (Piece V)}
    (h : ∀ j ∈ l, Disjoint i.support j.support) : Disjoint i.B (missing l) := by
  induction l with
  | nil => exact disjoint_bot_right
  | cons j l ih =>
    apply Finset.disjoint_union_right.mpr
    exact ⟨(h j List.mem_cons_self).mono Finset.subset_union_right Finset.subset_union_right,
      ih fun k hk ↦ h k (List.mem_cons_of_mem _ hk)⟩

variable [Fintype V] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Ω : EuclideanSpace ℂ (Config X)} {A C : Finset V} {l : List (Piece V)}

private theorem entropy_missing_le (hΩ : ‖Ω‖ = 1)
    (hp : l.Pairwise (fun i j ↦ Disjoint i.support j.support)) :
    regionEntropy Ω (missing l) ≤ (l.map fun i ↦ regionEntropy Ω i.B).sum := by
  induction l with
  | nil => exact le_of_eq (regionEntropy_empty X Ω hΩ)
  | cons i l ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp hp
    rw [List.map_cons, List.sum_cons]
    exact (regionEntropy_union_le X Ω hΩ i.B (missing l) (disjoint_missing h)).trans
      (add_le_add le_rfl (ih ht))

/-- The two input entropies plus the conditional entropy of each insertion. -/
noncomputable def recoveryCost (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (l : List (Piece V)) : ℝ :=
  regionEntropy Ω A + regionEntropy Ω C +
    (l.map fun i ↦ regionEntropy Ω i.support - regionEntropy Ω i.S).sum

/-- Ordinary mutual informations, one per piece and one between the kept inputs. -/
noncomputable def informationCost (Ω : EuclideanSpace ℂ (Config X)) (A C : Finset V)
    (l : List (Piece V)) : ℝ :=
  regionMutualInformation Ω A C +
    (l.map fun i ↦ regionMutualInformation Ω i.B i.supportᶜ).sum

private theorem insertion_information (Ω : EuclideanSpace ℂ (Config X)) (i : Piece V) :
    regionMutualInformation Ω i.B i.supportᶜ =
      regionEntropy Ω i.B + (regionEntropy Ω i.support - regionEntropy Ω i.S) := by
  have he : i.B ∪ i.supportᶜ = i.Sᶜ := by
    ext v
    simp only [Piece.support, Finset.mem_union, Finset.mem_compl]
    have hd : v ∈ i.S → v ∉ i.B := fun hv ↦ Finset.disjoint_left.mp i.separate hv
    tauto
  rw [regionMutualInformation, he, regionEntropy_compl X, regionEntropy_compl X]
  ring

theorem Split.recoveryCost_eq (h : Split A C l) (Ω : EuclideanSpace ℂ (Config X)) :
    recoveryCost Ω A C l = informationCost Ω A C l -
      ((l.map fun i ↦ regionEntropy Ω i.B).sum - regionEntropy Ω (missing l)) := by
  unfold recoveryCost informationCost
  simp_rw [insertion_information Ω]
  rw [List.sum_map_add, h.partition, regionEntropy_compl X, regionMutualInformation]
  ring

theorem Split.recoveryCost_le (h : Split A C l) (hΩ : ‖Ω‖ = 1) :
    recoveryCost Ω A C l ≤ informationCost Ω A C l := by
  rw [h.recoveryCost_eq]
  exact sub_le_self _ (sub_nonneg.mpr (entropy_missing_le hΩ h.independent))

end TNLean.PEPS.TorusCover
