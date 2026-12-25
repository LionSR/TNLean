/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Sites.ThreeRegion.Cut

/-!
# Nearest-neighbour edges at two cuts of a finite chain

The cuts are immediately after sites u and v, with u < v. The three regions are
[0,u+1), [u+1,v+1), and the complement of their union. A valid edge r acts on
[r,r+2), and the condition r+1 < L makes both sites actual chain sites.

This is the elementary support classification needed for ALVV,
arXiv:1602.08828v2, `eq:H-mid-cut` and `item:small-sr` (local source lines 806–831),
and the algebraic step in `prop:Cheby-AGSP-eff` (lines 1324–1332). The convention
here agrees with the explicitly named cuts (i1,i1+1) and (i2,i2+1).
Adjacent cuts are allowed; their crossing supports share the middle site.

## Bond operators at two cuts

A family of operators supported on the bonds of a finite chain admits one
collection of three regional families and two crossing factors. Every
ordinary bond operator is the sum of its three regional terms. The same
crossing factors satisfy the tensor identities and the rank bound q².
All choices depend only on the operator family and the cuts.

This statement concerns the literal bond family, with one label for each
edge. The grouped window operators, their coefficient counts, cut movement
and matrix product operator construction are separate assertions.

### References

Supporting locality algebra for ALVV, arXiv:1602.08828v2,
`eq:H-mid-cut`, lines 810–821, and `prop:Cheby-AGSP-eff`, lines 1324–1332.

## Two windows with independently supported bulk operators

`IsTwoWindowFamily` records the supports of the two windows of nearest-neighbour
terms and of the three bulk operators. When the windows touch, the middle bulk
support is a singleton. `IsThreeCutForm` records regional forms of a family with
two crossing terms, in the coordinates of three regions.

### References

ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821, and
Proposition 5.7 (`prop:Cheby-AGSP-eff`), lines 1324–1332.
-/

@[expose] public section

section

open ManyBody (interval interval_mono mem_interval)

namespace TNLean.MPS.AreaLaw

/-- Nearest-neighbour supports at cuts immediately following u and v.
The edge indexed by r has interval support [r,r+2).
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut` and `item:small-sr`, lines 806–831. -/
theorem interval_edge_classification_of_lt
    {L u v : ℕ} (huv : u < v) (hv : v + 1 < L) :
    interval L u (u + 2) ⊆
        interval L 0 (u + 1) ∪ interval L (u + 1) (v + 1) ∧
      interval L u (u + 2) ∩ interval L 0 (u + 1) =
        {⟨u, by omega⟩} ∧
      Disjoint (interval L v (v + 2)) (interval L 0 (u + 1)) ∧
      interval L v (v + 2) ∩ interval L (u + 1) (v + 1) =
        {⟨v, by omega⟩} ∧
      ∀ r : ℕ, r + 1 < L → r ≠ u → r ≠ v →
        interval L r (r + 2) ⊆ interval L 0 (u + 1) ∨
        interval L r (r + 2) ⊆ interval L (u + 1) (v + 1) ∨
        interval L r (r + 2) ⊆
          (interval L 0 (u + 1) ∪ interval L (u + 1) (v + 1))ᶜ := by
  classical
  have hUnion (x : Fin L) :
      x ∈ interval L 0 (u + 1) ∪ interval L (u + 1) (v + 1) ↔
        x.val < v + 1 := by
    simp only [Finset.mem_union, mem_interval]
    omega
  have hOutside (x : Fin L) :
      x ∈ (interval L 0 (u + 1) ∪ interval L (u + 1) (v + 1))ᶜ ↔
        v + 1 ≤ x.val := by
    rw [Finset.mem_compl, hUnion]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply (hUnion x).mpr
    have hx' := mem_interval.mp hx
    omega
  · ext x
    simp only [Finset.mem_inter, mem_interval, Finset.mem_singleton, Fin.ext_iff]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have hxr := mem_interval.mp hx
    have hxl := mem_interval.mp hx'
    omega
  · ext x
    simp only [Finset.mem_inter, mem_interval, Finset.mem_singleton, Fin.ext_iff]
    omega
  · intro r _hr hru hrv
    by_cases hleft : r < u
    · left
      exact interval_mono (Nat.zero_le r) (by omega)
    · by_cases hmiddle : r < v
      · right
        left
        exact interval_mono (by omega) (by omega)
      · right
        right
        intro x hx
        apply (hOutside x).mpr
        have hx' := mem_interval.mp hx
        omega

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open Matrix
open scoped Kronecker

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- The sum of three operators acting on the regions `T`, `(T ∪ E) \ T` and the complement of
`T ∪ E`, in the three-region coordinates. ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`,
lines 810–821. -/
abbrev regionalSum {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (T E : Finset V)
    (B : Matrix (T → Fin q) (T → Fin q) ℂ)
    (C : Matrix (↥((T ∪ E) \ T) → Fin q) (↥((T ∪ E) \ T) → Fin q) ℂ)
    (D : Matrix ({x // x ∉ T ∪ E} → Fin q) ({x // x ∉ T ∪ E} → Fin q) ℂ) :
    Matrix (((T → Fin q) × (↥((T ∪ E) \ T) → Fin q)) × ({x // x ∉ T ∪ E} → Fin q))
      (((T → Fin q) × (↥((T ∪ E) \ T) → Fin q)) × ({x // x ∉ T ∪ E} → Fin q)) ℂ :=
  (B ⊗ₖ (1 : Matrix (↥((T ∪ E) \ T) → Fin q) (↥((T ∪ E) \ T) → Fin q) ℂ)) ⊗ₖ
      (1 : Matrix ({x // x ∉ T ∪ E} → Fin q) ({x // x ∉ T ∪ E} → Fin q) ℂ) +
    ((1 : Matrix (T → Fin q) (T → Fin q) ℂ) ⊗ₖ C) ⊗ₖ
      (1 : Matrix ({x // x ∉ T ∪ E} → Fin q) ({x // x ∉ T ∪ E} → Fin q) ℂ) +
    (1 : Matrix ((T → Fin q) × (↥((T ∪ E) \ T) → Fin q))
      ((T → Fin q) × (↥((T ∪ E) \ T) → Fin q)) ℂ) ⊗ₖ D

/-- The regional form of a family `F` of operators in the three-region coordinates of `T`, of the
middle region `(T ∪ E) \ T` and of the complement of `T ∪ E`, with two crossing terms `F u` and
`F v`. Every other term is a sum of three regional operators; `F u` acts on the first two regions
and `F v` on the last two, with crossing factors of operator Schmidt rank at most `q ^ 2`.
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821, and `prop:Cheby-AGSP-eff`,
lines 1324–1332. -/
structure IsThreeCutForm {V α : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (T E : Finset V)
    (F : α → Matrix (V → Fin q) (V → Fin q) ℂ) (u v : α)
    (HL : α → Matrix (T → Fin q) (T → Fin q) ℂ)
    (HM : α → Matrix (↥((T ∪ E) \ T) → Fin q) (↥((T ∪ E) \ T) → Fin q) ℂ)
    (HR : α → Matrix ({x // x ∉ T ∪ E} → Fin q) ({x // x ∉ T ∪ E} → Fin q) ℂ)
    (UL : Matrix ((T → Fin q) × (↥((T ∪ E) \ T) → Fin q))
      ((T → Fin q) × (↥((T ∪ E) \ T) → Fin q)) ℂ)
    (VR : Matrix ((↥((T ∪ E) \ T) → Fin q) × ({x // x ∉ T ∪ E} → Fin q))
      ((↥((T ∪ E) \ T) → Fin q) × ({x // x ∉ T ∪ E} → Fin q)) ℂ) : Prop where
  /-- Every term other than the two crossing terms is a sum of regional operators. -/
  ordinary : ∀ r, r ≠ u → r ≠ v →
    (F r).submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm =
      regionalSum T E (HL r) (HM r) (HR r)
  /-- The first crossing term acts on the first two regions. -/
  left : (F u).submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm
      (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm =
    UL ⊗ₖ (1 : Matrix ({x // x ∉ T ∪ E} → Fin q) ({x // x ∉ T ∪ E} → Fin q) ℂ)
  /-- The second crossing term acts on the last two regions. -/
  right : (F v).submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm
      (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm =
    ((1 : Matrix (T → Fin q) (T → Fin q) ℂ) ⊗ₖ VR).reindex
      (Equiv.prodAssoc (T → Fin q) (↥((T ∪ E) \ T) → Fin q) ({x // x ∉ T ∪ E} → Fin q)).symm
      (Equiv.prodAssoc (T → Fin q) (↥((T ∪ E) \ T) → Fin q) ({x // x ∉ T ∪ E} → Fin q)).symm
  /-- The first crossing factor has operator Schmidt rank at most `q ^ 2`. -/
  rank_left : operatorSchmidtRank UL ≤ q ^ 2
  /-- The second crossing factor has operator Schmidt rank at most `q ^ 2`. -/
  rank_right : operatorSchmidtRank VR ≤ q ^ 2

/-- Regional operators for the ordinary terms and the two crossing bonds at the cuts after the
sites `u < v` give a regional form of the whole family.
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821. -/
theorem exists_isThreeCutForm_of_crossing_bonds {L q u v : ℕ} (huv : u < v) (hv : v + 1 < L)
    {α : Type*} {F : α → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} {x y : α}
    (hx : F x ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L u (u + 2) : Finset (Fin L)))
    (hy : F y ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L v (v + 2) : Finset (Fin L))) :
    let T := interval L 0 (u + 1)
    let E := interval L (u + 1) (v + 1)
    ∃ UL VR, ∀ HL HM HR,
      (∀ r, r ≠ x → r ≠ y →
        (F r).submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm
            (ManyBody.threeCutEquiv (fun _ ↦ Fin q) Finset.subset_union_left).symm =
          regionalSum T E (HL r) (HM r) (HR r)) →
      IsThreeCutForm T E F x y HL HM HR UL VR := by
  intro T E
  obtain ⟨huD, huT, hvD, hvE, -⟩ := interval_edge_classification_of_lt (L := L) huv hv
  obtain ⟨UL, hUL, hrUL⟩ :=
    ManyBody.exists_reindex_threeCutEquiv_eq_kronecker_one_operatorSchmidtRank_le
      Finset.subset_union_left huD hx
  obtain ⟨VR, hVR, hrVR⟩ :=
    ManyBody.exists_reindex_threeCutEquiv_eq_reindex_one_kronecker_operatorSchmidtRank_le
      (Finset.subset_union_left : T ⊆ T ∪ E) hvD hy
  have hvM : interval L v (v + 2) ∩ ((T ∪ E) \ T) = {⟨v, by omega⟩} := by
    rw [Finset.union_sdiff_cancel_left (ManyBody.disjoint_interval_interval (L := L) 0 _ _)]
    exact hvE
  exact ⟨UL, VR, fun HL HM HR h ↦ ⟨h, hUL, hVR,
    by simpa only [T, huT, Finset.card_singleton, Nat.mul_one] using hrUL,
    by simpa only [hvM, Finset.card_singleton, Nat.mul_one] using hrVR⟩⟩

/-- Actual two crossing factors and three regional families of the terms of a
nearest-neighbour bond interaction, all in one three-region partition.
Supporting locality algebra for ALVV, arXiv:1602.08828v2, eq:H-mid-cut,
lines 810–821, and prop:Cheby-AGSP-eff, lines 1324–1332. -/
theorem exists_threeCut_edge_factors
    {L q : ℕ} (H : ManyBody.BondInteraction L q) (u v : Fin (L - 1)) (huv : u.val < v.val) :
    ∃ HL HM HR UL VR, IsThreeCutForm (interval L 0 (u.val + 1))
      (interval L (u.val + 1) (v.val + 1)) H.term u v HL HM HR UL VR := by
  have hv : v.val + 1 < L := by omega
  obtain ⟨UL, VR, hform⟩ := exists_isThreeCutForm_of_crossing_bonds huv hv (H.mem u) (H.mem v)
  let T := interval L 0 (u.val + 1)
  let E := interval L (u.val + 1) (v.val + 1)
  have hAB : T ⊆ T ∪ E := Finset.subset_union_left
  have hTE : Disjoint T E := ManyBody.disjoint_interval_interval (L := L) 0 _ _
  have hlocal : ∀ r : Fin (L - 1), ∃ B C D, r ≠ u → r ≠ v →
      (H.term r).submatrix (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm
          (ManyBody.threeCutEquiv (fun _ ↦ Fin q) hAB).symm =
        regionalSum T E B C D := by
    intro r
    by_cases hru : r = u
    · exact ⟨0, 0, 0, by simp [hru]⟩
    by_cases hrv : r = v
    · exact ⟨0, 0, 0, by simp [hrv]⟩
    rcases (interval_edge_classification_of_lt (L := L) huv hv).2.2.2.2 r.val (by omega)
      (fun h ↦ hru (Fin.ext h)) (fun h ↦ hrv (Fin.ext h)) with hrT | hrE | hrU
    · obtain ⟨B, hB⟩ :=
        ManyBody.exists_reindex_threeCutEquiv_eq_kronecker_one_kronecker_one hAB hrT (H.mem r)
      exact ⟨B, 0, 0, fun _ _ ↦ by simpa [regionalSum] using hB⟩
    · obtain ⟨C, hC⟩ :=
        ManyBody.exists_reindex_threeCutEquiv_eq_one_kronecker_kronecker_one hAB
          (hrE.trans (Finset.union_sdiff_cancel_left hTE).ge) (H.mem r)
      exact ⟨0, C, 0, fun _ _ ↦ by simpa [regionalSum] using hC⟩
    · obtain ⟨D, hD⟩ :=
        ManyBody.exists_reindex_threeCutEquiv_eq_one_kronecker hAB hrU (H.mem r)
      exact ⟨0, 0, D, fun _ _ ↦ by simpa [regionalSum] using hD⟩
  choose HL HM HR hlocal using hlocal
  exact ⟨HL, HM, HR, UL, VR, hform HL HM HR hlocal⟩

/-- The labels of a two-window family: `2 * ℓ` terms in each window and three bulk operators.
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821. -/
abbrev TwoWindowLabel (ℓ : ℕ) : Type := (Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3

/-- A two-window family on a chain of `L` sites: the terms of the windows act on the bonds
`[a + r, a + r + 2)` and `[b + r, b + r + 2)`, and the three bulk operators act on `[0, a + 1)`,
`[a + 2 * ℓ, b + 1)` and `[b + 2 * ℓ, L)`. The bulk operators are supplied independently.
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821. -/
structure IsTwoWindowFamily {L q ℓ : ℕ} (a b : ℕ)
    (F : TwoWindowLabel ℓ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) : Prop where
  /-- The terms of the left window. -/
  left : ∀ r, F (Sum.inl (Sum.inl r)) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
    (interval L (a + r.val) (a + r.val + 2) : Finset (Fin L))
  /-- The terms of the right window. -/
  right : ∀ r, F (Sum.inl (Sum.inr r)) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
    (interval L (b + r.val) (b + r.val + 2) : Finset (Fin L))
  /-- The left bulk operator. -/
  leftBulk : F (Sum.inr 0) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
    (interval L 0 (a + 1) : Finset (Fin L))
  /-- The middle bulk operator. -/
  middleBulk : F (Sum.inr 1) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
    (interval L (a + 2 * ℓ) (b + 1) : Finset (Fin L))
  /-- The right bulk operator. -/
  rightBulk : F (Sum.inr 2) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
    (interval L (b + 2 * ℓ) L : Finset (Fin L))

end TNLean.MPS.AreaLaw
end

end
