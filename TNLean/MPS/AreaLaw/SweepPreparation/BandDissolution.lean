/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.Circuit.Party.Sheet.StackChange
import TNLean.Network.Party.SheetBoundedChanges

/-!
# One corrected band dissolution on a chain

The sheets of the band operation satisfy the stated final ownership identities.
Eight primitive mutual-information estimates yield the eight actual circuit steps, with their
source and error bounds, in any surrounding stack of spectator sheets. This is a conditional
intermediate construction: deriving the information estimates from logarithmic separation and
assembling the full sweep are separate results.

Integer-ended bands are half-open. The exchange window remains open, including at odd widths.
The main sheet is restored outside its original band, which passes to the right-hand party.
The auxiliary sheet is retained at its actual final owners.

**Local fix (half-open lattice bands):** The printed open integer-ended moves miss the site
`a - 3 * w`: it passes from C to A to B, but lies in neither final open band and would remain
at B. Half-open integer-ended bands restore C at that site. The open real exchange window is
unchanged. The retired auxiliary retains A on `[a - 3*w, a - 2*w)`, B on
`[a - 2*w, a - w)`, and C elsewhere; it is not an all-C copy. The distinguished physical
outputs belong to the main sheet, while the auxiliary registers retain their actual owners.
These corrections are documented in
`docs/paper-gaps/tnlean_one_dimensional_band_sweep_corrections.tex`.

Source: the one-dimensional note, Part II, `part2b_mps_protocol.tex`, `con:band`, lines 248–276;
the corrected endpoint convention in
`docs/paper-gaps/tnlean_one_dimensional_band_sweep_corrections.tex`.
The construction uses a particular adjacent main/auxiliary occurrence in a stack. It never
identifies auxiliary copies by their geometric centre: a repeated centre at a different stage
or side is a different stack occurrence, preserved among the spectators until activated.
-/

open ManyBody (interval mem_interval)

noncomputable section

open Matrix QuantumCircuit.Party
open ManyBody (Config regionMutualInformation)
open scoped InnerProductSpace

namespace TNLean.MPS.AreaLaw.OneBand

variable {L q : ℕ} {Party : Type}

/-- The initial main sheet, with its actual ownership outside the local band unchanged. -/
def main₀ (own : Fin L → Party) : Sheet (Fin L) Party := ⟨own⟩

/-- A fresh auxiliary copy held privately by the left-hand party. -/
def aux₀ (C : Party) : Sheet (Fin L) Party := ⟨fun _ ↦ C⟩

def aux₁ (B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (aux₀ C).changeOwner (interval L (a - 6 * w) (a - w)) B

def aux₂ (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (aux₁ B C a w).changeOwner (interval L (a - 5 * w) (a - 2 * w)) A

def aux₃ (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (aux₂ A B C a w).changeOwner (interval L (a - 4 * w) (a - 3 * w)) C

/-- The open exchange window, with no integer rounding or parity premise. -/
def exchangeRegion (L a w : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x ↦
    (a : ℝ) - 7 * w < x.val ∧ (x.val : ℝ) < a - (7 / 2 : ℝ) * w

variable [DecidableEq Party] in
/-- The set `T = Z ∩ Y` of the exchange of the main sheet with the third auxiliary sheet inside
the open window `Y`. -/
abbrev exchangeTSet (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Finset (Fin L) :=
  Sheet.exchangeEnv (main₀ own) (aux₃ A B C a w) C ∩ exchangeRegion L a w

variable [DecidableEq Party] in
/-- The set `E = Z ∖ Y` of the exchange of the main sheet with the third auxiliary sheet inside
the open window `Y`. -/
abbrev exchangeESet (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Finset (Fin L) :=
  Sheet.exchangeEnv (main₀ own) (aux₃ A B C a w) C \ exchangeRegion L a w

/-- The main sheet after the exchange inside the open window. -/
def main₄ (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  Sheet.swapIn (main₀ own) (aux₃ A B C a w) (exchangeRegion L a w)

/-- This sheet is retired immediately after the exchange; later events do not change it. -/
def aux₄ (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  Sheet.swapIn (aux₃ A B C a w) (main₀ own) (exchangeRegion L a w)

/-- Death of the C-owned band into A. Its information sheet is this after-death sheet. -/
def main₅ (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (main₄ own A B C a w).changeOwner (interval L (a - 4 * w) a) A

/-- Death of the A-owned band into B, again using the after-death environment. -/
def main₆ (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (main₅ own A B C a w).changeOwner (interval L (a - 5 * w) (a + w)) B

def main₇ (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (main₆ own A B C a w).changeOwner (interval L (a - 3 * w) a) C

def main₈ (own : Fin L → Party) (A B C : Party) (a w : ℕ) : Sheet (Fin L) Party :=
  (main₇ own A B C a w).changeOwner (interval L (a - 6 * w) (a - 3 * w)) C

/-- The actual nine sheet pairs. Only the selected auxiliary occurrence is modified. -/
def frames (own : Fin L → Party) (A B C : Party) (a w : ℕ) :
    ℕ → List (Sheet (Fin L) Party)
  | 0 => [main₀ own, aux₀ C]
  | 1 => [main₀ own, aux₁ B C a w]
  | 2 => [main₀ own, aux₂ A B C a w]
  | 3 => [main₀ own, aux₃ A B C a w]
  | 4 => [main₄ own A B C a w, aux₄ own A B C a w]
  | 5 => [main₅ own A B C a w, aux₄ own A B C a w]
  | 6 => [main₆ own A B C a w, aux₄ own A B C a w]
  | 7 => [main₇ own A B C a w, aux₄ own A B C a w]
  | _ => [main₈ own A B C a w, aux₄ own A B C a w]

def participants (A B C : Party) (j : Fin 8) : Set Party :=
  match j.val with
  | 0 => {C, B}
  | 1 => {B, A}
  | 2 => {A, C}
  | 3 => {C}
  | 4 => {C, A}
  | 5 => {A, B}
  | 6 => {B, C}
  | _ => {B, C}

/-! ## Exact geometric obligations, not additional hypotheses on the construction -/

/-- The auxiliary ownership function on its four assigned A/B intervals. -/
private theorem aux₃_owner_normal_form (A B C : Party) (a w : ℕ) (x : Fin L) :
    (aux₃ A B C a w).owner x =
      if x ∈ interval L (a - 6 * w) (a - 5 * w) then B
      else if x ∈ interval L (a - 5 * w) (a - 4 * w) then A
      else if x ∈ interval L (a - 3 * w) (a - 2 * w) then A
      else if x ∈ interval L (a - 2 * w) (a - w) then B else C := by
  classical
  simp only [aux₃, aux₂, aux₁, aux₀, Sheet.changeOwner, mem_interval]
  split_ifs <;> first | rfl | omega

/-- The open exchange window lies strictly below the surviving right auxiliary intervals. -/
private theorem exchangeRegion_subset_window (a w : ℕ) (hleft : 8 * w ≤ a) :
    exchangeRegion L a w ⊆ interval L (a - 7 * w) (a - 3 * w) := by
  intro x hx
  have hx' : (a : ℝ) - 7 * w < x.val ∧
      (x.val : ℝ) < a - (7 / 2 : ℝ) * w := by
    simpa only [exchangeRegion, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  have h7 : ((a - 7 * w : ℕ) : ℝ) = (a : ℝ) - 7 * w := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have h3 : ((a - 3 * w : ℕ) : ℝ) = (a : ℝ) - 3 * w := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hl : ((a - 7 * w : ℕ) : ℝ) ≤ x.val := by
    rw [h7]
    linarith [hx'.1]
  have hu : (x.val : ℝ) < ((a - 3 * w : ℕ) : ℝ) := by
    rw [h3]
    linarith [hx'.2]
  simp only [mem_interval]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- Both left auxiliary intervals are exchanged, including their half-open endpoints. -/
private theorem left_changes_subset_exchangeRegion (a w : ℕ) (hw : 1 ≤ w)
    (hleft : 8 * w ≤ a) :
    interval L (a - 6 * w) (a - 4 * w) ⊆ exchangeRegion L a w := by
  intro x hx
  have hx' := mem_interval.mp hx
  have h6 : ((a - 6 * w : ℕ) : ℝ) = (a : ℝ) - 6 * w := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have h4 : ((a - 4 * w : ℕ) : ℝ) = (a : ℝ) - 4 * w := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hl : ((a - 6 * w : ℕ) : ℝ) ≤ x.val := by exact_mod_cast hx'.1
  have hu : (x.val : ℝ) < ((a - 4 * w : ℕ) : ℝ) := by exact_mod_cast hx'.2
  rw [h6] at hl
  rw [h4] at hu
  simp only [exchangeRegion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> linarith only [hw0, hl, hu]

/-- Only the two left auxiliary intervals can change the main ownership in the exchange. -/
private theorem main₄_owner_normal_form (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C) (x : Fin L) :
    (main₄ own A B C a w).owner x =
      if x ∈ interval L (a - 6 * w) (a - 5 * w) then B
      else if x ∈ interval L (a - 5 * w) (a - 4 * w) then A else own x := by
  classical
  change (if x ∈ exchangeRegion L a w then
    (aux₃ A B C a w).owner x else own x) = _
  by_cases hxY : x ∈ exchangeRegion L a w
  · have hxwin := exchangeRegion_subset_window (L := L) a w hleft hxY
    have hown : own x = C := hC x (by
      simp only [mem_interval] at hxwin ⊢
      omega)
    have hrightA : x ∉ interval L (a - 3 * w) (a - 2 * w) := by
      simp only [mem_interval] at hxwin ⊢
      omega
    have hrightB : x ∉ interval L (a - 2 * w) (a - w) := by
      simp only [mem_interval] at hxwin ⊢
      omega
    rw [ite_eq_left hxY, aux₃_owner_normal_form]
    simp only [hrightA, hrightB, ite_false, hown]
  · have hnotLeft : x ∉ interval L (a - 6 * w) (a - 4 * w) := by
      intro hx
      exact hxY (left_changes_subset_exchangeRegion (L := L) a w hw hleft hx)
    have hleftB : x ∉ interval L (a - 6 * w) (a - 5 * w) := by
      simp only [mem_interval] at hnotLeft ⊢
      omega
    have hleftA : x ∉ interval L (a - 5 * w) (a - 4 * w) := by
      simp only [mem_interval] at hnotLeft ⊢
      omega
    simp only [hxY, hleftB, hleftA, ite_false]

/-- The main ownership identity, with no restriction on ownership away from the local window. -/
theorem main₈_eq_changeOwner (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C) :
    main₈ own A B C a w =
      (main₀ own).changeOwner (interval L a (a + w)) B := by
  classical
  ext x
  change (main₈ own A B C a w).owner x =
    if x ∈ interval L a (a + w) then B else own x
  simp only [main₈, main₇, main₆, main₅, Sheet.changeOwner]
  rw [main₄_owner_normal_form own A B C a w hw hleft hC]
  by_cases hxC : x ∈ interval L (a - 8 * w) a
  · have hown := hC x hxC
    rw [hown]
    simp only [mem_interval] at hxC ⊢
    split_ifs <;> first | rfl | omega
  · simp only [mem_interval] at hxC ⊢
    split_ifs <;> first | rfl | omega

/-- The retired auxiliary retains A and B registers, even after A loses its main band. -/
theorem aux₄_eq_raw (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C) :
    aux₄ own A B C a w = ⟨fun x ↦
      if x ∈ interval L (a - 3 * w) (a - 2 * w) then A
      else if x ∈ interval L (a - 2 * w) (a - w) then B else C⟩ := by
  classical
  ext x
  change (if x ∈ exchangeRegion L a w then own x else
    (aux₃ A B C a w).owner x) =
      if x ∈ interval L (a - 3 * w) (a - 2 * w) then A
      else if x ∈ interval L (a - 2 * w) (a - w) then B else C
  rw [aux₃_owner_normal_form]
  by_cases hxY : x ∈ exchangeRegion L a w
  · have hxwin := exchangeRegion_subset_window (L := L) a w hleft hxY
    have hown : own x = C := hC x (by
      simp only [mem_interval] at hxwin ⊢
      omega)
    rw [ite_eq_left hxY, hown]
    simp only [mem_interval] at hxwin ⊢
    split_ifs <;> first | rfl | omega
  · have hnotLeft : x ∉ interval L (a - 6 * w) (a - 4 * w) := by
      intro hx
      exact hxY (left_changes_subset_exchangeRegion (L := L) a w hw hleft hx)
    rw [ite_eq_right hxY]
    simp only [mem_interval] at hnotLeft ⊢
    split_ifs <;> first | rfl | omega

variable [DecidableEq Party]

/-- The information sets of the exchange. The common-C interval across the upper
boundary of Y belongs to neither information set. Source: Part II, lines 305–309. -/
theorem exchange_regions (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hAC : A ≠ C) (hBC : B ≠ C) (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C) :
    exchangeTSet own A B C a w =
        interval L (a - 6 * w) (a - 4 * w) ∧
      exchangeESet own A B C a w =
        interval L (a - 3 * w) (a - w) ∪ (main₀ own).birthEnv C := by
  classical
  have hY : exchangeRegion L a w ⊆ interval L (a - 7 * w) (a - 3 * w) :=
    exchangeRegion_subset_window a w hleft
  have hleftY : interval L (a - 6 * w) (a - 4 * w) ⊆ exchangeRegion L a w :=
    left_changes_subset_exchangeRegion a w hw hleft
  have hYowner : ∀ x ∈ exchangeRegion L a w, own x = C := by
    intro x hx
    have hxwin := hY hx
    exact hC x (by
      simp only [mem_interval] at hxwin ⊢
      omega)
  have hrightNotY : ∀ x ∈ interval L (a - 3 * w) (a - w),
      x ∉ exchangeRegion L a w := by
    intro x hx hxY
    have hxwin := hY hxY
    simp only [mem_interval] at hx hxwin
    omega
  have hZ : ∀ x, x ∈ Sheet.exchangeEnv (main₀ own) (aux₃ A B C a w) C ↔
      x ∈ interval L (a - 6 * w) (a - 4 * w) ∨
        x ∈ interval L (a - 3 * w) (a - w) ∨ own x ≠ C := by
    intro x
    rw [Sheet.mem_exchangeEnv]
    change ¬(own x = C ∧ (aux₃ A B C a w).owner x = C) ↔ _
    rw [aux₃_owner_normal_form]
    simp only [mem_interval]
    split_ifs
    · exact iff_of_true (fun h ↦ hBC h.2) (Or.inl (by omega))
    · exact iff_of_true (fun h ↦ hAC h.2) (Or.inl (by omega))
    · exact iff_of_true (fun h ↦ hAC h.2) (Or.inr (Or.inl (by omega)))
    · exact iff_of_true (fun h ↦ hBC h.2) (Or.inr (Or.inl (by omega)))
    · simp only [and_true]
      constructor
      · exact fun h ↦ Or.inr (Or.inr h)
      · rintro (h | h | h)
        · omega
        · omega
        · exact h
  constructor
  · ext x
    simp only [exchangeTSet, Finset.mem_inter]
    rw [hZ]
    constructor
    · rintro ⟨hx | hx | hx, hxY⟩
      · exact hx
      · exact (hrightNotY x hx hxY).elim
      · exact (hx (hYowner x hxY)).elim
    · intro hx
      exact ⟨Or.inl hx, hleftY hx⟩
  · ext x
    simp only [exchangeESet, Finset.mem_sdiff, Finset.mem_union]
    have hbirth : x ∈ (main₀ own).birthEnv C ↔ own x ≠ C := Sheet.mem_birthEnv _
    rw [hZ, hbirth]
    constructor
    · rintro ⟨hx | hx | hx, hxNotY⟩
      · exact (hxNotY (hleftY hx)).elim
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨Or.inr (Or.inl hx), hrightNotY x hx⟩
      · exact ⟨Or.inr (Or.inr hx), fun hxY ↦ hx (hYowner x hxY)⟩

/-! ## Reusing the existing primitive circuits and stack lifts -/

variable [Fintype Party]

/-- A birth on one sheet among spectator sheets, at information exponent twenty-four and
error exponent twelve. One-dimensional note, Lemma `lem:birth`, `part2b_mps_protocol.tex`,
lines 70–94. -/
theorem birth_liftOne (F : Sheet (Fin L) Party) (T : Finset (Fin L)) (P Q : Party)
    (hTP : ∀ x ∈ T, F.owner x = P)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hI : regionMutualInformation Ω T (F.birthEnv P) ≤ (L : ℝ) ^ (-24 : ℤ))
    (pre post : List (Sheet (Fin L) Party)) {W : Party → Type} [∀ p, Fintype (W p)]
    [∀ p, DecidableEq (W p)] (ξ : EuclideanSpace ℂ (Config W)) (hξ : ‖ξ‖ ≤ 1) :
    HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω) (pre ++ F :: post)
      (pre ++ F.changeOwner T Q :: post) ξ {P, Q} 1 1 1 ((L : ℝ) ^ (-12 : ℤ)) := by
  have hI' : regionMutualInformation Ω T (F.birthEnv P) ≤ (L : ℝ) ^ (-(2 * (12 : ℝ))) := by
    simpa only [show -(2 * (12 : ℝ)) = (-24 : ℝ) by norm_num, Real.rpow_neg_ofNat] using hI
  obtain ⟨_, _, v, hv, hu, hs, _, herr⟩ :=
    F.birth_bounded (Q := Q) hTP hΩ (Nat.cast_nonneg _) hI'
  exact hasSourceBoundedChange_liftOne pre post
    (Word.isBoundedChange_toOriginalCircuit hv hu hs le_rfl (by
      simpa only [Real.rpow_neg_ofNat] using herr))
    (Word.isSourceBounded_toOriginalCircuit v hv) (fun S ↦ S.norm_refVec_le hΩ.le) hξ

/-- The MI hypothesis is explicitly evaluated AFTER the death. -/
private theorem death_liftOne (F : Sheet (Fin L) Party) (T : Finset (Fin L)) (P Q : Party)
    (hTP : ∀ x ∈ T, F.owner x = P)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hI : regionMutualInformation Ω T
      ((F.changeOwner T Q).birthEnv Q) ≤ (L : ℝ) ^ (-24 : ℤ))
    (pre post : List (Sheet (Fin L) Party)) {W : Party → Type} [∀ p, Fintype (W p)]
    [∀ p, DecidableEq (W p)] (ξ : EuclideanSpace ℂ (Config W)) (hξ : ‖ξ‖ ≤ 1) :
    HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω) (pre ++ F :: post)
      (pre ++ F.changeOwner T Q :: post) ξ {Q, P} 1 1 1 ((L : ℝ) ^ (-12 : ℤ)) := by
  let G := F.changeOwner T Q
  have hback : G.changeOwner T P = F := by
    ext x
    change (if x ∈ T then P else if x ∈ T then Q else F.owner x) = F.owner x
    by_cases hx : x ∈ T
    · simpa only [hx, ↓reduceIte] using (hTP x hx).symm
    · simp only [hx, ↓reduceIte]
  have hGT : ∀ x ∈ T, G.owner x = Q := by
    intro x hx
    simp [G, Sheet.changeOwner, hx]
  have hI' : regionMutualInformation Ω T
      (G.birthEnv Q) ≤ (L : ℝ) ^ (-(2 * (12 : ℝ))) := by
    simpa only [show -(2 * (12 : ℝ)) = (-24 : ℝ) by norm_num, Real.rpow_neg_ofNat] using hI
  obtain ⟨_, _, M, hM, hu, _, hn, _, herr⟩ :=
    G.death_bounded (Q := P) hGT hΩ (Nat.cast_nonneg _) hI'
  have hc := Monomial.isBoundedChange_toOriginalCircuit hM hu hn le_rfl le_rfl
    (by simpa only [Real.rpow_neg_ofNat] using herr)
  have hop : HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω)
      (pre ++ G.changeOwner T P :: post) (pre ++ G :: post) ξ {Q, P} 1 1 1
      ((L : ℝ) ^ (-12 : ℤ)) :=
    hasSourceBoundedChange_liftOne pre post hc
      (Monomial.isSourceBounded_toOriginalCircuit M hM) (fun S ↦ S.norm_refVec_le hΩ.le) hξ
  simpa only [hback] using hop

/-- The exchange is an actual private original circuit, with no non-private gate. -/
private theorem exchange_circuit (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hI : regionMutualInformation Ω
      (exchangeTSet own A B C a w) (exchangeESet own A B C a w) ≤ (L : ℝ) ^ (-24 : ℤ)) :
    ∃ c : OriginalCircuit
        (fun p ↦ (main₀ own).system q p × (aux₃ A B C a w).system q p)
        (fun p ↦ (main₄ own A B C a w).system q p × (aux₄ own A B C a w).system q p),
      c.IsBoundedChange {C} 1 1 (4 * (L : ℝ) ^ (-12 : ℤ))
        (prodVec ((main₀ own).refVec Ω) ((aux₃ A B C a w).refVec Ω))
        (prodVec ((main₄ own A B C a w).refVec Ω) ((aux₄ own A B C a w).refVec Ω)) ∧
      c.IsSourceBounded 1 ∧ c.nonprivateCount = 0 := by
  have hI' : regionMutualInformation Ω
      (exchangeTSet own A B C a w) (exchangeESet own A B C a w) ≤
        (L : ℝ) ^ (-(2 * (12 : ℝ))) := by
    simpa only [show -(2 * (12 : ℝ)) = (-24 : ℝ) by norm_num, Real.rpow_neg_ofNat] using hI
  obtain ⟨_, _, _, c, hcA, _, hcS, _, herr⟩ :=
    Sheet.exchange_bounded (q := q) (main₀ own) (aux₃ A B C a w) (exchangeRegion L a w) C hΩ
      (Nat.cast_nonneg _) hI'
  have hw := (Sheet.isAllowed_renameWord (q := q) (main₀ own) (aux₃ A B C a w)
    (exchangeRegion L a w)).comp hcA
  have h0 : Word.sourceCount (PartyCircuit.comp (Sheet.renameWord (q := q) (main₀ own)
      (aux₃ A B C a w) (exchangeRegion L a w)) c) = 0 := by
    simp only [Word.sourceCount, Word.sources_comp, List.length_append] at hcS ⊢
    rw [hcS, zero_add]
    rfl
  with_reducible_and_instances
    refine ⟨_, Word.isBoundedChange_toOriginalCircuit_of_sourceCount_eq_zero hw h0 {C} 1 1
        (herr.trans_eq (by rw [← Real.rpow_intCast]; norm_num)),
      Word.isSourceBounded_toOriginalCircuit _ hw,
      Word.nonprivateCount_toOriginalCircuit_of_sourceCount_eq_zero _ hw h0⟩

/-- An INTERMEDIATE one-band construction from exactly the primitive information bounds.
It constructs every map; no circuit, output vector or evolving-state information bound is supplied.
The eventual source theorem must derive the eight estimates from logarithmic separation. -/
theorem circuits_of_primitive_information
    (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C)
    (hA : ∀ x ∈ interval L a (a + w), own x = A)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hI₀ : regionMutualInformation Ω
      (interval L (a - 6 * w) (a - w)) ((aux₀ C).birthEnv C) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₁ : regionMutualInformation Ω
      (interval L (a - 5 * w) (a - 2 * w)) ((aux₁ B C a w).birthEnv B) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₂ : regionMutualInformation Ω
      (interval L (a - 4 * w) (a - 3 * w)) ((aux₂ A B C a w).birthEnv A) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₃ : regionMutualInformation Ω
      (exchangeTSet own A B C a w) (exchangeESet own A B C a w) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₄ : regionMutualInformation Ω
      (interval L (a - 4 * w) a) ((main₅ own A B C a w).birthEnv A) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₅ : regionMutualInformation Ω
      (interval L (a - 5 * w) (a + w)) ((main₆ own A B C a w).birthEnv B) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₆ : regionMutualInformation Ω
      (interval L (a - 3 * w) a) ((main₆ own A B C a w).birthEnv B) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI₇ : regionMutualInformation Ω
      (interval L (a - 6 * w) (a - 3 * w))
      ((main₈ own A B C a w).birthEnv C) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (pre post : List (Sheet (Fin L) Party)) {W : Party → Type} [∀ p, Fintype (W p)]
    [∀ p, DecidableEq (W p)] (ξ : EuclideanSpace ℂ (Config W)) (hξ : ‖ξ‖ ≤ 1) :
    ∃ c : (j : Fin 8) →
        OriginalCircuit
          (stackSystem (Sheet.system q) (pre ++ frames own A B C a w j.val ++ post) W)
          (stackSystem (Sheet.system q) (pre ++ frames own A B C a w (j.val + 1) ++ post) W),
      ∀ j, (c j).IsBoundedChange (participants A B C j) 1 1
          (if j.val = 3 then 4 * (L : ℝ) ^ (-12 : ℤ) else (L : ℝ) ^ (-12 : ℤ))
          (stackVec (fun S ↦ S.refVec Ω) (pre ++ frames own A B C a w j.val ++ post) ξ)
          (stackVec (fun S ↦ S.refVec Ω)
            (pre ++ frames own A B C a w (j.val + 1) ++ post) ξ) ∧
        (c j).IsSourceBounded 1 ∧ (j.val = 3 → (c j).nonprivateCount = 0) := by
  -- These are geometric consequences to prove, not assumptions supplied by the caller.
  have h₁ : ∀ x ∈ interval L (a - 5 * w) (a - 2 * w),
      (aux₁ B C a w).owner x = B := by
    intro x hx
    have hx' : x ∈ interval L (a - 6 * w) (a - w) := by
      simp only [mem_interval] at hx ⊢
      omega
    exact ite_eq_left hx'
  have h₂ : ∀ x ∈ interval L (a - 4 * w) (a - 3 * w),
      (aux₂ A B C a w).owner x = A := by
    intro x hx
    have hx' : x ∈ interval L (a - 5 * w) (a - 2 * w) := by
      simp only [mem_interval] at hx ⊢
      omega
    exact ite_eq_left hx'
  have h₄ : ∀ x ∈ interval L (a - 4 * w) a,
      (main₄ own A B C a w).owner x = C := by
    intro x hx
    rw [main₄_owner_normal_form own A B C a w hw hleft hC]
    have hown : own x = C := hC x (by
      simp only [mem_interval] at hx ⊢
      omega)
    rw [hown]
    simp only [mem_interval] at hx ⊢
    split_ifs <;> first | rfl | omega
  have h₅ : ∀ x ∈ interval L (a - 5 * w) (a + w),
      (main₅ own A B C a w).owner x = A := by
    intro x hx
    simp only [main₅, Sheet.changeOwner]
    rw [main₄_owner_normal_form own A B C a w hw hleft hC]
    by_cases hxA : x ∈ interval L a (a + w)
    · have hown := hA x hxA
      rw [hown]
      simp only [mem_interval] at hx hxA ⊢
      split_ifs <;> first | rfl | omega
    · simp only [mem_interval] at hx hxA ⊢
      split_ifs <;> first | rfl | omega
  have h₆ : ∀ x ∈ interval L (a - 3 * w) a,
      (main₆ own A B C a w).owner x = B := by
    intro x hx
    have hx' : x ∈ interval L (a - 5 * w) (a + w) := by
      simp only [mem_interval] at hx ⊢
      omega
    exact ite_eq_left hx'
  have h₇ : ∀ x ∈ interval L (a - 6 * w) (a - 3 * w),
      (main₇ own A B C a w).owner x = B := by
    intro x hx
    simp only [main₇, main₆, main₅, Sheet.changeOwner]
    rw [main₄_owner_normal_form own A B C a w hw hleft hC]
    simp only [mem_interval] at hx ⊢
    split_ifs <;> first | rfl | omega
  have hsteps : ∀ j : Fin 8, ∃ c :
      OriginalCircuit (stackSystem (Sheet.system q) (pre ++ frames own A B C a w j.val ++ post) W)
        (stackSystem (Sheet.system q) (pre ++ frames own A B C a w (j.val + 1) ++ post) W),
      c.IsBoundedChange (participants A B C j) 1 1
          (if j.val = 3 then 4 * (L : ℝ) ^ (-12 : ℤ) else (L : ℝ) ^ (-12 : ℤ))
          (stackVec (fun S ↦ S.refVec Ω) (pre ++ frames own A B C a w j.val ++ post) ξ)
          (stackVec (fun S ↦ S.refVec Ω)
            (pre ++ frames own A B C a w (j.val + 1) ++ post) ξ) ∧
        c.IsSourceBounded 1 ∧ (j.val = 3 → c.nonprivateCount = 0) := by
    intro j
    fin_cases j
    · rw [frames.eq_1, frames.eq_2]
      have hop := birth_liftOne (aux₀ C)
        (interval L (a - 6 * w) (a - w)) C B (by intro x hx; rfl) hΩ hI₀
        (pre ++ [main₀ own]) post ξ hξ
      have hn : HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω)
          (pre ++ [main₀ own, aux₀ C] ++ post)
          (pre ++ [main₀ own, aux₁ B C a w] ++ post)
          ξ {C, B} 1 1 1 ((L : ℝ) ^ (-12 : ℤ)) := by
        simpa only [aux₁, List.append_assoc, List.cons_append, List.nil_append] using hop
      obtain ⟨c, hc, hs⟩ := hn
      refine ⟨c, ?_, hs, ?_⟩
      · simpa [participants] using hc
      · norm_num
    · rw [frames.eq_2, frames.eq_3]
      have hop := birth_liftOne (aux₁ B C a w)
        (interval L (a - 5 * w) (a - 2 * w)) B A h₁ hΩ hI₁
        (pre ++ [main₀ own]) post ξ hξ
      have hn : HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω)
          (pre ++ [main₀ own, aux₁ B C a w] ++ post)
          (pre ++ [main₀ own, aux₂ A B C a w] ++ post)
          ξ {B, A} 1 1 1 ((L : ℝ) ^ (-12 : ℤ)) := by
        simpa only [aux₂, List.append_assoc, List.cons_append, List.nil_append] using hop
      obtain ⟨c, hc, hs⟩ := hn
      refine ⟨c, ?_, hs, ?_⟩
      · simpa [participants] using hc
      · norm_num
    · rw [frames.eq_3, frames.eq_4]
      have hop := birth_liftOne (aux₂ A B C a w)
        (interval L (a - 4 * w) (a - 3 * w)) A C h₂ hΩ hI₂
        (pre ++ [main₀ own]) post ξ hξ
      have hn : HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω)
          (pre ++ [main₀ own, aux₂ A B C a w] ++ post)
          (pre ++ [main₀ own, aux₃ A B C a w] ++ post)
          ξ {A, C} 1 1 1 ((L : ℝ) ^ (-12 : ℤ)) := by
        simpa only [aux₃, List.append_assoc, List.cons_append, List.nil_append] using hop
      obtain ⟨c, hc, hs⟩ := hn
      refine ⟨c, ?_, hs, ?_⟩
      · simpa [participants] using hc
      · norm_num
    · rw [frames.eq_4, frames.eq_5]
      rw [show pre ++ [main₀ own, aux₃ A B C a w] ++ post =
          pre ++ main₀ own :: aux₃ A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append],
        show pre ++ [main₄ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₄ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
      obtain ⟨cx, hx, hsx, hzero⟩ := exchange_circuit own A B C a w hΩ hI₃
      have hwith : ∃ c : OriginalCircuit
          (stackSystem (Sheet.system q) (pre ++ main₀ own :: aux₃ A B C a w :: post) W)
          (stackSystem (Sheet.system q)
            (pre ++ main₄ own A B C a w :: aux₄ own A B C a w :: post) W),
          c.IsBoundedChange {C} 1 1 (4 * (L : ℝ) ^ (-12 : ℤ))
            (stackVec (fun S ↦ S.refVec Ω) (pre ++ main₀ own :: aux₃ A B C a w :: post) ξ)
            (stackVec (fun S ↦ S.refVec Ω)
              (pre ++ main₄ own A B C a w :: aux₄ own A B C a w :: post) ξ) ∧
          c.IsSourceBounded 1 ∧ ((3 : ℕ) = 3 → c.nonprivateCount = 0) := by
        refine ⟨liftTwo (Sheet.system q) W post cx pre,
          isBoundedChange_liftTwo pre post hx (fun S ↦ S.norm_refVec_le hΩ.le) hξ,
          isSourceBounded_liftTwo (Sheet.system q) W post cx hsx pre, ?_⟩
        intro _
        simpa only [nonprivateCount_liftTwo] using hzero
      simpa only [participants, ↓reduceIte, Int.reduceNeg, _root_.zpow_neg, zpow_ofNat,
        forall_const] using hwith
    · rw [frames.eq_5, frames.eq_6]
      rw [show pre ++ [main₄ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₄ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append],
        show pre ++ [main₅ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₅ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
      have hop := death_liftOne (main₄ own A B C a w)
        (interval L (a - 4 * w) a) C A h₄ hΩ hI₄ pre
        (aux₄ own A B C a w :: post) ξ hξ
      obtain ⟨c, hc, hs⟩ := hop
      refine ⟨c, hc.mono ?_ le_rfl le_rfl (by simp), hs, by simp⟩
      intro x hx
      simp only [participants, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · rw [frames.eq_6, frames.eq_7]
      rw [show pre ++ [main₅ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₅ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append],
        show pre ++ [main₆ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₆ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
      have hop := death_liftOne (main₅ own A B C a w)
        (interval L (a - 5 * w) (a + w)) A B h₅ hΩ hI₅ pre
        (aux₄ own A B C a w :: post) ξ hξ
      obtain ⟨c, hc, hs⟩ := hop
      refine ⟨c, hc.mono ?_ le_rfl le_rfl (by simp), hs, by simp⟩
      intro x hx
      simp only [participants, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · rw [frames.eq_7, frames.eq_8]
      rw [show pre ++ [main₆ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₆ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append],
        show pre ++ [main₇ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₇ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
      have hop := birth_liftOne (main₆ own A B C a w)
        (interval L (a - 3 * w) a) B C h₆ hΩ hI₆ pre
        (aux₄ own A B C a w :: post) ξ hξ
      obtain ⟨c, hc, hs⟩ := hop
      refine ⟨c, hc.mono ?_ le_rfl le_rfl (by simp), hs, by simp⟩
      intro x hx
      simp only [participants, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · rw [frames.eq_8, show frames own A B C a w 8 =
          [main₈ own A B C a w, aux₄ own A B C a w] from rfl]
      rw [show pre ++ [main₇ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₇ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append],
        show pre ++ [main₈ own A B C a w, aux₄ own A B C a w] ++ post =
          pre ++ main₈ own A B C a w :: aux₄ own A B C a w :: post by
            simp only [List.append_assoc, List.cons_append, List.nil_append]]
      have hop := death_liftOne (main₇ own A B C a w)
        (interval L (a - 6 * w) (a - 3 * w)) B C h₇ hΩ hI₇ pre
        (aux₄ own A B C a w :: post) ξ hξ
      obtain ⟨c, hc, hs⟩ := hop
      refine ⟨c, hc.mono ?_ le_rfl le_rfl (by simp), hs, by simp⟩
      intro x hx
      simp only [participants, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
  choose c hc using hsteps
  exact ⟨c, hc⟩

/-- The boundary alternative in the last sentence of con:band. No left-hand C party
and no auxiliary copy are introduced. This is again conditional on the primitive MI estimate. -/
theorem boundary_change_of_primitive_information
    (own : Fin L → Party) (A B : Party) (w : ℕ)
    (hA : ∀ x ∈ interval L 0 w, own x = A)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hI : regionMutualInformation Ω
      (interval L 0 w) (((main₀ own).changeOwner
        (interval L 0 w) B).birthEnv B) ≤ (L : ℝ) ^ (-24 : ℤ))
    (pre post : List (Sheet (Fin L) Party)) {W : Party → Type} [∀ p, Fintype (W p)]
    [∀ p, DecidableEq (W p)] (ξ : EuclideanSpace ℂ (Config W)) (hξ : ‖ξ‖ ≤ 1) :
    HasSourceBoundedChange (sys := Sheet.system q) (fun S ↦ S.refVec Ω) (pre ++ main₀ own :: post)
      (pre ++ (main₀ own).changeOwner (interval L 0 w) B :: post)
      ξ {B, A} 1 1 1 ((L : ℝ) ^ (-12 : ℤ)) :=
  death_liftOne (main₀ own) (interval L 0 w) A B hA hΩ hI pre post ξ hξ

end TNLean.MPS.AreaLaw.OneBand
