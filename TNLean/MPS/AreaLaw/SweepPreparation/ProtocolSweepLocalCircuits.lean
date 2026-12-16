/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.SweepPreparation.ProtocolSweepPath
import TNLean.MPS.AreaLaw.SweepPreparation.ChainStageIncidence
import TNLean.MPS.AreaLaw.SweepPreparation.ProtocolSweepFrames
import QICLean.ManyBody.Hamiltonian.GroundSpace
import TNLean.MPS.AreaLaw.SweepPreparation.BandDissolution
import TNLean.MPS.AreaLaw.Entropy.AreaLaw
import Mathlib.Data.Nat.Dist

/-!
# Conditional circuits on the actual eighteen-operation stage path

The construction combines the two initial births, the actual eight-operation
bands, and the exceptional first
left death with seven empty circuits. The source and target are the existing
nineteen stage boundaries. Private entrance and exit permutations are composed
inside the adjacent primitive operations and occupy no additional slot.

All information hypotheses concern the original vector and the actual primitive
sheets. They are explicit intermediate assumptions, not a replacement for the
physical information estimates. No circuit, trajectory, endpoint identity,
owner relation, aggregate information certificate or lifetime bound is supplied.
The existing chronological composition and error/count theorems are not repeated.

The stage-sheet geometry and the eight-operation band construction are those
of the existing modules; their hypotheses and retained auxiliary labels are unchanged.

Source: the one-dimensional note, Part II, `con:sweep`, lines 330–343,
`con:band`, lines 260–276, and `prop:sweep`, proof, lines 365–378.

**Local fix (half-open lattice bands):** The operations and their retained
auxiliaries are those of the corrected band construction. See
`docs/paper-gaps/tnlean_one_dimensional_band_sweep_corrections.tex`.

## Physical local circuits for the chain sweep

A uniform logarithmic width supplies every primitive information estimate
needed by the existing eighteen-operation stage construction. The two
information constants and length cutoffs are enlarged before the chain,
Hamiltonian, ground state, width and stage are introduced.
All estimates concern the same original ground-state vector.

It constructs circuits only for one actual stage. Chronological composition,
total participation, total error and the final approximation are separate.

**Scope restriction (contiguous chains):** The sites are `Fin L`. See
`docs/paper-gaps/tnlean_one_dimensional_connected_domain_scope.tex`.

**Local fix (half-open lattice bands):** The actual corrected bands and
retained auxiliary owners are used. See
`docs/paper-gaps/tnlean_one_dimensional_band_sweep_corrections.tex`.

Sources: the one-dimensional note, Part II, `lem:logsep`, lines 472–488;
Part II, `con:sweep`, lines 330–343, and `prop:sweep`, lines 365–378.
The selected constant gives information at exponent 24 and local circuit
error at exponent 12.
-/

noncomputable section BandInformation

/-!
## Original-state information bounds for one band

All eight estimates concern the same original ground-state vector, not an evolving vector.

**Scope restriction (contiguous chains):** The sites are `Fin L`; the broader finite-domain
reading remains recorded in `docs/paper-gaps/tnlean_one_dimensional_connected_domain_scope.tex`.

**Local fix (half-open lattice bands):** Integer-ended moves include their left endpoints,
restoring the site `a - 3*w` to C. The real exchange window remains open, and the retired
auxiliary retains its actual A and B owners. See
`docs/paper-gaps/tnlean_one_dimensional_band_sweep_corrections.tex`.

Sources: the one-dimensional note, `part2b_mps_protocol.tex`, Construction con:band,
lines 248–276, and Lemma lem:band, lines 287–318; `part2a_mps_information.tex`,
Lemma lem:logsep, lines 472–488.
The information exponent is 24, as in the source's logarithmic width choice.
-/

open scoped Matrix.Norms.L2Operator

open ManyBody (interval mem_interval ChainInteraction)

open QuantumCircuit.Party

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw.OneBand

section Geometry

variable {L : ℕ} {Party : Type} [DecidableEq Party]

/-- An interval is separated from the exterior of any sufficiently enlarged interval. -/
private theorem interval_separation_of_notMem {b c u v w : ℕ}
    (hleft : u + w ≤ b) (hright : c + w ≤ v)
    (x y : Fin L) (hx : x ∈ interval L b c) (hy : y ∉ interval L u v) :
    w ≤ Nat.dist x.val y.val := by
  simp only [mem_interval] at hx hy
  unfold Nat.dist
  omega

/-- Constant ownership on an enlarged interval separates the actual birth environment. -/
private theorem separation_of_owner_window (F : Sheet (Fin L) Party) (P : Party)
    {b c u v w : ℕ}
    (howner : ∀ y ∈ interval L u v, F.owner y = P)
    (hleft : u + w ≤ b) (hright : c + w ≤ v) :
    ∀ x ∈ interval L b c, ∀ y ∈ F.birthEnv P, w ≤ Nat.dist x.val y.val := by
  intro x hx y hy
  apply interval_separation_of_notMem hleft hright x y hx
  intro hywindow
  exact (Sheet.mem_birthEnv F).mp hy (howner y hywindow)

omit [DecidableEq Party] in
/-- The actual after-death owner windows. No exterior owner is prescribed.
Source: Part II, Lemma lem:band, the after-exchange ownership calculation. -/
private theorem after_death_owner_windows
    (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hA : ∀ x ∈ interval L a (a + w), own x = A)
    (hB : ∀ x ∈ interval L (a + w) (a + 2 * w), own x = B) :
    (∀ x ∈ interval L (a - 5 * w) (a + w),
      (main₅ own A B C a w).owner x = A) ∧
    (∀ x ∈ interval L (a - 6 * w) (a + 2 * w),
      (main₆ own A B C a w).owner x = B) := by
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have h6 : 6 * w ≤ a := by omega
  have h4 : 4 * w ≤ a := by omega
  have hc6 : ((a - 6 * w : ℕ) : ℝ) = (a : ℝ) - 6 * w := by
    simp only [Nat.cast_sub h6, Nat.cast_mul, Nat.cast_ofNat]
  have hc4 : ((a - 4 * w : ℕ) : ℝ) = (a : ℝ) - 4 * w := by
    simp only [Nat.cast_sub h4, Nat.cast_mul, Nat.cast_ofNat]
  have hin (x : Fin L) (hlo : a - 6 * w ≤ x.val) (hhi : x.val < a - 4 * w) :
      x ∈ exchangeRegion L a w := by
    have hloR : ((a - 6 * w : ℕ) : ℝ) ≤ x.val := by exact_mod_cast hlo
    have hhiR : (x.val : ℝ) < ((a - 4 * w : ℕ) : ℝ) := by exact_mod_cast hhi
    rw [hc6] at hloR
    rw [hc4] at hhiR
    simp only [exchangeRegion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> linarith
  have hout (x : Fin L) (hx : a ≤ x.val) : x ∉ exchangeRegion L a w := by
    intro hy
    simp only [exchangeRegion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hxR : (a : ℝ) ≤ x.val := by exact_mod_cast hx
    linarith [hy.2]
  constructor
  · intro x hx
    have hx' : a - 5 * w ≤ x.val ∧ x.val < a + w := by
      simpa only [mem_interval] using hx
    by_cases hdeath : x ∈ interval L (a - 4 * w) a
    · simp only [main₅, Sheet.changeOwner, ite_eq_left hdeath]
    · by_cases hxa : x.val < a
      · have hxhi : x.val < a - 4 * w := by
          simp only [mem_interval] at hdeath
          omega
        have hY : x ∈ exchangeRegion L a w := hin x (by omega) hxhi
        have h₂ : x ∈ interval L (a - 5 * w) (a - 2 * w) := by
          simp only [mem_interval]
          omega
        have h₃ : x ∉ interval L (a - 4 * w) (a - 3 * w) := by
          simp only [mem_interval]
          omega
        have haux : (aux₃ A B C a w).owner x = A := by
          simp only [aux₃, aux₂, Sheet.changeOwner, ite_eq_right h₃, ite_eq_left h₂]
        change (if x ∈ interval L (a - 4 * w) a then A else
          if x ∈ exchangeRegion L a w then
            (aux₃ A B C a w).owner x else own x) = A
        simpa only [hdeath, hY, ite_false, ite_true] using haux
      · have hxA : x ∈ interval L a (a + w) := by
          simp only [mem_interval]
          omega
        have hY : x ∉ exchangeRegion L a w := hout x (by omega)
        change (if x ∈ interval L (a - 4 * w) a then A else
          if x ∈ exchangeRegion L a w then
            (aux₃ A B C a w).owner x else own x) = A
        simpa only [hdeath, hY, ite_false] using hA x hxA
  · intro x hx
    have hx' : a - 6 * w ≤ x.val ∧ x.val < a + 2 * w := by
      simpa only [mem_interval] using hx
    by_cases hdeath : x ∈ interval L (a - 5 * w) (a + w)
    · simp only [main₆, Sheet.changeOwner, ite_eq_left hdeath]
    · by_cases hxa : x.val < a
      · have hxhi : x.val < a - 5 * w := by
          simp only [mem_interval] at hdeath
          omega
        have hY : x ∈ exchangeRegion L a w := hin x hx'.1 (by omega)
        have h₁ : x ∈ interval L (a - 6 * w) (a - w) := by
          simp only [mem_interval]
          omega
        have h₂ : x ∉ interval L (a - 5 * w) (a - 2 * w) := by
          simp only [mem_interval]
          omega
        have h₃ : x ∉ interval L (a - 4 * w) (a - 3 * w) := by
          simp only [mem_interval]
          omega
        have h₄ : x ∉ interval L (a - 4 * w) a := by
          simp only [mem_interval]
          omega
        have haux : (aux₃ A B C a w).owner x = B := by
          simp only [aux₃, aux₂, aux₁, Sheet.changeOwner, ite_eq_right h₃,
            ite_eq_right h₂, ite_eq_left h₁]
        change (if x ∈ interval L (a - 5 * w) (a + w) then B else
          if x ∈ interval L (a - 4 * w) a then A else
          if x ∈ exchangeRegion L a w then
            (aux₃ A B C a w).owner x else own x) = B
        simpa only [hdeath, h₄, hY, ite_false, ite_true] using haux
      · have hxB : x ∈ interval L (a + w) (a + 2 * w) := by
          simp only [mem_interval] at hdeath ⊢
          omega
        have h₄ : x ∉ interval L (a - 4 * w) a := by
          simp only [mem_interval]
          omega
        have hY : x ∉ exchangeRegion L a w := hout x (by omega)
        change (if x ∈ interval L (a - 5 * w) (a + w) then B else
          if x ∈ interval L (a - 4 * w) a then A else
          if x ∈ exchangeRegion L a w then
            (aux₃ A B C a w).owner x else own x) = B
        simpa only [hdeath, h₄, hY, ite_false] using hB x hxB

/-- The eight exact geometric margins for the existing primitive information sets.
The exchange environment is Z minus Y, rather than the complement of Y.
Source: Part II, Lemma lem:band, lines 300–318. -/
theorem primitive_separation
    (own : Fin L → Party) (A B C : Party) (a w : ℕ)
    (hAC : A ≠ C) (hBC : B ≠ C)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C)
    (hA : ∀ x ∈ interval L a (a + w), own x = A)
    (hB : ∀ x ∈ interval L (a + w) (a + 2 * w), own x = B) :
    (∀ x ∈ interval L (a - 6 * w) (a - w),
      ∀ y ∈ (aux₀ (L := L) C).birthEnv C, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ interval L (a - 5 * w) (a - 2 * w),
      ∀ y ∈ (aux₁ (L := L) B C a w).birthEnv B, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ interval L (a - 4 * w) (a - 3 * w),
      ∀ y ∈ (aux₂ (L := L) A B C a w).birthEnv A, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ exchangeTSet own A B C a w,
      ∀ y ∈ exchangeESet own A B C a w, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ interval L (a - 4 * w) a,
      ∀ y ∈ (main₅ own A B C a w).birthEnv A, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ interval L (a - 5 * w) (a + w),
      ∀ y ∈ (main₆ own A B C a w).birthEnv B, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ interval L (a - 3 * w) a,
      ∀ y ∈ (main₆ own A B C a w).birthEnv B, w ≤ Nat.dist x.val y.val) ∧
    (∀ x ∈ interval L (a - 6 * w) (a - 3 * w),
      ∀ y ∈ (main₈ own A B C a w).birthEnv C, w ≤ Nat.dist x.val y.val) := by
  classical
  obtain ⟨hownerA, hownerB⟩ :=
    after_death_owner_windows own A B C a w hw hleft hA hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact ((Sheet.mem_birthEnv (aux₀ C)).mp hy rfl).elim
  · apply separation_of_owner_window (aux₁ B C a w) B
      (u := a - 6 * w) (v := a - w)
    · intro y hy
      simp only [aux₁, Sheet.changeOwner, ite_eq_left hy]
    · omega
    · omega
  · apply separation_of_owner_window (aux₂ A B C a w) A
      (u := a - 5 * w) (v := a - 2 * w)
    · intro y hy
      simp only [aux₂, Sheet.changeOwner, ite_eq_left hy]
    · omega
    · omega
  · obtain ⟨hT, hE⟩ :=
      exchange_regions own A B C a w hAC hBC hw hleft hC
    intro x hx y hy
    rw [hT] at hx
    rw [hE] at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · simp only [mem_interval] at hx hy
      unfold Nat.dist
      omega
    · have hne := (Sheet.mem_birthEnv (main₀ own)).mp hy
      have hout : y ∉ interval L (a - 8 * w) a := by
        intro hyC
        exact hne (hC y hyC)
      exact interval_separation_of_notMem (by omega) (by omega) x y hx hout
  · exact separation_of_owner_window (main₅ own A B C a w) A
      hownerA (by omega) (by omega)
  · exact separation_of_owner_window (main₆ own A B C a w) B
      hownerB (by omega) (by omega)
  · exact separation_of_owner_window (main₆ own A B C a w) B
      hownerB (by omega) (by omega)
  · have hownerC : ∀ y ∈ interval L (a - 8 * w) a,
        (main₈ own A B C a w).owner y = C := by
      rw [main₈_eq_changeOwner own A B C a w hw hleft hC]
      intro y hy
      have hout : y ∉ interval L a (a + w) := by
        simp only [mem_interval] at hy ⊢
        omega
      simpa only [main₀, Sheet.changeOwner, hout, ite_false] using hC y hy
    exact separation_of_owner_window (main₈ own A B C a w) C
      hownerC (by omega) (by omega)

end Geometry

/-- The actual eight primitive information estimates follow from the existing physical
logarithmic-separation theorem. Constants precede the chain, ground state and ownership data.
Source: Lemma lem:band, `part2b_mps_protocol.tex`, and Lemma lem:logsep,
`part2a_mps_information.tex`. -/
theorem primitive_information_of_logarithmic_separation
    (q : ℕ) (hq : 1 ≤ q) (R : ℕ) (J Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ (D₂₄ : ℝ) (L₀ : ℕ), 0 < D₂₄ ∧ 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (E₀ : ℝ),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ (Party : Type) [DecidableEq Party]
        (own : Fin L → Party) (A B C : Party) (a w : ℕ),
        A ≠ C → B ≠ C → 1 ≤ w → 8 * w ≤ a →
        (∀ x ∈ interval L (a - 8 * w) a, own x = C) →
        (∀ x ∈ interval L a (a + w), own x = A) →
        (∀ x ∈ interval L (a + w) (a + 2 * w), own x = B) →
        D₂₄ * Real.log (L : ℝ) ≤ (w : ℝ) →
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 6 * w) (a - w))
          ((aux₀ (L := L) C).birthEnv C) ≤ (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 5 * w) (a - 2 * w))
          ((aux₁ (L := L) B C a w).birthEnv B) ≤ (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 4 * w) (a - 3 * w))
          ((aux₂ (L := L) A B C a w).birthEnv A) ≤ (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (exchangeTSet own A B C a w) (exchangeESet own A B C a w) ≤
            (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 4 * w) a)
          ((main₅ own A B C a w).birthEnv A) ≤ (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 5 * w) (a + w))
          ((main₆ own A B C a w).birthEnv B) ≤ (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 3 * w) a)
          ((main₆ own A B C a w).birthEnv B) ≤ (L : ℝ) ^ (-24 : ℤ)) ∧
        (ManyBody.regionMutualInformation Ω
          (interval L (a - 6 * w) (a - 3 * w))
          ((main₈ own A B C a w).birthEnv C) ≤ (L : ℝ) ^ (-24 : ℤ)) := by
  classical
  obtain ⟨D₂₄, L₀, hD, hL₀, hlogsep⟩ :=
    ManyBody.ChainInteraction.mutualInformation_le_of_logarithmic_separation
      q hq R J Δ hΔ 24 (by norm_num) 1 le_rfl
  refine ⟨D₂₄, L₀, hD, hL₀, ?_⟩
  intro L hL h hh hhJ Ω E₀ hΩ hgap hspan Party _ own A B C a w hAC hBC hw hleft hC hA hB hwidth
  obtain ⟨hd₀, hd₁, hd₂, hd₃, hd₄, hd₅, hd₆, hd₇⟩ :=
    primitive_separation own A B C a w
      hAC hBC hw hleft hC hA hB
  have hinterval (b c : ℕ) (E : Finset (Fin L))
      (hd : ∀ x ∈ interval L b c, ∀ y ∈ E, w ≤ Nat.dist x.val y.val) :
      ManyBody.regionMutualInformation Ω
        (interval L b c) E ≤ (L : ℝ) ^ (-24 : ℤ) := by
    have hT : ∃ (n : ℕ) (a z : Fin n → ℕ), n ≤ 1 ∧
        interval L b c = Finset.univ.biUnion (fun i ↦ interval L (a i) (z i)) :=
      ⟨1, fun _ ↦ b, fun _ ↦ c, le_rfl, by simp⟩
    have hi := hlogsep L hL h hh hhJ Ω E₀ hΩ hgap hspan (interval L b c) E hT
      (fun x hx y hy ↦ hwidth.trans (by exact_mod_cast hd x hx y hy))
    have hexponent : -(24 : ℝ) = ((-24 : ℤ) : ℝ) := by norm_num
    rw [hexponent, Real.rpow_intCast] at hi
    exact hi
  refine ⟨hinterval _ _ _ hd₀, hinterval _ _ _ hd₁, hinterval _ _ _ hd₂,
    ?_, hinterval _ _ _ hd₄, hinterval _ _ _ hd₅, hinterval _ _ _ hd₆,
    hinterval _ _ _ hd₇⟩
  have hT := (exchange_regions own A B C a w
    hAC hBC hw hleft hC).1
  rw [hT]
  apply hinterval
  intro x hx y hy
  apply hd₃ x _ y hy
  rwa [hT]

end TNLean.MPS.AreaLaw.OneBand

end BandInformation

section ProtocolSweepLocalCircuits

section

open ManyBody (interval mem_interval)

noncomputable section

namespace TNLean.MPS.AreaLaw.ChainSweep

open Matrix QuantumCircuit.Party
open ManyBody (Config)

variable {L w q : ℕ}

/-- A bounded change of the chain sheets, with at most `rs` pair sources in each monomial, read
from the copies of `Ω` and with the trivial idle system.
Source: Part II, bounded changes, `part2b_mps_protocol.tex`, lines 47–64. -/
private abbrev HasSheetsChange (Ω : EuclideanSpace ℂ (Fin L → Fin q))
    (Fs Fs' : List (Sheet (Fin L) (Party L w))) (S : Set (Party L w)) (r K rs : ℕ) (ε : ℝ) :
    Prop :=
  HasSourceBoundedChange (sys := Sheet.system q) (W := fun _ ↦ Unit) (fun S ↦ S.refVec Ω) Fs Fs'
    (EuclideanSpace.single (fun _ ↦ ()) 1) S r K rs ε

/-- The actual local boundary may select or restore the labelled left copy.
Source: Part II, `con:sweep`, move (3), lines 336–338. -/
private theorem left_boundary_perm (k : Fin (stageCount L w)) (hk : 0 < k.val)
    (j : Fin 9) :
    (stageBoundaryFrames L w k (j.val + 2)).Perm
      (leftBandFrames L w k hk j.val) := by
  by_cases h0 : j.val = 0
  · simpa only [h0, zero_add] using stageBoundaryFrames_left_entrance_perm k hk
  · by_cases h8 : j.val = 8
    · simpa only [h8, Nat.reduceAdd, stageBoundaryFrames_ten] using
        (leftBandFrames_eight_perm k hk).symm
    · rw [stageBoundaryFrames_left k hk (by omega) (by have h := j.isLt; omega)]
      have he : j.val + 2 - 2 = j.val := by omega
      rw [he]

/-- The actual local boundary may select or restore the labelled right copy.
Source: Part II, `con:sweep`, move (4), lines 339–342. -/
private theorem right_boundary_perm (k : Fin (stageCount L w)) (j : Fin 9) :
    (stageBoundaryFrames L w k (j.val + 10)).Perm
      (rightBandFrames L w k j.val) := by
  by_cases h0 : j.val = 0
  · simpa only [h0, zero_add] using stageBoundaryFrames_right_entrance_perm k
  · by_cases h8 : j.val = 8
    · simpa only [h8, stageBoundaryFrames_last k (by decide : 18 ≤ 18)] using
        (rightBandFrames_eight_perm k).symm
    · rw [stageBoundaryFrames_right k (by omega) (by have h := j.isLt; omega)]
      have he : j.val + 10 - 10 = j.val := by omega
      rw [he]

/-- The existing eight-operation construction with a uniform error bound.
The eight hypotheses remain the actual primitive information inequalities.
Source: Part II, `con:band`, lines 260–276. -/
private theorem band_changes (own : Fin L → Party L w) (A B C : Party L w) (a : ℕ)
    (hw : 1 ≤ w) (hleft : 8 * w ≤ a)
    (hC : ∀ x ∈ interval L (a - 8 * w) a, own x = C)
    (hA : ∀ x ∈ interval L a (a + w), own x = A)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hI0 : ManyBody.regionMutualInformation Ω (interval L (a - 6 * w) (a -
      w)) ((OneBand.aux₀ (Party := Party L w) C).birthEnv C) ≤ (L : ℝ) ^
      (-24 : ℤ))
    (hI1 : ManyBody.regionMutualInformation Ω (interval L (a - 5 * w) (a - 2
      * w)) ((OneBand.aux₁ (Party := Party L w) B C a w).birthEnv B) ≤ (L : ℝ)
      ^ (-24 : ℤ))
    (hI2 : ManyBody.regionMutualInformation Ω (interval L (a - 4 * w) (a - 3
      * w)) ((OneBand.aux₂ (Party := Party L w) A B C a w).birthEnv A) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI3 : ManyBody.regionMutualInformation Ω
      (OneBand.exchangeTSet own A B C a w) (OneBand.exchangeESet own A B C a w) ≤
        (L : ℝ) ^ (-24 : ℤ))
    (hI4 : ManyBody.regionMutualInformation Ω (interval L (a - 4 * w) a)
      ((OneBand.main₅ (Party := Party L w) own A B C a w).birthEnv A) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI5 : ManyBody.regionMutualInformation Ω (interval L (a - 5 * w) (a +
      w)) ((OneBand.main₆ (Party := Party L w) own A B C a w).birthEnv B) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI6 : ManyBody.regionMutualInformation Ω (interval L (a - 3 * w) a)
      ((OneBand.main₆ (Party := Party L w) own A B C a w).birthEnv B) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hI7 : ManyBody.regionMutualInformation Ω (interval L (a - 6 * w) (a - 3
      * w)) ((OneBand.main₈ (Party := Party L w) own A B C a w).birthEnv C) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (post : List (Sheet (Fin L) (Party L w))) :
    ∀ j : Fin 8, HasSheetsChange Ω
      (OneBand.frames (Party := Party L w) own A B C a w j.val ++ post)
      (OneBand.frames (Party := Party L w) own A B C a w (j.val + 1) ++ post)
      (OneBand.participants A B C j) 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)) := by
  obtain ⟨c, hc⟩ := OneBand.circuits_of_primitive_information (W := fun _ ↦ Unit) own A
    B C a w
    hw hleft hC hA hΩ
    hI0 hI1 hI2 hI3 hI4 hI5 hI6 hI7 [] post (EuclideanSpace.single (fun _ ↦ ()) 1) (by simp)
  intro j
  have he : (if j.val = 3 then 4 * (L : ℝ) ^ (-12 : ℤ)
      else (L : ℝ) ^ (-12 : ℤ)) ≤ 4 * (L : ℝ) ^ (-12 : ℤ) := by
    have hε : 0 ≤ (L : ℝ) ^ (-12 : ℤ) := by positivity
    split_ifs <;> nlinarith
  exact ⟨c j, ((hc j).1).mono (fun _ h ↦ h) le_rfl le_rfl he, (hc j).2.1⟩

/-- The boundary band is initially held by the actual remainder party.
No additional owner hypothesis is supplied by the stage theorem.
Source: Part II, `con:sweep`, exceptional move (3), lines 337–338. -/
private theorem first_band_owned (k : Fin (stageCount L w)) (hk : k.val = 0) :
    ∀ x ∈ interval L 0 w,
      (afterBlockBirth L w k).owner x = Sum.inl k.castSucc := by
  intro x hx
  have hxw : x.val < w := (mem_interval.mp hx).2
  have hR : x ∉ remainderBirthTarget L w k := by
    simp only [remainderBirthTarget, hk, zero_add, one_mul, mem_interval]
    omega
  have hB : x ∉ blockBirthTarget L w k := by
    simp only [blockBirthTarget, hk, zero_mul, zero_add, one_mul, mem_interval]
    omega
  simp [afterBlockBirth, afterRemainderBirth, Sheet.changeOwner, hR, hB,
    stageFrame, stageOwner, hk]

/-- Assemble the eighteen stage circuits from the birth, left-band, boundary, and right-band
sheet-change bounds. -/
private theorem stage_circuits_of_branch_changes
    (k : Fin (stageCount L w))
    (Ω : EuclideanSpace ℂ (Fin L → Fin q))
    (h4ε : 0 ≤ 4 * (L : ℝ) ^ (-12 : ℤ))
    (hbirth0 : HasSheetsChange Ω
      (stageBoundaryFrames L w k 0) (stageBoundaryFrames L w k 1)
      {Sum.inl k.castSucc, Sum.inl k.succ} 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)))
    (hbirth1 : HasSheetsChange Ω
      (stageBoundaryFrames L w k 1) (stageBoundaryFrames L w k 2)
      {Sum.inl k.castSucc, Sum.inr k} 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)))
    (hleft : ∀ hk : 0 < k.val, ∀ j : Fin 8,
      HasSheetsChange Ω
        (stageBoundaryFrames L w k (j.val + 2))
        (stageBoundaryFrames L w k (j.val + 2 + 1))
        (OneBand.participants (Sum.inl k.castSucc) (Sum.inr k)
          (Sum.inr ⟨k.val - 1, by omega⟩) j) 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)))
    (hright : ∀ j : Fin 8, HasSheetsChange Ω
      (stageBoundaryFrames L w k (j.val + 10))
      (stageBoundaryFrames L w k (j.val + 10 + 1))
      (OneBand.participants (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k) j)
      1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)))
    (hboundary : k.val = 0 → HasSheetsChange Ω
      (stageBoundaryFrames L w k 2) (stageBoundaryFrames L w k 3)
      {Sum.inr k, Sum.inl k.castSucc} 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ))) :
    ∃ c : (j : Fin 18) → OriginalCircuit
        (stackSystem (Sheet.system q) (stageBoundaryFrames L w k j.val) fun _ ↦ Unit)
        (stackSystem (Sheet.system q) (stageBoundaryFrames L w k (j.val + 1)) fun _ ↦ Unit),
      ∀ j, (c j).IsBoundedChange (stageParticipants k j) 1 1
          (4 * (L : ℝ) ^ (-12 : ℤ))
          (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val))
          (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))) ∧
        (c j).IsSourceBounded 1 ∧ (c j).nonprivateCount ≤ 1 ∧
        ((k.val = 0 ∧ 3 ≤ j.val ∧ j.val < 10) →
          (c j).nonprivateCount = 0 ∧
            ‖toEuclideanLin (c j).op
                (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val)) -
              framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))‖ = 0 ∧
            (c j).toPartyCircuit.IsLocal) := by
  classical
  have hsteps : ∀ j : Fin 18, ∃ c : OriginalCircuit
        (stackSystem (Sheet.system q) (stageBoundaryFrames L w k j.val) fun _ ↦ Unit)
        (stackSystem (Sheet.system q) (stageBoundaryFrames L w k (j.val + 1)) fun _ ↦ Unit),
      c.IsBoundedChange (stageParticipants k j) 1 1 (4 * (L : ℝ) ^ (-12 : ℤ))
          (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val))
          (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))) ∧
        c.IsSourceBounded 1 ∧
        ((k.val = 0 ∧ 3 ≤ j.val ∧ j.val < 10) → c.nonprivateCount = 0 ∧
          ‖toEuclideanLin c.op (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val)) -
            framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))‖ = 0 ∧
          c.toPartyCircuit.IsLocal) := by
    intro j
    by_cases h0 : j.val = 0
    · have he : j = 0 := Fin.ext h0
      subst j
      obtain ⟨c, hc, hs⟩ := hbirth0
      refine ⟨c, ?_, hs, ?_⟩
      · exact hc.mono (fun x hx ↦ by simpa [stageParticipants] using hx) le_rfl le_rfl le_rfl
      · rintro ⟨_, hlo, _⟩
        omega
    · by_cases h1 : j.val = 1
      · have he : j = 1 := Fin.ext h1
        subst j
        obtain ⟨c, hc, hs⟩ := hbirth1
        refine ⟨c, ?_, hs, ?_⟩
        · exact hc.mono (fun x hx ↦ by simpa [stageParticipants] using hx) le_rfl le_rfl le_rfl
        · rintro ⟨_, hlo, _⟩
          omega
      · by_cases hlt : j.val < 10
        · by_cases hk : 0 < k.val
          · let u : Fin 8 := ⟨j.val - 2, by omega⟩
            have he : u.val + 2 = j.val := by dsimp [u]; omega
            have hp : stageParticipants k j =
                OneBand.participants (Sum.inl k.castSucc) (Sum.inr k)
                  (Sum.inr ⟨k.val - 1, by omega⟩) u := by
              simp only [stageParticipants, dite_eq_right h0, dite_eq_right h1,
                dite_eq_left hlt, dite_eq_left hk]
              rfl
            have hop : HasSheetsChange Ω
                (stageBoundaryFrames L w k j.val)
                (stageBoundaryFrames L w k (j.val + 1))
                (stageParticipants k j) 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)) := by
              rw [hp]
              simpa only [he] using hleft hk u
            obtain ⟨c, hc, hs⟩ := hop
            refine ⟨c, hc, hs, ?_⟩
            rintro ⟨hk0, _, _⟩
            omega
          · have hk0 : k.val = 0 := by omega
            by_cases h2 : j.val = 2
            · have he : j = 2 := Fin.ext h2
              subst j
              obtain ⟨c, hc, hs⟩ := hboundary hk0
              refine ⟨c, ?_, hs, ?_⟩
              · exact hc.mono (fun x hx ↦ by simpa [stageParticipants, hk0] using hx)
                  le_rfl le_rfl le_rfl
              · rintro ⟨_, hlo, _⟩
                omega
            · have hS : stageBoundaryFrames L w k j.val = afterLeftFrames L w k :=
                stageBoundaryFrames_first_left k hk0 (by omega) (by omega)
              have hT : stageBoundaryFrames L w k (j.val + 1) =
                  afterLeftFrames L w k :=
                stageBoundaryFrames_first_left k hk0 (by omega) (by omega)
              rw [hS, hT]
              refine ⟨OriginalCircuit.done _, ?_,
                OriginalCircuit.isSourceBounded_of_nonprivateCount_eq_zero rfl 1,
                fun _ ↦ ⟨rfl, by simp, trivial⟩⟩
              simpa using OriginalCircuit.isBoundedChange_of_nonprivateCount_eq_zero
                (c := OriginalCircuit.done _) rfl (stageParticipants k j) 1 1 h4ε
                (framesVec (fun S ↦ S.refVec Ω) (afterLeftFrames L w k))
        · let u : Fin 8 := ⟨j.val - 10, by have hj := j.isLt; omega⟩
          have he : u.val + 10 = j.val := by dsimp [u]; omega
          have hp : stageParticipants k j =
              OneBand.participants (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k) u := by
            simp only [stageParticipants, dite_eq_right h0, dite_eq_right h1, dite_eq_right hlt]
            rfl
          have hop : HasSheetsChange Ω
              (stageBoundaryFrames L w k j.val)
              (stageBoundaryFrames L w k (j.val + 1))
              (stageParticipants k j) 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)) := by
            rw [hp]
            simpa only [he] using hright u
          obtain ⟨c, hc, hs⟩ := hop
          refine ⟨c, hc, hs, ?_⟩
          rintro ⟨_, _, hbad⟩
          omega
  choose c hc using hsteps
  exact ⟨c, fun j ↦ ⟨(hc j).1, (hc j).2.1, (hc j).1.nonprivateCount_le, (hc j).2.2⟩⟩

/-- The actual local circuits of a stage, conditional only on the original-state
primitive information inequalities. The seven exceptional padding positions
are empty circuits, without gates and with zero error.
This is an intermediate statement, not the physical information theorem.
Source: Part II, `con:sweep`, lines 330–343, and `prop:sweep`, lines 365–378. -/
theorem local_stage_circuits_of_primitive_information
    (hw : 1 ≤ w) (k : Fin (stageCount L w))
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (hRem : ManyBody.regionMutualInformation Ω
      (remainderBirthTarget L w k) ((stageFrame L w k.castSucc).birthEnv
        (Sum.inl k.castSucc)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hBlock : ManyBody.regionMutualInformation Ω
      (blockBirthTarget L w k) ((afterRemainderBirth L w k).birthEnv
        (Sum.inl k.castSucc)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hBoundary : k.val = 0 →
      ManyBody.regionMutualInformation Ω
        (leftBandTarget L w k) ((afterLeftTransfer L w k).birthEnv (Sum.inr k)) ≤
          (L : ℝ) ^ (-24 : ℤ))
    (hLeft0 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 6 * w) ((k.val * (20 * w)) - w)) ((OneBand.aux₀ (Party := Party L w)
      (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w)))).birthEnv
      (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w)))) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hLeft1 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 5 * w) ((k.val * (20 * w)) - 2 * w)) ((OneBand.aux₁
      (Party := Party L w) (Sum.inr k) (Sum.inr (⟨k.val - 1, by omega⟩ : Fin
      (stageCount L w))) (k.val * (20 * w)) w).birthEnv (Sum.inr k)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hLeft2 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 4 * w) ((k.val * (20 * w)) - 3 * w)) ((OneBand.aux₂
      (Party := Party L w) (Sum.inl k.castSucc) (Sum.inr k) (Sum.inr (⟨k.val -
      1, by omega⟩ : Fin (stageCount L w))) (k.val * (20 * w)) w).birthEnv (Sum.inl k.castSucc)) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hLeft3 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω
      (OneBand.exchangeTSet (afterBlockBirth L w k).owner (Sum.inl k.castSucc) (Sum.inr k)
        (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w))) (k.val * (20 * w)) w)
      (OneBand.exchangeESet (afterBlockBirth L w k).owner (Sum.inl k.castSucc) (Sum.inr k)
        (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w))) (k.val * (20 * w)) w) ≤
      (L : ℝ) ^ (-24 : ℤ))
    (hLeft4 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 4 * w) (k.val * (20 * w))) ((OneBand.main₅ (Party := Party L w)
      (afterBlockBirth L w k).owner (Sum.inl k.castSucc) (Sum.inr k)
      (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w))) (k.val * (20 * w)) w).birthEnv
      (Sum.inl k.castSucc)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hLeft5 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 5 * w) ((k.val * (20 * w)) + w)) ((OneBand.main₆ (Party := Party L w)
      (afterBlockBirth L w k).owner (Sum.inl k.castSucc) (Sum.inr k)
      (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w))) (k.val * (20 * w)) w).birthEnv
      (Sum.inr k)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hLeft6 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 3 * w) (k.val * (20 * w))) ((OneBand.main₆ (Party := Party L w)
      (afterBlockBirth L w k).owner (Sum.inl k.castSucc) (Sum.inr k)
      (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w))) (k.val * (20 * w)) w).birthEnv
      (Sum.inr k)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hLeft7 : ∀ hk : 0 < k.val, ManyBody.regionMutualInformation Ω (interval
      L ((k.val * (20 * w)) - 6 * w) ((k.val * (20 * w)) - 3 * w)) ((OneBand.main₈
      (Party := Party L w) (afterBlockBirth L w k).owner (Sum.inl
      k.castSucc) (Sum.inr k) (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w))) (k.val * (20
      * w)) w).birthEnv (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w)))) ≤ (L : ℝ) ^
      (-24 : ℤ))
    (hRight0 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 6 * w) (((k.val + 1) * (20 * w)) - w)) ((OneBand.aux₀ (Party := Party L w)
      (Sum.inr k)).birthEnv (Sum.inr k)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight1 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 5 * w) (((k.val + 1) * (20 * w)) - 2 * w)) ((OneBand.aux₁ (Party := Party L w)
      (Sum.inl k.succ) (Sum.inr k) ((k.val + 1) * (20 * w)) w).birthEnv
      (Sum.inl k.succ)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight2 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 4 * w) (((k.val + 1) * (20 * w)) - 3 * w)) ((OneBand.aux₂ (Party := Party L w)
      (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k) ((k.val + 1) * (20 *
      w)) w).birthEnv (Sum.inl k.castSucc)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight3 : ManyBody.regionMutualInformation Ω
      (OneBand.exchangeTSet (leftBandMain L w k).owner (Sum.inl k.castSucc) (Sum.inl k.succ)
        (Sum.inr k) ((k.val + 1) * (20 * w)) w)
      (OneBand.exchangeESet (leftBandMain L w k).owner (Sum.inl k.castSucc) (Sum.inl k.succ)
        (Sum.inr k) ((k.val + 1) * (20 * w)) w) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight4 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 4 * w) ((k.val + 1) * (20 * w))) ((OneBand.main₅ (Party := Party L w)
      (leftBandMain L w k).owner (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k)
      ((k.val + 1) * (20 * w)) w).birthEnv (Sum.inl k.castSucc)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight5 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 5 * w) (((k.val + 1) * (20 * w)) + w)) ((OneBand.main₆ (Party := Party L w)
      (leftBandMain L w k).owner (Sum.inl k.castSucc) (Sum.inl k.succ)
      (Sum.inr k) ((k.val + 1) * (20 * w)) w).birthEnv (Sum.inl k.succ)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight6 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 3 * w) ((k.val + 1) * (20 * w))) ((OneBand.main₆ (Party := Party L w)
      (leftBandMain L w k).owner (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k)
      ((k.val + 1) * (20 * w)) w).birthEnv (Sum.inl k.succ)) ≤ (L : ℝ) ^ (-24 : ℤ))
    (hRight7 : ManyBody.regionMutualInformation Ω (interval L (((k.val + 1) *
      (20 * w)) - 6 * w) (((k.val + 1) * (20 * w)) - 3 * w)) ((OneBand.main₈ (Party := Party L w)
      (leftBandMain L w k).owner (Sum.inl k.castSucc) (Sum.inl k.succ)
      (Sum.inr k) ((k.val + 1) * (20 * w)) w).birthEnv (Sum.inr k)) ≤ (L : ℝ) ^ (-24 : ℤ))
    : ∃ c : (j : Fin 18) → OriginalCircuit
        (stackSystem (Sheet.system q) (stageBoundaryFrames L w k j.val) fun _ ↦ Unit)
        (stackSystem (Sheet.system q) (stageBoundaryFrames L w k (j.val + 1)) fun _ ↦ Unit),
      ∀ j, (c j).IsBoundedChange (stageParticipants k j) 1 1
          (4 * (L : ℝ) ^ (-12 : ℤ))
          (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val))
          (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))) ∧
        (c j).IsSourceBounded 1 ∧ (c j).nonprivateCount ≤ 1 ∧
        ((k.val = 0 ∧ 3 ≤ j.val ∧ j.val < 10) →
          (c j).nonprivateCount = 0 ∧
            ‖toEuclideanLin (c j).op
                (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val)) -
              framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))‖ = 0 ∧
            (c j).toPartyCircuit.IsLocal) := by
  classical
  have hε : 0 ≤ (L : ℝ) ^ (-12 : ℤ) := by positivity
  have h4ε : 0 ≤ 4 * (L : ℝ) ^ (-12 : ℤ) := by positivity
  have hsmall : (L : ℝ) ^ (-12 : ℤ) ≤ 4 * (L : ℝ) ^ (-12 : ℤ) := by nlinarith
  have hbirth0 : HasSheetsChange Ω
      (stageBoundaryFrames L w k 0) (stageBoundaryFrames L w k 1)
      {Sum.inl k.castSucc, Sum.inl k.succ} 1 1 1
      (4 * (L : ℝ) ^ (-12 : ℤ)) := by
    have hop := OneBand.birth_liftOne (W := fun _ ↦ Unit) (stageFrame L w k.castSucc)
      (remainderBirthTarget L w k) (Sum.inl k.castSucc) (Sum.inl k.succ)
      (birth_targets_owned hw k).1 hΩ hRem []
      ((initialAuxiliaryOrder L w).map (auxiliaryFrameBefore L w k.val))
      (EuclideanSpace.single (fun _ ↦ ()) 1) (by simp)
    have hwiden := hop.mono (fun _ h ↦ h) le_rfl le_rfl le_rfl hsmall
    simpa only [stageBoundaryFrames_zero, stageBoundaryFrames_one, sweepFrames,
      afterRemainderBirth, Fin.val_castSucc, List.nil_append] using hwiden
  have hbirth1 : HasSheetsChange Ω
      (stageBoundaryFrames L w k 1) (stageBoundaryFrames L w k 2)
      {Sum.inl k.castSucc, Sum.inr k} 1 1 1
      (4 * (L : ℝ) ^ (-12 : ℤ)) := by
    have hop := OneBand.birth_liftOne (W := fun _ ↦ Unit) (afterRemainderBirth L w k)
      (blockBirthTarget L w k) (Sum.inl k.castSucc) (Sum.inr k)
      (birth_targets_owned hw k).2 hΩ hBlock []
      ((initialAuxiliaryOrder L w).map (auxiliaryFrameBefore L w k.val))
      (EuclideanSpace.single (fun _ ↦ ()) 1) (by simp)
    have hwiden := hop.mono (fun _ h ↦ h) le_rfl le_rfl le_rfl hsmall
    simpa only [stageBoundaryFrames_one, stageBoundaryFrames_two, afterBlockBirth,
      List.nil_append] using hwiden
  have hleft (hk : 0 < k.val) : ∀ j : Fin 8,
      HasSheetsChange Ω
      (stageBoundaryFrames L w k (j.val + 2))
      (stageBoundaryFrames L w k (j.val + 2 + 1))
      (OneBand.participants (Sum.inl k.castSucc) (Sum.inr k)
        (Sum.inr ⟨k.val - 1, by omega⟩) j) 1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)) := by
    obtain ⟨hC, hA, -⟩ := left_band_owners hw k hk
    have hb := band_changes (afterBlockBirth L w k).owner
      (Sum.inl k.castSucc) (Sum.inr k) (Sum.inr ⟨k.val - 1, by omega⟩)
      (k.val * (20 * w)) hw (stage_left_margin w k.val (by omega)) hC hA hΩ
      (hLeft0 hk) (hLeft1 hk) (hLeft2 hk) (hLeft3 hk)
      (hLeft4 hk) (hLeft5 hk) (hLeft6 hk) (hLeft7 hk)
      (((initialAuxiliaryOrder L w).erase (leftCopyLabel L w k hk)).map
        (auxiliaryFrameBefore L w k.val))
    intro j
    have hop := hb j
    change HasSheetsChange Ω (leftBandFrames L w k hk j.val)
      (leftBandFrames L w k hk (j.val + 1)) _ 1 1 1 _ at hop
    have ht := left_boundary_perm k hk j.succ
    have he : j.val + 1 + 2 = j.val + 2 + 1 := by omega
    simpa only [Fin.val_castSucc, Fin.val_succ, he] using
      (hop.perm_left (left_boundary_perm k hk j.castSucc)).perm_right
        ht.symm
  have hright : ∀ j : Fin 8, HasSheetsChange Ω
      (stageBoundaryFrames L w k (j.val + 10))
      (stageBoundaryFrames L w k (j.val + 10 + 1))
      (OneBand.participants (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k) j)
      1 1 1 (4 * (L : ℝ) ^ (-12 : ℤ)) := by
    obtain ⟨hC, hA, -⟩ := right_band_owners k
    have howners : leftBandMain L w k = afterLeftTransfer L w k :=
      leftBandMain_eq_afterLeftTransfer hw k
    have hlow : 8 * w ≤ (k.val + 1) * (20 * w) := by
      have ht := Nat.mul_le_mul_right (20 * w) (show 1 ≤ k.val + 1 by omega)
      nlinarith
    have hb := band_changes (leftBandMain L w k).owner
      (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k)
      ((k.val + 1) * (20 * w)) hw hlow
      (by simpa only [howners] using hC) (by simpa only [howners] using hA) hΩ
      hRight0 hRight1 hRight2 hRight3 hRight4 hRight5 hRight6 hRight7
      (((initialAuxiliaryOrder L w).erase (Sum.inl k)).map (leftAuxiliaryFrame L w k))
    intro j
    have hop := hb j
    change HasSheetsChange Ω (rightBandFrames L w k j.val)
      (rightBandFrames L w k (j.val + 1)) _ 1 1 1 _ at hop
    have ht := right_boundary_perm k j.succ
    have he : j.val + 1 + 10 = j.val + 10 + 1 := by omega
    simpa only [Fin.val_castSucc, Fin.val_succ, he] using
      (hop.perm_left (right_boundary_perm k j.castSucc)).perm_right
        ht.symm
  have hboundary (hk : k.val = 0) :
      HasSheetsChange Ω
      (stageBoundaryFrames L w k 2) (stageBoundaryFrames L w k 3)
      {Sum.inr k, Sum.inl k.castSucc} 1 1 1
      (4 * (L : ℝ) ^ (-12 : ℤ)) := by
    have hraw : OneBand.main₀
        (afterBlockBirth L w k).owner = afterBlockBirth L w k := rfl
    have ht : leftBandTarget L w k = interval L 0 w := by simp [leftBandTarget, hk]
    have hI : ManyBody.regionMutualInformation Ω
        (interval L 0 w) (((OneBand.main₀
          (afterBlockBirth L w k).owner).changeOwner (interval L 0 w)
            (Sum.inr k)).birthEnv (Sum.inr k)) ≤ (L : ℝ) ^ (-24 : ℤ) := by
      simpa only [afterLeftTransfer, ht, hraw] using hBoundary hk
    have hop := OneBand.boundary_change_of_primitive_information (W := fun _ ↦ Unit)
      (afterBlockBirth L w k).owner (Sum.inl k.castSucc) (Sum.inr k) w
      (first_band_owned k hk) hΩ hI []
      ((initialAuxiliaryOrder L w).map (auxiliaryFrameBefore L w k.val))
      (EuclideanSpace.single (fun _ ↦ ()) 1) (by simp)
    have hwiden := hop.mono (fun _ h ↦ h) le_rfl le_rfl le_rfl hsmall
    rw [stageBoundaryFrames_two, stageBoundaryFrames_first_death k hk, ht]
    simpa only [List.nil_append, hraw] using hwiden
  exact stage_circuits_of_branch_changes k Ω h4ε hbirth0 hbirth1 hleft hright hboundary

end TNLean.MPS.AreaLaw.ChainSweep
end

end

section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.MPS.AreaLaw.ChainSweep

open Matrix QuantumCircuit.Party
open ManyBody (Config)

open ManyBody (IsGapped groundSpace ChainInteraction)

/-- The physical assumptions imply the actual eighteen local circuits at
every stage, including the seven empty operations after the first direct
death. The constants precede all chain and state data. Neither information
bounds nor owner, circuit, endpoint or norm conclusions are assumed.
Source: Part II, `prop:sweep`, construction and geometric proof, lines 365–378,
using Part II, `lem:logsep`, lines 472–488. -/
theorem local_stage_circuits_of_logarithmic_separation
    (q : ℕ) (hq : 1 ≤ q) (R : ℕ) (J Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ (D₂₄ : ℝ) (L₀ : ℕ), 0 < D₂₄ ∧ 1 ≤ L₀ ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (E₀ : ℝ),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ (w : ℕ), 1 ≤ w →
        D₂₄ * Real.log (L : ℝ) ≤ (w : ℝ) →
      ∀ k : Fin (stageCount L w),
        ∃ c : (j : Fin 18) → OriginalCircuit
            (stackSystem (Sheet.system q) (stageBoundaryFrames L w k j.val) fun _ ↦ Unit)
            (stackSystem (Sheet.system q) (stageBoundaryFrames L w k (j.val + 1)) fun _ ↦ Unit),
          ∀ j, (c j).IsBoundedChange (stageParticipants k j) 1 1
              (4 * (L : ℝ) ^ (-12 : ℤ))
              (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val))
              (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))) ∧
            (c j).IsSourceBounded 1 ∧ (c j).nonprivateCount ≤ 1 ∧
            ((k.val = 0 ∧ 3 ≤ j.val ∧ j.val < 10) →
              (c j).nonprivateCount = 0 ∧
                ‖toEuclideanLin (c j).op
                (framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k j.val)) -
                  framesVec (fun S ↦ S.refVec Ω) (stageBoundaryFrames L w k (j.val + 1))‖ = 0 ∧
                (c j).toPartyCircuit.IsLocal) := by
  classical
  obtain ⟨Dstage, Nstage, hDstage, hNstage, hstage⟩ :=
    birth_death_information_of_logarithmic_separation q hq R J Δ hΔ
  obtain ⟨Dband, Nband, _, _, hband⟩ :=
    OneBand.primitive_information_of_logarithmic_separation q hq R J Δ hΔ
  refine ⟨max Dstage Dband, max Nstage Nband,
    hDstage.trans_le (le_max_left _ _), hNstage.trans (le_max_left _ _), ?_⟩
  intro L hL h hh hhJ Ω E₀ hΩ hgap hspan w hw hwidth k
  have hLs : Nstage ≤ L := (le_max_left _ _).trans hL
  have hLb : Nband ≤ L := (le_max_right _ _).trans hL
  have hlog : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hNstage.trans hLs)
  have hwidthStage : Dstage * Real.log (L : ℝ) ≤ (w : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog).trans hwidth
  have hwidthBand : Dband * Real.log (L : ℝ) ≤ (w : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog).trans hwidth
  have hdiv : 4 ≤ L / (20 * w) := by
    have hk := k.isLt
    unfold stageCount at hk
    omega
  have hfour : 4 * (20 * w) ≤ L :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 20 * w)).1 hdiv
  have hgeometry : 3 * (20 * w) ≤ L := by omega
  obtain ⟨hRem, hBlock, hBoundary⟩ :=
    hstage L hLs h hh hhJ Ω E₀ hΩ hgap hspan w hw hwidthStage k
  have hleftOwners := left_band_owners hw k
  have hleft (hk : 0 < k.val) :=
    hband L hLb h hh hhJ Ω E₀ hΩ hgap hspan (Party L w)
      (afterBlockBirth L w k).owner
      (Sum.inl k.castSucc) (Sum.inr k)
      (Sum.inr (⟨k.val - 1, by omega⟩ : Fin (stageCount L w)))
      (k.val * (20 * w)) w (by simp)
      (by
        intro he
        have hv := congrArg Fin.val (Sum.inr.inj he)
        change k.val = k.val - 1 at hv
        omega)
      hw (stage_left_margin w k.val (by omega))
      (hleftOwners hk).1 (hleftOwners hk).2.1 (hleftOwners hk).2.2 hwidthBand
  have hrightOwners := right_band_owners k
  rw [← leftBandMain_eq_afterLeftTransfer hw k]
    at hrightOwners
  have hright :=
    hband L hLb h hh hhJ Ω E₀ hΩ hgap hspan (Party L w)
      (leftBandMain L w k).owner
      (Sum.inl k.castSucc) (Sum.inl k.succ) (Sum.inr k)
      ((k.val + 1) * (20 * w)) w (by simp) (by simp)
      hw (stage_left_margin w (k.val + 1) (by omega))
      hrightOwners.1 hrightOwners.2.1 hrightOwners.2.2 hwidthBand
  exact local_stage_circuits_of_primitive_information (q := q)
    hw k Ω hΩ hRem hBlock hBoundary
    (fun hk ↦ (hleft hk).1) (fun hk ↦ (hleft hk).2.1)
    (fun hk ↦ (hleft hk).2.2.1) (fun hk ↦ (hleft hk).2.2.2.1)
    (fun hk ↦ (hleft hk).2.2.2.2.1) (fun hk ↦ (hleft hk).2.2.2.2.2.1)
    (fun hk ↦ (hleft hk).2.2.2.2.2.2.1) (fun hk ↦ (hleft hk).2.2.2.2.2.2.2)
    hright.1 hright.2.1 hright.2.2.1 hright.2.2.2.1
    hright.2.2.2.2.1 hright.2.2.2.2.2.1 hright.2.2.2.2.2.2.1 hright.2.2.2.2.2.2.2

end TNLean.MPS.AreaLaw.ChainSweep
end

end

end ProtocolSweepLocalCircuits
