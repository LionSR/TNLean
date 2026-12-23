/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftWordNodeEnergy
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.BalancedIntervalTree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.HardTruncationResidual
import QICLean.ManyBody.Entropy.RegionEntropy
import QICLean.Analysis.Order.QuadraticScalarShift
import QICLean.ManyBody.Entropy.Cut.RegionalViability
import QICLean.Spectral.Eigenvalue.CompressionEnergyBounds
import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.ManyBody.Entropy.Filter.Optimizer
import QICLean.ManyBody.Replica.RelativePin

/-!
# Recursive energy estimates on a fixed interval tree

The retained spaces and their operator families are fixed before assigning
energy estimates. Short leaves use actual attained minima. At every long
node, the scalar is the actual raw compressed minimum on the same family's
one-word child image, minus three. All assigned estimates have one-sided
error at most 49/16.

This is a corrected auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, line 1631, and the energy proof at line 1807.
**Local fix (recursive one-sided estimates):** The raw compressed minimum
is biased downward by three and the middle center uses the exact collar
minima. The family is not identified with literal soft Generate; no
running-time conclusion follows. See
`docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.
-/

section BalancedRegionalEnergy

section

open ManyBody (interval)

open Matrix
open scoped BigOperators TensorProduct InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- A realized node update uses the estimates already assigned to its two
children, actual attained collar minima, and the same family's raw compressed
minimum. Corrected auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, line 1631. -/
def IsSoftWordNodeEnergyRealization {L q N l k u v r : ℕ} (hq : 0 < q)
    (hlk : l ≤ k) (hkr : k ≤ r)
    (Φ : ManyBody.BondInteraction L q)
    (F : Fin N → EuclideanSpace ℂ (interval L l r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L l r → Fin q))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L l k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)))
    (p1 p2 p : ℝ) : Prop :=
  ∃ (eLeft eRight : ℝ) (xLeft xRight : (Fin L → Fin q) → ℂ),
    star xLeft ⬝ᵥ xLeft = 1 ∧
    ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1 *ᵥ xLeft = (eLeft : ℂ) • xLeft ∧
    (ManyBody.BondInteraction.threeRegionHamiltonians l u Φ 1 - (eLeft : ℂ) • 1).PosSemidef ∧
    star xRight ⬝ᵥ xRight = 1 ∧
    ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1 *ᵥ xRight = (eRight : ℂ) • xRight ∧
    (ManyBody.BondInteraction.threeRegionHamiltonians v r Φ 1 - (eRight : ℂ) • 1).PosSemidef ∧
    IsRegionalLowerEnergyEstimate Φ u v 10 (p1 + p2 - eLeft - eRight - 2) ∧
    IsSoftWordEnergyUpdate (u := u) (v := v) hq hlk hkr Φ F S1 S2
      (p1 + p2 - eLeft - eRight - 2) p

private theorem realize_node_update {L q N l k u v r : ℕ} (hq : 0 < q)
    (hlk : l ≤ k) (hkr : k ≤ r)
    (Φ : ManyBody.BondInteraction L q)
    (F : Fin N → EuclideanSpace ℂ (interval L l r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L l r → Fin q))
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L l k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q)))
    (hn : HasSoftWordNodeEnergyUpdate (u := u) (v := v) hq hlk hkr Φ F S1 S2)
    (p1 p2 : ℝ) (hp1 : IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1)
    (hp2 : IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2) :
    ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
      IsSoftWordNodeEnergyRealization (u := u) (v := v) hq hlk hkr Φ F S1 S2 p1 p2 p := by
  obtain ⟨eL, eR, xL, xR, hxL, hL, hLmin, hxR, hR, hRmin, hupdate⟩ := hn
  obtain ⟨hcenter, p, hp, hraw⟩ := hupdate p1 p2 hp1 hp2
  exact ⟨p, hp, eL, eR, xL, xR, hxL, hL, hLmin, hxR, hR, hRmin, hcenter, hraw⟩

private theorem exists_leaf_energy {L q : ℕ} (hq : 0 < q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) :
    ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r 0 p := by
  obtain ⟨eA, _eB, _eP, x, _z, hx, hAx, _hBx, hA, _hB, _rest⟩ :=
    exists_adjacent_interval_energy_merge hq hlr le_rfl hrL Φ h0 h1
  exact ⟨eA, eA, x, hx, hAx, hA, by simp, le_rfl⟩

private noncomputable def recursiveEnergy {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (width : ℕ) (hwidth : 1 ≤ width)
    (R : ∀ (l r : ℕ), l ≤ r → r ≤ L → width < r - l → ℝ → ℝ → ℝ → Prop)
    (hleaf : ∀ (l r : ℕ), l ≤ r → r ≤ L →
      ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r 0 p)
    (hnode : ∀ (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l),
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
          R l r hlr hrL hlong p1 p2 p)
    (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) :
    {p : ℝ // IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p} :=
  if hshort : r - l ≤ width then
    ⟨Classical.choose (hleaf l r hlr hrL), by
      obtain ⟨e, x, hx, hAx, hA, hpLower, hpUpper⟩ :=
        Classical.choose_spec (hleaf l r hlr hrL)
      exact ⟨e, x, hx, hAx, hA, by linarith only [hpLower], hpUpper⟩⟩
  else
    let k := l + (r - l) / 2
    let p1 := recursiveEnergy Φ width hwidth R hleaf hnode l k (by omega) (by omega)
    let p2 := recursiveEnergy Φ width hwidth R hleaf hnode k r (by omega) hrL
    let choice := hnode l r hlr hrL (by omega) p1.val p2.val p1.property p2.property
    ⟨Classical.choose choice, (Classical.choose_spec choice).1⟩
termination_by r - l
decreasing_by all_goals omega

private theorem recursiveEnergy_node {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (width : ℕ) (hwidth : 1 ≤ width)
    (R : ∀ (l r : ℕ), l ≤ r → r ≤ L → width < r - l → ℝ → ℝ → ℝ → Prop)
    (hleaf : ∀ (l r : ℕ), l ≤ r → r ≤ L →
      ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r 0 p)
    (hnode : ∀ (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l),
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
          R l r hlr hrL hlong p1 p2 p)
    (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l) :
    let k := l + (r - l) / 2
    let hpk : l ≤ k := by dsimp only [k]; omega
    let hkr : k ≤ r := by dsimp only [k]; omega
    R l r hlr hrL hlong
      (recursiveEnergy Φ width hwidth R hleaf hnode l k hpk (hkr.trans hrL)).val
      (recursiveEnergy Φ width hwidth R hleaf hnode k r hkr hrL).val
      (recursiveEnergy Φ width hwidth R hleaf hnode l r hlr hrL).val := by
  intro k hpk hkr
  let left := recursiveEnergy Φ width hwidth R hleaf hnode l k hpk (hkr.trans hrL)
  let right := recursiveEnergy Φ width hwidth R hleaf hnode k r hkr hrL
  let choice := hnode l r hlr hrL hlong left.val right.val left.property right.property
  have hvalue : (recursiveEnergy Φ width hwidth R hleaf hnode l r hlr hrL).val =
      Classical.choose choice := by
    rw [recursiveEnergy]
    split
    · omega
    · rfl
  rw [hvalue]
  exact (Classical.choose_spec choice).2

/-- Actual short-leaf minima and an explicit energy-preserving node relation
construct one simultaneous scalar assignment at the balanced children. The
relation is arbitrary; no particular filtering or sampling construction is
assumed. Auxiliary to ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, line 1631. -/
theorem exists_energy_with_node_relation {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (width : ℕ) (hwidth : 1 ≤ width)
    (R : ∀ (l r : ℕ), l ≤ r → r ≤ L → width < r - l → ℝ → ℝ → ℝ → Prop)
    (hleaf : ∀ (l r : ℕ), l ≤ r → r ≤ L →
      ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r 0 p)
    (hnode : ∀ (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l),
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
          R l r hlr hrL hlong p1 p2 p)
 :
    ∃ estimate : ℕ → ℕ → ℝ,
      (∀ (l r : ℕ), l ≤ r → r ≤ L →
        IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r)) ∧
      (∀ (l r : ℕ), l ≤ r → r ≤ L → r - l ≤ width →
        IsRegionalLowerEnergyEstimate Φ l r 0 (estimate l r)) ∧
      ∀ (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l),
        let k := l + (r - l) / 2
        R l r hlr hrL hlong (estimate l k) (estimate k r) (estimate l r) := by
  classical
  let values := recursiveEnergy Φ width hwidth R hleaf hnode
  let estimate := fun l r : ℕ ↦ if valid : l ≤ r ∧ r ≤ L then
    (values l r valid.1 valid.2).val else 0
  have heval (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) :
      estimate l r = (values l r hlr hrL).val := by
    simp only [estimate, dite_eq_left (show l ≤ r ∧ r ≤ L from ⟨hlr, hrL⟩)]
  refine ⟨estimate, ?_, ?_, ?_⟩
  · intro l r hlr hrL
    rw [heval l r hlr hrL]
    exact (values l r hlr hrL).property
  · intro l r hlr hrL hshort
    rw [heval l r hlr hrL]
    change IsRegionalLowerEnergyEstimate Φ l r 0
      (recursiveEnergy Φ width hwidth R hleaf hnode l r hlr hrL).val
    rw [recursiveEnergy]
    split
    · exact Classical.choose_spec (hleaf l r hlr hrL)
    · contradiction
  · intro l r hlr hrL hlong k
    have hpk : l ≤ k := by dsimp only [k]; omega
    have hkr : k ≤ r := by dsimp only [k]; omega
    rw [heval l k hpk (hkr.trans hrL), heval k r hkr hrL, heval l r hlr hrL]
    exact recursiveEnergy_node Φ width hwidth R hleaf hnode l r hlr hrL hlong

/-- A node relation required only on the actual root merge list determines
one simultaneous scalar assignment there. Off that list the existing global
recursion is extended by original attained minima, without a node hypothesis.
The relation may describe arbitrary actual terminal images and interval cuts.
Conditional auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, line 1631 and line 1807. -/
theorem exists_root_energy_with_node_relation {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (width : ℕ) (hwidth : 1 ≤ width)
    (R : LongIntervalIndex L width → ℝ → ℝ → ℝ → Prop)
    (hleaf : ∀ (l r : ℕ), l ≤ r → r ≤ L →
      ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r 0 p)
    (p0 r0 : ℕ) (hp0r0 : p0 ≤ r0) (hr0L : r0 ≤ L)
    (hnode : ∀ J : LongIntervalIndex L width,
      J.val ∈ balancedIntervalMergeList width hwidth p0 r0 →
      let l := J.val.1
      let r := J.val.2
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧ R J p1 p2 p) :
    ∃ estimate : ℕ → ℕ → ℝ,
      IsRegionalLowerEnergyEstimate Φ p0 r0 (49 / 16) (estimate p0 r0) ∧
      (r0 - p0 ≤ width → IsRegionalLowerEnergyEstimate Φ p0 r0 0 (estimate p0 r0)) ∧
      ∀ J : LongIntervalIndex L width,
        J.val ∈ balancedIntervalMergeList width hwidth p0 r0 →
        let l := J.val.1
        let r := J.val.2
        let k := l + (r - l) / 2
        IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r) ∧
        (k - l ≤ width → IsRegionalLowerEnergyEstimate Φ l k 0 (estimate l k)) ∧
        (r - k ≤ width → IsRegionalLowerEnergyEstimate Φ k r 0 (estimate k r)) ∧
        R J (estimate l k) (estimate k r) (estimate l r) := by
  classical
  let rootList := balancedIntervalMergeList width hwidth p0 r0
  let Rfull := fun (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l)
      (p1 p2 p : ℝ) ↦
    let J : LongIntervalIndex L width := ⟨(l, r), hlr, hrL, hlong⟩
    if (l, r) ∈ rootList then R J p1 p2 p else IsRegionalLowerEnergyEstimate Φ l r 0 p
  have hstep (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : width < r - l) :
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
          Rfull l r hlr hrL hlong p1 p2 p := by
    intro k p1 p2 hp1 hp2
    by_cases hmem : (l, r) ∈ rootList
    · obtain ⟨p, hp, hrel⟩ := hnode ⟨(l, r), hlr, hrL, hlong⟩ hmem p1 p2 hp1 hp2
      exact ⟨p, hp, by simpa only [Rfull, ite_eq_left hmem] using hrel⟩
    · obtain ⟨p, hp0⟩ := hleaf l r hlr hrL
      have hp : IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p := by
        obtain ⟨e, x, hx, hAx, hA, hplower, hpupper⟩ := hp0
        exact ⟨e, x, hx, hAx, hA, by linarith only [hplower], hpupper⟩
      exact ⟨p, hp, by simpa only [Rfull, ite_eq_right hmem] using hp0⟩
  obtain ⟨estimate, hgood, hshort, hlong⟩ :=
    exists_energy_with_node_relation Φ width hwidth Rfull hleaf hstep
  refine ⟨estimate, hgood p0 r0 hp0r0 hr0L, hshort p0 r0 hp0r0 hr0L, ?_⟩
  intro J hJ l r k
  have hpk : l ≤ k := by dsimp only [k]; omega
  have hkr : k ≤ r := by dsimp only [k]; omega
  refine ⟨hgood l r J.property.1 J.property.2.1,
    hshort l k hpk (hkr.trans J.property.2.1), hshort k r hkr J.property.2.1, ?_⟩
  have hrel := hlong l r J.property.1 J.property.2.1 J.property.2.2
  have hmem : (l, r) ∈ rootList := hJ
  simpa only [Rfull, ite_eq_left hmem] using hrel

/-- A simultaneous scalar assignment on a fixed balanced interval tree.
Every valid interval has lower error at most 49/16; short leaves use actual
minima, and long nodes realize the same-family update at their actual
balanced children. Corrected auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, line 1631. -/
def IsBalancedRegionalEnergyAssignment {L q ell : ℕ} (hq : 0 < q)
    (Φ : ManyBody.BondInteraction L q)
    (N : LongIntervalIndex L (4 * ell) → ℕ)
    (F : ∀ J : LongIntervalIndex L (4 * ell),
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (operation : IntervalMergeOperation L q) (hwidth : 1 ≤ 4 * ell)
    (estimate : ℕ → ℕ → ℝ) : Prop :=
  (∀ (l r : ℕ), l ≤ r → r ≤ L →
    IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r)) ∧
  (∀ (l r : ℕ), l ≤ r → r ≤ L → r - l ≤ 4 * ell →
    IsRegionalLowerEnergyEstimate Φ l r 0 (estimate l r)) ∧
  ∀ J : LongIntervalIndex L (4 * ell),
    let l := J.val.1
    let r := J.val.2
    let k := l + (r - l) / 2
    let hpk : l ≤ k := by dsimp only [k]; omega
    let hkr : k ≤ r := by dsimp only [k]; omega
    let S1 := balancedIntervalSpace operation (4 * ell) hwidth l k
    let S2 := balancedIntervalSpace operation (4 * ell) hwidth k r
    IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell)
      hq hpk hkr Φ (F J) S1 S2 (estimate l k) (estimate k r) (estimate l r)

/-- The node update on a fixed physical tree constructs one simultaneous
recursive energy assignment. Actual regional minima are used at all short
leaves. The targets, retained spaces and operator families are not selected
again. Corrected auxiliary to ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, line 1631, and line 1807. -/
theorem exists_balanced_regional_energy_assignment {L q ell : ℕ}
    (hq : 0 < q) (hwidth : 1 ≤ 4 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (N : LongIntervalIndex L (4 * ell) → ℕ)
    (F : ∀ J : LongIntervalIndex L (4 * ell),
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (operation : IntervalMergeOperation L q)
    (hcallbacks : ∀ J : LongIntervalIndex L (4 * ell),
      let l := J.val.1
      let r := J.val.2
      let k := l + (r - l) / 2
      let hpk : l ≤ k := by dsimp only [k]; omega
      let hkr : k ≤ r := by dsimp only [k]; omega
      let S1 := balancedIntervalSpace operation (4 * ell) hwidth l k
      let S2 := balancedIntervalSpace operation (4 * ell) hwidth k r
      HasSoftWordNodeEnergyUpdate (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J) S1 S2) :
    ∃ estimate : ℕ → ℕ → ℝ,
      IsBalancedRegionalEnergyAssignment hq Φ N F operation hwidth estimate := by
  classical
  let R := fun (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : 4 * ell < r - l)
      (p1 p2 p : ℝ) ↦
    let J : LongIntervalIndex L (4 * ell) := ⟨(l, r), hlr, hrL, hlong⟩
    let k := l + (r - l) / 2
    let hpk : l ≤ k := by dsimp only [k]; omega
    let hkr : k ≤ r := by dsimp only [k]; omega
    IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
      (balancedIntervalSpace operation (4 * ell) hwidth l k)
      (balancedIntervalSpace operation (4 * ell) hwidth k r) p1 p2 p
  have hleaf := exists_leaf_energy hq Φ h0 h1
  have hnode (l r : ℕ) (hlr : l ≤ r) (hrL : r ≤ L) (hlong : 4 * ell < r - l) :
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧
          R l r hlr hrL hlong p1 p2 p := by
    intro k p1 p2 hp1 hp2
    exact realize_node_update hq (by dsimp only [k]; omega) (by dsimp only [k]; omega)
      Φ _ _ _ (hcallbacks ⟨(l, r), hlr, hrL, hlong⟩) p1 p2 hp1 hp2
  obtain ⟨estimate, hgood, hshort, hlong⟩ :=
    exists_energy_with_node_relation Φ (4 * ell) hwidth R hleaf hnode
  refine ⟨estimate, hgood, hshort, ?_⟩
  intro J l r k hpk hkr S1 S2
  exact hlong l r J.property.1 J.property.2.1 J.property.2.2

/-- Node callbacks are required only on the actual root merge list.
One scalar function then has the certified lower energy at the root and
those internal nodes, true minima at their short children, and literal
same-family raw updates at exactly those listed nodes. Outside this root
subtree, the construction uses original attained minima as a mathematical
extension. Auxiliary to ALVV, arXiv:1602.08828v2, lines 1631 and 1807. -/
theorem exists_balanced_root_regional_energy_assignment {L q ell : ℕ}
    (hq : 0 < q) (hwidth : 1 ≤ 4 * ell)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (N : LongIntervalIndex L (4 * ell) → ℕ)
    (F : ∀ J : LongIntervalIndex L (4 * ell),
      Fin (N J) → EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q) →L[ℂ]
        EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))
    (operation : IntervalMergeOperation L q) (p0 r0 : ℕ)
    (hp0r0 : p0 ≤ r0) (hr0L : r0 ≤ L)
    (hcallbacks : ∀ J : LongIntervalIndex L (4 * ell),
      J.val ∈ balancedIntervalMergeList (4 * ell) hwidth p0 r0 →
      let l := J.val.1
      let r := J.val.2
      let k := l + (r - l) / 2
      let hpk : l ≤ k := by dsimp only [k]; omega
      let hkr : k ≤ r := by dsimp only [k]; omega
      HasSoftWordNodeEnergyUpdate (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
        (balancedIntervalSpace operation (4 * ell) hwidth l k)
        (balancedIntervalSpace operation (4 * ell) hwidth k r)) :
    ∃ estimate : ℕ → ℕ → ℝ,
      IsRegionalLowerEnergyEstimate Φ p0 r0 (49 / 16) (estimate p0 r0) ∧
      (r0 - p0 ≤ 4 * ell → IsRegionalLowerEnergyEstimate Φ p0 r0 0 (estimate p0 r0)) ∧
      ∀ J : LongIntervalIndex L (4 * ell),
        J.val ∈ balancedIntervalMergeList (4 * ell) hwidth p0 r0 →
        let l := J.val.1
        let r := J.val.2
        let k := l + (r - l) / 2
        let hpk : l ≤ k := by dsimp only [k]; omega
        let hkr : k ≤ r := by dsimp only [k]; omega
        IsRegionalLowerEnergyEstimate Φ l r (49 / 16) (estimate l r) ∧
        (k - l ≤ 4 * ell → IsRegionalLowerEnergyEstimate Φ l k 0 (estimate l k)) ∧
        (r - k ≤ 4 * ell → IsRegionalLowerEnergyEstimate Φ k r 0 (estimate k r)) ∧
        IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
          (balancedIntervalSpace operation (4 * ell) hwidth l k)
          (balancedIntervalSpace operation (4 * ell) hwidth k r)
          (estimate l k) (estimate k r) (estimate l r) := by
  classical
  let R := fun (J : LongIntervalIndex L (4 * ell)) (p1 p2 p : ℝ) ↦
    let l := J.val.1
    let r := J.val.2
    let k := l + (r - l) / 2
    let hpk : l ≤ k := by dsimp only [k]; omega
    let hkr : k ≤ r := by dsimp only [k]; omega
    IsSoftWordNodeEnergyRealization (u := l + ell) (v := r - ell) hq hpk hkr Φ (F J)
      (balancedIntervalSpace operation (4 * ell) hwidth l k)
      (balancedIntervalSpace operation (4 * ell) hwidth k r) p1 p2 p
  have hleaf := exists_leaf_energy hq Φ h0 h1
  have hnode (J : LongIntervalIndex L (4 * ell))
      (hJ : J.val ∈ balancedIntervalMergeList (4 * ell) hwidth p0 r0) :
      let l := J.val.1
      let r := J.val.2
      let k := l + (r - l) / 2
      ∀ p1 p2 : ℝ,
        IsRegionalLowerEnergyEstimate Φ l k (49 / 16) p1 →
        IsRegionalLowerEnergyEstimate Φ k r (49 / 16) p2 →
        ∃ p : ℝ, IsRegionalLowerEnergyEstimate Φ l r (49 / 16) p ∧ R J p1 p2 p := by
    intro l r k p1 p2 hp1 hp2
    exact realize_node_update hq (by omega) (by omega)
      Φ _ _ _ (hcallbacks J hJ) p1 p2 hp1 hp2
  obtain ⟨estimate, hgood, hshort, hlong⟩ :=
    exists_root_energy_with_node_relation Φ (4 * ell) hwidth R hleaf p0 r0 hp0r0 hr0L hnode
  refine ⟨estimate, hgood, hshort, ?_⟩
  intro J hJ
  exact hlong J hJ

end TNLean.MPS.AreaLaw.ALVV

end

end BalancedRegionalEnergy

section RegionalEnergyEstimate

/-!
## Native interval compressed energy estimates

The actual matrix on an interval is chosen before the candidate space.
A sufficiently viable candidate has compressed minimum within three of
that matrix's genuine minimum. Subtracting three gives a one-sided
estimate. This is a variational auxiliary for ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632, and its
correctness proof at lines 1793–1807. No filtering procedure or running
time is asserted here. The explicit candidate loss bound
`1 / (100 * (L + 1))` does not follow from a constant-accuracy tree.
The source energy estimate compresses the generated soft Hamiltonian;
closing that estimate requires its own quantitative energy argument.
-/

open ManyBody (interval mem_interval)

open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator TensorProduct Kronecker

namespace TNLean.MPS.AreaLaw

open Matrix

/-- Conjugation by a linear isometric equivalence, evaluated at a vector. -/
private theorem isometry_apply_of_conj_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : T.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
      T.symm.toContinuousLinearEquiv.toContinuousLinearMap = B) (v : E) :
    T (A v) = B (T v) := by
  rw [← h]
  exact congrArg (fun w ↦ T (A w)) (T.symm_apply_apply v).symm

/-- The native interval operator and its minimum are chosen before every
candidate. A candidate viable for the full original ground space has an
actual compressed minimum within three of the regional minimum.
Subtracting three gives a one-sided estimate. Auxiliary to ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632, and lines 1793–1807. -/
theorem exists_native_regional_compressed_energy_estimate {L q l r : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let H := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    let J := interval L l r
    let beta := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
    ∃ (K : Matrix (J → Fin q) (J → Fin q) ℂ) (hK : K.IsHermitian),
      ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 =
        ManyBody.place (X := fun _ ↦ Fin q) J K ∧
      let _ : Nonempty (J → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let e := minEigenvalue hK
      ∀ (δ : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))),
        0 ≤ δ → δ ≤ 1 / (100 * ((L : ℝ) + 1)) →
        Submodule.IsViable (F := EuclideanSpace ℂ ({x // x ∉ J} → Fin q)) δ S
          (G.map Tm.toLinearEquiv.toLinearMap) →
        ∃ (n : ℕ) (hn : Module.finrank ℂ S = n + 1),
          let lam := (S.orthogonalCompression_isSymmetric
            (isSymmetric_toEuclideanLin_iff.mpr hK)).eigenvalues hn (Fin.last n)
          e ≤ lam ∧ lam ≤ e + 3 ∧ e - 3 ≤ lam - 3 ∧ lam - 3 ≤ e := by
  classical
  intro config H hH G J beta tau U Phi Tm
  let : Nonempty (Fin L → Fin q) := config
  let : Nonempty (J → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  let σ0 : Fin L → Fin q := fun _ ↦ ⟨0, hq⟩
  let y0 := ((ManyBody.cutEquiv (fun _ ↦ Fin q) J) σ0).2
  let g : (J → Fin q) → (Fin L → Fin q) := fun x ↦
    (ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (x, y0)
  have hginj : Function.Injective g := by
    intro x y heq
    exact congrArg Prod.fst ((ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm.injective heq)
  let A := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
  let K := A.submatrix g g
  have hAs : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A J := by
    change _ ∈ ManyBody.supportedOperators _ _
    apply sum_mem
    intro i hi
    apply (Φ.mem i).mono
    intro v hv
    have hi' : l ≤ i.val ∧ i.val + 1 < r := (Finset.mem_filter.mp hi).2
    rw [mem_interval] at hv ⊢
    omega
  have hApos : A.PosSemidef := (Finset.sum_nonneg fun i _ ↦ h0 i).posSemidef
  have hK : K.IsHermitian := hApos.isHermitian.submatrix g
  have hAK : A = ManyBody.place (X := fun _ ↦ Fin q) J K := by
    obtain ⟨K', hAK'⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hAs
    have hKK' : K = K' := by
      ext x y
      change ManyBody.cutOperator J A (x, y0) (y, y0) = K' x y
      rw [hAK', ManyBody.cutOperator_place]
      simp
    rw [hKK']
    exact hAK'
  with_reducible_and_instances
    obtain ⟨e0, x0, hx0, hAx0, hC, hCnorm, hground, hproject⟩ :=
      exists_regional_ground_energy_bound hq hlr hrL Φ h0 h1
  have hKlow : (K - (e0 : ℂ) • 1).PosSemidef := by
    have hC' : (A - (e0 : ℂ) • 1).PosSemidef := hC
    have hsub := hC'.submatrix g
    change (A.submatrix g g - (e0 : ℂ) •
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ).submatrix g g).PosSemidef at hsub
    rw [submatrix_one g hginj] at hsub
    exact hsub
  have hlift (s : ℝ) : ManyBody.place (X := fun _ ↦ Fin q) J
      (K - (s : ℂ) • 1) = A - (s : ℂ) • 1 := by
    have hsub : ManyBody.place (X := fun _ ↦ Fin q) J (K - (s : ℂ) • 1) =
        ManyBody.place J K - ManyBody.place J ((s : ℂ) • 1) :=
      ManyBody.place_sub _ _
    rw [hsub, ManyBody.place_smul, ManyBody.place_one, ← hAK]
  let e := minEigenvalue hK
  have hKmin : (K - (e : ℂ) • 1).PosSemidef := sub_minEigenvalue_smul_one_posSemidef hK
  have hAlow : (A - (e : ℂ) • 1).PosSemidef := by
    rw [← hlift e]
    exact (hKmin.kronecker (PosSemidef.one :
      (1 : Matrix ({v : Fin L // v ∉ J} → Fin q)
        ({v : Fin L // v ∉ J} → Fin q) ℂ).PosSemidef)).submatrix
      (ManyBody.cutEquiv (fun _ ↦ Fin q) J)
  have he0 : e0 = e :=
    minEigenvalue_eq_of_attained_lower_bounds A K hK e0 x0 hx0 hAx0 hKlow hAlow
  have hTA (v : EuclideanSpace ℂ (Fin L → Fin q)) :
      Tm (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) A v) =
        TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) K)
          (1 : EuclideanSpace ℂ ({x // x ∉ J} → Fin q) →L[ℂ]
            EuclideanSpace ℂ ({x // x ∉ J} → Fin q)) (Tm v) := by
    have hmatrix : A = (∑ _i : Unit, (1 : Matrix ({v // v ∉ J} → Fin q)
        ({v // v ∉ J} → Fin q) ℂ) ⊗ₖ K).submatrix tau tau := by
      rw [hAK, Fintype.sum_unique]
      ext σ ρ
      exact mul_comm (K _ _) _
    have hconj := Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
      tau (fun _ : Unit ↦ 1) (fun _ : Unit ↦ K) A hmatrix
    simp only [Fintype.sum_unique, map_one] at hconj
    exact isometry_apply_of_conj_eq Tm _ _ hconj v
  refine ⟨K, hK, hAK, ?_⟩
  intro localConfig eChosen δ S hδ0 hδsmall hviable
  let V := (S.tensorProd (⊤ : Submodule ℂ (EuclideanSpace ℂ ({x // x ∉ J} → Fin q)))).comap
    Tm.toLinearEquiv.toLinearMap
  have hmap : V.map Tm.toLinearEquiv.toLinearMap = S.tensorProd
      (⊤ : Submodule ℂ (EuclideanSpace ℂ ({x // x ∉ J} → Fin q))) :=
    Submodule.map_comap_eq_of_surjective Tm.surjective _
  have hclose : Submodule.IsCloseTo δ V G := by
    apply (Submodule.isCloseTo_map_iff Tm).mp
    rw [hmap]
    exact hviable
  obtain ⟨_hwhole, v, hv, hvne, hvenergy⟩ := hproject δ V hδ0 hδsmall hclose
  have hAv : (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) A v) v).re ≤
      (e + 3) * ‖v‖ ^ 2 := by
    change (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (A - (e0 : ℂ) • 1) v) v).re ≤ 3 * ‖v‖ ^ 2 at hvenergy
    rw [he0] at hvenergy
    rw [Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one A e v] at hvenergy
    linarith only [hvenergy]
  have hwenergy : (inner ℂ
      (TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) K)
        (1 : EuclideanSpace ℂ ({x // x ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({x // x ∉ J} → Fin q)) (Tm v)) (Tm v)).re ≤
        (e + 3) * ‖Tm v‖ ^ 2 := by
    rw [← hTA v, Tm.inner_map_map, Tm.norm_map]
    exact hAv
  have hwne : Tm v ≠ 0 := by
    intro heq
    exact hvne (Tm.injective (heq.trans Tm.map_zero.symm))
  obtain ⟨n, hn, hlower, hlam⟩ := hK.exists_compression_min_between_of_tensor_energy
    S e (e + 3) hKmin hv hwne hwenergy
  refine ⟨n, hn, hlower, hlam, ?_, ?_⟩
  · exact sub_le_sub_right hlower 3
  · exact (sub_le_iff_le_add).mpr hlam

end TNLean.MPS.AreaLaw

end RegionalEnergyEstimate
