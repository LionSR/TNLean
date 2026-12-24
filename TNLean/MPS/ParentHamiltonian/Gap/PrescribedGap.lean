/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.Gap.PrescribedOpenGap
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.FixedAmbientMartingaleBound
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.OpenParentGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.C3Threshold
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Prescribed gaps for sufficiently long parent interactions

For every \(0<\eta<1\), a primitive tensor has canonical parent gap at
least \(1-\eta\) at every sufficiently large interaction range and every
sufficiently long periodic chain, and so has every normal tensor, since
primitive normalization does not change the Hamiltonians. The same conclusion
holds for sums of inequivalent normal blocks at sufficiently large even ranges.
The local interactions are orthogonal projectors with coefficient one.

These are quantitative consequences of Nachtergaele's projector decay and
martingale bounds, arXiv:cond-mat/9410110, Theorem 2.1 and Section 6, together
with the finite-range comparison in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`. The interaction range
increases with the requested lower bound; no improvement at a fixed shorter
range is asserted.
-/

@[expose] public section

open MPTensor

open Filter
open scoped Topology ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A gap \(1-\eta/2\) of the open-chain parent Hamiltonian on a sufficiently long comparison
window implies the gap \(1-\eta\) of the Hamiltonian of the parent interaction on the ring; each
gap is stated above the kernel: every eigenvalue is `0` or at least the gap. The explicit window
condition is \(2(R-1)^2\le m\eta\), where \(m\) counts local interactions. -/
theorem hamiltonian_parentRingInteraction_gap_ge_one_sub_of_open_gap
    (A : MPTensor α (Fin D)) {R m : ℕ} (hR : 1 ≤ R) (hmR : R ≤ m)
    {η : ℝ} (hη : 0 < η) (hηone : η < 1)
    (hmη : 2 * ((R : ℝ) - 1) ^ 2 ≤ (m : ℝ) * η)
    (hOpen : ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R (m + R - 1)).hamiltonian) z →
        z = 0 ∨ (((1 - η / 2 : ℝ)) : ℂ) ≤ z)
    (N : ℕ) (hN : 2 * m ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) z →
        z = 0 ∨ (((1 - η) : ℝ) : ℂ) ≤ z := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmR' : (R : ℝ) ≤ m := by exact_mod_cast hmR
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one (hR'.trans hmR')
  have hden : 0 < (m : ℝ) - R + 1 := by linarith
  have hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * (1 - η / 2) := by
    linarith [mul_pos hmpos (sub_pos.mpr hηone)]
  have hcoef : 1 - η ≤
      ((m : ℝ) * (1 - η / 2) - ((R : ℝ) - 1) ^ 2) /
        ((m : ℝ) - R + 1) := by
    apply (le_div_iff₀ hden).2
    linarith [mul_nonneg (sub_pos.mpr hηone).le (sub_nonneg.mpr hR')]
  obtain ⟨_, hGap⟩ :=
    hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
      A hR hmR hnum hOpen
  exact ManyBody.forall_hasEigenvalue_mono hcoef (hGap N hN)

/-- Every sufficiently long canonical interaction of a primitive tensor has
periodic gap at least \(1-\eta\). A comparison window containing \(m\)
interactions suffices when \(l+1\le m\) and \(2l^2\le m\eta\); the
periodic chain then needs at least \(2m\) sites. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.eventually_parentRingInteraction_gap_ge_one_sub
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {η : ℝ}
    (hη : 0 < η) (hηone : η < 1) :
    ∀ᶠ l : ℕ in atTop, ∀ (m : ℕ) (hm : l + 1 ≤ m),
      2 * (l : ℝ) ^ 2 ≤ (m : ℝ) * η →
      ∀ (N : ℕ) (hN : 2 * m ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction A (l + 1) N).hamiltonian) z →
          z = 0 ∨ (((1 - η) : ℝ) : ℂ) ≤ z := by
  filter_upwards [hP.eventually_openChain_groundProjection_defect_mul_sqrt_lt hρ
    (div_pos hη (by norm_num : (0 : ℝ) < 4))] with l hl
  obtain ⟨hl, hInj, ε, hε, hsmall, hDefect⟩ := hl
  have hsqrt : 0 < Real.sqrt ((l + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hεlt : ε < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) := by
    apply (lt_div_iff₀ hsqrt).2
    linarith
  have hcoef : 1 - η / 2 ≤ (1 - ε * Real.sqrt ((l + 1 : ℕ) : ℝ)) ^ 2 := by
    linarith [sq_nonneg (ε * Real.sqrt ((l + 1 : ℕ) : ℝ))]
  have hC3 : ∀ (K : ℕ) (hK : 0 < K),
      ‖openChainTailGroundProjectionES A K (l + 1) ∘L
        openChainMartingaleDifferenceES A K l‖ ≤ ε := by
    intro K hK
    rw [openChainTailGroundProjection_comp_martingaleDifference]
    exact hDefect K
  intro m hm hmη N hN
  refine hamiltonian_parentRingInteraction_gap_ge_one_sub_of_open_gap A (by omega) hm hη hηone
    (by simpa using hmη) ?_ N hN
  exact ManyBody.forall_hasEigenvalue_mono hcoef
    (hamiltonian_parentChainInteraction_gap_of_fixedAmbient_c3 A hε hεlt
      (fun n hn ↦ fixedAmbient_martingaleDifference_norm_le_of_openChain hl hInj hε hC3
        _ n (Finset.mem_range.mp hn)))

/-- The prescribed-gap conclusion for an arbitrary normal tensor, with no
normalization hypothesis. Primitive normalization preserves each parent
Hamiltonian exactly, so the same interaction and chain-length bounds apply. -/
theorem eventually_hamiltonian_parentRingInteraction_gap_ge_one_sub_of_isNormal
    [NeZero D] {A : MPTensor α (Fin D)} (hA : Kraus.IsNormal A)
    {η : ℝ} (hη : 0 < η) (hηone : η < 1) :
    ∀ᶠ l : ℕ in atTop, ∀ (m : ℕ) (hm : l + 1 ≤ m),
      2 * (l : ℝ) ^ 2 ≤ (m : ℝ) * η →
      ∀ (N : ℕ) (hN : 2 * m ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction A (l + 1) N).hamiltonian) z →
          z = 0 ∨ (((1 - η) : ℝ) : ℂ) ≤ z := by
  obtain ⟨B, _, ρ, _, _, _, hP, hρ, hGS, _, _⟩ :=
    exists_hasComplementaryFixedPointGap_gauge_of_isNormal hA
  filter_upwards [hP.eventually_parentRingInteraction_gap_ge_one_sub hρ hη hηone]
    with l hl
  intro m hm hmη N hN
  have : NeZero N := ⟨by omega⟩
  rw [hamiltonian_parentRingInteraction_eq_of_groundSpace_eq (hGS (l + 1)) N]
  exact hl m hm hmη N hN

/-- For a weighted sum of normal blocks, no two of them related by a gauge and a scalar, every
sufficiently large even interaction range has periodic gap at least \(1-\eta\) at all
sufficiently large chain lengths. The block weights are nonzero; the local interactions are
orthogonal projectors with coefficient one, and the blocks need no normalization. The open-chain
gap is at least \(1-\eta/2\), and a sufficiently long comparison window loses at most
\(\eta/2\). -/
theorem eventually_toTensorFromBlocks_hamiltonian_parentRingInteraction_gap_ge_one_sub_of_isNormal
    {r : ℕ} {dim : Fin r → ℕ} [Nonempty α] [∀ j, NeZero (dim j)]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hNormal : ∀ j, Kraus.IsNormal (A j))
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    {η : ℝ} (hη : 0 < η) (hηone : η < 1) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin
          (parentRingInteraction
            (toTensorFromBlocks (μ := μ) A) (2 * p) N).hamiltonian) z →
          z = 0 ∨ (((1 - η) : ℝ) : ℂ) ≤ z := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_toTensorFromBlocks_hamiltonian_parentChainInteraction_gap_ge_one_sub_of_isNormal
      μ A hμ hNormal hDistinct (half_pos hη) (by linarith)] with p hp hOpen
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (((2 * p : ℕ) : ℝ) - 1) ^ 2 / η)
  refine (eventually_ge_atTop (2 * max n (2 * p))).mono fun N hN _ ↦
    hamiltonian_parentRingInteraction_gap_ge_one_sub_of_open_gap _ (by omega) (le_max_right _ _)
      hη hηone (((div_lt_iff₀ hη).mp hn).le.trans ?_) (hOpen _ (by omega)) N hN
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) hη.le

end MPSTensor
