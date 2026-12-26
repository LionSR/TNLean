/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.EndpointRecovery
public import TNLean.MPS.MPDO.RFP.MomentTransfer
public import TNLean.MPS.MPDO.RFP.RelativeGibbs
import TNLean.MPS.MPDO.RFP.RecoveryDimension
import TNLean.Algebra.BoundedTracePowers
import QICLean.Entropy.Typical.PureCompression

/-!
# State decomposition from an endpoint reference

A two-site support condition and a linear operation on the two ends of
each open interval give joint recovery through three sites. An additional
description of the reference as one virtual insertion gives the two-site
case and sharpens the coefficient bound to the single-site dimension.
Commutation of the state with the reference follows from the moment bound.

The construction of this reference from the common Markov splitting
is a separate step. See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor.CommutingBond

variable {d D : ℕ} (B : CommutingBond d) (M : MPOTensor d D)

/-- The local requirements on the reference bond. The closing map
acts only on the two ends of the open state. Linearity suffices. -/
structure IsEndpointReference : Prop where
  /-- No forbidden bond occurs in the two-site marginal. -/
  support : B.bond_pos.supportProj * M.reducedBlockState 3 2 (by decide) =
    M.reducedBlockState 3 2 (by decide)
  /-- A single operation closes all the open marginals. -/
  closes : ∃ J : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, ∀ n : ℕ,
    onEndpoints (n + 1) J
      (M.reducedBlockState (n + 4) (n + 3) (by omega)) = B.product (by omega : 2 ≤ n + 3)
  /-- One virtual insertion realizes the same reference on every ring.
  This also handles two sites, where the full ring is not a proper marginal. -/
  insertion : ∃ X, ∀ n : ℕ, physCloseN M (n + 2) X = B.product (by omega : 2 ≤ n + 2)

private noncomputable def indices (n : ℕ) : Finset (Fin (n + 2) → Fin d) :=
  Finset.univ.filter fun i ↦
    (B.product_posSemidef (by omega : 2 ≤ n + 2)).isHermitian.eigenvalues i ≠ 0

private noncomputable def basis (n : ℕ) : Matrix (Fin (n + 2) → Fin d) (B.indices n) ℂ :=
  (B.product_posSemidef (by omega : 2 ≤ n + 2)).isHermitian.spectralSelectionEmbedding
    (B.indices n)

private noncomputable def weight (n : ℕ) (i : B.indices n) : ℝ :=
  (B.product_posSemidef (by omega : 2 ≤ n + 2)).isHermitian.eigenvalues i

private noncomputable def reference (n : ℕ) : Matrix (B.indices n) (B.indices n) ℂ :=
  diagonal fun i ↦ (B.weight n i : ℂ)

private noncomputable def state (n : ℕ) : Matrix (B.indices n) (B.indices n) ℂ :=
  (B.basis n)ᴴ * normalizedMPO M (n + 2) * B.basis n

private theorem weight_pos (n : ℕ) (i : B.indices n) : 0 < B.weight n i :=
  lt_of_le_of_ne ((B.product_posSemidef (by omega : 2 ≤ n + 2)).eigenvalues_nonneg i)
    (Finset.mem_filter.mp i.property).2.symm

private theorem reference_pos (n : ℕ) : (B.reference n).PosDef :=
  PosDef.diagonal fun i ↦ by exact_mod_cast B.weight_pos n i

private theorem isometry (n : ℕ) : (B.basis n)ᴴ * B.basis n = 1 :=
  IsHermitian.isIsometry_spectralSelectionEmbedding _ _

private theorem range_eq (n : ℕ) : B.basis n * (B.basis n)ᴴ =
    (B.product_posSemidef (by omega : 2 ≤ n + 2)).supportProj := by
  rw [basis, IsHermitian.spectralSelectionEmbedding_mul_conjTranspose,
    PosSemidef.supportProj, IsHermitian.supportProj_eq]
  rfl

private theorem intertwine (n : ℕ) :
    B.product (by omega : 2 ≤ n + 2) * B.basis n = B.basis n * B.reference n := by
  have hp := B.product_posSemidef (by omega : 2 ≤ n + 2)
  let U := hp.isHermitian.eigenvectorUnitary
  have he : B.product (by omega : 2 ≤ n + 2) * U.val =
      U.val * diagonal (fun i ↦ (hp.isHermitian.eigenvalues i : ℂ)) := by
    conv_lhs => lhs; rw [hp.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
    rfl
  ext i j
  have hj := congrArg (fun A ↦ A i j.val) he
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at hj
  rw [reference, Matrix.mul_diagonal, Matrix.mul_apply]
  exact hj

private theorem restore_reference (n : ℕ) :
    B.basis n * B.reference n * (B.basis n)ᴴ = B.product (by omega : 2 ≤ n + 2) := by
  rw [← B.intertwine, Matrix.mul_assoc, B.range_eq,
    (B.product_posSemidef (by omega : 2 ≤ n + 2)).mul_supportProj_self]

variable {B M}

private theorem state_pos (B : CommutingBond d) (hM : IsMPDO M) (n : ℕ) :
    (B.state M n).PosSemidef :=
  (normalizedMPO_posSemidef M (n + 2) (hM _ (by omega))).conjTranspose_mul_mul_same _

namespace IsEndpointReference

variable (b : B.IsEndpointReference M) (h : IsRFPViaTS M) (hM : IsMPDO M)
    (ht : (mpo M 1).trace ≠ 0)

include b h in
/-- Joint recovery through three sites. The short ring uses the virtual
insertion. All longer rings allow both ends to be held fixed. -/
theorem exists_channels_three (n : ℕ) :
    ∃ (C : ChainOperator d (n + 2) →ₗ[ℂ] ChainOperator d 3)
      (R : ChainOperator d 3 →ₗ[ℂ] ChainOperator d (n + 2)),
      IsChannel C ∧ IsChannel R ∧
      C (normalizedMPO M (n + 2)) = normalizedMPO M 3 ∧
      R (normalizedMPO M 3) = normalizedMPO M (n + 2) ∧
      C (B.product (by omega : 2 ≤ n + 2)) = B.product (by decide : 2 ≤ 3) ∧
      R (B.product (by decide : 2 ≤ 3)) = B.product (by omega : 2 ≤ n + 2) := by
  cases n with
  | zero =>
    obtain ⟨X, hX⟩ := b.insertion
    obtain ⟨C, R, hc, hr, hc', hr'⟩ := h.exists_block_channels 1
    obtain ⟨S, T, hs, ht, hs', ht'⟩ := h.exists_block_channels 2
    have hnorm (m : ℕ) (hm : 0 < m) :
        normalizedMPO M m = (mpo M 1).trace⁻¹ • physCloseN M m 1 := by
      rw [normalizedMPO, h.trace_mpo_eq hm, physCloseN_identity_eq_mpo]
    refine ⟨T.comp C, R.comp S, isChannel_comp hc ht, isChannel_comp hs hr, ?_, ?_, ?_, ?_⟩
    · rw [hnorm _ (by decide), hnorm 3 (by decide), map_smul, LinearMap.comp_apply, hc', ht']
    · rw [hnorm 3 (by decide), hnorm _ (by decide), map_smul, LinearMap.comp_apply, hs', hr']
    · rw [← hX 0, ← hX 1, LinearMap.comp_apply, hc', ht']
    · rw [← hX 0, ← hX 1, LinearMap.comp_apply, hs', hr']
  | succ n =>
    obtain ⟨C, R, hc, hr, hcρ, hrρ, hj⟩ := h.exists_joint_channels n
    obtain ⟨J, he⟩ := b.closes
    obtain ⟨hcG, hrG⟩ := hj J
    refine ⟨C, R, hc, hr, hcρ, hrρ, ?_, ?_⟩
    · rw [← he n, ← he 0]
      exact hcG
    · rw [← he n, ← he 0]
      exact hrG

include b h in
/-- The closed reference can be unnormalized, but its trace is independent
of the ring size, including the two-site ring. -/
theorem trace_product_eq_three (n : ℕ) :
    trace (B.product (by omega : 2 ≤ n + 2)) = trace (B.product (by decide : 2 ≤ 3)) := by
  obtain ⟨C, _, hc, _, _, _, hcG, _⟩ := b.exists_channels_three h n
  rw [← hcG, hc.tp]

include b h hM in
/-- The state is supported on the reference also at length two.
Transport the inclusion on three sites through the common channel. -/
theorem support_product (n : ℕ) :
    (B.product_posSemidef (by omega : 2 ≤ n + 2)).supportProj * normalizedMPO M (n + 2) =
      normalizedMPO M (n + 2) := by
  obtain ⟨_, R, _, hr, _, hrρ, _, hrG⟩ := b.exists_channels_three h n
  have hp := B.product_posSemidef (by decide : 2 ≤ 3)
  have he := hp.supportProj_mul_of_cpMap
    (B.product_support_normalizedMPO h hM b.support (by decide : 2 < 3)) hr.cp
  rw [hrρ, PosSemidef.supportProj_congr _ (B.product_posSemidef (by omega)) hrG] at he
  exact he

include b h hM in
private theorem restore_state (n : ℕ) :
    B.basis n * B.state M n * (B.basis n)ᴴ = normalizedMPO M (n + 2) := by
  apply (normalizedMPO_posSemidef M _ (hM _ (by omega))).restore_of_supportProj_mul
    (B.product_posSemidef (by omega : 2 ≤ n + 2))
    (b.support_product h hM n)
  rw [B.range_eq, PosSemidef.supportProj_mul_self]

include b h hM ht in
private theorem state_trace (n : ℕ) : (B.state M n).trace = 1 := by
  have he := normalizedMPO_trace M (n + 2) (by rw [h.trace_mpo_eq (by omega)]; exact ht)
  rw [← b.restore_state h hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc, B.isometry,
    Matrix.one_mul] at he
  exact he

include b h hM ht in
private theorem nonempty_indices (n : ℕ) : Nonempty (B.indices n) := by
  by_contra! hne
  have he := b.state_trace h hM ht n
  simp [Matrix.trace] at he

include b h hM ht in
private theorem recover (n : ℕ) :
    ∃ (C : Matrix (B.indices n) (B.indices n) ℂ →ₗ[ℂ] Matrix (B.indices 1) (B.indices 1) ℂ)
      (R : Matrix (B.indices 1) (B.indices 1) ℂ →ₗ[ℂ] Matrix (B.indices n) (B.indices n) ℂ),
      IsChannel C ∧ IsChannel R ∧
      C (B.reference n) = B.reference 1 ∧ R (B.reference 1) = B.reference n ∧
      C (B.state M n) = B.state M 1 ∧ R (B.state M 1) = B.state M n := by
  have hn := b.nonempty_indices h hM ht n
  have : Nonempty (B.indices 1) := b.nonempty_indices h hM ht 1
  obtain ⟨C, R, hc, hr, hcρ, hrρ, hcG, hrG⟩ := b.exists_channels_three h n
  obtain ⟨C', hc', hce⟩ := exists_isChannel_in_coordinates (B.isometry n) (B.isometry 1) hc
  obtain ⟨R', hr', hre⟩ := exists_isChannel_in_coordinates (B.isometry 1) (B.isometry n) hr
  refine ⟨C', R', hc', hr', hce _ _ ?_, hre _ _ ?_, hce _ _ ?_, hre _ _ ?_⟩
  · rw [B.restore_reference, B.restore_reference]
    exact hcG
  · rw [B.restore_reference, B.restore_reference]
    exact hrG
  · rw [b.restore_state h hM, b.restore_state h hM]
    exact hcρ
  · rw [b.restore_state h hM, b.restore_state h hM]
    exact hrρ

include b h hM ht in
private theorem moment_bound :
    ∃ L : ℝ, ∀ n q : ℕ, ‖modularMoment (B.reference n) (B.state M n) q‖ ≤ L ^ q := by
  obtain ⟨L, hl⟩ := (Set.finite_range
    (fun p : B.indices 1 × B.indices 1 ↦ B.weight 1 p.1 / B.weight 1 p.2)).bddAbove
  refine ⟨max 0 L, ?_⟩
  intro n q
  obtain ⟨C, R, hc, hr, hcG, hrG, hcX, hrX⟩ := b.recover h hM ht n
  apply norm_modularMoment_le (B.weight_pos n) (B.state_pos hM n)
    (b.state_trace h hM ht n) (le_max_left _ _)
  intro i j hij
  obtain ⟨a, a', ha⟩ := IsWeightPreserving.exists_ratio_of_channels
    (B.weight_pos n) (B.weight_pos 1) hc hr hcG hrG hcX hrX hij
  rw [ha]
  exact le_trans (hl ⟨(a, a'), rfl⟩) (le_max_right _ _)

include b h hM ht in
private theorem reference_commute (n : ℕ) : Commute (B.reference n) (B.state M n) := by
  obtain ⟨L, hl⟩ := b.moment_bound h hM ht
  let Z := (mpo M 1).trace ^ 2
  have hz : 0 < ‖Z‖ := norm_pos_iff.mpr (pow_ne_zero _ ht)
  let r := d * d * D * (d * d) * D
  refine commute_of_modularMoment_bounded (B.weight_pos n) (B.state_pos hM n).isHermitian
    (C := (r : ℝ) / ‖Z‖) ?_
  intro q
  obtain ⟨T, he⟩ := B.exists_moment_transfer h ht q
  have he' (m : ℕ) : trace (T ^ (m + 2)) = Z * modularMoment (B.reference m) (B.state M m) q :=
    he (by omega : 2 ≤ m + 2) (B.reference_pos m) (B.isometry m) (B.intertwine m)
      (b.restore_state h hM m)
  have hb (N : ℕ) (hN : 2 ≤ N) : ‖trace (T ^ N)‖ ≤ ‖Z‖ * L ^ q := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
    rw [hm, Nat.add_comm, he', norm_mul]
    exact mul_le_mul_of_nonneg_left (hl m q) (norm_nonneg _)
  change ‖modularMoment (B.reference n) (B.state M n) q‖ ≤ (r : ℝ) / ‖Z‖
  rw [le_div_iff₀' hz, ← norm_mul, ← he']
  simpa only [Fintype.card_fin] using norm_trace_pow_le_card_of_bounded T hb (n + 2)

include b h hM ht in
/-- Commutation with the reference product follows from the endpoint
description. It is not required of the periodic state in advance. -/
theorem commute_product (n : ℕ) :
    Commute (B.product (by omega : 2 ≤ n + 2)) (normalizedMPO M (n + 2)) := by
  have hc := b.reference_commute h hM ht n
  rw [← B.restore_reference, ← b.restore_state h hM, commute_iff_eq]
  have he (X Y : Matrix (B.indices n) (B.indices n) ℂ) :
      B.basis n * X * (B.basis n)ᴴ * (B.basis n * Y * (B.basis n)ᴴ) =
        B.basis n * (X * Y) * (B.basis n)ᴴ := by
    rw [Matrix.mul_assoc _ (B.basis n)ᴴ, ← Matrix.mul_assoc (B.basis n)ᴴ,
      ← Matrix.mul_assoc (B.basis n)ᴴ, B.isometry, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [he, he, hc.eq]

include b h hM ht in
private theorem count_one_site :
    (relativeCoefficients (B.reference 1) (B.state M 1)).card ≤ d := by
  obtain ⟨X, hX⟩ := b.insertion
  obtain ⟨C, R, hc, hr, hc', hr'⟩ := h.exists_block_channels 2
  let e := Equiv.funUnique (Fin 1) (Fin d)
  let A := (equivReindexMap e).comp C
  let T := R.comp (equivReindexMap e.symm)
  have ha : IsChannel A := isChannel_comp hc (equivReindexMap_isChannel e)
  have ht' : IsChannel T := isChannel_comp (equivReindexMap_isChannel e.symm) hr
  have he (Y) : T (A (physCloseN M 3 Y)) = physCloseN M 3 Y := by
    have hu (Z) : equivReindexMap e.symm (equivReindexMap e Z) = Z := by
      ext
      simp [equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]
    simp only [T, A, LinearMap.comp_apply, hu, hc', hr']
  have hn := b.nonempty_indices h hM ht 1
  refine relativeCoefficients_card_le_of_recovery (B.reference_pos 1) (B.state_pos hM 1)
    (B.isometry 1) ha ht' ?_ ?_
  · rw [B.restore_reference, ← hX 1, he]
  · rw [b.restore_state h hM, normalizedMPO, ← physCloseN_identity_eq_mpo, map_smul,
      map_smul, he]

include b h hM ht in
/-- **State decomposition from an endpoint reference.** There is a fixed
set of at most `d` positive real coefficients. For every length at
least two the normalized state is the Gibbs factor of the fixed
interaction times a weighted sum of orthogonal commuting projections.
The translates of that interaction commute by `interaction_commute`.
The probabilities of the spectral sectors are fixed and strictly positive. -/
theorem exists_gibbs_projections :
    ∃ (s : Finset ℝ) (p : ℝ → ℝ), s.card ≤ d ∧ (∀ t ∈ s, 0 < t) ∧ (∀ t ∈ s, 0 < p t) ∧
      ∀ n : ℕ, ∃ P : ℝ → ChainOperator d (n + 2),
        (∀ t, IsOrthogonalProjection (P t)) ∧ (∀ t u, t ≠ u → P t * P u = 0) ∧
        (∀ t, Commute (P t) (B.hamiltonian (by omega : 2 ≤ n + 2))) ∧
        (∀ t ∈ s, trace (normalizedMPO M (n + 2) * P t) = (p t : ℂ)) ∧
        normalizedMPO M (n + 2) = exp (-B.hamiltonian (by omega : 2 ≤ n + 2)) *
          ∑ t ∈ s, (t : ℂ) • P t := by
  classical
  let s := relativeCoefficients (B.reference 1) (B.state M 1)
  obtain ⟨_, hpos⟩ := relativeCoefficients_spec (B.reference 1) (B.state_pos hM 1)
  have he (z : ℂ) (hz : z ∈ s) : (z.re : ℂ) = z := by
    obtain ⟨t, _, rfl⟩ := hpos z hz
    rfl
  have hmem {t : ℝ} (ht' : t ∈ s.image Complex.re) : (t : ℂ) ∈ s := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht'
    rwa [he z hz]
  let p := relativeSectorMass (B.reference 1) (B.state M 1)
  have hmass {t : ℝ} (ht' : t ∈ s.image Complex.re) : 0 < p t :=
    relativeSectorMass_pos (B.reference_pos 1) (B.state_pos hM 1) (hmem ht')
  refine ⟨s.image Complex.re, fun t ↦ (p t).re,
    Finset.card_image_le.trans (b.count_one_site h hM ht), ?_,
    fun _ ht' ↦ (Complex.pos_iff.mp (hmass ht')).1, ?_⟩
  · intro t ht'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨u, hu, rfl⟩ := hpos z hz
    exact hu
  · intro n
    obtain ⟨C, R, hc, hr, hcG, hrG, hcX, hrX⟩ := b.recover h hM ht n
    have hn : 2 ≤ n + 2 := by omega
    obtain ⟨P, hp, ho, hpH, hprob, heq⟩ := exists_relative_gibbs_projections
      (B.reference_pos n) (B.reference_pos 1) (B.state_pos hM n)
      (b.reference_commute h hM ht n) hc hr hcG hrG hcX hrX (B.isometry n)
      (B.hamiltonian_isHermitian hn)
      (B.exp_neg_hamiltonian_mul hn (B.reference_pos n) (B.intertwine n))
    refine ⟨fun t ↦ P t, fun t ↦ hp t,
      fun t u htu ↦ ho _ _ (by exact_mod_cast htu), fun t ↦ hpH t, ?_, ?_⟩
    · intro t ht'
      have htr := hprob t (hmem ht')
      rw [b.restore_state h hM] at htr
      exact htr.trans (Complex.ext rfl (Complex.pos_iff.mp (hmass ht')).2.symm)
    rw [b.restore_state h hM] at heq
    rw [heq, Finset.sum_image]
    · congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      dsimp only
      rw [he z hz]
    · intro z hz w hw hzw
      exact (he z hz).symm.trans ((congrArg Complex.ofReal hzw).trans (he w hw))

end IsEndpointReference

end MPOTensor.CommutingBond
