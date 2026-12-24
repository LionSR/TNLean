/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.SpectatorTransport
public import QICLean.Kraus.PrimitiveFixedPoint
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.C3Threshold

/-!
# The fixed-final-volume open-chain C3 estimate

This file compares Nachtergaele's local open-chain martingale product with the
corresponding operators in one fixed final-volume Hilbert space.  The proof
handles the two boundary ranges separately and uses right-spectator conjugacy
for every remaining active index.

## References

* Nachtergaele, arXiv:cond-mat/9410110, condition C3, lines 1083--1094.
* Nachtergaele, arXiv:cond-mat/9410110, proof of Theorem 2.1(i), lines 1178--1259.
-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Before the first full interaction window fits, the fixed-ambient prefix
Hamiltonian vanishes. -/
theorem hamiltonian_prefix_parentChainInteraction_eq_zero_of_lt
    (A : MPTensor α (Fin D)) {L N n : ℕ} (hnL : n < L) :
    Matrix.toEuclideanLin
        ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤ n).hamiltonian = 0 := by
  rw [ManyBody.Interaction.hamiltonian_restrict,
    Finset.filter_false_of_mem fun i _ ↦ by omega, ManyBody.Interaction.partialHamiltonian_empty,
    map_zero]

/-- Before the first full interaction window fits, the fixed-ambient ground
projection is the identity. -/
theorem openPrefixGroundProjectionES_eq_one_of_lt
    (A : MPTensor α (Fin D)) {L N n : ℕ} (hnL : n < L) :
    openPrefixGroundProjectionES A L N n = 1 := by
  have hzero := hamiltonian_prefix_parentChainInteraction_eq_zero_of_lt A (N := N) hnL
  simp only [openPrefixGroundProjectionES, hzero, LinearMap.ker_zero,
    Submodule.starProjection_top']
  rfl

/-- For indices strictly below the C3 endpoint, the fixed-ambient martingale
difference vanishes because both adjacent prefix Hamiltonians are zero. -/
theorem fixedAmbient_martingaleDifference_eq_zero_of_lt
    (A : MPTensor α (Fin D)) {l N n : ℕ} (hnl : n < l) :
    (fixedAmbientNestedGroundProjectionsES A (l + 1) N).martingaleDifference n = 0 := by
  rw [FrustrationFree.NestedGroundProjections.martingaleDifference]
  change openPrefixGroundProjectionES A (l + 1) N n -
      openPrefixGroundProjectionES A (l + 1) N (n + 1) = 0
  rw [openPrefixGroundProjectionES_eq_one_of_lt A (by omega),
    openPrefixGroundProjectionES_eq_one_of_lt A (by omega), sub_self]

/-- At the first full-window prefix, the prefix and local-interval Hamiltonians
are the same single local interaction. -/
theorem hamiltonian_prefix_parentChainInteraction_eq_restrict_at_endpoint
    (A : MPTensor α (Fin D)) (L N : ℕ) :
    Matrix.toEuclideanLin
        ((parentChainInteraction A L N).restrict fun i ↦ i.val + L ≤ L).hamiltonian =
      Matrix.toEuclideanLin
          ((parentChainInteraction A L N).restrict fun i ↦ L - L ≤ i.val ∧ i.val + L ≤
              L).hamiltonian := by
  rw [ManyBody.Interaction.hamiltonian_restrict, ManyBody.Interaction.hamiltonian_restrict,
    Finset.filter_congr fun i _ ↦ (by simp : i.val + L ≤ L ↔ L - L ≤ i.val ∧ i.val + L ≤ L)]

/-- At the endpoint \(n=l\), the local ground projection is the next prefix
ground projection. -/
theorem openIntervalGroundProjectionES_at_endpoint
    (A : MPTensor α (Fin D)) (l N : ℕ) :
    openIntervalGroundProjectionES A (l + 1) l N l =
      openPrefixGroundProjectionES A (l + 1) N (l + 1) := by
  have hHamiltonian :=
    hamiltonian_prefix_parentChainInteraction_eq_restrict_at_endpoint A (l + 1) N
  have hker :
      LinearMap.ker
          (Matrix.toEuclideanLin
              ((parentChainInteraction A (l + 1) N).restrict fun i ↦ l + 1 - (l + 1) ≤ i.val ∧
                  i.val + (l + 1) ≤ l + 1).hamiltonian) =
        LinearMap.ker
            (Matrix.toEuclideanLin
                ((parentChainInteraction A (l + 1) N).restrict fun i ↦ i.val + (l + 1) ≤ l +
                    1).hamiltonian) :=
    congrArg LinearMap.ker hHamiltonian.symm
  simp only [openIntervalGroundProjectionES, openPrefixGroundProjectionES]
  exact congrArg (fun U : Submodule ℂ (EuclideanSpace ℂ (Fin N → α)) =>
    U.starProjection.toLinearMap) hker

/-- Nachtergaele's C3 product vanishes at the endpoint \(n=l\):
\(Q_l E_l = G_{[0,l+1)} (1 - G_{[0,l+1)}) = 0\). -/
theorem openIntervalGroundProjectionES_comp_martingaleDifference_at_endpoint
    (A : MPTensor α (Fin D)) (l N : ℕ) :
    (openIntervalGroundProjectionES A (l + 1) l N l).comp
        ((fixedAmbientNestedGroundProjectionsES A (l + 1) N).martingaleDifference l) = 0 := by
  rw [FrustrationFree.NestedGroundProjections.martingaleDifference]
  change (openIntervalGroundProjectionES A (l + 1) l N l).comp
      (openPrefixGroundProjectionES A (l + 1) N l -
        openPrefixGroundProjectionES A (l + 1) N (l + 1)) = 0
  rw [openPrefixGroundProjectionES_eq_one_of_lt A (by omega),
    openIntervalGroundProjectionES_at_endpoint A l N,
    LinearMap.comp_sub]
  let P := openPrefixGroundProjectionES A (l + 1) N (l + 1)
  change P * 1 - P * P = 0
  rw [mul_one]
  apply sub_eq_zero.mpr
  simpa only [P, fixedAmbientNestedGroundProjectionsES] using
    ((fixedAmbientNestedGroundProjectionsES A (l + 1) N).isSymmetricProjection (l + 1)
      |>.isIdempotentElem.eq).symm

/-- After splitting off the right spectators, the fixed-ambient martingale
component is the fiberwise extension of the physical open-chain component. -/
theorem fixedAmbient_martingaleDifference_conj_rightSpectatorConfigLinearIsometryEquiv
    {A : MPTensor α (Fin D)} [NeZero D] {K l r : ℕ}
    (hInj : Kraus.IsNBlkInjective A l) (hl : 0 < l) (hK : 0 < K) :
    (rightSpectatorConfigLinearIsometryEquiv (K + l + 1) r).toLinearEquiv.toLinearMap.comp
        (((fixedAmbientNestedGroundProjectionsES A (l + 1)
          ((K + l + 1) + r)).martingaleDifference (K + l)).comp
          (rightSpectatorConfigLinearIsometryEquiv
            (K + l + 1) r).symm.toLinearEquiv.toLinearMap) =
      (ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α))
        (openChainMartingaleDifferenceES A K l)).toLinearMap := by
  have hleft :=
    openPrefixGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv
      (r := r) hInj hl (show l + 1 ≤ K + l by omega)
  have hwhole :=
    openPrefixWholeGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv
      (r := r) hInj hl (show l + 1 ≤ K + l + 1 by omega)
  rw [FrustrationFree.NestedGroundProjections.martingaleDifference]
  change (rightSpectatorConfigLinearIsometryEquiv (K + l + 1) r).toLinearEquiv.toLinearMap.comp
      ((openPrefixGroundProjectionES A (l + 1) ((K + l + 1) + r) (K + l) -
        openPrefixGroundProjectionES A (l + 1) ((K + l + 1) + r) (K + l + 1)).comp
        (rightSpectatorConfigLinearIsometryEquiv
          (K + l + 1) r).symm.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.sub_comp, LinearMap.comp_sub]
  rw [hleft, hwhole]
  exact congrArg ContinuousLinearMap.toLinearMap
    (ContinuousLinearMap.rightFiberwiseMap_sub
      (S := (Fin r → α)) (openChainLeftGroundProjectionES A (K + l))
        ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection).symm

/-- Conjugating the fixed C3 product gives the fiberwise extension of the
physical open-chain C3 product. -/
theorem openIntervalGroundProjectionES_comp_martingaleDifference_conj_rightSpectator
    {A : MPTensor α (Fin D)} [NeZero D] {K l r : ℕ}
    (hInj : Kraus.IsNBlkInjective A l) (hl : 0 < l) (hK : 0 < K) :
    (rightSpectatorConfigLinearIsometryEquiv (K + (l + 1)) r).toLinearEquiv.toLinearMap.comp
        (((openIntervalGroundProjectionES A (l + 1) l
          ((K + (l + 1)) + r) (K + l)).comp
          ((fixedAmbientNestedGroundProjectionsES A (l + 1)
            ((K + (l + 1)) + r)).martingaleDifference (K + l))).comp
          (rightSpectatorConfigLinearIsometryEquiv
            (K + (l + 1)) r).symm.toLinearEquiv.toLinearMap) =
      (ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α))
        (openChainTailGroundProjectionES A K (l + 1) ∘L
          openChainMartingaleDifferenceES A K l)).toLinearMap := by
  let U := rightSpectatorConfigLinearIsometryEquiv (α := α) (K + (l + 1)) r
  let Q := openIntervalGroundProjectionES A (l + 1) l
    ((K + (l + 1)) + r) (K + l)
  let E := (fixedAmbientNestedGroundProjectionsES A (l + 1)
    ((K + (l + 1)) + r)).martingaleDifference (K + l)
  let q := openChainTailGroundProjectionES A K (l + 1)
  let e := openChainMartingaleDifferenceES A K l
  have hQ :=
    openIntervalGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv
      A (K := K) (l := l) (r := r)
  have hE :=
    fixedAmbient_martingaleDifference_conj_rightSpectatorConfigLinearIsometryEquiv
      (r := r) hInj hl hK
  apply LinearMap.ext
  intro x
  change U (Q (E (U.symm x))) =
    ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α)) (q.comp e) x
  have hQx := LinearMap.congr_fun hQ (U (E (U.symm x)))
  change U (Q (U.symm (U (E (U.symm x))))) =
    ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α)) q (U (E (U.symm x))) at hQx
  rw [LinearIsometryEquiv.symm_apply_apply] at hQx
  have hEx := LinearMap.congr_fun hE x
  change U (E (U.symm x)) =
    ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α)) e x at hEx
  rw [hEx] at hQx
  exact hQx

/-- The fixed-volume C3 product has norm at most that of its physical
open-chain representative.  This inequality also covers an empty spectator
configuration type. -/
theorem norm_openIntervalGroundProjectionES_comp_martingaleDifference_le_openChain
    {A : MPTensor α (Fin D)} [NeZero D] {K l r : ℕ}
    (hInj : Kraus.IsNBlkInjective A l) (hl : 0 < l) (hK : 0 < K) :
    ‖LinearMap.toContinuousLinearMap
        ((openIntervalGroundProjectionES A (l + 1) l
          ((K + (l + 1)) + r) (K + l)).comp
          ((fixedAmbientNestedGroundProjectionsES A (l + 1)
            ((K + (l + 1)) + r)).martingaleDifference (K + l)))‖ ≤
      ‖openChainTailGroundProjectionES A K (l + 1) ∘L
        openChainMartingaleDifferenceES A K l‖ := by
  let U := rightSpectatorConfigLinearIsometryEquiv (α := α) (K + (l + 1)) r
  let T := LinearMap.toContinuousLinearMap
    ((openIntervalGroundProjectionES A (l + 1) l
      ((K + (l + 1)) + r) (K + l)).comp
      ((fixedAmbientNestedGroundProjectionsES A (l + 1)
        ((K + (l + 1)) + r)).martingaleDifference (K + l)))
  let t := openChainTailGroundProjectionES A K (l + 1) ∘L
    openChainMartingaleDifferenceES A K l
  have hconj :=
    openIntervalGroundProjectionES_comp_martingaleDifference_conj_rightSpectator
      (r := r) hInj hl hK
  have hconjCLM :
      U.toLinearIsometry.toContinuousLinearMap.comp
          (T.comp U.symm.toLinearIsometry.toContinuousLinearMap) =
        ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α)) t := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun hconj x
  calc
    ‖T‖ = ‖U.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp U.symm.toLinearIsometry.toContinuousLinearMap)‖ :=
      (ContinuousLinearMap.norm_conj_linearIsometryEquiv U T).symm
    _ = ‖ContinuousLinearMap.rightFiberwiseMap (S := (Fin r → α)) t‖ :=
      congrArg norm hconjCLM
    _ ≤ ‖t‖ := ContinuousLinearMap.norm_rightFiberwiseMap_le t

/-- A uniform bound for the physical open-chain martingale products gives
exactly the same bound at every index of every fixed final volume. The
products at the early indices vanish. -/
theorem fixedAmbient_martingaleDifference_norm_le_of_openChain
    [NeZero D] {A : MPTensor α (Fin D)} {l : ℕ} (hl : 1 < l)
    (hInj : Kraus.IsNBlkInjective A l) {ε : ℝ} (hε : 0 ≤ ε)
    (hOpen : ∀ K : ℕ, 0 < K →
      ‖openChainTailGroundProjectionES A K (l + 1) ∘L
        openChainMartingaleDifferenceES A K l‖ ≤ ε)
    (N n : ℕ) (hnN : n < N) :
    ‖LinearMap.toContinuousLinearMap
      ((openIntervalGroundProjectionES A (l + 1) l N n).comp
        ((fixedAmbientNestedGroundProjectionsES A (l + 1) N).martingaleDifference n))‖ ≤
      ε := by
  rcases lt_trichotomy n l with hnl | rfl | hln
  · rw [fixedAmbient_martingaleDifference_eq_zero_of_lt A hnl,
      LinearMap.comp_zero]
    simpa only [map_zero, norm_zero] using hε
  · rw [openIntervalGroundProjectionES_comp_martingaleDifference_at_endpoint A n N]
    simpa using hε
  · obtain ⟨K, rfl⟩ : ∃ K, n = K + l := ⟨n - l, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, N = (K + (l + 1)) + r :=
      ⟨N - (K + (l + 1)), by omega⟩
    exact (norm_openIntervalGroundProjectionES_comp_martingaleDifference_le_openChain
      (r := r) hInj hl.le (by omega)).trans (hOpen K (by omega))

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A primitive MPS satisfies Nachtergaele's C3 bound on every active index of
the fixed final-volume filtration.  The same overlap length and coefficient as
in the physical open-chain estimate are used. -/
theorem exists_fixedAmbient_martingaleDifference_norm_lt_c3_threshold
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ l : ℕ, ∃ ε : ℝ, ∃ _hl : 1 < l, ∃ _hInj : Kraus.IsNBlkInjective A l,
      0 ≤ ε ∧ ε < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) ∧
      ∀ (N n : ℕ), n < N →
        ‖LinearMap.toContinuousLinearMap
          ((openIntervalGroundProjectionES A (l + 1) l N n).comp
            ((fixedAmbientNestedGroundProjectionsES A (l + 1) N).martingaleDifference n))‖ ≤
          ε := by
  obtain ⟨l, ε, hl, hInj, hε, hε_lt, hOpen⟩ :=
    hP.exists_openChain_martingaleDifference_norm_lt_c3_threshold hρ
  exact ⟨l, ε, hl, hInj, hε, hε_lt,
    fixedAmbient_martingaleDifference_norm_le_of_openChain hl hInj hε hOpen⟩

end Kraus.HasComplementaryFixedPointGap
