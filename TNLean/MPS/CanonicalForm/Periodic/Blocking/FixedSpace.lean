/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Periodic.Blocking.StepOrbitSectors
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.HLift
import QICLean.Channel.KrausMap.SingleKrausPositivity
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.OrbitSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorRelation

/-!
# Periods of fixed points after blocking

The fixed space of a positive power has finite-order dynamics. Its vectors
supported on one step-orbit projection are scalar multiples of that projection.
Lifting invariant projections from a compressed block then proves irreducibility.
Together with the exact peripheral spectrum, this proves the prescribed-blocking
conclusion of arXiv:1708.00029, Lemma `lem:blocking-arbitrary`.

## Main results

* `IsPeriodic.adjoint_pow_fixed_iff_gcd`: the fixed space depends only on the gcd.
* `IsPeriodic.adjoint_pow_fixed_of_pow_fixed`: a fixed point of a positive power
  of the adjoint transfer map is fixed by its `m`-th power.
* `sum_adjoint_pow_stepOrbitProjection`: the adjoint iterates of one step-orbit
  projection resolve the identity.
* `IsPeriodic.adjoint_pow_fixed_eq_smul_stepOrbitProjection`: supported fixed-point rigidity.
* `IsPeriodic.isIrreducibleFamily_compressed_stepOrbit`: the compressed blocks are irreducible.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Fin.NatCast

namespace MPSTensor

open Polynomial in
/-- If every eigenvalue of `f` of modulus one is an `m`-th root of unity, a vector fixed by `f ^ p`
is fixed by `f ^ gcd(m, p)`. Write `t ^ p - 1 = (t ^ gcd(m, p) - 1) q`; no root of `q` is an
eigenvalue of `f`, so `q(f)` is invertible. -/
private theorem pow_gcd_fixed_of_peripheral_roots {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (f : M →ₗ[ℂ] M) {m p : ℕ} (hp : 0 < p)
    (hroots : ∀ z, Module.End.HasEigenvalue f z → ‖z‖ = 1 → z ^ m = 1)
    {x : M} (hx : (f ^ p) x = x) : (f ^ m.gcd p) x = x := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨q, hq⟩ : (X ^ m.gcd p - 1 : ℂ[X]) ∣ X ^ p - 1 := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right m p
    nth_rewrite 2 [hk]
    simpa only [pow_mul, one_pow] using sub_dvd_pow_sub_pow (X ^ m.gcd p : ℂ[X]) 1 k
  obtain ⟨a, b, hab⟩ : IsCoprime (X ^ m.gcd p - 1 : ℂ[X]) q :=
    Separable.isCoprime (hq ▸ X_pow_sub_one_separable_iff.2 (Nat.cast_ne_zero.2 hp.ne'))
  have hunit : IsUnit (aeval f q) := by
    by_contra h
    rw [← spectrum.zero_mem_iff ℂ, spectrum.map_polynomial_aeval_of_nonempty f q
      ((Module.End.exists_eigenvalue f).imp fun _ h => h.mem_spectrum)] at h
    obtain ⟨z, hz, hqz⟩ := h
    have hzp : z ^ p = 1 := by
      simpa [hqz, sub_eq_zero] using congrArg (eval z) hq
    have hzm := hroots z (Module.End.hasEigenvalue_iff_mem_spectrum.2 hz)
      (Complex.norm_eq_one_of_pow_eq_one hzp hp.ne')
    simpa [hqz, pow_gcd_eq_one.2 ⟨hzm, hzp⟩] using congrArg (eval z) hab
  have h := congrArg (fun P => aeval f P x) hq
  rw [mul_comm] at h
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, hx,
    one_apply_eq_self, sub_self, mul_apply_eq_comp] at h
  exact ((Module.End.isUnit_iff _).1 hunit).1 (sub_eq_zero.1 h.symm)

/-- Positive powers have the same adjoint fixed space as the gcd of the power
and the original period. Source: the periodic spectral structure used in
arXiv:1708.00029, Lemma 6. -/
theorem IsPeriodic.adjoint_pow_fixed_iff_gcd {α : Type*} [Fintype α] {D m : ℕ}
    {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) {p : ℕ} (hp : 0 < p)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    (Kraus.mapLM (fun i => (A i)ᴴ) ^ p) X = X ↔
      (Kraus.mapLM (fun i => (A i)ᴴ) ^ m.gcd p) X = X := by
  refine ⟨pow_gcd_fixed_of_peripheral_roots _ hp fun z hz hnorm => ?_, fun hX => ?_⟩
  · have hper : star z ∈ peripheralEigenvalues (Kraus.mapLM A) :=
      ⟨(Kraus.hasEigenvalue_mapLM_conjTranspose_iff A z).mp hz, by rwa [norm_star]⟩
    rw [hA.peripheral_eq] at hper
    simpa only [star_pow, star_star, star_one] using congrArg star (show star z ^ m = 1 from hper)
  · rw [pow_apply_eq_iterate] at hX ⊢
    exact Function.IsPeriodicPt.trans_dvd hX (Nat.gcd_dvd_right m p)

/-- Any vector fixed by a positive power of the adjoint transfer map is fixed
by its m-th power. This is a spectral reduction in the prescribed-blocking argument
of arXiv:1708.00029, Lemma 6. -/
theorem IsPeriodic.adjoint_pow_fixed_of_pow_fixed {α : Type*} [Fintype α] {D m : ℕ}
    {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) {p : ℕ} (hp : 0 < p)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : (Kraus.mapLM (fun i => (A i)ᴴ) ^ p) X = X) :
    (Kraus.mapLM (fun i => (A i)ᴴ) ^ m) X = X := by
  have h := (hA.adjoint_pow_fixed_iff_gcd hp X).1 hX
  rw [pow_apply_eq_iterate] at h ⊢
  exact Function.IsPeriodicPt.trans_dvd h (Nat.gcd_dvd_left m p)

/-- The adjoint transfer map moves a cyclic family of matrices by one step at each power. -/
private theorem adjoint_pow_apply_cyclic {α : Type*} [Fintype α] {D m : ℕ} [NeZero m]
    {P : Fin m → Matrix (Fin D) (Fin D) ℂ} {A : MPTensor α (Fin D)} (hA : IsLeftCanonical A)
    (hshift : ∀ u i, P u * A i = A i * P (u + 1)) (j : ℕ) (u : Fin m) :
    (Kraus.mapLM (fun i => (A i)ᴴ) ^ j) (P u) = P (u + (j : Fin m)) := by
  have hstep (u : Fin m) : Kraus.mapLM (fun i => (A i)ᴴ) (P u) = P (u + 1) := by
    simp only [Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, hshift]
    simp only [← Matrix.mul_assoc, ← Finset.sum_mul]
    rw [show (∑ i, (A i)ᴴ * A i) = 1 from hA, Matrix.one_mul]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hstep, Nat.cast_succ, add_assoc]

/-- Averaging one grouped projection over gcd(m,p) consecutive adjoint iterates
recovers the identity. Source: the cyclic projections in arXiv:1708.00029, Lemma 6. -/
theorem sum_adjoint_pow_stepOrbitProjection {α : Type*} [Fintype α] {D m : ℕ} [NeZero m]
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (hsum : ∑ u, P u = 1)
    (A : MPTensor α (Fin D)) (hA : IsLeftCanonical A)
    (hshift : ∀ u i, P u * A i = A i * P (u + 1))
    (p : ℕ) (a : Fin (m.gcd p)) :
    ∑ j : Fin (m.gcd p), (Kraus.mapLM (fun i => (A i)ᴴ) ^ j.val)
      (stepOrbitProjection P p a) = 1 := by
  let f := Kraus.mapLM (fun i => (A i)ᴴ)
  let e := Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))
  have hcoord (j : Fin (m.gcd p)) (k : Fin (m / m.gcd p)) :
      e (a, k) + (j.val : Fin m) = e (j, k) + (a.val : Fin m) := by
    apply Fin.ext
    change ((a.val + p * k.val) % m + j.val % m) % m =
      ((j.val + p * k.val) % m + a.val % m) % m
    simp only [← Nat.add_mod]
    congr 1
    omega
  change ∑ j : Fin (m.gcd p), (f ^ j.val) (stepOrbitProjection P p a) = 1
  simp only [stepOrbitProjection, map_sum, f, adjoint_pow_apply_cyclic hA hshift]
  change ∑ j : Fin (m.gcd p), ∑ k : Fin (m / m.gcd p), P (e (a, k) + (j.val : Fin m)) = 1
  simp_rw [hcoord]
  calc
    ∑ j : Fin (m.gcd p), ∑ k : Fin (m / m.gcd p), P (e (j, k) + (a.val : Fin m)) =
        ∑ u : Fin m, P (u + (a.val : Fin m)) := by
      simpa only [Fintype.sum_prod_type] using e.sum_comp (fun u => P (u + (a.val : Fin m)))
    _ = ∑ u : Fin m, P u := Equiv.sum_comp (Equiv.addRight (a.val : Fin m)) P
    _ = 1 := hsum

/-- An adjoint fixed point of the blocked map supported on one step orbit is scalar
on that orbit. This is the fixed-space rigidity needed for arXiv:1708.00029, Lemma 6. -/
theorem IsPeriodic.adjoint_pow_fixed_eq_smul_stepOrbitProjection
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero m] {A : MPTensor α (Fin D)} (hA : IsPeriodic m A)
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hproj : ∀ u, IsOrthogonalProjection (P u)) (hsum : ∑ u, P u = 1)
    (hshift : ∀ u i, P u * A i = A i * P (u + 1))
    {p : ℕ} (hp : 0 < p) (a : Fin (m.gcd p))
    (X : Matrix (Fin D) (Fin D) ℂ) (hXQ : stepOrbitProjection P p a * X = X)
    (hX : (Kraus.mapLM (fun i => (A i)ᴴ) ^ p) X = X) :
    ∃ c : ℂ, X = c • stepOrbitProjection P p a := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  let : NeZero (m.gcd p) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left p hA.period_pos)⟩
  let f := Kraus.mapLM (fun i => (A i)ᴴ)
  let e := Fin.stepOrbitEquiv m p hA.period_pos
  let Q := stepOrbitProjection P p a
  let R := fun j : Fin (m.gcd p) =>
    ∑ k : Fin (m / m.gcd p), P (e (a, k) + (j.val : Fin m))
  have hmulstep (u : Fin m) (Y : Matrix (Fin D) (Fin D) ℂ) :
      f (P u * Y) = P (u + 1) * f Y := by
    have hs (i : α) : (A i)ᴴ * P u = P (u + 1) * (A i)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, (hproj u).1.eq, (hproj (u + 1)).1.eq]
        using congrArg Matrix.conjTranspose (hshift u i)
    simp only [f, Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hs]
    simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
  have hiter (j : ℕ) (u : Fin m) (Y : Matrix (Fin D) (Fin D) ℂ) :
      (f ^ j) (P u * Y) = P (u + (j : Fin m)) * (f ^ j) Y := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih, hmulstep, Nat.cast_add,
        Nat.cast_one, add_assoc]
  have hR (j : Fin (m.gcd p)) : (f ^ j.val) Q = R j := by
    simp only [Q, stepOrbitProjection, map_sum, f, adjoint_pow_apply_cyclic hA.leftCanonical hshift,
      R, e]
  have hRproj (j : Fin (m.gcd p)) : IsOrthogonalProjection (R j) := by
    apply isOrthogonalProjection_sum_of_pairwise_mul_eq_zero
    · exact fun k => hproj _
    · intro k l hkl
      apply orthogonalProjection_mul_eq_zero_of_sum_eq_one P hproj hsum
      intro he
      exact hkl (congrArg Prod.snd (e.injective (add_right_cancel he)))
  have hRsum : ∑ j, R j = 1 := by
    simpa only [← hR] using
      sum_adjoint_pow_stepOrbitProjection P hsum A hA.leftCanonical hshift p a
  have hR0 : R 0 = Q := by
    simpa only [Fin.val_zero, pow_zero, one_apply_eq_self] using (hR 0).symm
  have hsupport (j : Fin (m.gcd p)) : R j * (f ^ j.val) X = (f ^ j.val) X := by
    have ht : (f ^ j.val) (Q * X) = R j * (f ^ j.val) X := by
      simp only [Q, stepOrbitProjection, Matrix.sum_mul, map_sum, hiter, R, e]
    rw [hXQ] at ht
    exact ht.symm
  have hfix : f (orbitSumProjection (m := m.gcd p) f X) =
      orbitSumProjection (m := m.gcd p) f X :=
    orbitSumProjection_fixed_of_pow_fix ((hA.adjoint_pow_fixed_iff_gcd hp X).mp hX)
  have hUnital : Kraus.IsUnital (fun i => (A i)ᴴ) := by
    simpa only [Kraus.IsUnital, Matrix.conjTranspose_conjTranspose]
      using (show (∑ i, (A i)ᴴ * A i) = 1 from hA.leftCanonical)
  have hIrr : IsIrreducibleMap f := Kraus.isIrreducibleMap_mapLM_conjTranspose A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hA.irreducible)
  obtain ⟨c, hc⟩ := SchwarzMap.fixed_eq_scalar_of_irreducible_unital
    f (Kraus.isPositiveMap_mapLM _)
    (by simpa only [f, Kraus.mapLM_apply] using Kraus.map_one_of_isUnital _ hUnital)
    hIrr hfix
  have hrecover : Q * orbitSumProjection (m := m.gcd p) f X = X := by
    change Q * (∑ j : Fin (m.gcd p), (f ^ j.val) X) = X
    rw [Matrix.mul_sum, Finset.sum_eq_single 0]
    · simpa only [Fin.val_zero, pow_zero, one_apply_eq_self] using hXQ
    · intro j _ hj
      rw [← hsupport j, ← Matrix.mul_assoc, ← hR0,
        orthogonalProjection_mul_eq_zero_of_sum_eq_one R hRproj hRsum (Ne.symm hj),
        Matrix.zero_mul]
    · simp
  refine ⟨c, ?_⟩
  calc
    X = Q * orbitSumProjection (m := m.gcd p) f X := hrecover.symm
    _ = Q * (c • 1) := by rw [hc]
    _ = c • Q := by simp

/-- Each compressed step-orbit block is irreducible. This completes the
irreducibility assertion of arXiv:1708.00029, Lemma 6. -/
theorem IsPeriodic.isIrreducibleFamily_compressed_stepOrbit
    {α : Type*} [Fintype α] {D m n : ℕ} [NeZero m] {A : MPTensor α (Fin D)} (hA : IsPeriodic m A)
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hproj : ∀ u, IsOrthogonalProjection (P u)) (hsum : ∑ u, P u = 1)
    (hshift : ∀ u i, P u * A i = A i * P (u + 1))
    {p : ℕ} (hp : 0 < p) (a : Fin (m.gcd p))
    (C : MPTensor (Fin p → α) (Fin n)) (V : Matrix (Fin D) (Fin n) ℂ)
    (hiso : Vᴴ * V = 1) (hV : V * Vᴴ = stepOrbitProjection P p a)
    (hC : ∀ i, C i = Vᴴ * Kraus.block A p i * V) :
    Kraus.IsIrreducibleFamily C := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  let f := Kraus.mapLM (fun i => (A i)ᴴ)
  let g := Kraus.mapLM (fun i => (C i)ᴴ)
  have hpow : Kraus.mapLM (fun i => (Kraus.block A p i)ᴴ) = f ^ p :=
    LinearMap.ext (transferMap_adjoint_blocked_eq_pow A p)
  have hint (i) : (Kraus.block A p i)ᴴ * V = V * (C i)ᴴ := by
    have hcomm : (V * Vᴴ) * Kraus.block A p i = Kraus.block A p i * (V * Vᴴ) := by
      rw [hV]
      exact stepOrbitProjection_mul_block P A hshift p a i
    have hs := congrArg Matrix.conjTranspose hcomm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hs
    calc
      (Kraus.block A p i)ᴴ * V = ((Kraus.block A p i)ᴴ * (V * Vᴴ)) * V := by
        simp only [Matrix.mul_assoc, hiso, Matrix.mul_one]
      _ = ((V * Vᴴ) * (Kraus.block A p i)ᴴ) * V := by rw [hs]
      _ = V * (C i)ᴴ := by
        rw [hC i]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hlift (Y : Matrix (Fin n) (Fin n) ℂ) :
      (f ^ p) (V * Y * Vᴴ) = V * g Y * Vᴴ := by
    rw [← hpow]
    exact transferMap_conj_of_intertwine _ _ V hint Y
  apply Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM C
  apply (Kraus.isIrreducibleMap_mapLM_conjTranspose_iff C).mp
  intro R hR hInv
  let L := V * R * Vᴴ
  have hLproj : IsOrthogonalProjection L := by
    constructor
    · change (V * R * Vᴴ)ᴴ = V * R * Vᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.1.eq,
        Matrix.mul_assoc]
    · change (V * R * Vᴴ) * (V * R * Vᴴ) = V * R * Vᴴ
      change singleKrausMap V R * singleKrausMap V R =
        singleKrausMap V R
      rw [← Matrix.singleKrausMap_mul_of_isometry V hiso, hR.2]
  have hLinv : PreservesCorner L (f ^ p) := by
    intro Y
    have harg : L * Y * L = V * (R * (Vᴴ * Y * V) * R) * Vᴴ := by
      simp only [L, Matrix.mul_assoc]
    rw [harg, hlift]
    calc
      L * (V * g (R * (Vᴴ * Y * V) * R) * Vᴴ) * L =
          V * (R * g (R * (Vᴴ * Y * V) * R) * R) * Vᴴ := by
        change singleKrausMap V R * singleKrausMap V _ *
          singleKrausMap V R = singleKrausMap V _
        rw [← Matrix.singleKrausMap_mul_of_isometry V hiso,
          ← Matrix.singleKrausMap_mul_of_isometry V hiso]
      _ = V * g (R * (Vᴴ * Y * V) * R) * Vᴴ := by rw [hInv]
  have hLfix : (f ^ p) L = L := hFixUpgrade_of_peripheral hA.leftCanonical
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hA.irreducible) hLproj hLinv
  have hLsupport : stepOrbitProjection P p a * L = L := by
    rw [← hV]
    simp only [L, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Vᴴ V, hiso, Matrix.one_mul]
  obtain ⟨c, hc⟩ := hA.adjoint_pow_fixed_eq_smul_stepOrbitProjection
    P hproj hsum hshift hp a L hLsupport hLfix
  have hscalar : R = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg (fun Z => Vᴴ * Z * V) hc
    rw [← hV] at h
    simp only [L, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at h
    simpa only [← Matrix.mul_assoc Vᴴ V, hiso, Matrix.one_mul, Matrix.mul_one] using h
  by_cases hc0 : c = 0
  · left
    simpa only [hc0, zero_smul] using hscalar
  · right
    apply smul_right_injective _ hc0
    calc
      c • R = (c • (1 : Matrix (Fin n) (Fin n) ℂ)) * R := by simp
      _ = R * R := by rw [← hscalar]
      _ = R := hR.2
      _ = c • 1 := hscalar

end MPSTensor
