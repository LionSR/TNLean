/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Word
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Circle
public import QICLean.Algebra.Combinatorics.FinStepOrbit
public import TNLean.MPS.Tensor.Defs
public import TNLean.MPS.CanonicalForm.Periodic.Blocking.StepOrbitSectors

/-!
# Products of cyclically rephased tensor letters

The first equality in arXiv:1708.00029, `eq:Aprime-is-cPA`, expresses a word
of the rephased tensor as a sum over cyclic sectors. Its coefficient is the
product of the phases encountered along the word. We use the source's
projector convention `P u * A i = A i * P (u + 1)`.

## Main statements

* `MPSTensor.mul_evalWord_sectorPhaseTensor`: the phase product in one sector.
* `MPSTensor.evalWord_sectorPhaseTensor`: the sum over all sectors.
* `MPSTensor.isLeftCanonical_sectorPhaseTensor`: unit phases preserve left canonicality.
* `MPSTensor.exists_isLeftCanonical_evalWord_eq_sum_orbit_phases`: prescribed roots on
  step orbits are realized by a left-canonical rephasing.

The word identities allow arbitrary complex coefficients. The final existence theorem
constructs unit phases from the prescribed roots on the step-`p` orbits. Canonicalization
and the blocked equal-case theorem are separate parts of the root construction in
Theorem 4.1.
* `MPSTensor.exists_isLeftCanonical_block_eq_of_orbit_action`,
  `MPSTensor.exists_isLeftCanonical_blockTensor_eq_of_unitary_conj`: absorbing an orbitwise phase
  into a blocked tensor root.
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix

section SectorPhaseWord

open Fin.NatCast

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ}

/-- Rephase each outgoing cyclic sector, as in arXiv:1708.00029, the definition
of `A'_j` immediately before `eq:Aprime-is-cPA`. -/
noncomputable def sectorPhaseTensor (A : MPTensor α (Fin D))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (c : Fin m → ℂ) : MPTensor α (Fin D) :=
  fun i => ∑ u, c u • (P u * A i)

omit [Fintype α] in
/-- A projection extracts one letter's phase from the sector sum in
arXiv:1708.00029, `eq:Aprime-is-cPA`. -/
theorem mul_sectorPhaseTensor (A : MPTensor α (Fin D))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (c : Fin m → ℂ)
    (hP : ∀ u v, P u * P v = if u = v then P u else 0)
    (u : Fin m) (i : α) :
    P u * sectorPhaseTensor A P c i = c u • (P u * A i) := by
  simp [sectorPhaseTensor, Matrix.mul_sum, ← Matrix.mul_assoc, hP]

omit [Fintype α] in
/-- The phase accumulated along a word is the product of its successive sector
phases (arXiv:1708.00029, first equality of `eq:Aprime-is-cPA`). -/
theorem mul_evalWord_sectorPhaseTensor [Finite α] [NeZero m] (A : MPTensor α (Fin D))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (c : Fin m → ℂ)
    (hP : ∀ u v, P u * P v = if u = v then P u else 0)
    (hShift : ∀ u i, P u * A i = A i * P (u + 1))
    (w : List α) (u : Fin m) :
    P u * Kraus.evalWord (sectorPhaseTensor A P c) w =
      (∏ k ∈ Finset.range w.length, c (u + k • (1 : Fin m))) • (P u * Kraus.evalWord A w) := by
  have : Fintype α := Fintype.ofFinite α
  induction w generalizing u with
  | nil => simp
  | cons i w ih =>
    rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, mul_sectorPhaseTensor A P c hP,
      Matrix.smul_mul, hShift, Matrix.mul_assoc, ih]
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, ← hShift, smul_smul,
      Kraus.evalWord_cons, List.length_cons, Finset.prod_range_succ',
      add_nsmul, one_nsmul, zero_nsmul, add_zero, add_assoc,
      add_comm, mul_comm]

omit [Fintype α] in
/-- Summing the sector identities gives the first equality of
arXiv:1708.00029, `eq:Aprime-is-cPA`, for an arbitrary word. -/
theorem evalWord_sectorPhaseTensor [Finite α] [NeZero m] (A : MPTensor α (Fin D))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (c : Fin m → ℂ)
    (hP : ∀ u v, P u * P v = if u = v then P u else 0)
    (hSum : ∑ u, P u = 1)
    (hShift : ∀ u i, P u * A i = A i * P (u + 1))
    (w : List α) :
    Kraus.evalWord (sectorPhaseTensor A P c) w =
      ∑ u, (∏ k ∈ Finset.range w.length, c (u + k • (1 : Fin m))) •
        (P u * Kraus.evalWord A w) := by
  have : Fintype α := Fintype.ofFinite α
  simp only [← mul_evalWord_sectorPhaseTensor A P c hP hShift,
    ← Finset.sum_mul, hSum, Matrix.one_mul]

/-- Unit-modulus sector phases preserve left-canonical normalization. This supplies
trace preservation for the rephasing before `eq:Aprime-is-cPA` in arXiv:1708.00029,
Theorem 4.1, when the original block is left canonical. -/
theorem isLeftCanonical_sectorPhaseTensor (A : MPTensor α (Fin D))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (c : Fin m → ℂ)
    (hP : ∀ u v, P u * P v = if u = v then P u else 0)
    (hHerm : ∀ u, (P u)ᴴ = P u) (hSum : ∑ u, P u = 1)
    (hc : ∀ u, ‖c u‖ = 1) (hA : IsLeftCanonical A) :
    IsLeftCanonical (sectorPhaseTensor A P c) := by
  have hc' (u) : (starRingEnd ℂ) (c u) * c u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc u]
    norm_num
  have hU : (∑ u, c u • P u)ᴴ * (∑ u, c u • P u) = 1 := by
    simp [mul_comm _ ((starRingEnd ℂ) _), Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, hHerm, Matrix.sum_mul, Matrix.mul_sum,
      smul_smul, hP, hc', hSum]
  have heq (i) : sectorPhaseTensor A P c i = (∑ u, c u • P u) * A i := by
    simp [sectorPhaseTensor, Matrix.sum_mul]
  have hi (i) : (sectorPhaseTensor A P c i)ᴴ * sectorPhaseTensor A P c i =
      (A i)ᴴ * A i := by
    rw [heq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (∑ u, c u • P u)ᴴ, hU, Matrix.one_mul]
  simpa only [IsLeftCanonical, Kraus.IsTP, hi] using hA

/-- Redistribute a root of unity on each step orbit into unit phases on the individual
cyclic sectors, preserving left canonicality and realizing the required blocked tensor.
Source: arXiv:1708.00029, `eq:Aprime-is-cPA` and its preceding construction. -/
theorem exists_isLeftCanonical_evalWord_eq_sum_orbit_phases [NeZero m]
    (A : MPTensor α (Fin D)) (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hP : ∀ u v, P u * P v = if u = v then P u else 0)
    (hHerm : ∀ u, (P u)ᴴ = P u) (hSum : ∑ u, P u = 1)
    (hShift : ∀ u i, P u * A i = A i * P (u + 1)) (hA : IsLeftCanonical A)
    (p : ℕ) (c : Fin (m.gcd p) → ℂ) (hc : ∀ a, c a ^ (m / m.gcd p) = 1) :
    ∃ A' : MPTensor α (Fin D), IsLeftCanonical A' ∧ ∀ w : List α, w.length = p →
      Kraus.evalWord A' w = ∑ u,
        c ((Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))).symm u).1 •
          (P u * Kraus.evalWord A w) := by
  have hq : 0 < m / m.gcd p :=
    Nat.div_gcd_pos_of_pos_left p (Nat.pos_of_ne_zero (NeZero.ne m))
  let cc : Fin (m.gcd p) → Circle := fun a =>
    ⟨c a, by
      simpa [Submonoid.unitSphere] using
        Complex.norm_eq_one_of_pow_eq_one (hc a) (Nat.ne_of_gt hq)⟩
  have hcc (a) : cc a ^ (m / m.gcd p) = 1 := by
    apply Circle.coe_injective
    change c a ^ (m / m.gcd p) = 1
    exact hc a
  obtain ⟨b, hb⟩ := Fin.exists_stepOrbit_phases m p cc hcc
  refine ⟨sectorPhaseTensor A P (fun u => (b u : ℂ)),
    isLeftCanonical_sectorPhaseTensor A P _ hP hHerm hSum (fun u => Circle.norm_coe _) hA, ?_⟩
  intro w hw
  rw [evalWord_sectorPhaseTensor A P _ hP hSum hShift]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  have hp := congrArg Circle.coeHom (hb u)
  simp only [map_prod] at hp
  change (∏ k ∈ Finset.range p, (b (u + (↑k : Fin m)) : ℂ)) =
    c ((Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))).symm u).1 at hp
  simpa only [nsmul_one, hw] using hp

end MPSTensor

end SectorPhaseWord

section SectorPhaseBlocking

/-!
## Absorbing an orbitwise phase into a blocked tensor root

The orbit phases in arXiv:1708.00029, `eq:ZPA-is-cPA`, can be redistributed
among the original cyclic sectors to obtain `A'` with `A'^(p) = Z A^(p)`.
This is `eq:Aprime-is-cPA` and the comparison following it, lines 778–807.
Unitary conjugation then gives the target blocked tensor while preserving
left canonicality, as in lines 807–810.

These results take the displayed orbit action as input. They do not construct
the periodic decomposition of a blocked tensor or its equal-case multiplicity
gauge; those are the preceding steps of the corrected forward theorem.

**Local fix (orbit wraparound):** the local phases come from
`Fin.exists_stepOrbit_phases`, which advances the orbit coordinate modulo
`m / gcd m p`; the source's `k_{u+p} = k_u + 1` (lines 801–804) fails at the
largest coordinate. See `docs/paper-gaps/dccsp17_orbit_phase_wraparound.tex`.
-/

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ} [NeZero m]

private theorem sum_orbit_weighted (P : Fin m → Matrix (Fin D) (Fin D) ℂ) (p : ℕ)
    (c : Fin (m.gcd p) → ℂ) (X : Matrix (Fin D) (Fin D) ℂ) :
    (∑ u, c ((Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))).symm u).1 •
      (P u * X)) = ∑ a, c a • (stepOrbitProjection P p a * X) := by
  rw [← (Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))).sum_comp
    (fun u ↦ c ((Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))).symm u).1 •
      (P u * X))]
  simp [stepOrbitProjection, Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum]

/-- Absorb the orbitwise action of `Z` into unit phases on the original letters.
The resulting tensor remains left-canonical and blocks to `Z A^(p)`.
Source: arXiv:1708.00029, `eq:ZPA-is-cPA`, `eq:Aprime-is-cPA`, lines 778–807. -/
theorem exists_isLeftCanonical_block_eq_of_orbit_action
    (A : MPTensor α (Fin D)) (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hP : ∀ u v, P u * P v = if u = v then P u else 0)
    (hHerm : ∀ u, (P u)ᴴ = P u) (hSum : ∑ u, P u = 1)
    (hShift : ∀ u i, P u * A i = A i * P (u + 1)) (hA : IsLeftCanonical A)
    (p : ℕ) (c : Fin (m.gcd p) → ℂ) (hc : ∀ a, c a ^ (m / m.gcd p) = 1)
    (Z : Matrix (Fin D) (Fin D) ℂ)
    (hZ : ∀ a i, Z * (stepOrbitProjection P p a * Kraus.block A p i) =
      c a • (stepOrbitProjection P p a * Kraus.block A p i)) :
    ∃ A' : MPTensor α (Fin D), IsLeftCanonical A' ∧
      Kraus.block A' p = fun i ↦ Z * Kraus.block A p i := by
  obtain ⟨A', hA', hword⟩ := exists_isLeftCanonical_evalWord_eq_sum_orbit_phases
    A P hP hHerm hSum hShift hA p c hc
  refine ⟨A', hA', ?_⟩
  funext i
  change Kraus.evalWord A' (List.ofFn i) = _
  rw [hword _ (List.length_ofFn)]
  change (∑ u, c ((Fin.stepOrbitEquiv m p (Nat.pos_of_ne_zero (NeZero.ne m))).symm u).1 •
    (P u * Kraus.block A p i)) = _
  rw [sum_orbit_weighted]
  simp only [← hZ, ← Finset.mul_sum, ← Finset.sum_mul, sum_stepOrbitProjection,
    hSum, Matrix.one_mul]

/-- Unitary conjugation of a blocked tensor lifts to a left-canonical root at the
original physical dimension. Source: arXiv:1708.00029, lines 807–810,
where the final root is `Uᴴ A′ U`. -/
theorem exists_isLeftCanonical_blockTensor_eq_of_unitary_conj
    (A : MPTensor α (Fin D)) (p : ℕ) (hA : IsLeftCanonical A)
    (C : MPTensor (Fin p → α) (Fin D))
    (U : Matrix (Fin D) (Fin D) ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (he : ∀ i, Kraus.block A p i = U * C i * Uᴴ) :
    ∃ B : MPTensor α (Fin D), IsLeftCanonical B ∧ Kraus.block B p = C := by
  let B : MPTensor α (Fin D) := fun i ↦ Uᴴ * A i * U
  have hnorm : IsLeftCanonical B := by
    change (∑ i, (Uᴴ * A i * U)ᴴ * (Uᴴ * A i * U)) = 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, hU', Matrix.one_mul]
    calc
      ∑ i, Uᴴ * (A i)ᴴ * A i * U = Uᴴ * (∑ i, (A i)ᴴ * A i) * U := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA, Matrix.mul_one, hU]
  have hw (w : List α) : Kraus.evalWord B w = Uᴴ * Kraus.evalWord A w * U := by
    induction w with
    | nil => simp [Kraus.evalWord_nil, hU]
    | cons i w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih]
      dsimp only [B]
      simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc, hU', Matrix.one_mul]
  refine ⟨B, hnorm, ?_⟩
  funext i
  change Kraus.evalWord B (List.ofFn i) = _
  rw [hw]
  change Uᴴ * Kraus.block A p i * U = _
  rw [he]
  simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]
end MPSTensor

end SectorPhaseBlocking
