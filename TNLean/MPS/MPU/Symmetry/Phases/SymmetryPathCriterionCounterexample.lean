/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.Phases.RangeThreeDiagonalPath
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
import TNLean.MPS.MPU.Symmetry.Phases.StandardFormPathContinuity
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Counterexample to the unblocked forward symmetry path criterion

Lemma `lem:equivalent-symmetry` of arXiv:1703.09188 (lines 1369--1379) states that two MPUs
described by simple tensors are strictly equivalent under a symmetry `S` if and only if their
standard-form unitaries are joined by continuous families `u(p), v(p)` whose generated MPUs are
invariant under `S`. The formalized forward direction
(`MPOTensor.exists_gate_path_of_strictlyEquivalentUnderSymmetry`) produces continuous gates only
after blocking `2k` sites.

This file combines the range-three diagonal path and continuous unitary-preserving symmetry from
`RangeThreeDiagonalPath.lean` with a five-block (`10`-site) light-cone obstruction to prove that
the unblocked (`k = 1`) forward direction is false for general `FiniteChainOperatorSymmetry`, even
when the symmetry acts at all positive lengths, is continuous on every finite-chain matrix space,
and preserves the unitary group.

On five two-site blocks (`10` sites), any unblocked two-layer standard-form circuit
`U = V_shift * U_unshift` propagates site `0` only into `{9, 0, 1, 2}`, disjoint from site `3`.
Conjugating the bit-flip at site `0` by `U` therefore yields the same matrix element whether site
`3` is `0` or `1`, which forces `exp(-i (π / 2) sin(π q)) = 1` and hence `q ∈ {0, 1}` whenever `U`
lies on the path image at length `10`. By connectedness of `[0, 1]`, no continuous unblocked
symmetric gate path can join `parityIdentityTensor.blockOp 2` to `pauliZTensor.blockOp 2`.

See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

## Main results

* `MPOTensor.rangeThreeDiagonalPath_eq_zero_or_one_of_twoSiteCircuit`: any length-`10` operator
  along `rangeThreeDiagonalPath` realized by an unblocked two-site circuit must be an endpoint.
* `MPOTensor.not_exists_unblocked_gate_path_rangeThreePathSymmetry`: impossibility of an
  unblocked continuous symmetric standard-form gate path.
* `MPOTensor.exists_counterexample_unblocked_symmetry_path_criterion`: packaged existential
  refutation of unblocked Lemma `lem:equivalent-symmetry` for general symmetries.
-/

@[expose] public section

open scoped Matrix BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

/-! ### Light-cone obstruction for unblocked two-site standard-form circuits -/

/-- Probe configuration on five two-site blocks: bit `a` at site `0` (block `0`, first spin),
bit `b` at site `3` (block `1`, second spin), and `0` on all remaining eight sites. -/
private def probeConfig (a b : Fin 2) : Fin 5 → Fin 2 × Fin 2
  | 0 => (a, 0)
  | 1 => (0, b)
  | 2 => (0, 0)
  | 3 => (0, 0)
  | 4 => (0, 0)

/-- Flip the first spin of block `0` (site `0` of the ten-site chain). -/
private def flipSiteZero (σ : Fin 5 → Fin 2 × Fin 2) : Fin 5 → Fin 2 × Fin 2 :=
  fun x ↦ if x = 0 then (1 - (σ 0).1, (σ 0).2) else σ x

private theorem flipSiteZero_invol (σ : Fin 5 → Fin 2 × Fin 2) :
    flipSiteZero (flipSiteZero σ) = σ := by
  funext x
  by_cases hx : x = 0
  · subst hx
    simp only [flipSiteZero, ↓reduceIte]
    ext
    · change (1 - (1 - (σ 0).1) : Fin 2).val = (σ 0).1.val
      generalize (σ 0).1 = t
      fin_cases t <;> rfl
    · rfl
  · simp [flipSiteZero, hx]

private theorem flipSiteZero_probeConfig (a b : Fin 2) :
    flipSiteZero (probeConfig a b) = probeConfig (1 - a) b := by
  funext x
  fin_cases x <;> rfl

/-- Permutation matrix flipping site `0` on the five-block pair configuration space. -/
private def flipSiteZeroMatrix :
    Matrix (Fin 5 → Fin 2 × Fin 2) (Fin 5 → Fin 2 × Fin 2) ℂ :=
  fun σ τ ↦ if τ = flipSiteZero σ then 1 else 0

private theorem unshiftedLayer_conj_flipSiteZero {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (Fin 2 × Fin 2) ℂ) (hu : u.IsUnitaryBetween)
    (h h' : Fin 5 → Fin ℓ × Fin r) :
    (twoSiteUnshiftedLayer (N := 5) u * flipSiteZeroMatrix *
        (twoSiteUnshiftedLayer (N := 5) u)ᴴ) h h' =
      (if h 1 = h' 1 ∧ h 2 = h' 2 ∧ h 3 = h' 3 ∧ h 4 = h' 4 then
        ∑ a : Fin 2 × Fin 2, u (h 0) a * star (u (h' 0) (1 - a.1, a.2))
      else 0) := by
  have h1 : ∀ j : Fin 5 → Fin 2 × Fin 2,
      (twoSiteUnshiftedLayer (N := 5) u * flipSiteZeroMatrix) h j =
        twoSiteUnshiftedLayer (N := 5) u h (flipSiteZero j) := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipSiteZero j)]
    · simp [flipSiteZeroMatrix, flipSiteZero_invol]
    · intro k _ hk
      have hne : j ≠ flipSiteZero k := fun heq ↦
        hk (by rw [heq, flipSiteZero_invol])
      simp [flipSiteZeroMatrix, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_apply]
  simp_rw [h1, Matrix.conjTranspose_apply, twoSiteUnshiftedLayer, star_prod,
    ← Finset.prod_mul_distrib]
  have hflip : ∀ (j : Fin 5 → Fin 2 × Fin 2) (x : Fin 5),
      flipSiteZero j x = if x = 0 then (1 - (j x).1, (j x).2) else j x := by
    intro j x
    by_cases hx : x = 0
    · subst hx; simp [flipSiteZero]
    · simp [flipSiteZero, hx]
  simp_rw [hflip]
  rw [← Fintype.prod_sum (fun x (a : Fin 2 × Fin 2) ↦
    u (h x) (if x = 0 then (1 - a.1, a.2) else a) * star (u (h' x) a))]
  rw [Fin.prod_univ_five]
  have hpair : ∀ x : Fin 5, x ≠ 0 →
      (∑ a : Fin 2 × Fin 2, u (h x) (if x = 0 then (1 - a.1, a.2) else a) * star (u (h' x) a)) =
        if h x = h' x then 1 else 0 := by
    intro x hx
    have hneg : ∀ a : Fin 2 × Fin 2, (if x = 0 then (1 - a.1, a.2) else a) = a := fun _ ↦
      ite_eq_right hx
    simp_rw [hneg]
    have hu2 := congrFun (congrFun hu.2 (h x)) (h' x)
    rw [Matrix.mul_apply, Matrix.one_apply] at hu2
    simpa only [Matrix.conjTranspose_apply] using hu2
  have h0 : (∑ a : Fin 2 × Fin 2, u (h 0) (1 - a.1, a.2) * star (u (h' 0) a)) =
      ∑ a : Fin 2 × Fin 2, u (h 0) a * star (u (h' 0) (1 - a.1, a.2)) := by
    let e : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
      { toFun := fun a ↦ (1 - a.1, a.2)
        invFun := fun a ↦ (1 - a.1, a.2)
        left_inv := fun ⟨a₁, a₂⟩ ↦ by fin_cases a₁ <;> rfl
        right_inv := fun ⟨a₁, a₂⟩ ↦ by fin_cases a₁ <;> rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ _ ↦ ?_
    fin_cases a₁ <;> rfl
  simp only [↓reduceIte, h0, hpair 1 (by decide), hpair 2 (by decide), hpair 3 (by decide),
    hpair 4 (by decide)]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  congr 1
  exact propext ⟨fun h ↦ ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩, fun h ↦ ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩⟩

/-- One summand of `twoSiteCircuit_lightCone_entry_eq`: the sums over the primed middle
bond indices collapse onto the unprimed ones. -/
private theorem twoSiteCircuit_lightCone_step {ℓ r : ℕ}
    (v : Matrix (Fin 2 × Fin 2) (Fin r × Fin ℓ) ℂ) (K : Fin ℓ × Fin r → Fin ℓ × Fin r → ℂ)
    (b : Fin 2) (q0 q1 q2 q3 q4 q0' q4' : Fin r × Fin ℓ) :
    (∑ q1' : Fin r × Fin ℓ, ∑ q2' : Fin r × Fin ℓ, ∑ q3' : Fin r × Fin ℓ,
      (v (0, 0) q0 * v (b, 0) q1 * v (0, 0) q2 * v (0, 0) q3 * v (0, 0) q4) *
      (if q0.2 = q0'.2 ∧ q1 = q1' ∧ q2 = q2' ∧ q3 = q3' ∧ q4.1 = q4'.1 then
        K (q4.2, q0.1) (q4'.2, q0'.1)
      else 0) *
      (star (v (0, 0) q0') * star (v (b, 0) q1') * star (v (0, 0) q2') *
        star (v (0, 0) q3') * star (v (0, 1) q4'))) =
    (v (b, 0) q1 * star (v (b, 0) q1)) *
      ((if q0.2 = q0'.2 ∧ q4.1 = q4'.1 then K (q4.2, q0.1) (q4'.2, q0'.1) else 0) *
        (v (0, 0) q0 * star (v (0, 0) q0')) *
        (v (0, 0) q2 * star (v (0, 0) q2)) *
        (v (0, 0) q3 * star (v (0, 0) q3)) *
        (v (0, 0) q4 * star (v (0, 1) q4'))) := by
  rw [Finset.sum_eq_single q1]
  · rw [Finset.sum_eq_single q2]
    · rw [Finset.sum_eq_single q3]
      · by_cases h : q0.2 = q0'.2 ∧ q4.1 = q4'.1
        · simp only [h, and_self, ↓reduceIte]; ring
        · simp [h]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro x _ hx; simp [Ne.symm hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Light-cone invariance of a two-site standard-form circuit on five blocks (`10` sites).**
Conjugating the bit-flip on site `0` by `V_shift * U_unshift` produces an operator supported on
sites `{9, 0, 1, 2}`, so its matrix element between `probeConfig 0 b` and `probeConfig 1 b` is
independent of the value `b` at site `3`. -/
private theorem twoSiteCircuit_lightCone_entry_eq {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (Fin 2 × Fin 2) ℂ)
    (v : Matrix (Fin 2 × Fin 2) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    ((twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u) * flipSiteZeroMatrix *
        (twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u)ᴴ)
        (probeConfig 0 0) (probeConfig 1 0) =
      ((twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u) * flipSiteZeroMatrix *
          (twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u)ᴴ)
          (probeConfig 0 1) (probeConfig 1 1) := by
  let K : Fin ℓ × Fin r → Fin ℓ × Fin r → ℂ := fun a c ↦
    ∑ s : Fin 2 × Fin 2, u a s * star (u c (1 - s.1, s.2))
  let M := twoSiteUnshiftedLayer (N := 5) u * flipSiteZeroMatrix *
    (twoSiteUnshiftedLayer (N := 5) u)ᴴ
  have hmid : ∀ (i i' : Fin 5 → Fin 2 × Fin 2),
      ((twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u) * flipSiteZeroMatrix *
          (twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u)ᴴ) i i' =
        ∑ q : Fin 5 → Fin r × Fin ℓ, ∑ q' : Fin 5 → Fin r × Fin ℓ,
          (∏ x : Fin 5, v ((i x).2, (i (x + 1)).1) (q x)) *
          (if (q 0).2 = (q' 0).2 ∧ q 1 = q' 1 ∧ q 2 = q' 2 ∧ q 3 = q' 3 ∧
              (q 4).1 = (q' 4).1 then
            K ((q 4).2, (q 0).1) ((q' 4).2, (q' 0).1)
          else 0) *
          (∏ x : Fin 5, star (v ((i' x).2, (i' (x + 1)).1) (q' x))) := by
    intro i i'
    have hassoc :
        (twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u) * flipSiteZeroMatrix *
            (twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u)ᴴ =
          twoSiteShiftedLayer (N := 5) v * M * (twoSiteShiftedLayer (N := 5) v)ᴴ := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply]
    have hmul : ∀ h' : Fin 5 → Fin ℓ × Fin r,
        (twoSiteShiftedLayer (N := 5) v * M) i h' =
          ∑ h : Fin 5 → Fin ℓ × Fin r, twoSiteShiftedLayer (N := 5) v i h * M h h' := fun h' ↦
      Matrix.mul_apply
    simp_rw [hmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    let e := twoSiteShiftedPairEquiv (N := 5) (β := Fin ℓ) (γ := Fin r)
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    have hM : M (e.symm q) (e.symm q') =
        if (q 0).2 = (q' 0).2 ∧ q 1 = q' 1 ∧ q 2 = q' 2 ∧ q 3 = q' 3 ∧ (q 4).1 = (q' 4).1 then
          K ((q 4).2, (q 0).1) ((q' 4).2, (q' 0).1)
        else 0 := by
      dsimp only [M]
      rw [unshiftedLayer_conj_flipSiteZero u hu]
      have hcond : (e.symm q 1 = e.symm q' 1 ∧ e.symm q 2 = e.symm q' 2 ∧
          e.symm q 3 = e.symm q' 3 ∧ e.symm q 4 = e.symm q' 4) ↔
          ((q 0).2 = (q' 0).2 ∧ q 1 = q' 1 ∧ q 2 = q' 2 ∧ q 3 = q' 3 ∧ (q 4).1 = (q' 4).1) := by
        simp only [e, twoSiteShiftedPairEquiv, Equiv.coe_fn_symm_mk, Prod.ext_iff]
        have h1 : (1 - 1 : Fin 5) = 0 := by decide
        have h2 : (2 - 1 : Fin 5) = 1 := by decide
        have h3 : (3 - 1 : Fin 5) = 2 := by decide
        have h4 : (4 - 1 : Fin 5) = 3 := by decide
        rw [h1, h2, h3, h4]
        tauto
      have h0q : e.symm q 0 = ((q 4).2, (q 0).1) := by
        have h0 : (0 - 1 : Fin 5) = 4 := by decide
        simp [e, twoSiteShiftedPairEquiv, h0]
      have h0q' : e.symm q' 0 = ((q' 4).2, (q' 0).1) := by
        have h0 : (0 - 1 : Fin 5) = 4 := by decide
        simp [e, twoSiteShiftedPairEquiv, h0]
      simp only [hcond, h0q, h0q']
      rfl
    have hV : ∀ (j : Fin 5 → Fin 2 × Fin 2) (p : Fin 5 → Fin r × Fin ℓ),
        twoSiteShiftedLayer (N := 5) v j (e.symm p) =
          ∏ x : Fin 5, v ((j x).2, (j (x + 1)).1) (p x) := fun j p ↦ by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [e, twoSiteShiftedPairEquiv]
    rw [Matrix.conjTranspose_apply, hV i q, hV i' q', hM, star_prod]
  -- Show the entry at `(probeConfig 0 b, probeConfig 1 b)` is independent of `b`.
  have hindep : ∀ b : Fin 2,
      ((twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u) * flipSiteZeroMatrix *
          (twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u)ᴴ)
          (probeConfig 0 b) (probeConfig 1 b) =
        ∑ q0 : Fin r × Fin ℓ, ∑ q0' : Fin r × Fin ℓ,
        ∑ q2 : Fin r × Fin ℓ, ∑ q3 : Fin r × Fin ℓ,
        ∑ q4 : Fin r × Fin ℓ, ∑ q4' : Fin r × Fin ℓ,
          (if q0.2 = q0'.2 ∧ q4.1 = q4'.1 then K (q4.2, q0.1) (q4'.2, q0'.1) else 0) *
          (v (0, 0) q0 * star (v (0, 0) q0')) *
          (v (0, 0) q2 * star (v (0, 0) q2)) *
          (v (0, 0) q3 * star (v (0, 0) q3)) *
          (v (0, 0) q4 * star (v (0, 1) q4')) := by
    intro b
    rw [hmid]
    let split5 : (Fin 5 → Fin r × Fin ℓ) ≃
        (Fin r × Fin ℓ) × (Fin r × Fin ℓ) × (Fin r × Fin ℓ) ×
        (Fin r × Fin ℓ) × (Fin r × Fin ℓ) :=
      { toFun := fun q ↦ (q 0, q 1, q 2, q 3, q 4)
        invFun := fun ⟨q0, q1, q2, q3, q4⟩ x ↦
          match x with
          | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | 4 => q4
        left_inv := fun q ↦ by funext x; fin_cases x <;> rfl
        right_inv := fun ⟨q0, q1, q2, q3, q4⟩ ↦ rfl }
    have hprod0 : ∀ q : Fin 5 → Fin r × Fin ℓ,
        (∏ x : Fin 5, v ((probeConfig 0 b x).2, (probeConfig 0 b (x + 1)).1) (q x)) =
          v (0, 0) (q 0) * v (b, 0) (q 1) * v (0, 0) (q 2) * v (0, 0) (q 3) * v (0, 0) (q 4) := by
      intro q
      rw [Fin.prod_univ_five]
      rfl
    have hprod1 : ∀ q' : Fin 5 → Fin r × Fin ℓ,
        (∏ x : Fin 5, star (v ((probeConfig 1 b x).2, (probeConfig 1 b (x + 1)).1) (q' x))) =
          star (v (0, 0) (q' 0)) * star (v (b, 0) (q' 1)) * star (v (0, 0) (q' 2)) *
            star (v (0, 0) (q' 3)) * star (v (0, 1) (q' 4)) := by
      intro q'
      rw [Fin.prod_univ_five]
      rfl
    simp_rw [hprod0, hprod1]
    rw [← split5.symm.sum_comp]
    simp_rw [← split5.symm.sum_comp]
    have hsum5 : ∀ f : (Fin r × Fin ℓ) × (Fin r × Fin ℓ) × (Fin r × Fin ℓ) ×
        (Fin r × Fin ℓ) × (Fin r × Fin ℓ) → ℂ,
        ∑ t, f t = ∑ a, ∑ b', ∑ c, ∑ d, ∑ g, f (a, b', c, d, g) := fun f ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    rw [hsum5]
    refine (Finset.sum_congr₂ fun q0 _ q1 _ ↦ Finset.sum_congr₂ fun q2 _ q3 _ ↦
      Finset.sum_congr rfl fun q4 _ ↦ hsum5 _).trans ?_
    have hv1 : (∑ q1 : Fin r × Fin ℓ, v (b, 0) q1 * star (v (b, 0) q1)) = 1 := by
      have hv2 := congrFun (congrFun hv.2 (b, 0)) (b, 0)
      rw [Matrix.mul_apply, Matrix.one_apply] at hv2
      simpa only [Matrix.conjTranspose_apply, ↓reduceIte] using hv2
    have hstep := twoSiteCircuit_lightCone_step v K b
    calc
      _ = ∑ q0, ∑ q1, ∑ q2, ∑ q3, ∑ q4, ∑ q0', ∑ q4',
            (v (b, 0) q1 * star (v (b, 0) q1)) *
              ((if q0.2 = q0'.2 ∧ q4.1 = q4'.1 then K (q4.2, q0.1) (q4'.2, q0'.1) else 0) *
                (v (0, 0) q0 * star (v (0, 0) q0')) *
                (v (0, 0) q2 * star (v (0, 0) q2)) *
                (v (0, 0) q3 * star (v (0, 0) q3)) *
                (v (0, 0) q4 * star (v (0, 1) q4'))) := by
            refine Finset.sum_congr rfl fun q0 _ ↦ Finset.sum_congr rfl fun q1 _ ↦
              Finset.sum_congr rfl fun q2 _ ↦ Finset.sum_congr rfl fun q3 _ ↦
              Finset.sum_congr rfl fun q4 _ ↦ Finset.sum_congr rfl fun q0' _ ↦ ?_
            conv_lhs =>
              arg 2; ext q1'
              arg 2; ext q2'
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q1'
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q4' _ ↦ ?_
            exact hstep q0 q1 q2 q3 q4 q0' q4'
      _ = ∑ q0, ∑ q0', ∑ q2, ∑ q3, ∑ q4, ∑ q4',
            (∑ q1, v (b, 0) q1 * star (v (b, 0) q1)) *
              ((if q0.2 = q0'.2 ∧ q4.1 = q4'.1 then K (q4.2, q0.1) (q4'.2, q0'.1) else 0) *
                (v (0, 0) q0 * star (v (0, 0) q0')) *
                (v (0, 0) q2 * star (v (0, 0) q2)) *
                (v (0, 0) q3 * star (v (0, 0) q3)) *
                (v (0, 0) q4 * star (v (0, 1) q4'))) := by
            refine Finset.sum_congr rfl fun q0 _ ↦ ?_
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext q2; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext q2; arg 2; ext q3; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext q2; arg 2; ext q3; arg 2; ext q4; rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q2; arg 2; ext q3; arg 2; ext q4; arg 2; ext q0'; rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q2
              arg 2; ext q3
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext q2
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q0' _ ↦ Finset.sum_congr rfl fun q2 _ ↦
              Finset.sum_congr rfl fun q3 _ ↦ Finset.sum_congr rfl fun q4 _ ↦
              Finset.sum_congr rfl fun q4' _ ↦ ?_
            rw [Finset.sum_mul]
      _ = _ := by simp only [hv1, one_mul]
  rw [hindep 0, hindep 1]

/-- Evaluating `mpo (rangeThreeDiagonalPath q) 10` on the ten-site probe configurations. -/
private theorem rangeThreeDiagonalPath_probe_diag (q : unitInterval) (a b : Fin 2) :
    mpo (rangeThreeDiagonalPath q) 10
        (twoSiteChainConfigEquiv (Fin 2) 5 (probeConfig a b))
        (twoSiteChainConfigEquiv (Fin 2) 5 (probeConfig a b)) =
      Complex.exp (Complex.I *
        (((if a = 1 then Real.pi * (q : ℝ) else 0) +
          (if b = 1 then Real.pi * (q : ℝ) else 0) +
          (if a = 1 ∧ b = 1 then (Real.pi / 2) * Real.sin (Real.pi * (q : ℝ)) else 0) : ℝ) :
          ℂ)) := by
  rw [mpo_rangeThreeDiagonalPath_apply]
  simp only [↓reduceIte]
  let σ : Fin 10 → Fin 2 := twoSiteChainConfigEquiv (Fin 2) 5 (probeConfig a b)
  have hσ : ∀ k : Fin 10, σ k = if k = 0 then a else if k = 3 then b else 0 := by
    intro k
    change Kraus.blockConfigEquiv (Fin 2) 5 2
        (twoSitePairConfigEquiv (Fin 2) 5 (probeConfig a b)) k = _
    rw [Kraus.blockConfigEquiv_apply]
    fin_cases k <;> rfl
  have hprod : (∏ x : Fin 10,
        rangeThreePhase q
          (packBondBits (σ (x - 1 - 1 - 1)) (σ (x - 1 - 1)) (σ (x - 1))) (σ x)) =
      rangeThreePhase q (packBondBits 0 0 0) a * rangeThreePhase q (packBondBits a 0 0) b := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [hσ]
    have h0 : ((-1 - 1 - 1 : Fin 10) ≠ 0) ∧ ((-1 - 1 - 1 : Fin 10) ≠ 3) := by decide
    simp only [↓reduceIte, rangeThreePhase, bondBit0_packBondBits,
      show (0 : Fin 10) - 1 - 1 - 1 = (-1 - 1 - 1 : Fin 10) by decide, h0.1, h0.2]
    simp
  rw [hprod]
  simp only [rangeThreePhase, bondBit0_packBondBits, ← Complex.exp_add]
  congr 1
  fin_cases a <;> fin_cases b
  · simp
  · simp
  · simp
  · simp; ring

/-- If a point on `rangeThreeDiagonalPath` at length `10` is realized by an unblocked two-site
standard-form circuit on five blocks, its parameter must be an endpoint (`0` or `1`). -/
theorem rangeThreeDiagonalPath_eq_zero_or_one_of_twoSiteCircuit {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (Fin 2 × Fin 2) ℂ)
    (v : Matrix (Fin 2 × Fin 2) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (q : unitInterval)
    (hEq : Matrix.reindex (twoSiteChainConfigEquiv (Fin 2) 5).symm
        (twoSiteChainConfigEquiv (Fin 2) 5).symm (mpo (rangeThreeDiagonalPath q) 10) =
      twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u) :
    q = 0 ∨ q = 1 := by
  set U := twoSiteShiftedLayer (N := 5) v * twoSiteUnshiftedLayer (N := 5) u
  have hUdiag : ∀ σ τ : Fin 5 → Fin 2 × Fin 2,
      U σ τ = if σ = τ then
        mpo (rangeThreeDiagonalPath q) 10
          (twoSiteChainConfigEquiv (Fin 2) 5 σ) (twoSiteChainConfigEquiv (Fin 2) 5 σ)
      else 0 := by
    intro σ τ
    have h := congrFun (congrFun hEq.symm σ) τ
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply] at h
    change U σ τ = _
    by_cases hστ : σ = τ
    · subst hστ
      rw [h, ite_eq_left rfl]
    · have hne : twoSiteChainConfigEquiv (Fin 2) 5 σ ≠ twoSiteChainConfigEquiv (Fin 2) 5 τ :=
        fun he ↦ hστ ((twoSiteChainConfigEquiv (Fin 2) 5).injective he)
      rw [h, mpo_rangeThreeDiagonalPath_apply, ite_eq_right hne, ite_eq_right hστ]
  have hconj : ∀ (σ : Fin 5 → Fin 2 × Fin 2),
      (U * flipSiteZeroMatrix * Uᴴ) σ (flipSiteZero σ) =
        U σ σ * star (U (flipSiteZero σ) (flipSiteZero σ)) := by
    intro σ
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipSiteZero σ)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single σ]
      · simp [flipSiteZeroMatrix, Matrix.conjTranspose_apply]
      · intro ρ _ hρ; simp [hUdiag σ ρ, Ne.symm hρ]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ρ _ hρ
      simp [Matrix.conjTranspose_apply, hUdiag (flipSiteZero σ) ρ, Ne.symm hρ]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlc : (U * flipSiteZeroMatrix * Uᴴ) (probeConfig 0 0) (probeConfig 1 0) =
      (U * flipSiteZeroMatrix * Uᴴ) (probeConfig 0 1) (probeConfig 1 1) :=
    twoSiteCircuit_lightCone_entry_eq u v hu hv
  have hf0 : probeConfig 1 0 = flipSiteZero (probeConfig 0 0) :=
    (flipSiteZero_probeConfig 0 0).symm
  have hf1 : probeConfig 1 1 = flipSiteZero (probeConfig 0 1) :=
    (flipSiteZero_probeConfig 0 1).symm
  rw [hf0, hconj (probeConfig 0 0), hf1, hconj (probeConfig 0 1), ← hf0, ← hf1] at hlc
  simp only [hUdiag, ↓reduceIte, rangeThreeDiagonalPath_probe_diag] at hlc
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, ← Complex.exp_add] at hlc
  have hcancel : Complex.exp (Complex.I * (-((Real.pi / 2) * Real.sin (Real.pi * (q : ℝ)) : ℝ) : ℂ))
      = 1 := by
    have hmul : Complex.exp (-(Complex.I * (Real.pi * (q : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (-((Real.pi / 2) * Real.sin (Real.pi * (q : ℝ)) : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (Real.pi * (q : ℝ) : ℂ))) * 1 := by
      rw [mul_one, ← Complex.exp_add]
      convert hlc.symm using 2
      · simp; ring
      · simp
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
  have hexp : Complex.exp (((-((Real.pi / 2) * Real.sin (Real.pi * (q : ℝ))) : ℝ) : ℂ) * Complex.I)
      = 1 := by
    simpa [mul_comm] using hcancel
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_eq : (-((Real.pi / 2) * Real.sin (Real.pi * (q : ℝ))) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ)) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    simpa [mul_assoc] using hk
  have hreal : -((Real.pi / 2) * Real.sin (Real.pi * (q : ℝ))) = (k : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hk_eq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.property.1
  have hq1 : (q : ℝ) ≤ 1 := q.property.2
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (q : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hq0)
      (mul_le_of_le_one_right Real.pi_pos.le hq1)
  have hsin_le : Real.sin (Real.pi * (q : ℝ)) ≤ 1 := Real.sin_le_one _
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have h₁ := mul_le_mul_of_nonneg_right hle (mul_pos two_pos Real.pi_pos).le
      have h₂ := mul_le_mul_of_nonneg_left hsin_le (half_pos Real.pi_pos).le
      linarith only [h₁, h₂, hreal, Real.pi_pos]
    · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have h₁ := mul_le_mul_of_nonneg_right hge (mul_pos two_pos Real.pi_pos).le
      have h₂ := mul_nonneg (half_pos Real.pi_pos).le hsin_nonneg
      linarith only [h₁, h₂, hreal, Real.pi_pos]
  have hsin0 : Real.sin (Real.pi * (q : ℝ)) = 0 := by
    rw [hk0] at hreal
    simp only [Int.cast_zero, zero_mul, neg_eq_zero, mul_eq_zero] at hreal
    exact hreal.resolve_left (by positivity)
  rw [Real.sin_eq_zero_iff] at hsin0
  obtain ⟨n, hn⟩ := hsin0
  have hnq : (q : ℝ) = n := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn1 : n ≤ 1 := by
    have : (n : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · left; exact Subtype.ext (by simpa using hnq)
  · right; exact Subtype.ext (by simpa using hnq)

/-- **Impossibility of an unblocked symmetric standard-form gate path.** No continuous families
of unitary gates `u(p), v(p)` on pairs of qubits (of any intermediate ranks `ℓ, r`) can join
standard-form gates of `parityIdentityTensor.blockOp 2` and `pauliZTensor.blockOp 2` while
generating MPUs invariant under `rangeThreePathSymmetry.block 2`.

Source context: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1379;
see `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem not_exists_unblocked_gate_path_rangeThreePathSymmetry :
    ¬ ∃ (ℓ r : ℕ)
      (u : unitInterval → Matrix (Fin ℓ × Fin r) (Fin 2 × Fin 2) ℂ)
      (v : unitInterval → Matrix (Fin 2 × Fin 2) (Fin r × Fin ℓ) ℂ),
      Continuous u ∧ Continuous v ∧
      (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
      Nonempty (TwoSiteStandardFormData (parityIdentityTensor.blockOp 2) (u 0) (v 0)) ∧
      Nonempty (TwoSiteStandardFormData (pauliZTensor.blockOp 2) (u 1) (v 1)) ∧
      ∀ p, IsInvariantUnderSymmetry (rangeThreePathSymmetry.block 2)
        (standardFormTensorOfGates (u p) (v p)) := by
  rintro ⟨ℓ, r, u, v, hu, hv, hu', hv', ⟨S₀⟩, ⟨S₁⟩, hinv⟩
  have : NeZero ℓ := ⟨S₀.left_pos.ne'⟩
  have : NeZero r := ⟨S₀.right_pos.ne'⟩
  let eBlock := Kraus.blockConfigEquiv (Fin 2) 5 2
  let M : unitInterval → Matrix (Fin (5 * 2) → Fin 2) (Fin (5 * 2) → Fin 2) ℂ := fun p ↦
    Matrix.reindex eBlock eBlock (mpo (standardFormTensorOfGates (u p) (v p)) 5)
  have hMcont : Continuous M :=
    ((continuous_mpo 5).comp (continuous_standardFormTensorOfGates hu hv)).matrix_reindex
      eBlock eBlock
  have hMmem : ∀ p : unitInterval, M p ∈ rangeThreePathImage 10 := by
    intro p
    have h5 : (5 : ℕ) ∈ (rangeThreePathSymmetry.block 2).applicable := by
      change 0 < 5 * 2
      decide
    have hinvp := hinv p h5
    rw [FiniteChainOperatorSymmetry.block_action] at hinvp
    have hfix : rangeThreePathSymmetry.action (M p) = M p := by
      have h := congrArg (Matrix.reindex eBlock eBlock) hinvp
      simpa only [M, eBlock, Matrix.reindex_apply, Matrix.submatrix_submatrix,
        Equiv.symm_comp_self, Matrix.submatrix_id_id] using h
    have hunit : mpo (standardFormTensorOfGates (u p) (v p)) 5 ∈
        Matrix.unitaryGroup (Fin 5 → Fin 2 → Fin 2) ℂ :=
      TwoSiteStandardFormData.mpo_mem_unitaryGroup _ _ _
        (standardFormTensorOfGatesData (u p) (v p) (hu' p) (hv' p))
    have hne : M p ≠ 0 := by
      intro hzero
      have h0 : mpo (standardFormTensorOfGates (u p) (v p)) 5 = 0 := by
        have := congrArg (Matrix.reindex eBlock.symm eBlock.symm) hzero
        simpa [M] using this
      have h1 := Matrix.mem_unitaryGroup_iff'.mp hunit
      rw [h0, Matrix.mul_zero] at h1
      have h01 := congrFun (congrFun h1 (fun _ _ ↦ 0)) (fun _ _ ↦ 0)
      norm_num at h01
    exact (rangeThreePathSymmetry_fixed_iff_of_ne_zero 10 hne).mp hfix
  have hM01 : ∀ p : unitInterval,
      M p = mpo (rangeThreeDiagonalPath 0) 10 ∨ M p = mpo (rangeThreeDiagonalPath 1) 10 := by
    intro p
    obtain ⟨q, hq⟩ := hMmem p
    dsimp only at hq
    have hcirc := TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted (N := 5) _ _ _
      (standardFormTensorOfGatesData (u p) (v p) (hu' p) (hv' p))
    have hEq : Matrix.reindex (twoSiteChainConfigEquiv (Fin 2) 5).symm
        (twoSiteChainConfigEquiv (Fin 2) 5).symm (mpo (rangeThreeDiagonalPath q) 10) =
      twoSiteShiftedLayer (N := 5) (v p) * twoSiteUnshiftedLayer (N := 5) (u p) := by
      rw [hq, ← hcirc]
      ext σ τ
      simp [M, eBlock, twoSiteChainConfigEquiv, Matrix.reindex_apply]
    rcases rangeThreeDiagonalPath_eq_zero_or_one_of_twoSiteCircuit (u p) (v p) (hu' p) (hv' p)
      q hEq with rfl | rfl
    · exact Or.inl hq.symm
    · exact Or.inr hq.symm
  let τ₀ : Fin 10 → Fin 2 := twoSiteChainConfigEquiv (Fin 2) 5 (probeConfig 1 0)
  let f : unitInterval → ℂ := fun p ↦ M p τ₀ τ₀
  have hf_cont : Continuous f := hMcont.matrix_elem τ₀ τ₀
  have hval0 : mpo (rangeThreeDiagonalPath 0) 10 τ₀ τ₀ = 1 := by
    rw [rangeThreeDiagonalPath_probe_diag]
    simp
  have hval1 : mpo (rangeThreeDiagonalPath 1) 10 τ₀ τ₀ = -1 := by
    rw [rangeThreeDiagonalPath_probe_diag]
    simp only [Set.Icc.coe_one, mul_one, Real.sin_pi, mul_zero, ite_self, add_zero, ↓reduceIte,
      Fin.isValue, zero_ne_one]
    rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hsq : Set.EqOn (f ^ 2) 1 Set.univ := by
    intro p _
    change f p ^ 2 = 1
    rcases hM01 p with h | h
    · dsimp only [f]; rw [h, hval0]; norm_num
    · dsimp only [f]; rw [h, hval1]; norm_num
  have hconst : f 0 = f 1 := by
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hf_cont.continuousOn hsq with h | h
    · simpa using (h (Set.mem_univ 0)).trans (h (Set.mem_univ 1)).symm
    · simpa using (h (Set.mem_univ 0)).trans (h (Set.mem_univ 1)).symm
  have hf0 : f 0 = 1 := by
    have h0 := (standardFormTensorOfGatesData (u 0) (v 0) (hu' 0) (hv' 0)).mpo_eq_of_same_gates
      S₀ 5 (by decide)
    have hm : M 0 = mpo (rangeThreeDiagonalPath 0) 10 := by
      rw [mpo_rangeThreeDiagonalPath_zero (by decide)]
      dsimp only [M]
      rw [h0, mpo_blockOp]
      ext σ τ
      simp [eBlock, Matrix.reindex_apply]
    dsimp only [f]; rw [hm, hval0]
  have hf1 : f 1 = -1 := by
    have h1 := (standardFormTensorOfGatesData (u 1) (v 1) (hu' 1) (hv' 1)).mpo_eq_of_same_gates
      S₁ 5 (by decide)
    have hm : M 1 = mpo (rangeThreeDiagonalPath 1) 10 := by
      rw [mpo_rangeThreeDiagonalPath_one (by decide)]
      dsimp only [M]
      rw [h1, mpo_blockOp]
      ext σ τ
      simp [eBlock, Matrix.reindex_apply]
    dsimp only [f]; rw [hm, hval1]
  rw [hf0, hf1] at hconst
  norm_num at hconst

/-- **Refutation of the unblocked forward direction of Lemma `lem:equivalent-symmetry` for general
finite-chain symmetries.** There exist simple canonical-form-II tensors `𝒰₁, 𝒰₂` on `ℂ²` and a
continuous, unitary-preserving symmetry `S` imposed at all positive lengths such that `𝒰₁` and
`𝒰₂` are strictly equivalent under `S` (and their two-site blocks are strictly equivalent under
`S.block 2`), yet no continuous unblocked (`k = 1`) family of unitary standard-form gates joins
`𝒰₁.blockOp 2` and `𝒰₂.blockOp 2` through `S.block 2`-invariant MPUs.

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1379;
see `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem exists_counterexample_unblocked_symmetry_path_criterion :
    ∃ (S : FiniteChainOperatorSymmetry (Fin 2)) (𝒰₁ 𝒰₂ : MPOTensor 2 1),
      S.applicable = {N | 0 < N} ∧
      (∀ N, Continuous (@S.action N)) ∧
      (∀ N X, X ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ →
        S.action X ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) ∧
      Nonempty (IsMPUCanonicalFormII 𝒰₁) ∧ Nonempty (IsMPUCanonicalFormII 𝒰₂) ∧
      IsMPUSimple 𝒰₁ ∧ IsMPUSimple 𝒰₂ ∧
      StrictlyEquivalentUnderSymmetry S 𝒰₁ 𝒰₂ (Equiv.refl _) ∧
      StrictlyEquivalentUnderSymmetry (S.block 2) (𝒰₁.blockOp 2) (𝒰₂.blockOp 2) (Equiv.refl _) ∧
      ¬ ∃ (ℓ r : ℕ)
        (u : unitInterval → Matrix (Fin ℓ × Fin r) (Fin 2 × Fin 2) ℂ)
        (v : unitInterval → Matrix (Fin 2 × Fin 2) (Fin r × Fin ℓ) ℂ),
        Continuous u ∧ Continuous v ∧
        (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
        Nonempty (TwoSiteStandardFormData (𝒰₁.blockOp 2) (u 0) (v 0)) ∧
        Nonempty (TwoSiteStandardFormData (𝒰₂.blockOp 2) (u 1) (v 1)) ∧
        ∀ p, IsInvariantUnderSymmetry (S.block 2) (standardFormTensorOfGates (u p) (v p)) := by
  obtain ⟨hcf₁, -⟩ := parityIdentityTensor_exists_canonicalFormII
  obtain ⟨hcf₂, -⟩ := pauliZTensor_exists_canonicalFormII
  exact ⟨rangeThreePathSymmetry, parityIdentityTensor, pauliZTensor,
    rfl,
    continuous_rangeThreePathSymmetry_action,
    fun N _ hX ↦ rangeThreePathSymmetry_mem_unitaryGroup N hX,
    ⟨hcf₁⟩, ⟨hcf₂⟩,
    isMPUSimple_parityIdentityTensor, isMPUSimple_pauliZTensor,
    strictlyEquivalentUnderSymmetry_rangeThreePathSymmetry,
    strictlyEquivalentUnderSymmetry_blockOp_two_rangeThreePathSymmetry,
    not_exists_unblocked_gate_path_rangeThreePathSymmetry⟩

end MPOTensor
