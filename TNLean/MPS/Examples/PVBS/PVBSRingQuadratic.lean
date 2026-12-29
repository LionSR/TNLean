/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSOpenQuadratic
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Parity
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicWindowPermutation

/-!
# The parity twist of the periodic PVBS chain

The closing edge sees the usual parameter on the odd sector and its
negative on the even sector. This identity includes the two-site ring
where the same two sites occur in both orientations.

This is a project calculation for the periodic sum of the interaction of
Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8).
-/

@[expose] public section

noncomputable section

open Matrix ManyBody.Fermion

namespace MPSTensor

private theorem boundary_hops {V : Type*} [Fintype V] [LinearOrder V]
    {a b : V} (hab : a < b) (ha : ∀ j, a ≤ j) (hb : ∀ j, j ≤ b)
    {x : (V → Fin 2) → ℂ} {p : ℂ} (hx : fermionParity *ᵥ x = p • x) :
    (-p) • (((annihilation a)ᴴ * annihilation b) *ᵥ x) =
      ((spinLower a)ᴴ * spinLower b) *ᵥ x ∧
    (-p) • (((annihilation b)ᴴ * annihilation a) *ᵥ x) =
      ((spinLower b)ᴴ * spinLower a) *ᵥ x := by
  have ht := hopping_mul_parity_eq_neg_spinHop hab ha hb
  have hu := congrArg Matrix.conjTranspose ht
  simp only [conjTranspose_mul, conjTranspose_fermionParity, conjTranspose_conjTranspose,
    conjTranspose_neg] at hu
  rw [← (hopping_commute_parity b a).eq] at hu
  constructor
  · rw [neg_smul, ← mulVec_smul, ← hx, mulVec_mulVec, ht, neg_mulVec, neg_neg]
  · rw [neg_smul, ← mulVec_smul, ← hx, mulVec_mulVec, hu, neg_mulVec, neg_neg]

/-- The closing edge is the square with hopping parameter `-p q` on
the subspace of parity `p`. -/
theorem pvbsBondRow_square_boundary {V : Type*} [Fintype V] [LinearOrder V]
    (q : ℂ) {a b : V} (hab : a < b) (ha : ∀ j, a ≤ j) (hb : ∀ j, j ≤ b)
    {x : (V → Fin 2) → ℂ} {p : ℂ} (hp : p = 1 ∨ p = -1)
    (hx : fermionParity *ᵥ x = p • x) :
    ((destroy (pvbsBondRow (-p * q) b a))ᴴ * destroy (pvbsBondRow (-p * q) b a)) *ᵥ x =
      pvbsSpinBond q b a *ᵥ x := by
  obtain ⟨hl, hr⟩ := boundary_hops hab ha hb hx
  have hn : ‖-p * q‖ = ‖q‖ := by rcases hp with rfl | rfl <;> simp
  have hs : star (-p * q) = star q * -p := by rcases hp with rfl | rfl <;> simp
  rw [pvbsBondRow_square, pvbsSpinBond, hs, hn, mul_comm (-p)]
  simp only [smul_mulVec, sub_mulVec, add_mulVec, mul_smul, hl, hr]

/-- The periodic one-particle gradient in the sector of parity `p`.
Only the last bond changes, and only in the even sector. -/
def pvbsRingFactor (q p : ℂ) (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i ↦ pvbsBondRow (if i.val + 1 = N then -p * q else q)
    i (cyclicSuccessorEquiv N i)

/-- The entire periodic PVBS Hamiltonian agrees with the corresponding
quadratic lift on each parity subspace. -/
theorem hamiltonian_parentRingInteraction_pvbs_eq_quadratic (q : ℂ) {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {p : ℂ} (hp : p = 1 ∨ p = -1)
    {x : (Fin N → Fin 2) → ℂ} (hx : fermionParity *ᵥ x = p • x) :
    (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian *ᵥ x =
      quadratic ((pvbsRingFactor q p N)ᴴ * pvbsRingFactor q p N) *ᵥ x := by
  rw [ManyBody.LocalInteraction.hamiltonian, quadratic_gram, sum_mulVec, sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let j := cyclicSuccessorEquiv N i
  have hterm : (parentRingInteraction (pvbsTensor q) 2 N).term i *ᵥ x =
      pvbsSpinBond q i j *ᵥ x := by
    funext σ
    rw [pvbsSpinBond_mulVec q (cyclicSuccessorEquiv_ne hN i).symm, cyclicSuccessorEquiv_apply]
    exact toEuclideanLin_parentRingInteraction_term_pvbs_apply q hN i (WithLp.toLp 2 x) σ
  rw [hterm]
  have hj : j.val = (i.val + 1) % N := by rw [show j = _ from cyclicSuccessorEquiv_apply i]; rfl
  have hrow : (pvbsRingFactor q p N).row i =
      pvbsBondRow (if i.val + 1 = N then -p * q else q) i j := rfl
  rw [hrow]
  split
  · rename_i hi
    rw [hi, Nat.mod_self] at hj
    exact (pvbsBondRow_square_boundary q (show j < i by omega)
      (fun k ↦ by omega) (fun k ↦ by omega) hp hx).symm
  · rw [Nat.mod_eq_of_lt (by omega)] at hj
    have hcov : i ⋖ j := Fin.covBy_iff.mpr ⟨by omega, by intros; omega⟩
    rw [pvbsBondRow_square_of_covBy q hcov]

end MPSTensor
