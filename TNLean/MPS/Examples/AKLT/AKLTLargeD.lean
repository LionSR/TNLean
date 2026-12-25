/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLTPolynomialHamiltonian
public import TNLean.MPS.Examples.AKLT.AKLTSymmetricPhase
public import TNLean.MPS.Symmetry.QuasiLocalFlow.GappedPath
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.SymmetricRepresentative
import TNLean.MPS.Examples.AKLT.AKLTParentHamiltonian
import TNLean.MPS.ParentHamiltonian.Deformation.ParentHamiltonianSymmetry

/-!
# The gap closes between the AKLT chain and the large-`D` chain

The Hamiltonian `∑ᵢ (Sᶻᵢ)²` of a ring of spins one has a unique ground state, the product state in
which every spin has `Sᶻ = 0`, with a gap `1`. The AKLT Hamiltonian has a unique ground state and a
gap as well. Both are invariant under the `π`-rotations of the spins about two orthogonal axes, but
the classes of their ground states in `H²(ℤ₂ × ℤ₂, ℂˣ)` differ. Hence no continuously differentiable
path of two-site interactions whose Hamiltonians commute with the two rotations joins them with a
gap that is bounded below uniformly on long rings. In particular the gap closes along
`H_s = s ∑ᵢ (𝐒ᵢ·𝐒ᵢ₊₁ + (𝐒ᵢ·𝐒ᵢ₊₁)² / 3) + (1 - s) ∑ᵢ (Sᶻᵢ)²`, `0 ≤ s ≤ 1`.

The existence of a phase transition along `H_s` is due to Tasaki, arXiv:1804.04337, who works with
the ground states of the infinite chain and the indices of the reflection, time-reversal and
rotation symmetries together with the rotations about one axis. The statement here is on finite
rings, for the group `ℤ₂ × ℤ₂` alone, and is a consequence of the invariance of the class along
gapped symmetric paths (`MPSTensor.cohomologousTo_of_gappedPath`).

## Main results

* `MPSTensor.aklt_exists_not_isGapped_of_path`: the gap closes along every symmetric path from the
  AKLT state to a product state.
* `MPSTensor.exists_not_isGapped_akltLargeDHamiltonian`: the gap closes along `H_s`.

## References

* Tasaki, arXiv:1804.04337.
* Pollmann, Berg, Turner and Oshikawa, arXiv:0909.4059.
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody QuantumCircuit Set

namespace MPSTensor

/-! ### The gap closes on every symmetric path to a product state -/

/-- **The gap closes between the AKLT state and a product state.** Let `h` be a continuously
differentiable path of Hermitian two-site interactions of spins one whose Hamiltonians on the rings
commute with the `π`-rotations about two orthogonal axes. Let the ground spaces on long rings be
spanned by the AKLT state at one end, and at the other end by the product state of a vector `v`
that is an eigenvector of the rotations. Then for every `δ > 0` and every `N₀` there are a point of
the path and a ring of at least `N₀` sites on which the Hamiltonian has no gap `δ` above its lowest
eigenvalue: no gap is uniform in the point of the path and the length. The point may depend on
`N₀`. -/
theorem aklt_exists_not_isGapped_of_path {h : ℝ → MPOTensor.ChainOperator 3 2}
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) (hherm : ∀ s ∈ Icc (0 : ℝ) 1, (h s).IsHermitian)
    (hsymm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (g : Multiplicative (ZMod 2 × ZMod 2)) (N : ℕ) [NeZero N],
      2 ≤ N → Commute (Interaction.translationInvariant N (h s)).hamiltonian
        (piKronecker fun _ : Fin N ↦ akltZ2Z2Action g))
    {v : EuclideanSpace ℂ (Fin 3)} (hv : v ≠ 0)
    (hvu : ∀ g, ∃ c : ℂ, akltZ2Z2Action g *ᵥ v.ofLp = c • v.ofLp)
    (h0 : IsEventuallyUniqueGroundLine (h 0) (productTensor v))
    (h1 : IsEventuallyUniqueGroundLine (h 1) akltTensor) {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ (N : ℕ) (_ : NeZero N), N₀ ≤ N ∧
      ∀ E, ¬ IsGapped (Interaction.translationInvariant N (h s)).hamiltonian E δ := by
  by_contra! hcon
  obtain ⟨κ, hκ⟩ := exists_character_of_forall_exists_mulVec_eq_smul
    ((WithLp.ofLp_eq_zero 2).not.mpr hv) hvu
  refine aklt_isNontrivialSPT ?_
  refine (cohomologousTo_of_gappedPath (u := akltZ2Z2Unitary) hh hherm hsymm hδ
    (fun s hs N _ hN ↦ hcon s hs N ‹_› hN) h0 h1 (isInjective_productTensor hv).isNormal
    aklt_isNormal one_pos two_pos (trivialProjectiveRepresentation _) akltProjRep
    (twistedTensor_productTensor hκ) aklt_twistedTensor).symm.trans ?_
  exact (ScalarCohomology.H2π_eq_zero_iff_isMulCoboundary₂ _).mpr ⟨1, by simp⟩

/-! ### The Hamiltonian `∑ (Sᶻ)²` -/

private theorem spinOneOperator_two_mul_self :
    spinOneOperator 2 * spinOneOperator 2 = diagonal fun i ↦ if i = 0 then 0 else 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneOperator]

/-- The operator `(Sᶻ)²` on the first of two sites. -/
noncomputable def largeDInteraction : MPOTensor.ChainOperator 3 2 :=
  placeAt (X := fun _ : Fin 2 ↦ Fin 3) 0 (spinOneOperator 2 * spinOneOperator 2)

theorem hamiltonian_translationInvariant_largeDInteraction {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (Interaction.translationInvariant N largeDInteraction).hamiltonian =
      ∑ i, placeAt (X := fun _ : Fin N ↦ Fin 3) i (spinOneOperator 2 * spinOneOperator 2) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [largeDInteraction, spinOneOperator_two_mul_self, placeAt_diagonal, placeAt_diagonal,
    Interaction.translationInvariant_term_diagonal hN]
  simp only [show Fin.castLE hN 0 = 0 from rfl, add_zero]

/-- In the basis of `Sᶻ` the energy of `∑ᵢ (Sᶻᵢ)²` is the number of spins with `Sᶻ ≠ 0`. -/
private theorem hamiltonian_translationInvariant_largeDInteraction_eq_diagonal {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) : (Interaction.translationInvariant N largeDInteraction).hamiltonian =
      diagonal fun σ ↦ ((Finset.univ.filter fun i ↦ σ i ≠ 0).card : ℂ) := by
  rw [hamiltonian_translationInvariant_largeDInteraction hN]
  simp only [spinOneOperator_two_mul_self, placeAt_diagonal]
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [diagonal_apply]
  split_ifs with h
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
  · simp

private theorem mpvState_productTensor_single_zero (N : ℕ) :
    mpvState (productTensor (EuclideanSpace.single (0 : Fin 3) 1)) N =
      EuclideanSpace.single 0 1 := by
  refine (congrArg (WithLp.toLp 2) (mpv_productTensor _)).trans ?_
  ext σ
  simp [productVector, Finset.prod_ite_zero, funext_iff]

/-- The ground space of `∑ᵢ (Sᶻᵢ)²` is spanned by the product state of the vector of `Sᶻ = 0`. -/
theorem isEventuallyUniqueGroundLine_largeDInteraction :
    IsEventuallyUniqueGroundLine largeDInteraction
      (productTensor (EuclideanSpace.single 0 1)) := by
  refine .of_posSemidef_sub (e := fun _ ↦ 0) (N₀ := 2) (fun N _ _ ↦ ?_) (fun N _ hN ↦ ?_)
    fun N _ hN ↦ ?_
  · rw [mpvState_productTensor_single_zero]
    simp
  · rw [Complex.ofReal_zero, zero_smul, sub_zero,
      hamiltonian_translationInvariant_largeDInteraction_eq_diagonal hN]
    exact PosSemidef.diagonal fun σ ↦ Nat.cast_nonneg _
  · rw [hamiltonian_translationInvariant_largeDInteraction_eq_diagonal hN,
      mpvState_productTensor_single_zero]
    ext ψ
    rw [mem_groundSpace_iff_mulVec, Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨ψ 0, PiLp.ext fun σ ↦ ?_⟩
      by_cases hσ : σ = 0
      · simp [hσ]
      · have h1 := congrFun h σ
        rw [mulVec_diagonal, Complex.ofReal_zero, zero_smul, Pi.zero_apply, mul_eq_zero,
          Nat.cast_eq_zero, Finset.card_eq_zero] at h1
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
        have h2 := h1.resolve_left (Finset.ne_empty_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        simp [hσ, h2]
    · rintro ⟨c, rfl⟩
      ext σ
      rw [mulVec_diagonal]
      by_cases hσ : σ = 0 <;> simp [hσ]

/-! ### The AKLT Hamiltonian -/

private theorem toMatrix'_akltBondTerm :
    LinearMap.toMatrix' akltBondTerm =
      (2 : ℂ) • LinearMap.toMatrix' (parentInteraction akltTensor 2) + (-(2 / 3) : ℂ) • 1 := by
  rw [← akltBondTerm_shift_eq_parentInteraction]
  simp only [map_smul, map_add, LinearMap.toMatrix'_id]
  module

private theorem hamiltonian_translationInvariant_akltBondTerm_eq_sub {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) :
    (Interaction.translationInvariant N (LinearMap.toMatrix' akltBondTerm)).hamiltonian =
      (2 : ℂ) • (parentRingInteraction akltTensor 2 N).hamiltonian - (2 * N / 3 : ℂ) • 1 := by
  have h1 : (Interaction.translationInvariant N
      (1 : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ)).hamiltonian = (N : ℂ) • 1 := by
    simp only [LocalInteraction.hamiltonian, Interaction.translationInvariant_term_one hN,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [toMatrix'_akltBondTerm, Interaction.hamiltonian_translationInvariant_add,
    Interaction.hamiltonian_translationInvariant_smul,
    Interaction.hamiltonian_translationInvariant_smul, h1]
  change (2 : ℂ) • (parentRingInteraction akltTensor 2 N).hamiltonian + _ = _
  module

/-- On rings of at least two sites, the AKLT Hamiltonian is that of the translation-invariant
interaction of its two-site term. -/
theorem hamiltonian_translationInvariant_akltBondTerm {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (Interaction.translationInvariant N (LinearMap.toMatrix' akltBondTerm)).hamiltonian =
      LinearMap.toMatrix' (akltHamiltonian N) := by
  have h1 := congrArg LinearMap.toMatrix' (akltHamiltonian_add_eq_parentHamiltonian hN)
  rw [map_add, map_smul, map_smul, LinearMap.toMatrix'_id, toLin'_apply', toMatrix'_mulVecLin] at h1
  rw [hamiltonian_translationInvariant_akltBondTerm_eq_sub hN, ← h1, add_sub_cancel_right]

/-- The ground space of the AKLT Hamiltonian on rings of at least three sites is spanned by the AKLT
state, with energy `-2/3` for each site. -/
theorem isEventuallyUniqueGroundLine_akltBondTerm :
    IsEventuallyUniqueGroundLine (LinearMap.toMatrix' akltBondTerm) akltTensor := by
  refine .of_posSemidef_sub (e := fun N ↦ -(2 * N / 3)) (N₀ := 3)
    (fun N _ hN ↦ (aklt_parentHamiltonian_two_unique_gs hN).2) (fun N _ hN ↦ ?_)
    fun N _ hN ↦ ?_
  · rw [hamiltonian_translationInvariant_akltBondTerm_eq_sub (by omega)]
    convert (posSemidef_hamiltonian_parentRingInteraction akltTensor 2 N).smul
      (show (0 : ℂ) ≤ 2 by norm_num) using 1
    push_cast
    module
  · rw [← (aklt_parentHamiltonian_two_unique_gs hN).1,
      hamiltonian_translationInvariant_akltBondTerm_eq_sub (by omega)]
    ext ψ
    rw [mem_groundSpace_iff_mulVec, mem_groundSpace_iff_mulVec, sub_mulVec, smul_mulVec,
      smul_mulVec, one_mulVec]
    push_cast
    rw [zero_smul, sub_eq_iff_eq_add, neg_smul, neg_add_cancel, smul_eq_zero]
    exact or_iff_right two_ne_zero

/-! ### The interpolation -/

/-- The Hamiltonian `s ∑ᵢ (𝐒ᵢ·𝐒ᵢ₊₁ + (𝐒ᵢ·𝐒ᵢ₊₁)² / 3) + (1 - s) ∑ᵢ (Sᶻᵢ)²` on the ring of `N` spins
one, from the large-`D` chain at `s = 0` to the AKLT chain at `s = 1`. Tasaki, arXiv:1804.04337,
Eq. (1), there on the infinite chain. -/
noncomputable def akltLargeDHamiltonian (N : ℕ) (s : ℝ) :
    Matrix (Fin N → Fin 3) (Fin N → Fin 3) ℂ :=
  (s : ℂ) • LinearMap.toMatrix' (akltHamiltonian N) + ((1 - s : ℝ) : ℂ) •
    ∑ i, placeAt (X := fun _ : Fin N ↦ Fin 3) i (spinOneOperator 2 * spinOneOperator 2)

private noncomputable def akltLargeDInteraction (s : ℝ) : MPOTensor.ChainOperator 3 2 :=
  (s : ℂ) • LinearMap.toMatrix' akltBondTerm + ((1 - s : ℝ) : ℂ) • largeDInteraction

private theorem hamiltonian_translationInvariant_akltLargeDInteraction {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) (s : ℝ) :
    (Interaction.translationInvariant N (akltLargeDInteraction s)).hamiltonian =
      akltLargeDHamiltonian N s := by
  rw [akltLargeDInteraction, Interaction.hamiltonian_translationInvariant_add,
    Interaction.hamiltonian_translationInvariant_smul,
    Interaction.hamiltonian_translationInvariant_smul,
    hamiltonian_translationInvariant_akltBondTerm hN,
    hamiltonian_translationInvariant_largeDInteraction hN, akltLargeDHamiltonian]

private theorem commute_akltBondTerm (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Commute (LinearMap.toMatrix' akltBondTerm) (piKronecker fun _ : Fin 2 ↦ akltZ2Z2Action g) := by
  rw [toMatrix'_akltBondTerm]
  refine ((parentInteraction_matrix_commute_blockKron akltTensor (akltZ2Z2Action g)
    (mem_unitaryGroup_iff.mpr (aklt_isUnitary_Z2Z2 g)) ⟨akltProjRep.X g, fun i ↦ ?_⟩ 2).smul_left
      _).add_left ((Commute.one_left _).smul_left _)
  refine Eq.trans ?_ (congrArg (· * _) (akltTensor_twist_intertwine g i))
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rfl

private theorem commute_largeDInteraction (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Commute largeDInteraction (piKronecker fun _ : Fin 2 ↦ akltZ2Z2Action g) := by
  have h : Commute (spinOneOperator 2 * spinOneOperator 2) (akltZ2Z2Action g) := by
    have h1 : Commute (spinOneOperator 2 * spinOneOperator 2) akltPhysP1 := by
      rw [spinOneOperator_two_mul_self]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [akltPhysP1]
    have h2 : Commute (spinOneOperator 2 * spinOneOperator 2) akltPhysP2 := by
      rw [spinOneOperator_two_mul_self]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [akltPhysP2]
    rcases Multiplicative.zmod2sq_cases g with rfl | rfl | rfl | rfl
    · simp
    · simpa using h1
    · simpa using h2
    · simpa using h1.mul_right h2
  rw [largeDInteraction, placeAt_eq_piKronecker, commute_iff_eq, piKronecker_mul, piKronecker_mul]
  congr 1
  ext k : 1
  by_cases hk : k = 0
  · subst hk
    simpa using h.eq
  · simp [Function.update_of_ne hk]

/-- The two rotations multiply the vector of `Sᶻ = 0` by `-1` and `1`. -/
private theorem exists_mulVec_single_zero (g : Multiplicative (ZMod 2 × ZMod 2)) :
    ∃ c : ℂ, akltZ2Z2Action g *ᵥ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)).ofLp =
      c • (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)).ofLp := by
  have h1 : akltPhysP1 *ᵥ Pi.single 0 1 = (-1 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [akltPhysP1]
  have h2 : akltPhysP2 *ᵥ Pi.single 0 1 = (1 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [akltPhysP2]
  change ∃ c : ℂ, _ *ᵥ Pi.single 0 1 = c • Pi.single 0 1
  rcases Multiplicative.zmod2sq_cases g with rfl | rfl | rfl | rfl
  · exact ⟨1, by rw [map_one, one_mulVec, one_smul]⟩
  · exact ⟨-1, by simpa using h1⟩
  · exact ⟨1, by simpa using h2⟩
  · refine ⟨-1, ?_⟩
    rw [akltZ2Z2Action_11, ← mulVec_mulVec, h2, one_smul, h1]

/-- **The gap closes between the AKLT chain and the large-`D` chain.** For every `δ > 0` and every
`N₀` there are a parameter `0 ≤ s ≤ 1` and a ring of at least `N₀` sites on which
`s ∑ᵢ (𝐒ᵢ·𝐒ᵢ₊₁ + (𝐒ᵢ·𝐒ᵢ₊₁)² / 3) + (1 - s) ∑ᵢ (Sᶻᵢ)²` has no gap `δ` above its lowest eigenvalue. -/
theorem exists_not_isGapped_akltLargeDHamiltonian {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ N, N₀ ≤ N ∧ ∀ E, ¬ IsGapped (akltLargeDHamiltonian N s) E δ := by
  have hAKLT : (LinearMap.toMatrix' akltBondTerm).IsHermitian := by
    rw [toMatrix'_akltBondTerm]
    exact ((posSemidef_toMatrix'_parentInteraction akltTensor 2).isHermitian.smul
      (by simp [IsSelfAdjoint])).add (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hD : largeDInteraction.IsHermitian := by
    rw [largeDInteraction, spinOneOperator_two_mul_self]
    exact isHermitian_placeAt (isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]))
  obtain ⟨s, hs, N, _, hN, h⟩ := aklt_exists_not_isGapped_of_path (h := akltLargeDInteraction)
    (v := EuclideanSpace.single 0 1)
    (((Complex.ofRealCLM.contDiff.smul contDiff_const).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).smul
        contDiff_const)).contDiffOn)
    (fun s _ ↦ (hAKLT.smul (Complex.conj_ofReal s)).add (hD.smul (Complex.conj_ofReal _)))
    (fun s _ g N _ _ ↦ hamiltonian_translationInvariant_commute_blockKron (akltZ2Z2Action g) _
      (((commute_akltBondTerm g).smul_left _).add_left ((commute_largeDInteraction g).smul_left _)))
    (by simp) exists_mulVec_single_zero
    (by simpa [akltLargeDInteraction] using isEventuallyUniqueGroundLine_largeDInteraction)
    (by simpa [akltLargeDInteraction] using isEventuallyUniqueGroundLine_akltBondTerm) hδ
    (max N₀ 2)
  exact ⟨s, hs, N, (le_max_left _ _).trans hN, fun E ↦
    hamiltonian_translationInvariant_akltLargeDInteraction ((le_max_right _ _).trans hN) s ▸ h E⟩

end MPSTensor
