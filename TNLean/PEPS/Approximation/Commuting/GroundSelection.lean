/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.TorusLevels

/-!
# An energy per site below the ground energy density

For a candidate level `a`, impose the placed spectral tests of the local matrix.
A vector passing all tests has total energy equal to the number of sites times
`a`. Consequently at a level no greater than the ground density the joint space
is contained in the ground space. At the actual ground density of a simple
commuting ground line it contains the whole line.
-/

@[expose] public section

open Matrix ManyBody Finset Module
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.CommutingTorus

variable {r m n : ℕ} [NeZero m] [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}
    {hm : r ≤ m} {hn : r ≤ n}

theorem compatible_levels (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y)) (a : ℝ) :
    Compatible (translates hm hn (levelProjection a H)) where
  proj x := (levelProjection_isStar a H).map (placeAlongHom (X := fun _ ↦ α) (window hm hn x))
  comm x y := by
    rw [translates, translates, place_levelProjection _ h, place_levelProjection _ h]
    exact levelProjection_commute _ _ (hc x y)

theorem joint_level_iff (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    (a : ℝ) (u : (TorusVertex m n → α) → ℂ) :
    u ∈ (joint (translates hm hn (levelProjection a H))).mulVecLin.range ↔
      ∀ x, translates hm hn H x *ᵥ u = (a : ℂ) • u := by
  rw [(compatible_levels h hc a).mem_range]
  refine forall_congr' fun x ↦ ?_
  rw [translates, place_levelProjection _ h]
  exact levelProjection_mulVec (isHermitian_placeAlong (X := fun _ ↦ α) (window hm hn x) h) a

theorem joint_level_energy (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    {a : ℝ} {u : (TorusVertex m n → α) → ℂ}
    (hu : u ∈ (joint (translates hm hn (levelProjection a H))).mulVecLin.range) :
    (torusInteraction hm hn H).hamiltonian *ᵥ u =
      ((Fintype.card (TorusVertex m n) * a : ℝ) : ℂ) • u := by
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  exact energy_of_common_level ((joint_level_iff h hc a u).mp hu)

private theorem le_of_eigenvector {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℂ} (ha : A.IsHermitian) {u : I → ℂ} {a : ℝ}
    (hu : A *ᵥ u = (a : ℂ) • u) (hne : u ≠ 0) : minEigenvalue ha ≤ a := by
  have hx : a ∈ spectrum ℝ A := by
    apply mem_spectrum_of_levelProjection_ne_zero
    intro hz
    have hf := (levelProjection_mulVec ha a).mpr hu
    rw [hz, zero_mulVec] at hf
    exact hne hf.symm
  rw [ha.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact minEigenvalue_le ha i

variable [Nonempty α]

/-- Any feasible common level bounds the ground density from above. -/
theorem groundDensity_le_level (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    {a : ℝ} (hne : joint (translates hm hn (levelProjection a H)) ≠ 0) :
    groundDensity hm hn h ≤ a := by
  obtain ⟨u, hu⟩ := exists_mulVec_ne_zero hne
  have he := joint_level_energy h hc (a := a)
    (u := joint (translates hm hn (levelProjection a H)) *ᵥ u) ⟨u, rfl⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := TorusVertex m n)))).mpr
  rw [mul_comm]
  exact le_of_eigenvector (hermitian_torus hm hn h) he hu

/-- A common level at or below the ground density can only have ground vectors.
In particular a simple ground space rules out joint degeneracy. -/
theorem rank_le_one_of_level_le (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    (hd : finrank ℂ (groundSpace (torusInteraction hm hn H).hamiltonian
      (minEigenvalue (hermitian_torus hm hn h))) = 1)
    {a : ℝ} (hle : a ≤ groundDensity hm hn h) :
    (joint (translates hm hn (levelProjection a H))).rank ≤ 1 := by
  by_cases h0 : joint (translates hm hn (levelProjection a H)) = 0
  · rw [h0, Matrix.rank_zero]
    exact Nat.zero_le _
  have he := le_antisymm hle (groundDensity_le_level h hc h0)
  let G := groundSpace (torusInteraction hm hn H).hamiltonian
    (minEigenvalue (hermitian_torus hm hn h))
  let f := (WithLp.linearEquiv 2 ℂ ((TorusVertex m n → α) → ℂ)).toLinearMap
  have hsub : (joint (translates hm hn (levelProjection a H))).mulVecLin.range ≤ G.map f := by
    intro u hu
    refine ⟨WithLp.toLp 2 u, ?_, rfl⟩
    have hm' := joint_level_energy h hc hu
    rw [he, groundDensity, mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := TorusVertex m n)))] at hm'
    exact mem_groundSpace_iff_mulVec.mpr hm'
  rw [← finrank_range_mulVecLin]
  exact (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le f G).trans hd.le)

/-- The actual ground density gives a nonempty joint space. -/
theorem joint_groundDensity_ne_zero (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    (hd : finrank ℂ (groundSpace (torusInteraction hm hn H).hamiltonian
      (minEigenvalue (hermitian_torus hm hn h))) = 1) :
    joint (translates hm hn (levelProjection (groundDensity hm hn h) H)) ≠ 0 := by
  obtain ⟨u, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hd.symm ▸ Nat.zero_lt_one)
  have hu := u.property
  have hne : u.val ≠ 0 := fun he ↦ hne (Subtype.ext he)
  have hne' : u.val.ofLp ≠ 0 := fun he ↦ hne (WithLp.ofLp_injective 2 he)
  have he := common_level_of_unique hc (mem_groundSpace_iff_mulVec.mp hu) hne' hd
  obtain ⟨v, hv⟩ := (joint_level_iff h hc (groundDensity hm hn h) u.val.ofLp).mpr he
  intro hz
  rw [hz, mulVecLin_apply, zero_mulVec] at hv
  exact hne' hv.symm

end TNLean.PEPS.CommutingTorus
