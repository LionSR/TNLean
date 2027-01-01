/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.TorusMarginals
public import TNLean.PEPS.Approximation.Commuting.LevelProjection
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# A unique commuting ground line selects a local energy level

For a fixed torus, every term preserves the ground line. Translation symmetry
then gives the same local eigenvalue at every site, equal to the total ground
energy divided by the number of sites. This does not require that a local test
be minimized. In particular there are only finitely many possible energy
densities, independently of the size.
-/

@[expose] public section

open Matrix ManyBody Finset Module
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.CommutingTorus

/-- Any operator commuting with the Hamiltonian preserves a simple eigenline. -/
theorem acts_by_scalar {I : Type*} [Fintype I] [DecidableEq I] {H A : Matrix I I ℂ}
    {E : ℝ} {u : I → ℂ} (hu : H *ᵥ u = (E : ℂ) • u) (hu0 : u ≠ 0)
    (hd : finrank ℂ (groundSpace H E) = 1) (hc : Commute H A) :
    ∃ c : ℂ, A *ᵥ u = c • u := by
  have hmem : WithLp.toLp 2 u ∈ groundSpace H E := mem_groundSpace_iff_mulVec.mpr hu
  have hne : WithLp.toLp 2 u ≠ 0 := fun he ↦ hu0 (congrArg WithLp.ofLp he)
  have hmem' : WithLp.toLp 2 (A *ᵥ u) ∈ groundSpace H E := by
    rw [mem_groundSpace_iff_mulVec, WithLp.ofLp_toLp, mulVec_mulVec, hc.eq, ← mulVec_mulVec,
      hu, mulVec_smul]
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hd hmem hne] at hmem'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem'
  exact ⟨c, congrArg WithLp.ofLp hc.symm⟩

variable {r m n : ℕ} [NeZero m] [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}
    {hm : r ≤ m} {hn : r ≤ n}

/-- The periodic interaction with the specified rectangular periods. -/
noncomputable def torusInteraction (hm : r ≤ m) (hn : r ≤ n)
    (H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) :
    Interaction (fun _ : TorusVertex m n ↦ α) (fun x ↦ univ.map (window hm hn x)) where
  term := translates hm hn H
  mem x := placeAlong_mem_supportedOperators (X := fun _ ↦ α) (window hm hn x) H

theorem hermitian_torus (hm : r ≤ m) (hn : r ≤ n) (h : H.IsHermitian) :
    (torusInteraction hm hn H).hamiltonian.IsHermitian :=
  Interaction.isHermitian_hamiltonian (Φ := torusInteraction hm hn H) fun x ↦
    isHermitian_placeAlong (X := fun _ ↦ α) (window hm hn x) h

/-- The translation operator intertwines the individual local terms. -/
theorem shift_term (hm : r ≤ m) (hn : r ≤ n)
    (H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (x y : TorusVertex m n) :
    sitePermOp (Equiv.addLeft x) * translates hm hn H y =
      translates hm hn H (x + y) * sitePermOp (Equiv.addLeft x) := by
  let U := sitePermOp (α := α) (Equiv.addLeft x)
  have hu : Uᴴ * U = 1 := (sitePermOp_mem_unitary _).1
  have he : U * translates hm hn H y * Uᴴ = translates hm hn H (x + y) := by
    rw [translates, sitePermOp_mul_placeAlong_mul_conjTranspose, window_translate]
    rfl
  rw [← he, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem commute_translation (hm : r ≤ m) (hn : r ≤ n)
    (H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) (x : TorusVertex m n) :
    Commute (torusInteraction hm hn H).hamiltonian (sitePermOp (Equiv.addLeft x)) := by
  apply Commute.symm
  change _ * (∑ y, translates hm hn H y) = (∑ y, translates hm hn H y) * _
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [shift_term]
  exact Equiv.sum_comp (Equiv.addLeft x) fun y ↦
    translates hm hn H y * sitePermOp (Equiv.addLeft x)

theorem energy_of_common_level {u : (TorusVertex m n → α) → ℂ} {a : ℂ}
    (hu : ∀ x, translates hm hn H x *ᵥ u = a • u) :
    (torusInteraction hm hn H).hamiltonian *ᵥ u =
      ((Fintype.card (TorusVertex m n) : ℂ) * a) • u := by
  change (∑ x, translates hm hn H x) *ᵥ u = _
  rw [sum_mulVec]
  simp only [hu, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- The line may acquire a phase under translation. It cancels in the proof that
the local eigenvalue is independent of the anchor. -/
theorem common_level_of_unique
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    {E : ℝ} {u : (TorusVertex m n → α) → ℂ}
    (hu : (torusInteraction hm hn H).hamiltonian *ᵥ u = (E : ℂ) • u) (hu0 : u ≠ 0)
    (hd : finrank ℂ (groundSpace (torusInteraction hm hn H).hamiltonian E) = 1)
    (x : TorusVertex m n) :
    translates hm hn H x *ᵥ u = ((E / Fintype.card (TorusVertex m n) : ℝ) : ℂ) • u := by
  obtain ⟨a, ha⟩ := acts_by_scalar hu hu0 hd
    ((torusInteraction hm hn H).commute_hamiltonian (hc 0)).symm
  have he (y : TorusVertex m n) : translates hm hn H y *ᵥ u = a • u := by
    let U := sitePermOp (α := α) (Equiv.addLeft y)
    obtain ⟨c, hcu⟩ := acts_by_scalar hu hu0 hd (commute_translation hm hn H y)
    have hU : Uᴴ * U = 1 := (sitePermOp_mem_unitary _).1
    have hcn : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hcu
      exact hu0 (by rw [← one_mulVec u, ← hU, ← mulVec_mulVec, hcu, mulVec_zero])
    have heq := congrArg (fun A ↦ A *ᵥ u) (shift_term hm hn H y 0)
    simp only [add_zero, ← mulVec_mulVec, ha, hcu, mulVec_smul] at heq
    rw [smul_comm a c] at heq
    exact smul_right_injective _ hcn heq.symm
  have hea := smul_left_injective ℂ hu0 ((energy_of_common_level he).symm.trans hu)
  have hnz : (Fintype.card (TorusVertex m n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he, Complex.ofReal_div, Complex.ofReal_natCast, ← hea, mul_comm _ a,
    mul_div_cancel_right₀ _ hnz]

variable [Nonempty α]

/-- Ground energy per site. -/
noncomputable def groundDensity (hm : r ≤ m) (hn : r ≤ n) (h : H.IsHermitian) : ℝ :=
  minEigenvalue (hermitian_torus hm hn h) / Fintype.card (TorusVertex m n)

/-- A simple commuting ground line always has energy per site in the fixed local
spectrum. -/
theorem groundDensity_mem_spectrum (h : H.IsHermitian)
    (hc : ∀ x y, Commute (translates hm hn H x) (translates hm hn H y))
    (hd : finrank ℂ (groundSpace (torusInteraction hm hn H).hamiltonian
      (minEigenvalue (hermitian_torus hm hn h))) = 1) :
    groundDensity hm hn h ∈ spectrum ℝ H := by
  let hT := hermitian_torus hm hn h
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hT
  let u := (hT.eigenvectorBasis i).ofLp
  have hu : (torusInteraction hm hn H).hamiltonian *ᵥ u = (minEigenvalue hT : ℂ) • u := by
    unfold u
    rw [hT.mulVec_eigenvectorBasis, hi, Complex.coe_smul]
  have hne : u ≠ 0 := fun he ↦ hT.eigenvectorBasis.orthonormal.ne_zero i
    (WithLp.ofLp_injective 2 he)
  have he := common_level_of_unique hc hu hne hd 0
  have hf := (levelProjection_mulVec (isHermitian_placeAlong (X := fun _ ↦ α)
    (window hm hn 0) h) (groundDensity hm hn h)).mpr he
  rw [← place_levelProjection _ h] at hf
  apply mem_spectrum_of_levelProjection_ne_zero
  intro hz
  rw [hz, placeAlong_zero, zero_mulVec] at hf
  exact hne hf.symm

end TNLean.PEPS.CommutingTorus
