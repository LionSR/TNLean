/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Spectrum
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Hopping
public import QICLean.ManyBody.Sites.OneMagnon

/-!
# Parity-dependent one-particle Hamiltonians

On a ring, closing a nearest-neighbour spin chain changes the fermionic
boundary condition with the parity of the state. We give a spectral
formula for two (possibly unrelated) one-particle Hamiltonians, one
acting on each parity subspace. Their occupation bases need not agree.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V]

/-- Sites or modes occupied in a binary configuration. -/
def occupied (σ : V → Fin 2) : Finset V := Finset.univ.filter fun i ↦ σ i = 1

/-- Binary strings and their sets of occupied modes are equivalent. -/
def occupiedEquiv [DecidableEq V] : (V → Fin 2) ≃ Finset V where
  toFun := occupied
  invFun s i := if i ∈ s then 1 else 0
  left_inv σ := by
    funext i
    by_cases h : σ i = 1
    · simp [occupied, h]
    · simp [occupied, show σ i = 0 by omega]
  right_inv s := by
    ext i
    simp [occupied]

/-- Parity sign, positive on even configurations. -/
def parity (σ : V → Fin 2) : ℂ := (-1) ^ (occupied σ).card

theorem parity_eq_or (σ : V → Fin 2) : parity σ = 1 ∨ parity σ = -1 :=
  neg_one_pow_eq_or ℂ _

theorem energy_eq_sum (d : V → ℂ) (σ : V → Fin 2) :
    energy d σ = ∑ i ∈ occupied σ, d i := (Finset.sum_filter _ _).symm

theorem energy_one (σ : V → Fin 2) :
    energy (fun _ ↦ 1) σ = (occupied σ).card := by simp [energy_eq_sum]

theorem fermionParity_eq_diagonal :
    (fermionParity : Matrix (V → Fin 2) _ ℂ) = diagonal parity := by
  have hs : fermionSign = diagonal fun b : Fin 2 ↦ if b = 1 then (-1 : ℂ) else 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fermionSign]
  rw [fermionParity, hs, piKronecker_diagonal]
  congr 1
  funext σ
  rw [← Finset.prod_filter]
  simp [parity, occupied]

/-- The one-magnon embedding has odd parity. -/
theorem fermionParity_oneMagnon [DecidableEq V] (v : V → ℂ) :
    fermionParity *ᵥ SpinChain.oneMagnon v = (-1 : ℂ) • SpinChain.oneMagnon v := by
  funext σ
  rw [fermionParity_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∃ i, σ = SpinChain.singleDown i
  · obtain ⟨i, rfl⟩ := h
    have ho : occupied (SpinChain.singleDown i) = {i} := by
      ext j
      simp [occupied, SpinChain.singleDown]
    rw [parity, ho, Finset.card_singleton, pow_one]
  · simp [SpinChain.oneMagnon_eq_zero_of_not_singleDown v (show ∀ i, σ ≠ SpinChain.singleDown i
      from not_exists.mp h)]

variable [LinearOrder V]

/-- The identity on the one-particle space lifts to the total particle
number on the spin space. -/
theorem quadratic_one :
    quadratic (1 : Matrix V V ℂ) = diagonal (energy (fun _ ↦ 1)) := by
  apply Matrix.mulVec_injective
  funext x σ
  simp only [quadratic, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, number_eq_spinNumber, sum_mulVec,
    Finset.sum_apply, spinNumber_mulVec, mulVec_diagonal, energy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases show σ i = 0 ∨ σ i = 1 by omega with hi | hi <;> simp [hi]

/-- A number eigenstate of weight equal to that of `τ` vanishes on
every configuration of a different weight. -/
theorem support_of_number {x : (V → Fin 2) → ℂ} {τ : V → Fin 2}
    (hx : quadratic (1 : Matrix V V ℂ) *ᵥ x = energy (fun _ ↦ 1) τ • x)
    (σ : V → Fin 2) (h : (occupied σ).card ≠ (occupied τ).card) :
    x σ = 0 := by
  by_contra hne
  rw [quadratic_one] at hx
  have he := congrFun hx σ
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, energy_one, energy_one,
    mul_left_inj' hne, Nat.cast_inj] at he
  exact h he

private theorem parity_of_number (x : (V → Fin 2) → ℂ) (τ : V → Fin 2)
    (hx : quadratic (1 : Matrix V V ℂ) *ᵥ x = energy (fun _ ↦ 1) τ • x) :
    fermionParity *ᵥ x = parity τ • x := by
  funext σ
  rw [fermionParity_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : (occupied σ).card = (occupied τ).card
  · rw [parity, parity, h]
  · rw [support_of_number hx σ h, mul_zero, mul_zero]

/-- A labelled occupation eigenbasis can always be chosen with the
number and parity matching the occupied modes. -/
theorem exists_parity_eigenbasis {A : Matrix V V ℂ} {d : V → ℂ}
    (hA : A.IsHermitian) (h : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ x : (V → Fin 2) → (V → Fin 2) → ℂ, LinearIndependent ℂ x ∧
      (∀ σ, quadratic (1 : Matrix V V ℂ) *ᵥ x σ = energy (fun _ ↦ 1) σ • x σ) ∧
      (∀ σ, fermionParity *ᵥ x σ = parity σ • x σ) ∧
      ∀ σ, quadratic A *ᵥ x σ = energy d σ • x σ := by
  obtain ⟨e, he⟩ := hA.exists_equiv_eigenvalues_of_charpoly h
  let E := e.arrowCongr (Equiv.refl (Fin 2))
  let U := hA.eigenvectorUnitary
  obtain ⟨P, hP, hdiag⟩ := exists_occupation_basis U.property.1
  have hd (r : V → ℂ) (σ : V → Fin 2) :
      quadratic (U.val * diagonal r * star U.val) *ᵥ P.col (E σ) =
        energy (r ∘ e) σ • P.col (E σ) := by
    have hr : energy r (E σ) = energy (r ∘ e) σ := by
      conv_lhs => rw [energy, ← e.sum_comp]
      simp [E, energy]
    funext i
    have ht := congrArg (fun M ↦ M i (E σ)) (hdiag r)
    rw [mul_diagonal, hr, mul_comm (P i (E σ))] at ht
    exact ht
  have hn (σ) : quadratic (1 : Matrix V V ℂ) *ᵥ P.col (E σ) =
      energy (fun _ ↦ 1) σ • P.col (E σ) := by
    have ht := hd (fun _ ↦ 1) σ
    rw [diagonal_one, Matrix.mul_one, U.property.2] at ht
    exact ht
  refine ⟨P.col ∘ E, (linearIndependent_col_iff_isUnit.mpr hP).comp E E.injective, hn,
    fun σ ↦ parity_of_number _ _ (hn σ), ?_⟩
  · intro σ
    have ht := hd (fun i ↦ hA.eigenvalues i) σ
    rw [show (fun i ↦ (hA.eigenvalues i : ℂ)) ∘ e = d from funext he] at ht
    conv_lhs => rw [hA.spectral_theorem]
    exact ht

/-- **Parity selection.** If `H` agrees with a quadratic Hamiltonian in
each parity sector, use its one-particle labels only for subsets of the
corresponding parity. This gives every eigenvalue with multiplicity. -/
theorem charpoly_of_parity_quadratic {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (d : ℂ → V → ℂ)
    (h : ∀ p : ℂ, p = 1 ∨ p = -1 → ∃ A : Matrix V V ℂ, A.IsHermitian ∧
      A.charpoly = ∏ i, (X - C (d p i)) ∧
      ∀ x, fermionParity *ᵥ x = p • x → H *ᵥ x = quadratic A *ᵥ x) :
    H.charpoly = ∏ σ : V → Fin 2, (X - C (energy (d (parity σ)) σ)) := by
  choose A hA hchar hact using h
  choose x hx _ hp he using fun p hq ↦ exists_parity_eigenbasis (hA p hq) (hchar p hq)
  let v := fun σ ↦ x (parity σ) (parity_eq_or σ) σ
  have hv (σ) : fermionParity *ᵥ v σ = parity σ • v σ := hp _ _ _
  refine Matrix.charpoly_eq_of_mulVec_eq_smul (v := v) ?_ fun σ ↦
    (hact _ (parity_eq_or σ) _ (hv σ)).trans (he _ _ σ)
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  have hz : ∑ τ, ((parity τ + parity σ) * c τ) • x (parity σ) (parity_eq_or σ) τ = 0 := by
    have ht := congrArg (fun z ↦ fermionParity *ᵥ z + parity σ • z) hc
    rw [mulVec_zero, smul_zero, zero_add, mulVec_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib] at ht
    refine Eq.trans (Finset.sum_congr rfl fun τ _ ↦ ?_) ht
    rw [mul_smul, add_smul, mulVec_smul, hv, smul_comm (c τ)]
    by_cases ht : parity τ = parity σ
    · have heq : x (parity σ) (parity_eq_or σ) τ = v τ := by
        unfold v
        congr 1
        exact ht.symm
      rw [heq]
    · have hneg : parity τ + parity σ = 0 := by
        rcases parity_eq_or σ with hσ | hσ <;> rcases parity_eq_or τ with hτ | hτ <;>
          simp [hσ, hτ] at ht ⊢
      rw [← add_smul, ← add_smul, hneg, zero_smul, zero_smul]
  have ht := Fintype.linearIndependent_iff.mp (hx _ (parity_eq_or σ)) _ hz σ
  apply (mul_eq_zero.mp ht).resolve_left
  rcases parity_eq_or σ with hσ | hσ <;> rw [hσ] <;> norm_num

end ManyBody.Fermion
