/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Parity
import Mathlib.Data.Finset.Sort

/-!
# Fixed-number spectra and the filling principle

The physical compression to exactly `k` particles has its characteristic
polynomial labelled by `k`-element sets of one-particle modes. This holds
also when the quadratic representation is only valid on a single parity
sector. A sorted list gives the least energy by filling its first `k`
entries, with no nondegeneracy or positivity requirement.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace ManyBody.Fermion

variable {V : Type*} [Fintype V]

/-- The spin Hamiltonian compressed to the configurations of weight `k`. -/
def numberSector (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) (k : ℕ) :
    Matrix {σ : V → Fin 2 // (occupied σ).card = k}
      {σ : V → Fin 2 // (occupied σ).card = k} ℂ :=
  H.submatrix Subtype.val Subtype.val

/-- The dimension of the `k`-particle block, including the empty
block when more sites are requested than available. -/
theorem card_numberSector (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card {σ : V → Fin 2 // (occupied σ).card = k} = (Fintype.card V).choose k := by
  classical
  rw [← Fintype.card_finset_len]
  exact Fintype.card_congr ((occupiedEquiv (V := V)).subtypeEquiv
    (p := fun σ ↦ (occupied σ).card = k) (q := fun s ↦ s.card = k) (fun _ ↦ Iff.rfl))

variable [LinearOrder V] {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}

/-- Exact characteristic polynomial in the `k`-particle sector.
It suffices that the quadratic description agrees on the parity of `k`. -/
theorem charpoly_numberSector (k : ℕ) {A : Matrix V V ℂ} {d : V → ℝ}
    (hA : A.IsHermitian) (h : A.charpoly = ∏ i, (X - C (d i : ℂ)))
    (hact : ∀ x, fermionParity *ᵥ x = ((-1 : ℂ) ^ k) • x → H *ᵥ x = quadratic A *ᵥ x) :
    (numberSector H k).charpoly =
      ∏ s : {s : Finset V // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i) : ℂ)) := by
  obtain ⟨x, hx, hn, hp, he⟩ := exists_parity_eigenbasis hA h
  have hs (σ) (hσ : (occupied σ).card = k) (τ) (hτ : (occupied τ).card ≠ k) : x σ τ = 0 :=
    support_of_number (hn σ) τ (by rwa [hσ])
  have hH (σ) (hσ : (occupied σ).card = k) :
      H *ᵥ x σ = (↑(∑ i ∈ occupied σ, d i) : ℂ) • x σ := by
    rw [hact _ (by rw [hp, parity, hσ]), he, energy_eq_sum, Complex.ofReal_sum]
  rw [numberSector, Matrix.charpoly_submatrix_of_supported_eigenvectors
    (fun σ ↦ (occupied σ).card = k) hx hs hH]
  let e : {σ : V → Fin 2 // (occupied σ).card = k} ≃ {s : Finset V // s.card = k} :=
    (occupiedEquiv (V := V)).subtypeEquiv fun _ ↦ Iff.rfl
  conv_rhs => rw [← e.prod_comp]
  rfl

/-- Spectral support at fixed particle number, with any prescribed
single-particle list giving the characteristic polynomial. -/
theorem hasEigenvalue_numberSector_iff {k : ℕ} (d : V → ℝ)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset V // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i) : ℂ))) {μ : ℂ} :
    Module.End.HasEigenvalue (toEuclideanLin (numberSector H k)) μ ↔
      ∃ s : Finset V, s.card = k ∧ μ = ↑(∑ i ∈ s, d i) := by
  rw [Matrix.hasEigenvalue_iff_of_charpoly h]
  constructor
  · exact fun ⟨s, hs⟩ ↦ ⟨s, s.property, hs⟩
  · exact fun ⟨s, hs, he⟩ ↦ ⟨⟨s, hs⟩, he⟩

private theorem val_le_orderEmbedding {k N : ℕ} (e : Fin k ↪o Fin N) (i : Fin k) :
    i.val ≤ (e i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (e.strictMono Fin.castSucc_lt_succ))

/-- A nondecreasing list minimizes every fixed-size subset sum on
the initial segment. Tied values and negative entries are allowed. -/
theorem sum_range_le_sum_of_monotone {N : ℕ} (d : ℕ → ℝ)
    (hd : Monotone (fun i : Fin N ↦ d i.val)) (s : Finset (Fin N)) :
    ∑ j ∈ Finset.range s.card, d j ≤ ∑ i ∈ s, d i.val := by
  have hs := s.map_orderEmbOfFin_univ rfl
  conv_rhs => rw [← hs, Finset.sum_map]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let e := s.orderEmbOfFin rfl
  have hi := val_le_orderEmbedding e i
  exact hd (show (⟨i.val, lt_of_le_of_lt hi (e i).isLt⟩ : Fin N) ≤ e i from hi)

/-- The lowest `k` labels as a subset of `Fin N`. -/
def firstModes {N k : ℕ} (hk : k ≤ N) : Finset (Fin N) :=
  Finset.univ.map (Fin.castLEEmb hk)

theorem card_firstModes {N k : ℕ} (hk : k ≤ N) : (firstModes hk).card = k := by
  simp [firstModes]

theorem mem_firstModes {N k : ℕ} (hk : k ≤ N) {i : Fin N} :
    i ∈ firstModes hk ↔ i.val < k := by
  rw [firstModes, Finset.mem_map]
  constructor
  · rintro ⟨a, _, rfl⟩
    exact a.isLt
  exact fun hi ↦ ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩

theorem sum_firstModes {N k : ℕ} (hk : k ≤ N) (d : ℕ → ℝ) :
    ∑ i ∈ firstModes hk, d i.val = ∑ j ∈ Finset.range k, d j := by
  rw [firstModes, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The least eigenvalue of the physical `k`-particle block is the
sum of the `k` lowest mode energies. -/
theorem isLeast_numberSector {N k : ℕ}
    {H : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (d : ℕ → ℝ) (hd : Monotone (fun i : Fin N ↦ d i.val)) (hk : k ≤ N)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ))) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue (toEuclideanLin (numberSector H k)) (μ : ℂ)}
      (∑ j ∈ Finset.range k, d j) := by
  have hs (μ : ℝ) := hasEigenvalue_numberSector_iff (H := H) (k := k)
    (fun i : Fin N ↦ d i.val) h (μ := (μ : ℂ))
  constructor
  · apply (hs _).mpr
    exact ⟨firstModes hk, card_firstModes hk, congrArg Complex.ofReal (sum_firstModes hk d).symm⟩
  · intro μ hμ
    obtain ⟨s, hsk, he⟩ := (hs μ).mp hμ
    rw [Complex.ofReal_inj] at he
    rw [he, ← hsk]
    exact sum_range_le_sum_of_monotone d hd s

end ManyBody.Fermion
