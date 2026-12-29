/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Parity

/-!
# Spectral statistics of two interlaced bands

An interlacing comparison on single-mode energies transfers to every
decreasing function of the many-body energies. Multiplicities
are retained. The two parity bands can interlace the same shorter list
without interlacing each other.
-/

@[expose] public section

open Matrix Polynomial

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] {H : Matrix W W ℂ}

/-- Sum an arbitrary test function over a Hermitian spectrum with a
given factorization, including all multiplicities. -/
theorem Matrix.IsHermitian.sum_eigenvalues_of_charpoly (hH : H.IsHermitian)
    (d : V → ℝ) (h : H.charpoly = ∏ i, (X - C (d i : ℂ))) (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = ∑ j, f (d j) := by
  classical
  obtain ⟨e, he⟩ := hH.exists_equiv_eigenvalues_of_charpoly h
  rw [← e.sum_comp]
  exact Fintype.sum_congr _ _ fun j ↦ congrArg f (Complex.ofReal_inj.mp (he j))

namespace ManyBody.Fermion
variable [DecidableEq V]

/-- Evaluate a spectral sum from the two parity-dependent lists. -/
theorem sum_eigenvalues_of_parity_charpoly (hH : H.IsHermitian) (d : ℂ → V → ℝ)
    (h : H.charpoly = ∏ σ : V → Fin 2, (X - C (energy (fun i ↦ d (parity σ) i) σ)))
    (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = ∑ σ : V → Fin 2, f (∑ i ∈ occupied σ, d (parity σ) i) := by
  apply hH.sum_eigenvalues_of_charpoly
  simpa only [Complex.ofReal_sum, energy_eq_sum] using h

/-- A distinguished zero mode doubles every spectral sum. -/
theorem sum_eigenvalues_of_zero_mode_charpoly (hH : H.IsHermitian) (d : V → ℝ)
    (h : H.charpoly = (∏ σ : V → Fin 2, (X - C (energy (fun i ↦ d i) σ))) ^ 2)
    (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = 2 * ∑ σ : V → Fin 2, f (∑ i ∈ occupied σ, d i) := by
  let E (x : Fin 2 × (V → Fin 2)) := ∑ i ∈ occupied x.2, d i
  have he : H.charpoly = ∏ x, (X - C (E x : ℂ)) := by
    rw [h, Fintype.prod_prod_type]
    simp [E, energy_eq_sum, Complex.ofReal_sum]
  rw [hH.sum_eigenvalues_of_charpoly E he, Fintype.sum_prod_type]
  simp [E]

variable {n : ℕ}

private theorem sum_split (u : Fin n → ℝ) (f : ℝ → ℝ) (a : ℝ) :
    ∑ b : Fin 2, ∑ σ : Fin n → Fin 2,
      f ((if b = 1 then a else 0) + ∑ i ∈ occupied σ, u i) =
        ∑ σ : Fin n → Fin 2,
          (f (∑ i ∈ occupied σ, u i) + f (a + ∑ i ∈ occupied σ, u i)) := by
  simp [Fin.sum_univ_two, Finset.sum_add_distrib]

/-- **Many-body interlacing.** Adding a new mode at the top or the
bottom of the band brackets the entire spectral sum for any decreasing
function, even when the chosen band depends on occupation parity. -/
theorem sum_occupation_of_interlace (d : ℂ → Fin (n + 1) → ℝ) (u : Fin n → ℝ)
    {a b : ℝ} (ha : ∀ p, a ≤ d p 0) (hb : ∀ p, d p (Fin.last n) ≤ b)
    (h : ∀ p i, d p i.castSucc ≤ u i ∧ u i ≤ d p i.succ)
    {f : ℝ → ℝ} (hf : Antitone f) :
    let S (t : ℝ) := ∑ σ : Fin n → Fin 2,
      (f (∑ i ∈ occupied σ, u i) + f (t + ∑ i ∈ occupied σ, u i))
    let T := ∑ τ : Fin (n + 1) → Fin 2, f (∑ i ∈ occupied τ, d (parity τ) i)
    S b ≤ T ∧ T ≤ S a := by
  dsimp only
  constructor
  · let e := Fin.snocEquiv (n := n) fun _ ↦ Fin 2
    rw [← sum_split, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun σ _ ↦ hf ?_
    let τ : Fin (n + 1) → Fin 2 := e (x, σ)
    have hlast : τ (Fin.last n) = x := by simp [τ, e]
    have hcast (i : Fin n) : τ i.castSucc = σ i := by simp [τ, e]
    change ∑ i ∈ occupied τ, d (parity τ) i ≤ _
    rw [occupied, occupied, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc,
      hlast, add_comm]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
    · split <;> first | exact hb _ | exact le_rfl
    rw [hcast]
    split <;> first | exact (h _ _).1 | exact le_rfl
  · let e := Fin.consEquiv (n := n) fun _ ↦ Fin 2
    rw [← sum_split, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun σ _ ↦ hf ?_
    let τ : Fin (n + 1) → Fin 2 := e (x, σ)
    have hzero : τ 0 = x := by simp [τ, e]
    have hsucc (i : Fin n) : τ i.succ = σ i := by simp [τ, e]
    change _ ≤ ∑ i ∈ occupied τ, d (parity τ) i
    rw [occupied, occupied, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, hzero]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
    · split <;> first | exact ha _ | exact le_rfl
    rw [hsucc]
    split <;> first | exact (h _ _).2 | exact le_rfl

end ManyBody.Fermion
