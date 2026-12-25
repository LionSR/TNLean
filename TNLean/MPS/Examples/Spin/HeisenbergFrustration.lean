/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Spin.SpinHalf

/-!
# Frustration of the spin-½ Heisenberg chain

For spin-½ sites the exchange `S_j · S_k` has the expectation value at least `-3/4` in a unit
vector, with equality exactly on the vectors that are antisymmetric in the two sites: a singlet on
the bond. Two bonds with a common site compete: for three different sites

`⟨S_i · S_j⟩ + ⟨S_j · S_k⟩ ≥ -1`,

so that the closer one bond is to a singlet, the further the other one has to be from it. On an open
chain of `N ≥ 3` sites the energy of the antiferromagnet is therefore at least `-(2 N - 1) / 4`,
strictly above the value `-3 (N - 1) / 4` of a singlet on every bond.

The inequality for two bonds holds because the sum of the three exchanges of three spin-½ sites is
bounded below: there is no antisymmetric vector of three two-valued indices.

The source normalizes the energy of the singlet to `-1`; with the spin operators written there it is
`-3/4`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section I, line 199]
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace MPSTensor

variable {N : ℕ}

/-- The transposition of two sites on coefficient vectors. -/
private def swapSites (j k : Fin N) (ψ : NSiteSpace (Fin 2) N) : NSiteSpace (Fin 2) N :=
  fun σ ↦ ψ (σ ∘ Equiv.swap j k)

private lemma swapSites_swapSites (j k : Fin N) (ψ : NSiteSpace (Fin 2) N) :
    swapSites j k (swapSites j k ψ) = ψ := by
  ext σ
  simp only [swapSites, Function.comp_assoc]
  congr 1
  ext l
  simp

private lemma dotProduct_swapSites (j k : Fin N) (φ ψ : NSiteSpace (Fin 2) N) :
    star φ ⬝ᵥ swapSites j k ψ = star (swapSites j k φ) ⬝ᵥ ψ := by
  refine Fintype.sum_equiv ((Equiv.swap j k).arrowCongr (Equiv.refl _)) _ _ fun σ ↦ ?_
  change star (φ σ) * ψ (σ ∘ Equiv.swap j k) =
    star (φ ((σ ∘ (Equiv.swap j k).symm) ∘ Equiv.swap j k)) * ψ (σ ∘ (Equiv.swap j k).symm)
  rw [Equiv.symm_swap, Function.comp_assoc]
  congr 3
  ext l
  simp

private lemma re_dotProduct_self_nonneg (φ : NSiteSpace (Fin 2) N) : 0 ≤ (star φ ⬝ᵥ φ).re :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg φ)).1

private lemma star_swapSites_dotProduct_self (j k : Fin N) (ψ : NSiteSpace (Fin 2) N) :
    star (swapSites j k ψ) ⬝ᵥ swapSites j k ψ = star ψ ⬝ᵥ ψ := by
  rw [dotProduct_swapSites, swapSites_swapSites]

private lemma neg_le_re_swapSites (j k : Fin N) (ψ : NSiteSpace (Fin 2) N) :
    -(star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ swapSites j k ψ).re := by
  have h := re_dotProduct_self_nonneg (ψ + swapSites j k ψ)
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, star_swapSites_dotProduct_self,
    ← dotProduct_swapSites] at h
  simp only [Complex.add_re] at h
  linarith

private lemma re_swapSites_le (j k : Fin N) (ψ : NSiteSpace (Fin 2) N) :
    (star ψ ⬝ᵥ swapSites j k ψ).re ≤ (star ψ ⬝ᵥ ψ).re := by
  have h := re_dotProduct_self_nonneg (ψ - swapSites j k ψ)
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, star_swapSites_dotProduct_self,
    ← dotProduct_swapSites] at h
  simp only [Complex.sub_re] at h
  linarith

/-- The sum of the three transpositions of three two-valued sites is three times a projection. -/
private lemma swapSites_sum_sq {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ψ : NSiteSpace (Fin 2) N) :
    let T (φ : NSiteSpace (Fin 2) N) := swapSites i j φ + swapSites j k φ + swapSites i k φ
    T (T ψ) = (3 : ℂ) • T ψ := by
  intro T
  ext σ
  let u (x y z : Fin 2) : Cfg 2 N :=
    Function.update (Function.update (Function.update σ i x) j y) k z
  have hσ : σ = u (σ i) (σ j) (σ k) := by simp [u]
  have h1 (x y z) : u x y z ∘ Equiv.swap i j = u y x z := by
    ext l; by_cases hi : l = i <;> by_cases hj : l = j <;> by_cases hk : l = k <;>
      simp_all [u, Function.update_apply, Equiv.swap_apply_def]
  have h2 (x y z) : u x y z ∘ Equiv.swap j k = u x z y := by
    ext l; by_cases hi : l = i <;> by_cases hj : l = j <;> by_cases hk : l = k <;>
      simp_all [u, Function.update_apply, Equiv.swap_apply_def]
  have h3 (x y z) : u x y z ∘ Equiv.swap i k = u z y x := by
    ext l; by_cases hi : l = i <;> by_cases hj : l = j <;> by_cases hk : l = k <;>
      simp_all [u, Equiv.swap_apply_def]
  rw [hσ]
  simp only [T, swapSites, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  generalize σ i = x, σ j = y, σ k = z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> ring

private lemma re_swapSites_sum_nonneg {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ψ : NSiteSpace (Fin 2) N) :
    0 ≤ (star ψ ⬝ᵥ (swapSites i j ψ + swapSites j k ψ + swapSites i k ψ)).re := by
  have h := swapSites_sum_sq hij hjk hik ψ
  set φ := swapSites i j ψ + swapSites j k ψ + swapSites i k ψ with hφ
  have h2 : star φ ⬝ᵥ φ = 3 * (star ψ ⬝ᵥ φ) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← h]
    simp only [dotProduct_add, dotProduct_swapSites, ← add_dotProduct, ← star_add, ← hφ]
  have h3 := re_dotProduct_self_nonneg φ
  rw [h2] at h3
  simpa using h3

private lemma re_spinExchange {j k : Fin N} (hjk : j ≠ k) (ψ : NSiteSpace (Fin 2) N) :
    (star ψ ⬝ᵥ spinExchange spinHalfOperator j k ψ).re =
      (star ψ ⬝ᵥ swapSites j k ψ).re / 2 - (star ψ ⬝ᵥ ψ).re / 4 := by
  have h : spinExchange spinHalfOperator j k ψ =
      (1 / 2 : ℂ) • swapSites j k ψ - (1 / 4 : ℂ) • ψ :=
    funext fun σ ↦ spinExchange_spinHalfOperator_apply hjk ψ σ
  rw [h, dotProduct_sub, dotProduct_smul, dotProduct_smul, Complex.sub_re, smul_eq_mul,
    smul_eq_mul]
  simp [Complex.mul_re]
  ring

/-- The energy of one bond is at least that of a singlet, `-3/4`. -/
theorem neg_le_re_spinExchange_spinHalfOperator {j k : Fin N} (hjk : j ≠ k)
    (ψ : NSiteSpace (Fin 2) N) :
    -(3 / 4) * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ spinExchange spinHalfOperator j k ψ).re := by
  rw [re_spinExchange hjk]
  linarith [neg_le_re_swapSites j k ψ]

/-- The value `-3/4` is attained exactly on the vectors antisymmetric in the two sites. -/
theorem re_spinExchange_spinHalfOperator_eq_iff {j k : Fin N} (hjk : j ≠ k)
    (ψ : NSiteSpace (Fin 2) N) :
    (star ψ ⬝ᵥ spinExchange spinHalfOperator j k ψ).re = -(3 / 4) * (star ψ ⬝ᵥ ψ).re ↔
      ∀ σ, ψ (σ ∘ Equiv.swap j k) = -ψ σ := by
  rw [re_spinExchange hjk]
  constructor
  · intro h
    have h0 : (star (ψ + swapSites j k ψ) ⬝ᵥ (ψ + swapSites j k ψ)).re = 0 := by
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        star_swapSites_dotProduct_self, ← dotProduct_swapSites]
      simp only [Complex.add_re]
      linarith
    have h1 : ψ + swapSites j k ψ = 0 := dotProduct_star_self_eq_zero.mp
      (Complex.ext h0 (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).2.symm)
    exact fun σ ↦ eq_neg_of_add_eq_zero_right (congrFun h1 σ)
  · intro h
    have h1 : swapSites j k ψ = -ψ := funext h
    rw [h1, dotProduct_neg, Complex.neg_re]
    ring

/-- **Frustration of two bonds with a common site.** The energies of the two bonds add up to at
least `-1`, not to `-3/2`: the closer one of them is to a singlet, the further the other one is.
Source: CPGSV21, line 199. -/
theorem neg_le_re_spinExchange_add_spinExchange {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (ψ : NSiteSpace (Fin 2) N) :
    -(star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ spinExchange spinHalfOperator i j ψ).re +
      (star ψ ⬝ᵥ spinExchange spinHalfOperator j k ψ).re := by
  rw [re_spinExchange hij, re_spinExchange hjk]
  have h := re_swapSites_sum_nonneg hij hjk hik ψ
  simp only [dotProduct_add, Complex.add_re] at h
  linarith [re_swapSites_le i k ψ]

/-- The Hamiltonian `∑ S_i · S_{i+1}` of the open antiferromagnetic Heisenberg chain with `n + 1`
spin-½ sites and `n` bonds. Source: CPGSV21, line 199. -/
def heisenbergChain (n : ℕ) : NSiteSpace (Fin 2) (n + 1) →ₗ[ℂ] NSiteSpace (Fin 2) (n + 1) :=
  ∑ i : Fin n, spinExchange spinHalfOperator i.castSucc i.succ

/-- **The energy of the Heisenberg chain.** The energy of the chain with `n + 1` bonds is at least
`-(2 n + 3) / 4`. -/
theorem neg_le_re_heisenbergChain (n : ℕ) (ψ : NSiteSpace (Fin 2) (n + 1 + 1)) :
    -((2 * n + 3) / 4) * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ heisenbergChain (n + 1) ψ).re := by
  let e (i : Fin (n + 1)) := (star ψ ⬝ᵥ spinExchange spinHalfOperator i.castSucc i.succ ψ).re
  have hsum : (star ψ ⬝ᵥ heisenbergChain (n + 1) ψ).re = ∑ i, e i := by
    rw [heisenbergChain, LinearMap.sum_apply, dotProduct_sum, Complex.re_sum]
  have hb (i : Fin (n + 1)) : -(3 / 4) * (star ψ ⬝ᵥ ψ).re ≤ e i :=
    neg_le_re_spinExchange_spinHalfOperator (Fin.castSucc_lt_succ).ne ψ
  have hp (i : Fin n) : -(star ψ ⬝ᵥ ψ).re ≤ e i.castSucc + e i.succ :=
    neg_le_re_spinExchange_add_spinExchange (Fin.castSucc_lt_succ).ne
      (by rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_succ).ne)
      (by simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega) ψ
  have h2 : 2 * ∑ i, e i = e 0 + e (Fin.last n) + ∑ i : Fin n, (e i.castSucc + e i.succ) := by
    rw [Finset.sum_add_distrib, two_mul]
    nth_rw 1 [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_succ]
    ring
  have h3 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ univ) ↦ hp i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [hsum]
  linarith [hb 0, hb (Fin.last n)]

/-- **Frustration of the Heisenberg chain.** With at least two bonds, no nonzero vector has the
energy `-3/4` of a singlet on every bond. Source: CPGSV21, line 199. -/
theorem lt_re_heisenbergChain {n : ℕ} (hn : 2 ≤ n) {ψ : NSiteSpace (Fin 2) (n + 1)} (hψ : ψ ≠ 0) :
    n * (-(3 / 4) * (star ψ ⬝ᵥ ψ).re) < (star ψ ⬝ᵥ heisenbergChain n ψ).re := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : 0 < (star ψ ⬝ᵥ ψ).re :=
    (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hψ)).1
  refine lt_of_lt_of_le ?_ (neg_le_re_heisenbergChain n ψ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  push_cast
  nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < n)]

end MPSTensor
