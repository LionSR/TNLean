/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.KitaevChain.KitaevOpenMajorana

/-!
# The Kitaev chain on a ring

The Majorana modes `γ_{2j+1}, γ_{2j+2}` of neighbouring sites, and `γ_{2N-1}, γ_0` across the
closing bond, are paired. The amplitudes `tr(Y A^{i₁} ⋯ A^{i_N})` of the printed matrices give the
paired state when the fermions of a configuration are created from the last site to the first:

* `kitaevRingState_pairing`: with the sign of the reversed order, the state is a common
  eigenvector of all pair operators.
* `kitaevTwistedCoeff_not_eigenvector`: with the increasing order and `N ≥ 3` it is not.

**Local fix (order of the fermions):** arXiv:2011.12127, lines 2526--2532, does not fix the order.
See `docs/paper-gaps/rmp_kitaev_chain_bosonic_scope.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

/-- The printed state with fermions created in reversed order: with `k` occupied sites, reversing
the order of the creation operators multiplies the amplitude by `(-1)^{k(k-1)/2}`.
Source: arXiv:2011.12127, equation `Majchain` and lines 2526--2532. -/
noncomputable def kitaevRingState (N : ℕ) (σ : Fin N → Fin 2) : ℂ :=
  (-1) ^ ((List.ofFn σ).count 1).choose 2 * kitaevTwistedCoeff (List.ofFn σ)

/-- In reversed order the amplitudes are constant on configurations of odd parity and vanish on
those of even parity. -/
theorem kitaevRingState_eq {N : ℕ} (σ : Fin N → Fin 2) :
    kitaevRingState N σ = if Even ((List.ofFn σ).count 1) then 0 else -2 := by
  rw [kitaevRingState, kitaevTwistedCoeff_eq]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' ((List.ofFn σ).count 1)
  · simp [hm]
  · have hc : (2 * m + 1).choose 2 = (2 * m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos]
    have ho : ¬ Even (2 * m + 1) := by simp
    simp only [hm, ho, ↓reduceIte]
    rw [hc, pow_mul, Odd.neg_one_pow ⟨m, rfl⟩,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ]
    linear_combination -2 * (by rw [← mul_pow]; simp : (-1 : ℂ) ^ m * (-1) ^ m = 1)

private theorem count_ofFn_eq_sum {N : ℕ} (σ : Fin N → Fin 2) :
    (List.ofFn σ).count 1 = ∑ k, (σ k).val := by
  have h : ∀ l : List (Fin 2), l.count 1 = (l.map Fin.val).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.count_cons, ih]; fin_cases a <;> simp [add_comm]
  rw [h, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem count_flipBit {N : ℕ} (j : Fin N) (σ : Fin N → Fin 2) :
    (List.ofFn (flipBit j σ)).count 1 + (σ j).val = (List.ofFn σ).count 1 + (σ j + 1).val := by
  rw [count_ofFn_eq_sum, count_ofFn_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun k ↦ (σ k).val) (Finset.mem_univ j),
    Finset.sum_congr rfl fun k hk ↦ show (flipBit j σ k).val = (σ k).val by
      rw [flipBit, Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  simp only [flipBit, Function.update_self]
  omega

private theorem even_count_flipBit {N : ℕ} (j : Fin N) (σ : Fin N → Fin 2) :
    Even ((List.ofFn (flipBit j σ)).count 1) ↔ ¬ Even ((List.ofFn σ).count 1) := by
  have h := count_flipBit j σ
  obtain hj | hj : σ j = 0 ∨ σ j = 1 := by generalize σ j = a; fin_cases a <;> simp
  · rw [hj] at h
    rw [show (List.ofFn (flipBit j σ)).count 1 = _ + 1 from h, Nat.even_add_one]
  · rw [hj] at h
    rw [show (List.ofFn σ).count 1 = _ from h.symm, Fin.val_one, Nat.even_add_one, not_not]

private theorem kitaevSiteX_mulVec {N : ℕ} (j : Fin N) (v : (Fin N → Fin 2) → ℂ) :
    kitaevSiteX j *ᵥ v = fun σ ↦ v (flipBit j σ) := by
  ext σ
  simp [Matrix.mulVec, dotProduct, kitaevSiteX]

private theorem kitaevSiteX_mul_mulVec_ringState {N : ℕ} (i j : Fin N) :
    (kitaevSiteX i * kitaevSiteX j) *ᵥ kitaevRingState N = kitaevRingState N := by
  rw [← Matrix.mulVec_mulVec, kitaevSiteX_mulVec, kitaevSiteX_mulVec]
  ext σ
  simp only [kitaevRingState_eq, even_count_flipBit, not_not]

/-- **The Kitaev chain on a ring.** In reversed order, the state with the printed matrices and the
twist `Y` is a common eigenvector of all pair operators: `-iγ_{2j+1}γ_{2j+2}` has eigenvalue `1`
on every bond, and `-iγ_0γ_{2N-1}` has eigenvalue `-1` on the closing bond, so that
`-iγ_{2N-1}γ_0` has eigenvalue `1` there too.
Source: arXiv:2011.12127, lines 2526--2532. -/
theorem kitaevRingState_pairing {N : ℕ} (hN : 2 ≤ N) :
    (∀ j : Fin (N - 1), kitaevBondStabilizer N j *ᵥ kitaevRingState N = kitaevRingState N) ∧
      kitaevEdgeParity (by omega : 1 ≤ N) *ᵥ kitaevRingState N = -kitaevRingState N := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [(kitaevBondStabilizer_props N j j).1, kitaevSiteX_mul_mulVec_ringState]
  · rw [(kitaevEdgeParity_identities_and_props hN).2.1, ← Matrix.mulVec_mulVec,
      kitaevSiteX_mul_mulVec_ringState, (kitaevFermionParity_props N).2.2.1]
    ext σ
    have hZ : ∀ a : Fin 2, pauliZ a a = (-1) ^ a.val := by
      intro a; fin_cases a <;> simp [pauliZ]
    rw [physicalParityAction_kitaevParity_eq_prod_pauliZ, Pi.neg_apply]
    simp only [hZ]
    rw [Finset.prod_pow_eq_pow_sum, ← count_ofFn_eq_sum, kitaevRingState_eq]
    split_ifs with h
    · simp
    · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.1 h)]; ring

/-- **The increasing order does not give the paired state.** For at least three sites, the vector
with the printed amplitudes is no eigenvector of the pair operator of the first bond. -/
theorem kitaevTwistedCoeff_not_eigenvector {N : ℕ} (hN : 3 ≤ N) (c : ℂ) :
    kitaevBondStabilizer N ⟨0, by omega⟩ *ᵥ (fun σ ↦ kitaevTwistedCoeff (List.ofFn σ)) ≠
      c • fun σ ↦ kitaevTwistedCoeff (List.ofFn σ) := by
  intro h
  rw [(kitaevBondStabilizer_props N _ ⟨0, by omega⟩).1, ← Matrix.mulVec_mulVec, kitaevSiteX_mulVec,
    kitaevSiteX_mulVec] at h
  let e (k : ℕ) (hk : k < N) : Fin N → Fin 2 := flipBit ⟨k, hk⟩ 0
  have h0 : (List.ofFn (0 : Fin N → Fin 2)).count 1 = 0 := by simp
  have hup : ∀ (j : Fin N) (σ : Fin N → Fin 2), σ j = 0 →
      (List.ofFn (flipBit j σ)).count 1 = (List.ofFn σ).count 1 + 1 := by
    intro j σ hj
    simpa [hj] using count_flipBit j σ
  have hdown : ∀ (j : Fin N) (σ : Fin N → Fin 2), σ j = 1 →
      (List.ofFn (flipBit j σ)).count 1 + 1 = (List.ofFn σ).count 1 := by
    intro j σ hj
    simpa [hj] using count_flipBit j σ
  have h1 := congrFun h (e 0 (by omega))
  have h2 := congrFun h (e 2 (by omega))
  have c0 : (List.ofFn (e 0 (by omega))).count 1 = 1 := by rw [hup _ _ rfl, h0]
  have c2 : (List.ofFn (e 2 (by omega))).count 1 = 1 := by rw [hup _ _ rfl, h0]
  have c01 : (List.ofFn (flipBit ⟨1, by omega⟩ (flipBit ⟨0, by omega⟩ (e 0 (by omega))))).count 1
      = 1 := by
    have hd := hdown ⟨0, by omega⟩ (e 0 (by omega)) (by simp [e, flipBit])
    rw [hup _ _ (by simp [e, flipBit]), hd, c0]
  have c012 : (List.ofFn (flipBit ⟨1, by omega⟩ (flipBit ⟨0, by omega⟩ (e 2 (by omega))))).count 1
      = 3 := by
    rw [hup _ _ (by simp [e, flipBit]), hup _ _ (by simp [e, flipBit]), c2]
  simp only [Pi.smul_apply, smul_eq_mul, kitaevTwistedCoeff_eq, c0, c2, c01, c012] at h1 h2
  rw [ite_eq_right (by decide)] at h1 h2
  rw [ite_eq_right (by decide)] at h2
  norm_num at h1 h2
  rw [h1] at h2
  norm_num at h2

end MPSTensor
