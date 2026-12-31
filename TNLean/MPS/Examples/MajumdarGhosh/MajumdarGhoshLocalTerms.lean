/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhoshGroundSpace

/-!
# The local terms of the Majumdar-Ghosh chain in its ground space

The ground space on an even ring is spanned by the two coverings by singlets. They are eigenvectors
of the three-spin terms `(1/2)(S_i · S_{i+1} + S_{i+1} · S_{i+2} + S_i · S_{i+2})`. For the terms
`S_i · S_{i+1} + (1/2) S_i · S_{i+2}` they are not: the expectation values alternate between `-3/4`
and `0`, and the matrix element between the two coverings is `-3/8` times their overlap. So the
coverings diagonalize the term in the ground space only up to their overlap. In the sum and the
difference of the coverings, which are eigenvectors of the translation, these terms are not
diagonal, but the sum of two consecutive ones is.

**Local fix (coefficient of the outer pair):** the source prints the three-spin term with the
coefficient `1/2` in front of the product of the outer spins. The coverings are then not
eigenvectors, and the terms do not sum to the Hamiltonian. The coefficient is `1`. Documented in
`docs/paper-gaps/hastings05_majumdar_ghosh_terms.tex`.

## References

* [Hastings, *Solving gapped Hamiltonians locally*, arXiv:cond-mat/0508554, `proj3new.tex`, lines
  401--445](https://arxiv.org/abs/cond-mat/0508554)
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace MPSTensor

variable {N : ℕ}

private lemma exch_exch (a b : Fin N) (ψ : NSiteSpace (Fin 2) N) : swapSites a b (swapSites a b ψ)
    = ψ := by
  funext σ
  simp only [swapSites, Function.comp_assoc]
  congr 1
  funext v
  simp

private lemma dotProduct_exch (a b : Fin N) (ψ φ : NSiteSpace (Fin 2) N) :
    ψ ⬝ᵥ swapSites a b φ = swapSites a b ψ ⬝ᵥ φ := by
  have h := (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin 2))).sum_comp fun σ ↦
    ψ σ * swapSites a b φ σ
  refine h.symm.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
  have h1 : (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin 2))) σ = σ ∘ Equiv.swap a b := by
    funext v
    simp [Equiv.arrowCongr]
  rw [h1, ← congrFun (exch_exch a b φ) σ]
  rfl

private lemma exch_conj {a b c : Fin N} (hac : a ≠ c) (hbc : b ≠ c)
    (ψ : NSiteSpace (Fin 2) N) : swapSites a b (swapSites b c (swapSites a b ψ)) =
        swapSites a c ψ := by
  funext σ
  simp only [swapSites, Function.comp_assoc]
  congr 2
  rw [← Equiv.Perm.coe_mul, ← Equiv.Perm.coe_mul, ← mul_assoc, Equiv.swap_comm a b,
    Equiv.swap_comm b c, Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm]

private lemma spinExchange_eq {a b : Fin N} (hab : a ≠ b) (ψ : NSiteSpace (Fin 2) N) :
    spinExchange spinHalfOperator a b ψ = (1 / 2 : ℂ) • swapSites a b ψ - (1 / 4 : ℂ) • ψ := by
  funext σ
  simp [spinExchange_spinHalfOperator_apply hab, swapSites]

/-- In a vector annihilated by the sum of the three exchanges of three sites and antisymmetric in
two of them, the exchanges with the third site have expectation value `1 / 2`. -/
private lemma dotProduct_exch_eq_half {a b c : Fin N} (hac : a ≠ c) (hbc : b ≠ c)
    {ψ : NSiteSpace (Fin 2) N} (hψ : swapSites a b ψ + swapSites b c ψ + swapSites a c ψ = 0)
    (h : swapSites a b ψ = -ψ) :
    ψ ⬝ᵥ swapSites b c ψ = (1 / 2) * (ψ ⬝ᵥ ψ) ∧ ψ ⬝ᵥ swapSites a c ψ = (1 / 2) * (ψ ⬝ᵥ ψ) := by
  have h1 : ψ ⬝ᵥ swapSites a c ψ = ψ ⬝ᵥ swapSites b c ψ := by
    rw [← exch_conj hac hbc, dotProduct_exch, h]
    have h2 : swapSites b c (-ψ) = -swapSites b c ψ := rfl
    rw [h2, neg_dotProduct_neg]
  have h3 := congrArg (ψ ⬝ᵥ ·) hψ
  simp only [dotProduct_add, h, dotProduct_neg, dotProduct_zero, h1] at h3
  exact ⟨by linear_combination h3 / 2, by linear_combination h3 / 2 + h1⟩

/-- The term `S_i · S_{i+1} + (1/2) S_i · S_{i+2}` of the Majumdar-Ghosh
Hamiltonian at the site `i` of a ring. Source: arXiv:cond-mat/0508554, lines 402--405. -/
noncomputable def majumdarGhoshSiteTerm (i : Fin N) :
    NSiteSpace (Fin 2) N →ₗ[ℂ] NSiteSpace (Fin 2) N :=
  spinExchange spinHalfOperator i (cyclicForwardSite i 1) +
    (1 / 2 : ℂ) • spinExchange spinHalfOperator i (cyclicForwardSite i 2)

private lemma site_ne (hN3 : 3 ≤ N) (i : Fin N) : i ≠ cyclicForwardSite i 1 ∧
    i ≠ cyclicForwardSite i 2 ∧ cyclicForwardSite i 1 ≠ cyclicForwardSite i 2 := by
  refine ⟨?_, ?_, cyclicForwardSite_ne i (by omega) (by omega) (by omega)⟩
  · simpa using cyclicForwardSite_ne i (r := 0) (r' := 1) (by omega) (by omega) (by omega)
  · simpa using cyclicForwardSite_ne i (r := 0) (r' := 2) (by omega) (by omega) (by omega)

private lemma siteTerm_apply (hN3 : 3 ≤ N) (i : Fin N) (ψ : NSiteSpace (Fin 2) N) :
    majumdarGhoshSiteTerm i ψ = (1 / 2 : ℂ) • swapSites i (cyclicForwardSite i 1) ψ +
      (1 / 4 : ℂ) • swapSites i (cyclicForwardSite i 2) ψ - (3 / 8 : ℂ) • ψ := by
  obtain ⟨h1, h2, -⟩ := site_ne hN3 i
  rw [majumdarGhoshSiteTerm, LinearMap.add_apply, LinearMap.smul_apply, spinExchange_eq h1,
    spinExchange_eq h2]
  module

/-- **The symmetric local terms have exact eigenvectors.** Every vector of the ground space, and in
particular each of the two singlet coverings, is an eigenvector of
`(1/2)(S_i · S_{i+1} + S_{i+1} · S_{i+2} + S_i · S_{i+2})` for every `i`.
Source: arXiv:cond-mat/0508554, lines 424--430. -/
theorem majumdarGhosh_symmetric_term_apply (hN3 : 3 ≤ N) {ψ : NSiteSpace (Fin 2) N}
    (hψ : ψ ∈ chainGroundSpace majumdarGhoshTensor 3 N) (i : Fin N) :
    (1 / 2 : ℂ) • (spinExchange spinHalfOperator i (cyclicForwardSite i 1) ψ +
        spinExchange spinHalfOperator (cyclicForwardSite i 1) (cyclicForwardSite i 2) ψ +
        spinExchange spinHalfOperator i (cyclicForwardSite i 2) ψ) = (-3 / 8 : ℂ) • ψ := by
  obtain ⟨h1, h2, h3⟩ := site_ne hN3 i
  funext σ
  have h := swap_add_swap_add_swap_eq_zero_of_mem_chainGroundSpace hN3 hψ i σ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, spinExchange_spinHalfOperator_apply h1,
    spinExchange_spinHalfOperator_apply h2, spinExchange_spinHalfOperator_apply h3]
  linear_combination h / 4

private lemma exch_pairCoveringEven (hN : Even N) (hN3 : 3 ≤ N) {i : Fin N} (hi : Even i.val) :
    swapSites i (cyclicForwardSite i 1) (pairCoveringEven majumdarGhoshSinglet) =
      -(pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) := by
  have hlt : i.val + 1 < N := by
    obtain ⟨m, rfl⟩ := hN; obtain ⟨k, hk⟩ := hi; omega
  have hv : (cyclicForwardSite i 1).val = i.val + 1 := Nat.mod_eq_of_lt hlt
  obtain ⟨k, hk⟩ := hi
  let k₀ : Fin (N / 2) := ⟨k, by omega⟩
  funext σ
  simp only [swapSites, Pi.neg_apply, pairCoveringEven]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase _ (fun k : Fin (N / 2) ↦ majumdarGhoshSinglet _ _)
      (Finset.mem_univ k₀), ← neg_mul]
  congr 1
  · have e1 : (⟨2 * k₀.val, by omega⟩ : Fin N) = i := Fin.ext (by change 2 * k = _; omega)
    have e2 : (⟨2 * k₀.val + 1, by omega⟩ : Fin N) = cyclicForwardSite i 1 :=
      Fin.ext (by rw [hv]; change 2 * k + 1 = _; omega)
    rw [e1, e2, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    generalize σ i = x, σ (cyclicForwardSite i 1) = y
    fin_cases x <;> fin_cases y <;> simp [majumdarGhoshSinglet, majumdarGhoshSingletY]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj : j.val ≠ k := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne,
      Equiv.swap_apply_of_ne_of_ne] <;> refine Fin.ne_of_val_ne ?_ <;> simp only [hv] <;> omega

private lemma pairCoveringOdd_eq [NeZero N] (f : Fin 2 → Fin 2 → ℂ)
    (σ : Cfg 2 N) : pairCoveringOdd f σ = pairCoveringEven f (σ ∘ finRotate N) := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have := k.isLt
  simp only [Function.comp_apply, ← cyclicForwardSite_one_eq_finRotate]
  rfl

private lemma exch_pairCoveringOdd (hN : Even N) (hN3 : 3 ≤ N) {i : Fin N} (hi : Odd i.val) :
    swapSites i (cyclicForwardSite i 1) (pairCoveringOdd majumdarGhoshSinglet) =
      -(pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨j, rfl⟩ := (finRotate N).surjective i
  have hj : Even j.val := by
    rw [← cyclicForwardSite_one_eq_finRotate] at hi
    have hi : Odd ((j.val + 1) % N) := hi
    rcases Nat.lt_or_ge (j.val + 1) N with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.odd_add_one, Nat.not_odd_iff_even] at hi
      exact hi
    · rw [show j.val + 1 = N by omega, Nat.mod_self] at hi
      simp at hi
  funext σ
  have h := congrFun (exch_pairCoveringEven hN hN3 hj) (σ ∘ finRotate N)
  rw [Pi.neg_apply, swapSites, pairCoveringOdd_eq, pairCoveringOdd_eq]
  refine Eq.trans (congrArg _ ?_) h
  simp only [Function.comp_assoc, cyclicForwardSite_one_eq_finRotate]
  congr 1
  funext v
  exact (Equiv.congr_fun (Equiv.mul_swap_eq_swap_mul (finRotate N) j (finRotate N j)) v).symm

private lemma dotProduct_odd (hN3 : 3 ≤ N) :
    (pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        pairCoveringOdd majumdarGhoshSinglet =
      (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        pairCoveringEven majumdarGhoshSinglet := by
  have : NeZero N := ⟨by omega⟩
  simp only [dotProduct, pairCoveringOdd_eq]
  exact (Equiv.arrowCongr (finRotate N).symm (Equiv.refl (Fin 2))).sum_comp fun σ ↦
    pairCoveringEven majumdarGhoshSinglet σ * pairCoveringEven majumdarGhoshSinglet σ

private lemma star_pairCovering :
    star (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) =
        pairCoveringEven majumdarGhoshSinglet ∧
      star (pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) =
        pairCoveringOdd majumdarGhoshSinglet := by
  have h (a b : Fin 2) : star (majumdarGhoshSinglet a b) = majumdarGhoshSinglet a b := by
    fin_cases a <;> fin_cases b <;>
      simp [majumdarGhoshSinglet, majumdarGhoshSingletY, Complex.invSqrtTwo]
  constructor <;> funext σ <;> simp [pairCoveringEven, pairCoveringOdd, star_prod, h]

private lemma dotProduct_siteTerm_comm (hN3 : 3 ≤ N) (i : Fin N) (ψ φ : NSiteSpace (Fin 2) N) :
    ψ ⬝ᵥ majumdarGhoshSiteTerm i φ = φ ⬝ᵥ majumdarGhoshSiteTerm i ψ := by
  rw [dotProduct_comm φ]
  simp only [siteTerm_apply hN3, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_exch,
    add_dotProduct, sub_dotProduct, smul_dotProduct]

/-- The expectation value of a site term is `-3/4` if its first two sites form a singlet, and `0`
if its last two sites do. -/
private lemma dotProduct_siteTerm (hN3 : 3 ≤ N) {ψ : NSiteSpace (Fin 2) N}
    (hψ : ψ ∈ chainGroundSpace majumdarGhoshTensor 3 N) (i : Fin N) :
    (swapSites i (cyclicForwardSite i 1) ψ = -ψ →
      ψ ⬝ᵥ majumdarGhoshSiteTerm i ψ = -(3 / 4) * (ψ ⬝ᵥ ψ)) ∧
    (swapSites (cyclicForwardSite i 1) (cyclicForwardSite i 2) ψ = -ψ →
      ψ ⬝ᵥ majumdarGhoshSiteTerm i ψ = 0) := by
  obtain ⟨h1, h2, h3⟩ := site_ne hN3 i
  have hsum : swapSites i (cyclicForwardSite i 1) ψ +
      swapSites (cyclicForwardSite i 1) (cyclicForwardSite i 2) ψ +
        swapSites i (cyclicForwardSite i 2) ψ = 0 := funext fun σ ↦
    swap_add_swap_add_swap_eq_zero_of_mem_chainGroundSpace hN3 hψ i σ
  simp only [siteTerm_apply hN3, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor <;> intro h
  · rw [(dotProduct_exch_eq_half h2 h3 hsum h).2, h, dotProduct_neg]
    ring
  · have hc (a b : Fin N) : swapSites a b ψ = swapSites b a ψ := by
      unfold swapSites; rw [Equiv.swap_comm]
    obtain ⟨h4, h5⟩ := dotProduct_exch_eq_half h1.symm h2.symm
      (by rw [← hsum, hc _ i, hc _ i]; abel) h
    rw [hc, h5, hc, h4]
    ring

private lemma even_val_succ (hN : Even N) (i : Fin N) :
    Even (cyclicForwardSite i 1).val ↔ ¬Even i.val := by
  change Even ((i.val + 1) % N) ↔ _
  rcases Nat.lt_or_ge (i.val + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.even_add_one]
  · have h1 : i.val + 1 = N := by omega
    rw [h1, Nat.mod_self, ← Nat.even_add_one, h1]
    simp [hN]

private lemma expectation (hN : Even N) (hN4 : 4 ≤ N) (i : Fin N) :
    (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        majumdarGhoshSiteTerm i (pairCoveringEven majumdarGhoshSinglet) =
      (if Even i.val then -(3 / 4) * ((pairCoveringEven majumdarGhoshSinglet :
        NSiteSpace (Fin 2) N) ⬝ᵥ pairCoveringEven majumdarGhoshSinglet) else 0) ∧
    (pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        majumdarGhoshSiteTerm i (pairCoveringOdd majumdarGhoshSinglet) =
      (if Even i.val then 0 else -(3 / 4) * ((pairCoveringEven majumdarGhoshSinglet :
        NSiteSpace (Fin 2) N) ⬝ᵥ pairCoveringEven majumdarGhoshSinglet)) := by
  have hN3 : 3 ≤ N := by omega
  have he := dotProduct_siteTerm hN3
    (majumdarGhosh_pairCoveringEven_mem_chainGroundSpace hN (by omega) hN3) i
  have ho := dotProduct_siteTerm hN3
    (majumdarGhosh_pairCoveringOdd_mem_chainGroundSpace hN (by omega) hN3) i
  have hs : cyclicForwardSite i 2 = cyclicForwardSite (cyclicForwardSite i 1) 1 := by
    rw [cyclicForwardSite_forwardSite]
  rw [hs] at he ho
  split_ifs with hi
  · exact ⟨he.1 (exch_pairCoveringEven hN hN3 hi), ho.2 (exch_pairCoveringOdd hN hN3
      (Nat.not_even_iff_odd.mp fun h ↦ (even_val_succ hN i).mp h hi))⟩
  · refine ⟨he.2 (exch_pairCoveringEven hN hN3 ((even_val_succ hN i).mpr hi)), ?_⟩
    rw [ho.1 (exch_pairCoveringOdd hN hN3 (Nat.not_even_iff_odd.mp hi)), dotProduct_odd hN3]

/-- **The printed symmetric term.** With the coefficient `1/2` in front of `S_i · S_{i+2}`, as
printed in arXiv:cond-mat/0508554, lines 424--430, the even singlet covering is not an eigenvector
of the term whose first two sites form a singlet. -/
theorem majumdarGhosh_printed_symmetric_term_ne_smul (hN : Even N) (hN4 : 4 ≤ N) {i : Fin N}
    (hi : Even i.val) (c : ℂ) :
    let e : NSiteSpace (Fin 2) N := pairCoveringEven majumdarGhoshSinglet
    (1 / 2 : ℂ) • (spinExchange spinHalfOperator i (cyclicForwardSite i 1) e +
        spinExchange spinHalfOperator (cyclicForwardSite i 1) (cyclicForwardSite i 2) e +
        (1 / 2 : ℂ) • spinExchange spinHalfOperator i (cyclicForwardSite i 2) e) ≠ c • e := by
  intro e h
  have hN3 : 3 ≤ N := by omega
  obtain ⟨h1, h2, h3⟩ := site_ne hN3 i
  have hmem := majumdarGhosh_pairCoveringEven_mem_chainGroundSpace hN (L := 3) (by omega) hN3
  have hsum : swapSites i (cyclicForwardSite i 1) e +
      swapSites (cyclicForwardSite i 1) (cyclicForwardSite i 2) e +
        swapSites i (cyclicForwardSite i 2) e = 0 := funext fun σ ↦
    swap_add_swap_add_swap_eq_zero_of_mem_chainGroundSpace hN3 hmem i σ
  have hhalf := (dotProduct_exch_eq_half h2 h3 hsum (exch_pairCoveringEven hN hN3 hi)).2
  have hne : e ⬝ᵥ e ≠ 0 := by
    have h4 : star e = e := star_pairCovering.1
    nth_rw 1 [← h4]
    rw [Ne, dotProduct_star_self_eq_zero]
    exact (majumdarGhosh_pairCovering_linearIndependent hN hN4).ne_zero 0
  -- the exchange of the outer sites would have the eigenvalue `μ`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, swapSites i (cyclicForwardSite i 2) e = μ • e := by
    refine ⟨-8 * (c + 5 / 16), ?_⟩
    funext σ
    have h5 := congrFun h σ
    have h6 := congrFun hsum σ
    simp only [spinExchange_eq h1, spinExchange_eq h2, spinExchange_eq h3, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at h5 h6 ⊢
    linear_combination -8 * h5 + 2 * h6
  have hμ2 : μ * μ = 1 := by
    have h5 := exch_exch i (cyclicForwardSite i 2) e
    have h6 : swapSites i (cyclicForwardSite i 2) (μ • e) =
        μ • swapSites i (cyclicForwardSite i 2) e := rfl
    rw [hμ, h6, hμ, smul_smul] at h5
    have h7 := congrArg (e ⬝ᵥ ·) h5
    simp only [dotProduct_smul, smul_eq_mul] at h7
    exact mul_right_cancel₀ hne (h7.trans (one_mul _).symm)
  rw [hμ, dotProduct_smul, smul_eq_mul] at hhalf
  rw [mul_right_cancel₀ hne hhalf] at hμ2
  norm_num at hμ2

/-- If the first two of the three sites form a singlet in `ψ` and the last two in `φ`, or the other
way round, the matrix element of the site term is `-3/8` times the overlap. -/
private lemma dotProduct_siteTerm_of_ne (hN3 : 3 ≤ N) {ψ φ : NSiteSpace (Fin 2) N}
    (hφ : φ ∈ chainGroundSpace majumdarGhoshTensor 3 N) (i : Fin N)
    (h12 : ψ ⬝ᵥ swapSites i (cyclicForwardSite i 1) φ = -(ψ ⬝ᵥ φ))
    (h23 : ψ ⬝ᵥ swapSites (cyclicForwardSite i 1) (cyclicForwardSite i 2) φ = -(ψ ⬝ᵥ φ)) :
    ψ ⬝ᵥ majumdarGhoshSiteTerm i φ = -(3 / 8) * (ψ ⬝ᵥ φ) := by
  have h := congrArg (ψ ⬝ᵥ ·) (show swapSites i (cyclicForwardSite i 1) φ +
      swapSites (cyclicForwardSite i 1) (cyclicForwardSite i 2) φ +
        swapSites i (cyclicForwardSite i 2) φ = 0 from funext fun σ ↦
    swap_add_swap_add_swap_eq_zero_of_mem_chainGroundSpace hN3 hφ i σ)
  simp only [dotProduct_add, dotProduct_zero, h12, h23] at h
  simp only [siteTerm_apply hN3, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, h12]
  linear_combination h / 4

/-- **The local terms in the basis of singlet coverings.** On an even ring the expectation value of
`S_i · S_{i+1} + (1/2) S_i · S_{i+2}` in each of the two singlet coverings alternates between `-3/4`
and `0`, and the matrix element between them is `-3/8` times their overlap.
Source: arXiv:cond-mat/0508554, lines 412--417. -/
theorem majumdarGhosh_siteTerm_expectation (hN : Even N) (hN4 : 4 ≤ N) (i : Fin N) :
    star (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        majumdarGhoshSiteTerm i (pairCoveringEven majumdarGhoshSinglet) =
      (if Even i.val then -(3 / 4) * (star (pairCoveringEven majumdarGhoshSinglet :
        NSiteSpace (Fin 2) N) ⬝ᵥ pairCoveringEven majumdarGhoshSinglet) else 0) ∧
    star (pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        majumdarGhoshSiteTerm i (pairCoveringOdd majumdarGhoshSinglet) =
      (if Even i.val then 0 else -(3 / 4) * (star (pairCoveringOdd majumdarGhoshSinglet :
        NSiteSpace (Fin 2) N) ⬝ᵥ pairCoveringOdd majumdarGhoshSinglet)) ∧
    star (pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        majumdarGhoshSiteTerm i (pairCoveringEven majumdarGhoshSinglet) =
      -(3 / 8) * (star (pairCoveringOdd majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ⬝ᵥ
        pairCoveringEven majumdarGhoshSinglet) := by
  have hN3 : 3 ≤ N := by omega
  rw [star_pairCovering.1, star_pairCovering.2, dotProduct_odd hN3]
  obtain ⟨h1, h2⟩ := expectation hN hN4 i
  refine ⟨h1, h2, dotProduct_siteTerm_of_ne hN3
    (majumdarGhosh_pairCoveringEven_mem_chainGroundSpace hN (by omega) hN3) i ?_ ?_⟩
  · by_cases hi : Even i.val
    · rw [exch_pairCoveringEven hN hN3 hi, dotProduct_neg]
    · rw [dotProduct_exch, exch_pairCoveringOdd hN hN3 (Nat.not_even_iff_odd.mp hi),
        neg_dotProduct]
  · rw [show cyclicForwardSite i 2 = cyclicForwardSite (cyclicForwardSite i 1) 1 by
      rw [cyclicForwardSite_forwardSite]]
    by_cases hi : Even i.val
    · rw [dotProduct_exch, exch_pairCoveringOdd hN hN3
        (Nat.not_even_iff_odd.mp fun h ↦ (even_val_succ hN i).mp h hi), neg_dotProduct]
    · rw [exch_pairCoveringEven hN hN3 ((even_val_succ hN i).mpr hi), dotProduct_neg]

/-- **The local terms are not diagonal in the translation eigenvectors.** For `Ψ_S = Ψ_e + Ψ_o` and
`Ψ_A = Ψ_e - Ψ_o` the matrix element of the term at `i` is `∓(3/4)‖Ψ_e‖²`, which is not zero. The
sum of two consecutive terms has matrix element zero.
Source: arXiv:cond-mat/0508554, lines 433--443. -/
theorem majumdarGhosh_siteTerm_translation_eigenvectors (hN : Even N) (hN4 : 4 ≤ N) (i : Fin N) :
    let e : NSiteSpace (Fin 2) N := pairCoveringEven majumdarGhoshSinglet
    let o : NSiteSpace (Fin 2) N := pairCoveringOdd majumdarGhoshSinglet
    star (e + o) ⬝ᵥ majumdarGhoshSiteTerm i (e - o) =
        (if Even i.val then -(3 / 4) else 3 / 4) * (star e ⬝ᵥ e) ∧
      star e ⬝ᵥ e ≠ 0 ∧
      star (e + o) ⬝ᵥ (majumdarGhoshSiteTerm i + majumdarGhoshSiteTerm (cyclicForwardSite i 1))
        (e - o) = 0 := by
  intro e o
  have hreal : star (e + o) = e + o := by rw [star_add, star_pairCovering.1, star_pairCovering.2]
  have he : star e = e := star_pairCovering.1
  have hmain (k : Fin N) : star (e + o) ⬝ᵥ majumdarGhoshSiteTerm k (e - o) =
      (if Even k.val then -(3 / 4) else 3 / 4) * (star e ⬝ᵥ e) := by
    have h := expectation hN hN4 k
    have h1 := dotProduct_siteTerm_comm (by omega) k e o
    rw [hreal, he, map_sub, dotProduct_sub, add_dotProduct, add_dotProduct, h.1, h.2, h1]
    split_ifs <;> ring
  refine ⟨hmain i, ?_, ?_⟩
  · rw [Ne, dotProduct_star_self_eq_zero]
    exact (majumdarGhosh_pairCovering_linearIndependent hN hN4).ne_zero 0
  · rw [LinearMap.add_apply, dotProduct_add, hmain, hmain, ← add_mul]
    by_cases hi : Even i.val <;> simp [even_val_succ hN i, hi]

end MPSTensor
