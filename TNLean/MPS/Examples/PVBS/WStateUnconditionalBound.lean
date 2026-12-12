/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BlockSeparation.BlockWordSpanPropagation
import TNLean.MPS.Examples.PVBS.WStateBlocking
import TNLean.MPS.Transfer.Primitivity.ShitovBounds

/-!
# Unconditional single-length and prime-power W-state bounds

Every periodic translation-invariant MPS representation of a nonzero multiple of the
\(N\)-site W state obeys an explicit single-length upper bound on \(N\) in terms of its
bond dimension \(D\), with no primality, squarefreeness, canonical-form, or injectivity
hypothesis on the tensor or on \(N\).

## Proof structure

1. **Blocked primitive-sector bound.** Given a blocked decomposition at block length \(p > 0\)
   into primitive left-canonical blocks of total bond dimension at most \(D\) and common
   injectivity length \(L_0 > 0\), group MPV-phase-equivalent blocks via `mpvPhaseClassData`
   and discard classes whose summed coefficient vanishes. The remaining left-canonical
   primitive blocks span their simultaneous product algebra beyond
   \(n_0 = \max(L_0, 3(r'-1)(L_0+1))\). Across any block cut, the flattened W state has rank
   at most \(2\), forcing at most two \(1 \times 1\) blocks. Restricting the blocked alphabet
   `Fin p → Fin 2` to the two letters \(0^p\) and \(10^{p-1}\) reduces the amplitudes of
   \(1^m 0^{M-m}\) to two geometric sequences, contradicting `not_sum_pow_mul_pow_eq`.
   Hence \(M < 2 \max(L_0, 3(D-1)(L_0+1))\).
2. **All-length unconditional bound.** Combining the blocked bound with
   `exists_primitive_blocks_of_mpv_eq_smul_wIndicator` at \(p = \gcd(N, D!)\) and Shitov's
   quadratic quantum Wielandt threshold \(L_D = \max(1, D^2 + 2D - 3)\) yields
   \(N < \gcd(N, D!) \cdot B_D \le D! \cdot B_D\) for every \(N \ge 1\), where
   \(B_D = 2 \max(L_D, 3(D-1)(L_D+1)) = O(D^3)\). More generally, any positive divisor
   \(b \mid N\) divisible by all periods \(m \le D\) dividing \(N\) yields \(N < b \cdot B_D\),
   giving the sharper bound \(N < \operatorname{lcm}\{1 \le m \le D : m \mid N\} \cdot B_D\).
3. **Polynomial \(O(D^4)\) prime-power divisor bound.** For a prime power \(N = p^e\),
   every divisor \(m \le D\) of \(p^e\) is a power of \(p\) at most \(D\), so their least
   common multiple is the largest power of \(p\) dividing \(p^e\) that is at most \(D\).
   Taking \(b\) to be that power gives \(p^e < D \cdot B_D = O(D^4)\) (\(D = \Omega(N^{1/4})\)).
   Combining this with the isometric compression `exists_wBlockCompression_of_dvd` yields
   \(p^e < D \cdot B_D\) for every prime-power divisor \(p^e \mid N\) of an arbitrary
   represented length \(N > 0\).

**Scope restriction (asymptotic rate of the blocking route):** the blocked all-length estimate
depends factorially (or via \(\operatorname{lcm}(1, \dots, D)\)) on \(D\), and the prime-power
estimate is quartic (\(O(D^4)\)) rather than the review's \(D^3 \log D = \Omega(N)\)
(arXiv:2011.12127, Appendix A, line 2362). Direct cyclic-subspace separation in
`WStatePolynomialBound` now achieves \(N < 36 D^3\) (\(D = \Omega(N^{1/3})\)) unconditionally for
every positive length \(N > 0\), strictly sharpening the review's bound and resolving
`docs/paper-gaps/rmp_w_state_ti_bound.tex`.

## Main results

* `MPSTensor.lt_of_sum_mpv_eq_smul_wIndicator_blocked` — blocked-length upper bound from
  primitive left-canonical sectors with common injectivity length \(L_0\).
* `MPSTensor.lt_gcd_factorial_mul_of_mpv_eq_smul_wIndicator`,
  `MPSTensor.lt_factorial_mul_of_mpv_eq_smul_wIndicator`,
  `MPSTensor.lt_factorial_mul_of_isPeriodicWState` — unconditional single-length bounds for
  every \(N \ge 1\).
* `MPSTensor.exists_length_forall_bondDim_gt_of_isPeriodicWState` — unconditional divergence
  of the single-length periodic bond dimension with \(N\).
* `MPSTensor.lt_mul_of_mpv_eq_smul_wIndicator_of_dvd_periods`,
  `MPSTensor.lt_lcm_divisors_mul_of_mpv_eq_smul_wIndicator` — period-divisor and
  \(\operatorname{lcm}\)-of-small-divisors bounds.
* `MPSTensor.lt_mul_of_mpv_eq_smul_wIndicator_of_prime_pow`,
  `MPSTensor.prime_pow_divisor_lt_of_mpv_eq_smul_wIndicator` — polynomial \(O(D^4)\)
  prime-power length and prime-power divisor bounds.

## References

* Pérez-García, Verstraete, Wolf, Cirac 2007 (arXiv:quant-ph/0608197), Theorem 5 and
  Appendix "An open problem", lines 849–858, 2090–2097, and 2182–2225.
* Sanz, Pérez-García, Wolf, Cirac 2010 (arXiv:0909.5347), Theorem 1.
* Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A, "The W state",
  line 2362.
* Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete,
  Wolf and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

/-! ### Auxiliary word-counting and scalar-trace lemmas -/

private theorem count_one_excitedAt {N : ℕ} (hN : 0 < N) :
    (List.ofFn (excitedAt N ⟨0, hN⟩)).count (1 : Fin 2) = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h : excitedAt (M + 1) ⟨0, hN⟩ = Fin.cons 1 (fun _ : Fin M => 0) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [excitedAt]
    · simp [excitedAt, Fin.ext_iff]
  rw [h, List.ofFn_succ]
  simp [List.count_replicate]

private theorem wIndicator_excitedAt_zero {N : ℕ} (hN : 0 < N) :
    wIndicator N (excitedAt N ⟨0, hN⟩) = 1 := by
  rw [wIndicator_apply, count_one_excitedAt hN]
  simp

private theorem bondDim_pos_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) : 0 < D := by
  by_contra hD
  have hD0 : D = 0 := by omega
  subst hD0
  have h1 := hW (excitedAt N ⟨0, hN⟩)
  have hmpv : mpv A (excitedAt N ⟨0, hN⟩) = 0 := by
    simp [mpv_eq, coeff_eq, Matrix.trace]
  rw [hmpv, wIndicator_excitedAt_zero hN, mul_one] at h1
  exact hc h1.symm

private theorem count_flatMap_ofFn {p : ℕ} (l : List (Fin p → Fin 2)) :
    (l.flatMap List.ofFn).count (1 : Fin 2) =
      (l.map fun a => (List.ofFn a).count (1 : Fin 2)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem trace_pow_mul_pow_of_subsingleton {n : Type*} [Fintype n] [DecidableEq n]
    [Subsingleton n] (i : n) (M M' : Matrix n n ℂ) (p q : ℕ) :
    Matrix.trace (M ^ p * M' ^ q) = M i i ^ p * M' i i ^ q := by
  have hmul : ∀ P Q : Matrix n n ℂ, (P * Q) i i = P i i * Q i i := fun P Q => by
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i]
  have hpow : ∀ (P : Matrix n n ℂ) (k : ℕ), (P ^ k) i i = P i i ^ k := fun P k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  rw [Matrix.trace, Fintype.sum_subsingleton _ i, Matrix.diag_apply, hmul, hpow, hpow]

private theorem ofFn_blockConfigEquiv_append {R R' p : ℕ}
    (σ : Fin R → Fin p → Fin 2) (τ : Fin R' → Fin p → Fin 2) :
    List.ofFn (Kraus.blockConfigEquiv (Fin 2) (R + R') p (Fin.append σ τ)) =
      List.ofFn (Fin.append (Kraus.blockConfigEquiv (Fin 2) R p σ)
        (Kraus.blockConfigEquiv (Fin 2) R' p τ)) := by
  simp only [Kraus.ofFn_blockConfigEquiv, List.ofFn_fin_append, List.flatMap_append]

private theorem wIndicator_blockConfigEquiv_append {R R' p : ℕ}
    (σ : Fin R → Fin p → Fin 2) (τ : Fin R' → Fin p → Fin 2) :
    wIndicator ((R + R') * p)
        (Kraus.blockConfigEquiv (Fin 2) (R + R') p (Fin.append σ τ)) =
      weightIndicator (R * p) 1 (Kraus.blockConfigEquiv (Fin 2) R p σ) *
        weightIndicator (R' * p) 0 (Kraus.blockConfigEquiv (Fin 2) R' p τ) +
      weightIndicator (R * p) 0 (Kraus.blockConfigEquiv (Fin 2) R p σ) *
        weightIndicator (R' * p) 1 (Kraus.blockConfigEquiv (Fin 2) R' p τ) := by
  calc
    wIndicator ((R + R') * p)
        (Kraus.blockConfigEquiv (Fin 2) (R + R') p (Fin.append σ τ)) =
        wIndicator (R * p + R' * p)
          (Fin.append (Kraus.blockConfigEquiv (Fin 2) R p σ)
            (Kraus.blockConfigEquiv (Fin 2) R' p τ)) := by
      simp only [wIndicator_apply, ofFn_blockConfigEquiv_append]
    _ = _ := wIndicator_append _ _

private theorem wordTupleSpanTop_of_isPeriodic_one {α : Type*} [Fintype α]
    {r : ℕ} {dim : Fin r → ℕ}
    (B : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hdim : ∀ j, 0 < dim j)
    (hper : ∀ j, IsPeriodic 1 (B j))
    {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hC1 : ∀ j, Kraus.IsNBlkInjective (B j) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    {n : ℕ} (hn : max L₀ (3 * (r - 1) * (L₀ + 1)) ≤ n) :
    WordTupleSpanTop B n := by
  classical
  have hLeft : ∀ j, ∑ a : α, (B j a)ᴴ * B j a = 1 := fun j => (hper j).leftCanonical
  rcases le_or_gt r 1 with hr | hr
  · exact wordTupleSpanTop_of_ge_of_tracePreserving B
      (wordTupleSpanTop_of_le_one B hr hC1) hLeft (le_of_max_le_left hn)
  · have : ∀ j, NeZero (dim j) := fun j => ⟨(hdim j).ne'⟩
    have hOverlap : ∀ j, Filter.Tendsto (fun N => mpvOverlap (B j) (B j) N)
        Filter.atTop (nhds (1 : ℂ)) := fun j =>
      (isNormalTensor_of_isNormal_leftCanonical (B j) ⟨L₀, hL₀, hC1 j⟩
        (hLeft j)).selfOverlap_tendsto_one
    have hBase := wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1
      B (fun j => (hper j).irreducible) hLeft hOverlap hDistinct hC1
      (fun j => Kraus.isNBlkInjective_of_le hL₀ (hC1 j) (Nat.le_succ L₀))
      (fun j => Kraus.isNBlkInjective_of_le hL₀ (hC1 j) (by omega)) hL₀ hr
    refine wordTupleSpanTop_of_ge_of_tracePreserving B hBase hLeft ?_
    calc (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1)))
        = 3 * (r - 1) * (L₀ + 1) := by ring
      _ ≤ n := le_of_max_le_right hn

/-! ### Blocked primitive-sector W-state bound -/

/-- Blocked-length upper bound from a primitive left-canonical sector expansion of a
nonzero multiple of the flattened W state.

Phase-equivalent sectors on the blocked alphabet `Fin p → Fin 2` are merged via
`mpvPhaseClassData` and classes with vanishing coefficient are removed. Simultaneous
word-tuple spanning for the surviving left-canonical primitive blocks, together with the
cut-rank bound `≤ 2` across block bipartitions, forces at most two `1 × 1` blocks.
Evaluating on the two blocked letters `0^p` and `10^{p-1}` excludes this via
`not_sum_pow_mul_pow_eq`.

Source context: PGVWC07, arXiv:quant-ph/0608197, lines 2090–2097 and 2182–2225. -/
theorem lt_of_sum_mpv_eq_smul_wIndicator_blocked {D p M r L₀ : ℕ}
    (hp : 0 < p) (hL₀ : 0 < L₀)
    {dim : Fin r → ℕ}
    (B : (j : Fin r) → MPTensor (Fin p → Fin 2) (Fin (dim j)))
    (coef : Fin r → ℂ)
    (hdim : ∀ j, 0 < dim j) (hsum : (∑ j, dim j) ≤ D)
    (hper : ∀ j, IsPeriodic 1 (B j))
    (hC1 : ∀ j, Kraus.IsNBlkInjective (B j) L₀)
    {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Fin M → Fin p → Fin 2,
      (∑ j, coef j * mpv (B j) σ) =
        c * wIndicator (M * p) (Kraus.blockConfigEquiv (Fin 2) M p σ)) :
    M < 2 * max L₀ (3 * (D - 1) * (L₀ + 1)) := by
  classical
  by_contra hM
  push Not at hM
  have hM2 : 2 ≤ M := by
    have : L₀ ≤ max L₀ (3 * (D - 1) * (L₀ + 1)) := le_max_left _ _
    omega
  have hMpos : 0 < M := by omega
  have hrD : r ≤ D :=
    calc r = ∑ _j : Fin r, 1 := by simp
      _ ≤ ∑ j, dim j := Finset.sum_le_sum fun j _ => hdim j
      _ ≤ D := hsum
  -- Group MPV-phase-equivalent primitive sectors on the blocked alphabet `Fin p → Fin 2`.
  let cls := mpvPhaseClassData B
  have hphase : ∀ j q, ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ σ : Fin M → Fin p → Fin 2,
      mpv (B (cls.enum j q)) σ = ξ ^ M * mpv (B (cls.repr j)) σ := fun j q => by
    obtain ⟨ξ, hξ, h⟩ := cls.enum_phase j q
    exact ⟨ξ, hξ, h M hMpos⟩
  choose ξ _ hξ using hphase
  let γ : Fin cls.g → ℂ := fun j => ∑ q, coef (cls.enum j q) * ξ j q ^ M
  have hgrouped : ∀ σ : Fin M → Fin p → Fin 2,
      ∑ j, γ j * mpv (B (cls.repr j)) σ =
        c * wIndicator (M * p) (Kraus.blockConfigEquiv (Fin 2) M p σ) := fun σ => by
    rw [← hW σ, ← cls.regroup (fun k => coef k * mpv (B k) σ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [γ, hξ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hgr : cls.g ≤ r := by
    have h1 := cls.regroup (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    have h2 : ∑ j, cls.copies j = r := by exact_mod_cast h1
    calc cls.g = ∑ _j : Fin cls.g, 1 := by simp
      _ ≤ ∑ j, cls.copies j := Finset.sum_le_sum fun j _ => cls.copies_pos j
      _ = r := h2
  -- Retain only classes with nonzero grouped coefficient.
  let T : Finset (Fin cls.g) := Finset.univ.filter fun j => γ j ≠ 0
  let e : Fin T.card ≃ T := T.equivFin.symm
  let ι : Fin T.card → Fin cls.g := fun i => (e i : Fin cls.g)
  have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
  let r' : ℕ := T.card
  let dim' : Fin r' → ℕ := fun i => dim (cls.repr (ι i))
  let B' : (i : Fin r') → MPTensor (Fin p → Fin 2) (Fin (dim' i)) :=
    fun i => B (cls.repr (ι i))
  let γ' : Fin r' → ℂ := fun i => γ (ι i)
  have hγ' : ∀ i, γ' i ≠ 0 := fun i => (Finset.mem_filter.mp (e i).property).2
  have hr'D : r' ≤ D :=
    (Finset.card_le_univ T).trans (by simpa using hgr.trans hrD)
  have hW' : ∀ σ : Fin M → Fin p → Fin 2,
      ∑ i, γ' i * mpv (B' i) σ =
        c * wIndicator (M * p) (Kraus.blockConfigEquiv (Fin 2) M p σ) := fun σ => by
    rw [← hgrouped σ]
    have hfilt : ∑ j : Fin cls.g, γ j * mpv (B (cls.repr j)) σ =
        ∑ j ∈ T, γ j * mpv (B (cls.repr j)) σ := by
      rw [Finset.sum_filter_of_ne]
      intro j _ hj
      exact left_ne_zero_of_mul hj
    rw [hfilt, ← Finset.sum_coe_sort T]
    exact e.sum_comp (fun x : T => γ x * mpv (B (cls.repr x)) σ)
  set n₀ := max L₀ (3 * (r' - 1) * (L₀ + 1)) with hn₀
  have hn₀M : 2 * n₀ ≤ M := by
    have hle : n₀ ≤ max L₀ (3 * (D - 1) * (L₀ + 1)) := by
      rw [hn₀]
      gcongr
    omega
  have hSpan : ∀ n, n₀ ≤ n → WordTupleSpanTop B' n := fun n hn =>
    wordTupleSpanTop_of_isPeriodic_one B' (fun i => hdim _) (fun i => hper _)
      hL₀ (fun i => hC1 _) (cls.blocks_not_equiv.comp hι) hn
  -- Cut rank across the block bipartition `M = n₀ + R'`: `∑ i, dim' i ^ 2 ≤ 2`.
  have hsum_sq : ∑ i, dim' i ^ 2 ≤ 2 := by
    obtain ⟨R', hMR⟩ : ∃ R', M = n₀ + R' := ⟨M - n₀, by omega⟩
    have hW'' : ∀ σ : Fin (n₀ + R') → Fin p → Fin 2,
        ∑ i, γ' i * mpv (B' i) σ =
          c * wIndicator ((n₀ + R') * p) (Kraus.blockConfigEquiv (Fin 2) (n₀ + R') p σ) :=
      hMR ▸ hW'
    let u₁ : (Fin n₀ → Fin p → Fin 2) → ℂ :=
      fun σ => weightIndicator (n₀ * p) 1 (Kraus.blockConfigEquiv (Fin 2) n₀ p σ)
    let u₀ : (Fin n₀ → Fin p → Fin 2) → ℂ :=
      fun σ => weightIndicator (n₀ * p) 0 (Kraus.blockConfigEquiv (Fin 2) n₀ p σ)
    let V : Submodule ℂ ((Fin n₀ → Fin p → Fin 2) → ℂ) :=
      Submodule.span ℂ (Set.range ![u₁, u₀])
    have hVdim : Module.finrank ℂ V ≤ 2 := by
      have hcard := finrank_range_le_card (R := ℂ) ![u₁, u₀]
      rwa [Fintype.card_fin] at hcard
    refine le_trans (sum_sq_dim_le_finrank_of_forall_mem B' γ' hγ'
      (hSpan n₀ le_rfl) (hSpan R' (by omega)) V (fun τ => ?_)) hVdim
    have hfun : (fun σ : Fin n₀ → Fin p → Fin 2 =>
        ∑ i, γ' i * Matrix.trace (Kraus.evalWord (B' i) (List.ofFn σ) *
          Kraus.evalWord (B' i) (List.ofFn τ))) =
        (c * weightIndicator (R' * p) 0 (Kraus.blockConfigEquiv (Fin 2) R' p τ)) • u₁ +
        (c * weightIndicator (R' * p) 1 (Kraus.blockConfigEquiv (Fin 2) R' p τ)) • u₀ := by
      funext σ
      have hLHS : ∑ i, γ' i * Matrix.trace (Kraus.evalWord (B' i) (List.ofFn σ) *
          Kraus.evalWord (B' i) (List.ofFn τ)) =
          ∑ i, γ' i * mpv (B' i) (Fin.append σ τ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mpv_eq, coeff_eq, List.ofFn_fin_append, Kraus.evalWord_append]
      rw [hLHS, hW'' (Fin.append σ τ), wIndicator_blockConfigEquiv_append]
      simp only [u₁, u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  -- At most two blocks, each of size `1 × 1`.
  have hdim1 : ∀ i, dim' i = 1 := fun i => by
    have h1 := hdim (cls.repr (ι i))
    have h2 : dim' i ^ 2 ≤ 2 :=
      le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (dim' j ^ 2))
        (Finset.mem_univ i)) hsum_sq
    nlinarith
  have hr'2 : r' ≤ 2 := by simpa [hdim1] using hsum_sq
  have hM3 : r' = 2 → 3 ≤ M := fun h => by
    rw [h] at hn₀
    have : 6 ≤ n₀ := by rw [hn₀]; exact le_max_of_le_right (by omega)
    omega
  -- Restrict to the two blocked letters `a₀ = 0^p` and `a₁ = 1 0^{p-1}`.
  let a₀ : Fin p → Fin 2 := fun _ => 0
  let a₁ : Fin p → Fin 2 := excitedAt p ⟨0, hp⟩
  have ha₀ : (List.ofFn a₀).count (1 : Fin 2) = 0 := by
    simp [a₀, List.ofFn_const, List.count_replicate]
  have ha₁ : (List.ofFn a₁).count (1 : Fin 2) = 1 := count_one_excitedAt hp
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (γ' i) hMpos
  let idx : (i : Fin r') → Fin (dim' i) := fun i => ⟨0, hdim _⟩
  refine not_sum_pow_mul_pow_eq hr'2 hM2 hM3
    (fun i => z i * B' i a₀ (idx i) (idx i))
    (fun i => z i * B' i a₁ (idx i) (idx i)) hc (fun m _ _ hmM => ?_)
  let w : List (Fin p → Fin 2) := List.replicate m a₁ ++ List.replicate (M - m) a₀
  have hwlen : w.length = M := by simp [w]; omega
  let σ : Fin M → Fin p → Fin 2 := fun j => w[j.val]'(by omega)
  have hσ_ofFn : List.ofFn σ = w := by
    apply List.ext_getElem
    · simp [hwlen]
    · intro j hj _
      simp [σ]
  have hcount : (List.ofFn (Kraus.blockConfigEquiv (Fin 2) M p σ)).count (1 : Fin 2) = m := by
    rw [Kraus.ofFn_blockConfigEquiv, hσ_ofFn, count_flatMap_ofFn]
    simp [w, ha₀, ha₁, -List.count_ofFn]
  have key := hW' σ
  rw [wIndicator_apply, hcount] at key
  rw [show (if m = 1 then c else 0) = c * if m = 1 then 1 else 0 by split_ifs <;> simp, ← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Subsingleton (Fin (dim' i)) := Fin.subsingleton_iff_le_one.mpr (hdim1 i).le
  rw [mpv_eq, coeff_eq, hσ_ofFn]
  dsimp only [w]
  rw [Kraus.evalWord_append, Kraus.evalWord_replicate, Kraus.evalWord_replicate,
    trace_pow_mul_pow_of_subsingleton (idx i), mul_pow, mul_pow, ← hz i,
    show z i ^ M = z i ^ m * z i ^ (M - m) by rw [← pow_add, Nat.add_sub_cancel' hmM]]
  ring

/-! ### Unconditional all-length W-state bounds -/

/-- Unconditional single-length W-state bound at arbitrary positive length `N`.

For every positive length `N` and every translation-invariant tensor `A` of bond dimension
`D` whose periodic vector is a nonzero multiple of `W_N`,
`N < gcd N D! * B_D`, where `L_D = max 1 (D² + 2D - 3)` and
`B_D = 2 * max L_D (3 * (D - 1) * (L_D + 1))`.
No squarefreeness, primality, canonical-form, or injectivity hypothesis is required.

Source context: PGVWC07, arXiv:quant-ph/0608197, Theorem 5 and lines 2090–2097, 2182–2225;
arXiv:2011.12127, Appendix A, line 2362 (with Shitov's quadratic quantum Wielandt bound and
factorial blocking factor; see `docs/paper-gaps/rmp_w_state_ti_bound.tex`). -/
theorem lt_gcd_factorial_mul_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < N.gcd D.factorial *
      (2 * max (max 1 (D ^ 2 + 2 * D - 3))
        (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) := by
  obtain ⟨hp, hpN, -, r, dim, B, coef, hdim, hsum, hper, hC1, -, hblocked⟩ :=
    exists_primitive_blocks_of_mpv_eq_smul_wIndicator A hN hW
  have hM := lt_of_sum_mpv_eq_smul_wIndicator_blocked hp (by omega)
    B coef hdim hsum hper hC1 hc hblocked
  simpa only [Nat.mul_div_cancel' hpN] using Nat.mul_lt_mul_of_pos_left hM hp

/-- Unconditional factorial single-length bound for any periodic representation of a nonzero
multiple of `W_N` at arbitrary positive length `N`. -/
theorem lt_factorial_mul_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < D.factorial *
      (2 * max (max 1 (D ^ 2 + 2 * D - 3))
        (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) :=
  (lt_gcd_factorial_mul_of_mpv_eq_smul_wIndicator A hN hc hW).trans_le
    (Nat.mul_le_mul_right _ (Nat.gcd_le_right N (Nat.factorial_pos D)))

/-- Unconditional single-length bound for an exact periodic W-state representation
`IsPeriodicWState A N` at every positive length `N`. -/
theorem lt_factorial_mul_of_isPeriodicWState {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) (hW : IsPeriodicWState A N) :
    N < D.factorial *
      (2 * max (max 1 (D ^ 2 + 2 * D - 3))
        (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) :=
  lt_factorial_mul_of_mpv_eq_smul_wIndicator A hN one_ne_zero (fun σ => by simpa using hW σ)

/-- Unconditional growth of the single-length periodic W-state bond dimension: for every
bound `D₀`, there is a chain length `N₀` beyond which every periodic representation of `W_N`
(even with a tensor allowed to depend on `N`) has bond dimension strictly exceeding `D₀`.

Source context: arXiv:2011.12127, Appendix A, line 2362 (qualitative growth with `N`; the
quantitative `D = Ω(N^{1/3})` bound `N < 36 D³` for all `N > 0` is proved in
`WStatePolynomialBound`, resolving `docs/paper-gaps/rmp_w_state_ti_bound.tex`). -/
theorem exists_length_forall_bondDim_gt_of_isPeriodicWState (D₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ {N D : ℕ} (A : MPSTensor 2 D),
      N₀ ≤ N → IsPeriodicWState A N → D₀ < D := by
  let B := fun d : ℕ =>
    2 * max (max 1 (d ^ 2 + 2 * d - 3)) (3 * (d - 1) * (max 1 (d ^ 2 + 2 * d - 3) + 1))
  refine ⟨max 1 (D₀.factorial * B D₀), ?_⟩
  intro N D A hN hW
  by_contra hD
  push Not at hD
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hN)
  have hlt : N < D.factorial * B D := lt_factorial_mul_of_isPeriodicWState A hNpos hW
  have hL : max 1 (D ^ 2 + 2 * D - 3) ≤ max 1 (D₀ ^ 2 + 2 * D₀ - 3) :=
    max_le_max_left 1 (Nat.sub_le_sub_right
      (Nat.add_le_add (Nat.pow_le_pow_left hD 2) (Nat.mul_le_mul_left 2 hD)) 3)
  have hmono : D.factorial * B D ≤ D₀.factorial * B D₀ := by
    refine Nat.mul_le_mul (Nat.factorial_le hD) ?_
    dsimp only [B]
    gcongr
  have hge : D₀.factorial * B D₀ ≤ N := le_trans (le_max_right _ _) hN
  exact Nat.not_lt.mpr hge (hlt.trans_le hmono)

/-! ### Period-divisor reduction and polynomial `O(D^4)` prime-power bounds -/

private theorem exists_primitive_blocks_of_dvd_periods {D N b : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) (hb : 0 < b) (hbN : b ∣ N)
    (hper_dvd : ∀ m : ℕ, 0 < m → m ≤ D → m ∣ N → m ∣ b) :
    ∃ (r : ℕ) (dim : Fin r → ℕ)
      (B : (j : Fin r) → MPTensor (Fin b → Fin 2) (Fin (dim j))) (coef : Fin r → ℂ),
      (∀ j, 0 < dim j) ∧ (∑ j, dim j) ≤ D ∧
      (∀ j, IsPeriodic 1 (B j)) ∧
      (∀ j, Kraus.IsNBlkInjective (B j) (max 1 (D ^ 2 + 2 * D - 3))) ∧
      (∀ j, coef j ≠ 0) ∧
      ∀ σ : Fin (N / b) → Fin b → Fin 2,
        mpv (Kraus.block A b) σ = ∑ j, coef j * mpv (B j) σ := by
  classical
  let M := N / b
  have hMb : M * b = N := Nat.div_mul_cancel hbN
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hbN) hb
  obtain ⟨r, dim, μ, blocks, period, hper, hμ, hdim, hSame, hsum⟩ :=
    exists_periodic_blockDecomposition A
  have hdimD (k : Fin r) : dim k ≤ D :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (dim j)) (Finset.mem_univ k)).trans hsum
  have hperiodD (k : Fin r) : period k ≤ D :=
    (hper k).period_le_bondDim.trans (hdimD k)
  let S : Finset (Fin r) := Finset.univ.filter fun k => period k ∣ N
  let e : Fin S.card ≃ S := S.equivFin.symm
  let ι : Fin S.card → Fin r := fun k => (e k : Fin r)
  have hsurvives (k : Fin S.card) : period (ι k) ∣ N :=
    (Finset.mem_filter.mp (e k).property).2
  have hperiodb (k : Fin S.card) : period (ι k) ∣ b :=
    hper_dvd (period (ι k)) (hper (ι k)).period_pos (hperiodD (ι k)) (hsurvives k)
  let n : Fin S.card → ℕ := fun k => (period (ι k)).gcd b
  obtain ⟨sd, B, hsd, htotal, hperRaw, hblock⟩ :=
    exists_periodic_family_blockDecomposition
      (fun k => blocks (ι k)) (fun k => period (ι k)) (fun k => hper (ι k)) hb
  have hperB (k : Fin S.card) (a : Fin (n k)) : IsPeriodic 1 (B k a) := by
    have hperiod : period (ι k) / (period (ι k)).gcd b = 1 := by
      rw [Nat.gcd_eq_left_iff_dvd.mpr (hperiodb k),
        Nat.div_self ((hper (ι k)).period_pos)]
    exact hperiod ▸ hperRaw k a
  let f := (finSigmaFinEquiv (n := n)).symm
  have hselected : (∑ k, dim (ι k)) ≤ D := by
    calc (∑ k, dim (ι k)) = ∑ k ∈ S, dim k := by
          rw [← Finset.sum_coe_sort S]
          exact e.sum_comp (fun k : S => dim k)
      _ ≤ ∑ k, dim k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ D := hsum
  have htotalFlat : (∑ j, sd (f j).1 (f j).2) ≤ D := by
    calc (∑ j, sd (f j).1 (f j).2) = ∑ k, dim (ι k) := by
          rw [Equiv.sum_comp f (fun ka => sd ka.1 ka.2), Fintype.sum_sigma]
          exact Finset.sum_congr rfl (fun k _ => htotal k)
      _ ≤ D := hselected
  have hC1 (j : Fin (∑ k, n k)) :
      Kraus.IsNBlkInjective (B (f j).1 (f j).2) (max 1 (D ^ 2 + 2 * D - 3)) := by
    let original := B (f j).1 (f j).2
    let eC := (Fintype.equivFin (Fin b → Fin 2)).symm
    let C := Kraus.reindexPhysical eC original
    have hpos : 0 < sd (f j).1 (f j).2 := hsd _ _
    let : NeZero (sd (f j).1 (f j).2) := ⟨hpos.ne'⟩
    obtain ⟨hIrr, hTP, hPrim⟩ :=
      (IsPeriodic.one_iff_primitive C).mp ((hperB _ _).reindexPhysical eC)
    have hIrrMap := Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily C hIrr
    have hNorm := Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive C hTP hIrrMap hPrim
    have hd : sd (f j).1 (f j).2 ≤ D :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (sd (f j).1 (f j).2))
        (Finset.mem_univ j)).trans htotalFlat
    exact (isNBlkInjective_reindexPhysical_equiv eC original _).mp
      (isNBlkInjective_of_isNormal_of_bondDim_le_shitov C hNorm hd (le_max_right 1 _))
  have hblocked := sameMPV₂Pos_block_toTensorFromBlocks A μ blocks hSame b hb
  let γ : Fin r → ℂ := fun k => (μ k ^ b) ^ M
  have hdecomp (σ : Fin M → Fin b → Fin 2) :
      mpv (Kraus.block A b) σ = ∑ k, γ k * mpv (Kraus.block (blocks k) b) σ := by
    rw [hblocked M hM σ, mpv_toTensorFromBlocks_eq_sum]
    rfl
  have hzero (k : Fin r) (hk : ¬period k ∣ N) (σ : Fin M → Fin b → Fin 2) :
      mpv (Kraus.block (blocks k) b) σ = 0 := by
    rw [mpv_block_eq_mpv_blockConfig]
    exact pgvwc07_stateVector_eq_zero_of_not_dvd (blocks k) (hper k)
      (by simpa only [hMb] using hk) _
  have hsumS (σ : Fin M → Fin b → Fin 2) :
      mpv (Kraus.block A b) σ = ∑ k ∈ S, γ k * mpv (Kraus.block (blocks k) b) σ := by
    rw [hdecomp, Finset.sum_filter_of_ne]
    intro k _ hk
    by_contra hn
    exact right_ne_zero_of_mul hk (hzero k hn σ)
  have hsumSelected (σ : Fin M → Fin b → Fin 2) :
      mpv (Kraus.block A b) σ = ∑ k : Fin S.card,
        γ (ι k) * mpv (Kraus.block (blocks (ι k)) b) σ := by
    rw [hsumS, ← Finset.sum_coe_sort S]
    exact (e.sum_comp (fun k : S => γ k * mpv (Kraus.block (blocks k) b) σ)).symm
  have hflat := sameMPV₂_toTensorFromBlocks_refinement (fun k => μ (ι k) ^ b)
    (fun k => Kraus.block (blocks (ι k)) b) n sd B hblock
  refine ⟨∑ k, n k, (fun j => sd (f j).1 (f j).2), (fun j => B (f j).1 (f j).2),
    (fun j => γ (ι (f j).1)), (fun j => hsd _ _), htotalFlat,
    (fun j => hperB _ _), hC1, (fun j => pow_ne_zero _ (pow_ne_zero _ (hμ _).ne')), ?_⟩
  intro σ
  calc
    mpv (Kraus.block A b) σ =
        mpv (toTensorFromBlocks (fun k => μ (ι k) ^ b)
          (fun k => Kraus.block (blocks (ι k)) b)) σ := by
      rw [mpv_toTensorFromBlocks_eq_sum]
      exact hsumSelected σ
    _ = _ := by
      rw [hflat M σ, mpv_toTensorFromBlocks_eq_sum]
      rfl

/-- General blocking-divisor W-state bound: if `b > 0` divides `N` and every integer
`1 ≤ m ≤ D` dividing `N` also divides `b`, then any periodic W-state representation of bond
dimension `D` at length `N` satisfies `N < b * B_D`.

Blocking by `b` splits every surviving periodic block into primitive sectors of common
injectivity length `max 1 (D² + 2D - 3)` via Shitov's quadratic quantum Wielandt bound,
after which `lt_of_sum_mpv_eq_smul_wIndicator_blocked` bounds the quotient `N / b`. -/
theorem lt_mul_of_mpv_eq_smul_wIndicator_of_dvd_periods {D N b : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) (hb : 0 < b) (hbN : b ∣ N)
    (hper_dvd : ∀ m : ℕ, 0 < m → m ≤ D → m ∣ N → m ∣ b)
    {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < b * (2 * max (max 1 (D ^ 2 + 2 * D - 3))
      (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) := by
  obtain ⟨r, dim, B, coef, hdim, hsum, hper, hC1, -, hdecomp⟩ :=
    exists_primitive_blocks_of_dvd_periods A hN hb hbN hper_dvd
  have hMb : N / b * b = N := Nat.div_mul_cancel hbN
  have hWflat : ∀ σ : Cfg 2 (N / b * b), mpv A σ = c * wIndicator (N / b * b) σ :=
    hMb.symm ▸ hW
  have hblocked : ∀ σ : Fin (N / b) → Fin b → Fin 2,
      (∑ j, coef j * mpv (B j) σ) =
        c * wIndicator (N / b * b) (Kraus.blockConfigEquiv (Fin 2) (N / b) b σ) := by
    intro σ
    rw [← hdecomp σ, mpv_block_eq_mpv_blockConfig]
    exact hWflat (Kraus.blockConfigEquiv (Fin 2) (N / b) b σ)
  have hM := lt_of_sum_mpv_eq_smul_wIndicator_blocked hb (by omega)
    B coef hdim hsum hper hC1 hc hblocked
  simpa only [Nat.mul_div_cancel' hbN] using Nat.mul_lt_mul_of_pos_left hM hb

/-- Unconditional single-length bound with the least common multiple of all small divisors
of `N`: `N < lcm {m ∈ [1, D] | m ∣ N} * B_D`.

Since every divisor `m ∈ [1, D]` of `N` divides `gcd N D!`, this strictly sharpens the
`gcd N D!` bound whenever `N` has repeated small prime factors or composite small divisors. -/
theorem lt_lcm_divisors_mul_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < ((Finset.Icc 1 D).filter (· ∣ N)).lcm id *
      (2 * max (max 1 (D ^ 2 + 2 * D - 3))
        (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) := by
  let S : Finset ℕ := (Finset.Icc 1 D).filter (· ∣ N)
  have hbpos : 0 < S.lcm id := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    obtain ⟨m, hmS, hm0⟩ := Finset.lcm_eq_zero_iff.mp h0
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
    dsimp only [id] at hm0
    omega
  have hbN : S.lcm id ∣ N :=
    Finset.lcm_dvd fun m hm => (Finset.mem_filter.mp hm).2
  refine lt_mul_of_mpv_eq_smul_wIndicator_of_dvd_periods A hN hbpos hbN ?_ hc hW
  intro m hmpos hmD hmN
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, hmD⟩, hmN⟩)

/-- Polynomial `O(D^4)` (`D = Ω(N^{1/4})`) single-length W-state bound at prime-power
length `N = p^e`.

Every surviving period dividing `p^e` is a power of `p` at most `D`, so all surviving
periods divide the largest power `p^t ≤ D` dividing `p^e`. Blocking by `b = p^t ≤ D`
yields `p^e < p^t * B_D ≤ D * B_D = O(D^4)`, avoiding the factorial blocking factor. -/
theorem lt_mul_of_mpv_eq_smul_wIndicator_of_prime_pow {D p e : ℕ}
    (A : MPSTensor 2 D) (hp : p.Prime) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 (p ^ e), mpv A σ = c * wIndicator (p ^ e) σ) :
    p ^ e < D * (2 * max (max 1 (D ^ 2 + 2 * D - 3))
      (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) := by
  have hN : 0 < p ^ e := pow_pos hp.pos e
  have hD : 0 < D := bondDim_pos_of_mpv_eq_smul_wIndicator A hN hc hW
  let S : Finset ℕ := (Finset.range (e + 1)).filter fun k => p ^ k ≤ D
  have h0S : 0 ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ e), by simpa using Nat.succ_le_of_lt hD⟩
  let t : ℕ := S.max' ⟨0, h0S⟩
  have htS : t ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hte : t ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp htS).1)
  have hptD : p ^ t ≤ D := (Finset.mem_filter.mp htS).2
  have hlt := lt_mul_of_mpv_eq_smul_wIndicator_of_dvd_periods A hN (pow_pos hp.pos t)
    (pow_dvd_pow p hte) ?_ hc hW
  · exact hlt.trans_le (Nat.mul_le_mul_right _ hptD)
  · intro m _ hmD hmN
    obtain ⟨a, hae, rfl⟩ := (Nat.dvd_prime_pow hp).mp hmN
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmD⟩
    exact pow_dvd_pow p (Finset.le_max' S a haS)

/-- Polynomial `O(D^4)` bound on every prime-power divisor `p^e ∣ N` of an arbitrary
represented W-state length `N > 0`.

Isometric W-block compression (`exists_wBlockCompression_of_dvd`) produces a bond-dimension
`D` periodic W representation at length `p^e`, to which
`lt_mul_of_mpv_eq_smul_wIndicator_of_prime_pow` applies. -/
theorem prime_pow_divisor_lt_of_mpv_eq_smul_wIndicator {D N p e : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ)
    (hp : p.Prime) (hpe : p ^ e ∣ N) :
    p ^ e < D * (2 * max (max 1 (D ^ 2 + 2 * D - 3))
      (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1))) := by
  obtain ⟨B, c', hc', hB⟩ := exists_wBlockCompression_of_dvd A hN hc hW hpe
  exact lt_mul_of_mpv_eq_smul_wIndicator_of_prime_pow B hp hc' hB

end MPSTensor
