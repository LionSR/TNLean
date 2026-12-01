/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.WStatePeriodic
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.PGVWC07CutRank
import QICLean.Kraus.Wielandt.QuantumWielandt
import TNLean.MPS.CanonicalForm.BNTPresentation.PrimeLengthNormalBlocks
import TNLean.MPS.Transfer.Primitivity.ShitovBounds

/-!
# W state: the single-length bound from a canonical form with condition C1

**Source.** Pérez-García, Verstraete, Wolf, Cirac 2007 (arXiv:quant-ph/0608197), Appendix
"An open problem", subsection "W state", Corollary and proof,
`Papers/quant-ph_0608197/MPSarchive.tex` lines 2182–2225: if `W_N` is the periodic vector of
`D × D` matrices then, assuming Conjecture 2 (condition C1 by blocks with `L₀ = O(D²)`),
`D = Ω(N^{1/3})`. The proof cuts the chain into two pieces, each of at least
`3(b-1)(L₀+1)` sites, shows that the reduced state of one piece has rank at least
`∑_j D_j²`, uses that this rank is `2` for `W_N`, and excludes two blocks of size `1 × 1`;
hence `N/2 ≤ 3(b-1)(L₀+1)`.
Review: arXiv:2011.12127, Appendix A, "The W state", `Papers/2011.12127/TN-Review-main.tex`
line 2362, which cites this bound with the Wielandt index of Michałek and Shitov in the form
`D³ log D = Ω(N)`.

**Formalized here.** The inequality `N/2 ≤ 3(b-1)(L₀+1)` of the proof, for a periodic
tensor in the translation-invariant canonical form of PGVWC07 whose blocks satisfy condition
C1 at a common length `L₀`, and more generally for a sum `∑_j c_j |φ_{A^j}⟩` of block states
with nonzero coefficients, and for every nonzero multiple of `W_N`; with the threshold
`max(L₀, 3(b-1)(L₀+1))` described below. When the first matrix `A^j_0` of every block is
invertible, the source's `L₀ = D²` (lines 2115–2118, through Wolf's Theorem 6.9(2)) turns this
into `N < 2 max(D²+1, 3(D-1)(D²+2))`, the source's `D = Ω(N^{1/3})` for such blocks. For
arbitrary primitive blocks, Shitov's quadratic quantum Wielandt bound
(`TNLean.MPS.Transfer.Primitivity.ShitovBounds`, `L₀ = max 1 (D² + 2D - 3)`) gives
`N < 2 max(L₀, 3(D-1)(L₀+1))`, achieving `D = Ω(N^{1/3})` without Conjecture 2 or invertible
letters (strictly sharper than the review's `D³ log D = Ω(N)`).
Two project refinements retain the canonical-block hypotheses. Unequal cut lengths improve
`N < 2 * F` to `N < max (L₀ + F) (12 * (b - 1))`, where
`F = max L₀ (3 * (b - 1) * (L₀ + 1))`. The cubic estimate also holds when each
one-letter span contains an element with a nonzero eigenvalue, by Wolf, Theorem 6.9(3);
no invertible letter is needed for that variant.

Along the way: the reduced state of `W_N` across any cut has rank at most `2`, and a sum of at
most two translation-invariant product states is not a multiple of `W_N` for `N ≥ 3`.

**Scope restriction (canonical form and divisor-free lengths):** for the `PGVWC07CanonicalFormData`
results, the canonical form, condition C1 / primitivity, and pairwise distinctness of the blocks
are hypotheses. The reduction of an arbitrary `D × D` tensor to this situation is formalized below
for every length `N ≥ 2` with no divisor between `2` and `D` (including every prime length),
achieving `D = Ω(N^{1/3})` unconditionally via Shitov's quadratic quantum Wielandt bound.
Distinctness is taken in the form used by the direct-sum lemma, no two blocks related by a
gauge and a phase: the source's pairwise different block states (lines 1329–1330) read as
pairwise nonproportional, as recorded in `docs/paper-gaps/pgvwc07_direct_sum_input.tex`.
The all-length unconditional bound for arbitrary smooth composite lengths with small divisors
currently achieves `D = Ω(N^{1/5})` in `WStatePolynomialBound`; closing the remaining exponent
gap from `O(D⁵)` to `O(D³)` / `O(D³ log D)` at arbitrary composite lengths remains open.
Documented in `docs/paper-gaps/rmp_w_state_ti_bound.tex`.

**Local fix (single-block threshold):** for one block the printed inequality
`N/2 ≤ 3(b-1)(L₀+1)` reads `N ≤ 0`, which fails for `W_1 = |1⟩`, a product state; the proof
needs both pieces to have at least `L₀` sites to apply condition C1. The bound proved is
`N < 2 max(L₀, 3(b-1)(L₀+1))`. Documented in `docs/paper-gaps/rmp_w_state_ti_bound.tex`.

## Main definitions

* `weightIndicator N m` — the indicator of the configurations of `N` sites with `m`
  excitations.

## Main results

* `wIndicator_append` — the W amplitude of a concatenation splits as
  `u₁(σ)u₀(τ) + u₀(σ)u₁(τ)`.
* `finrank_span_wIndicator_append_le_two` — the reduced state of `W_N` across any cut has
  rank at most `2`.
* `not_sum_pow_mul_pow_eq` — at most two geometric amplitudes do not give a multiple of
  `W_N` on the words `1^m 0^{N-m}`, `m = 1, 2, 3` (two product states need `N ≥ 3`).
* `lt_of_sum_mpv_eq_smul_wIndicator` — the bound `N < 2 max(L₀, 3(b-1)(L₀+1))` for a sum
  of block states with arbitrary nonzero coefficients.
* `PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator` — the bound
  `N < 2 max(L₀, 3(b-1)(L₀+1))` for a canonical form.
* `PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator_of_isUnit` — with `A^j_0`
  invertible in every block, `N < 2 max(D²+1, 3(D-1)(D²+2))`.
* `PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator_of_isPrimitive` — with primitive
  blocks and Shitov's quadratic quantum Wielandt bound (`L₀ = max 1 (D² + 2D - 3)`),
  `N < 2 max(L₀, 3(D-1)(L₀+1))`, i.e., `D = Ω(N^{1/3})`.
* `MPSTensor.lt_of_mpv_eq_smul_wIndicator_of_no_small_divisor`,
  `MPSTensor.lt_of_mpv_eq_smul_wIndicator_of_prime`: unconditional cubic (`D = Ω(N^{1/3})`)
  W-state bounds at lengths without small divisors and at prime lengths.

## References

- [arXiv:quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197) -- Pérez-García,
  Verstraete, Wolf, Cirac, *Matrix Product State Representations*
- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- Cirac, Pérez-García, Schuch,
  Verstraete, *Matrix product states and projected entangled pair states: Concepts,
  symmetries, theorems*
- Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete,
  Wolf and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

section WStateCanonicalBound

/-! ### The W amplitude across a cut -/

/-- The indicator of the configurations of `N` sites with exactly `m` excitations; the W
amplitude is `weightIndicator N 1`. -/
def weightIndicator (N m : ℕ) : Cfg 2 N → ℂ :=
  fun σ => if (List.ofFn σ).count 1 = m then 1 else 0

/-- Source: arXiv:quant-ph/0608197, line 2208 (the decomposition behind "in the case of
`|W_N⟩` this rank is 2"). Cutting `N = R + R'` sites, the W amplitude of `σ τ` is
`u₁(σ)u₀(τ) + u₀(σ)u₁(τ)`, where `u_m` indicates `m` excitations. -/
theorem wIndicator_append {R R' : ℕ} (σ : Cfg 2 R) (τ : Cfg 2 R') :
    wIndicator (R + R') (Fin.append σ τ) =
      weightIndicator R 1 σ * weightIndicator R' 0 τ +
        weightIndicator R 0 σ * weightIndicator R' 1 τ := by
  simp only [wIndicator_apply, weightIndicator, List.ofFn_fin_append, List.count_append]
  rcases (List.ofFn σ).count 1 with _ | _ | a <;> rcases (List.ofFn τ).count 1 with _ | _ | b <;>
    simp
  omega

/-- Source: arXiv:quant-ph/0608197, line 2208 ("in the case of `|W_N⟩`, this rank is 2"). For
every configuration `τ` of the last `R'` sites, the amplitude `σ ↦ W(σ τ)` lies in the span of
the two indicators `u₁` and `u₀` on the first `R` sites; this span has dimension at most `2`. -/
theorem wIndicator_append_mem_span {R R' : ℕ} (τ : Cfg 2 R') :
    (fun σ : Cfg 2 R => wIndicator (R + R') (Fin.append σ τ)) ∈
      Submodule.span ℂ (Set.range ![weightIndicator R 1, weightIndicator R 0]) := by
  have : (fun σ : Cfg 2 R => wIndicator (R + R') (Fin.append σ τ)) =
      weightIndicator R' 0 τ • weightIndicator R 1 +
        weightIndicator R' 1 τ • weightIndicator R 0 := by
    funext σ
    rw [wIndicator_append]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The span of the two indicators `u₁`, `u₀` has dimension at most `2`. -/
theorem finrank_span_wIndicator_append_le_two (R : ℕ) :
    Module.finrank ℂ
      (Submodule.span ℂ (Set.range ![weightIndicator R 1, weightIndicator R 0])) ≤ 2 := by
  have := finrank_range_le_card (R := ℂ) ![weightIndicator R 1, weightIndicator R 0]
  rw [Fintype.card_fin] at this
  exact this

/-! ### At most two product states -/

/-- Project result, completing the step "It is trivial now to see that this is impossible"
of arXiv:quant-ph/0608197, lines 2208–2210. Let `x_k, y_k` (`k < r ≤ 2`) be complex numbers,
the weighted one-site amplitudes of at most two `1 × 1` blocks. The amplitude of the word
`1^m 0^{N-m}` is then `∑_k y_k^m x_k^{N-m}`; these amplitudes do not agree with `c W_N`,
`c ≠ 0`, for `m = 1, 2, 3`, as soon as `N ≥ 2`, and `N ≥ 3` when there are two blocks.

The restriction `N ≥ 3` for two blocks is necessary:
`W_2 = ((|0⟩+|1⟩)^{⊗2} - (|0⟩-|1⟩)^{⊗2})/2` is a sum of two translation-invariant
product states. -/
theorem not_sum_pow_mul_pow_eq {r : ℕ} (hr : r ≤ 2) {N : ℕ} (hN : 2 ≤ N)
    (hN₃ : r = 2 → 3 ≤ N) (x y : Fin r → ℂ) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ m, 1 ≤ m → m ≤ 3 → m ≤ N →
      ∑ k, y k ^ m * x k ^ (N - m) = if m = 1 then c else 0) : False := by
  interval_cases r
  · have h1 := h 1 le_rfl (by norm_num) (by omega)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, ite_true] at h1
    exact hc h1.symm
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have h1 := h 1 le_rfl (by norm_num) (by omega)
    have h2 := h 2 (by norm_num) (by norm_num) (by omega)
    simp only [Fin.sum_univ_one, ite_true, OfNat.ofNat_ne_one, ite_false,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h1 h2
    have hy : c * y 0 = 0 := by linear_combination (-y 0) * h1 + x 0 * h2
    rcases mul_eq_zero.mp hy with hc0 | hy0
    · exact hc hc0
    · rw [hy0] at h1; simp at h1; exact hc h1.symm
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by have := hN₃ rfl; omega⟩
    have h1 := h 1 le_rfl (by norm_num) (by omega)
    have h2 := h 2 (by norm_num) (by norm_num) (by omega)
    have h3 := h 3 (by norm_num) le_rfl (by omega)
    simp only [Fin.sum_univ_two, ite_true, OfNat.ofNat_ne_one, ite_false,
      show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega] at h1 h2 h3
    -- The two geometric sequences are annihilated by `(x₀ S - y₀)(x₁ S - y₁)`.
    have hyy : c * (y 0 * y 1) = 0 := by
      linear_combination -(y 0 * y 1) * h1 + (x 0 * y 1 + x 1 * y 0) * h2 - (x 0 * x 1) * h3
    rcases mul_eq_zero.mp hyy with hc0 | hyy
    · exact hc hc0
    rcases mul_eq_zero.mp hyy with hy | hy
    · rw [hy] at h1 h2
      have : c * y 1 = 0 := by linear_combination (-y 1) * h1 + x 1 * h2
      rcases mul_eq_zero.mp this with hc0 | hy1
      · exact hc hc0
      · rw [hy1] at h1; simp at h1; exact hc h1.symm
    · rw [hy] at h1 h2
      have : c * y 0 = 0 := by linear_combination (-y 0) * h1 + x 0 * h2
      rcases mul_eq_zero.mp this with hc0 | hy0
      · exact hc hc0
      · rw [hy0] at h1; simp at h1; exact hc h1.symm

/-! ### The bound -/

/-- On a one-dimensional index type, the trace of `M^p M'^q` is the product of the powers of
the single entries. -/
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

/-- Project result, extending the source proof: arXiv:quant-ph/0608197, Corollary in the
subsection "W state" and its proof, `Papers/quant-ph_0608197/MPSarchive.tex`
lines 2196–2225, in the conditional form the proof establishes, "Therefore
`N/2 ≤ 3(b-1)(L₀+1)`". The source argues for the canonical-form weights `λ_j^N`
(lines 1320–1327); the statement here allows arbitrary nonzero coefficients `c_j`, a
project generalization of the same argument, used by the prime-length reduction after
regrouping blocks.

Let `A^1, …, A^b` be blocks of positive size satisfying conditions 1–3 of the canonical form
(unital, with a positive definite fixed point of the dual map, irreducible) and condition C1 at
a common length `L₀ > 0`, with no two blocks related by a gauge and a phase. If
`∑_j c_j |φ_{A^j}⟩ = c W_N` on `N` sites for nonzero `c_j` and `c`, then
`N < 2 max(L₀, 3(b-1)(L₀+1))`.

The proof follows the source: cut the chain into pieces of at least
`max(L₀, 3(b-1)(L₀+1))` sites; by condition C1 and the direct-sum lemma the reduced state of
the first piece has rank at least `∑_j D_j²`; the W state has rank at most `2` across the cut,
so there are at most two blocks, all of size `1 × 1`; and at most two translation-invariant
product states do not give `c W_N`.

The scope restriction and the local fix stated in the module docstring apply: condition C1 at
`L₀` is a hypothesis, the distinctness hypothesis is stricter than the source's pairwise
different block states, and the threshold contains `L₀` for a single block. -/
theorem lt_of_sum_mpv_eq_smul_wIndicator {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor 2 (dim k)) (hdim : ∀ k, 0 < dim k)
    (hUnital : ∀ k, ∑ i, B k i * (B k i)ᴴ = 1)
    (hDual : ∀ k, ∃ Λ : Matrix (Fin (dim k)) (Fin (dim k)) ℂ, Λ.PosDef ∧
      Kraus.transferMap (ι := Fin 2) (n := Fin (dim k)) (fun a => (B k a)ᴴ) Λ = Λ)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (B k))
    {L₀ : ℕ} (hL₀ : 0 < L₀) (hC1 : ∀ k, Kraus.IsNBlkInjective (B k) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) B)
    (coef : Fin r → ℂ) (hcoef : ∀ k, coef k ≠ 0)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, ∑ k, coef k * mpv (B k) σ = c * wIndicator N σ) :
    N < 2 * max L₀ (3 * (r - 1) * (L₀ + 1)) := by
  classical
  by_contra hN
  push Not at hN
  set n₀ := max L₀ (3 * (r - 1) * (L₀ + 1)) with hn₀
  have hLn : L₀ ≤ n₀ := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  have hSpan : ∀ n, n₀ ≤ n → WordTupleSpanTop B n := fun n hn =>
    wordTupleSpanTop_of_ge_of_isNBlkInjective B hdim hUnital hDual hIrr hL₀ hC1 hDistinct hn
  -- Word-level form of the hypothesis.
  have hWord : ∀ w : List (Fin 2), w.length = N →
      ∑ k, coef k * Matrix.trace (Kraus.evalWord (B k) w) =
        c * if w.count 1 = 1 then 1 else 0 := by
    intro w hw
    subst hw
    simpa [List.ofFn_getElem] using hW (fun i => w[i])
  -- Cut rank: `∑_k D_k² ≤ 2`.
  have hsum : ∑ k, dim k ^ 2 ≤ 2 := by
    obtain ⟨R', rfl⟩ : ∃ R', N = n₀ + R' := ⟨N - n₀, by omega⟩
    refine le_trans (sum_sq_dim_le_finrank_of_forall_mem B coef hcoef (hSpan _ le_rfl)
      (hSpan R' (by omega))
      (Submodule.span ℂ (Set.range ![weightIndicator n₀ 1, weightIndicator n₀ 0]))
      (fun τ => ?_)) (finrank_span_wIndicator_append_le_two n₀)
    have hfun : (fun σ : Cfg 2 n₀ => ∑ k, coef k *
        Matrix.trace (Kraus.evalWord (B k) (List.ofFn σ) *
          Kraus.evalWord (B k) (List.ofFn τ))) =
        c • fun σ : Cfg 2 n₀ => wIndicator (n₀ + R') (Fin.append σ τ) := by
      funext σ
      rw [Pi.smul_apply, smul_eq_mul, ← hW]
      simp [List.ofFn_fin_append, Kraus.evalWord_append]
    rw [hfun]
    exact Submodule.smul_mem _ _ (wIndicator_append_mem_span τ)
  -- Hence at most two blocks, each of size `1 × 1`.
  have hdim1 : ∀ k, dim k = 1 := fun k => by
    have h1 := hdim k
    have h2 : dim k ^ 2 ≤ 2 :=
      le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (dim j ^ 2))
        (Finset.mem_univ k)) hsum
    nlinarith
  have hr : r ≤ 2 := by
    simpa [hdim1] using hsum
  have hN3 : r = 2 → 3 ≤ N := fun hr2 => by
    rw [hr2] at hn₀
    have : 6 ≤ n₀ := by rw [hn₀]; exact le_max_of_le_right (by omega)
    omega
  -- The amplitudes of the words `1^m 0^{N-m}`, with `z_k^N = c_k`.
  choose z hz using fun k => IsAlgClosed.exists_pow_nat_eq (coef k) (show 0 < N by omega)
  let i : (k : Fin r) → Fin (dim k) := fun k => ⟨0, hdim k⟩
  refine not_sum_pow_mul_pow_eq hr hN2 hN3
    (fun k => z k * B k 0 (i k) (i k))
    (fun k => z k * B k 1 (i k) (i k)) hc (fun m _ _ hmN => ?_)
  have hlen : (List.replicate m (1 : Fin 2) ++ List.replicate (N - m) 0).length = N := by
    simp; omega
  have hcount : (List.replicate m (1 : Fin 2) ++ List.replicate (N - m) 0).count 1 = m := by
    simp [List.count_replicate]
  have key := hWord _ hlen
  rw [hcount] at key
  rw [show (if m = 1 then c else 0) = c * if m = 1 then 1 else 0 by split_ifs <;> simp, ← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Subsingleton (Fin (dim k)) := Fin.subsingleton_iff_le_one.mpr (hdim1 k).le
  rw [Kraus.evalWord_append, Kraus.evalWord_replicate, Kraus.evalWord_replicate,
    trace_pow_mul_pow_of_subsingleton (i k), mul_pow, mul_pow, ← hz k,
    show z k ^ N = z k ^ m * z k ^ (N - m) by rw [← pow_add, Nat.add_sub_cancel' hmN]]
  ring

/-- Source: arXiv:quant-ph/0608197, Corollary in the subsection "W state" and its proof,
`Papers/quant-ph_0608197/MPSarchive.tex` lines 2182–2222, in the conditional form the proof
establishes: "Therefore `N/2 ≤ 3(b-1)(L₀+1)`".

Let `A` be a periodic tensor in the translation-invariant canonical form of PGVWC07 with `b`
blocks, each satisfying condition C1 at a common length `L₀ > 0`, with no two blocks related
by a gauge and a phase. If the periodic vector of `A` on `N` sites is `c W_N` for some `c ≠ 0`, then
`N < 2 max(L₀, 3(b-1)(L₀+1))`. This is `lt_of_sum_mpv_eq_smul_wIndicator` with the
coefficients `λ_j^N` of the canonical form.

The scope restriction and the local fix stated in the module docstring apply: the canonical
form with condition C1 at `L₀` is a hypothesis, the distinctness hypothesis is the source's
pairwise different block states read as pairwise nonproportional, and the threshold contains
`L₀` for a single block. -/
theorem PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator {D : ℕ} {A : MPSTensor 2 D}
    (h : PGVWC07CanonicalFormData A) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hC1 : ∀ k, Kraus.IsNBlkInjective (h.blocks k) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) h.blocks)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * max L₀ (3 * (h.r - 1) * (L₀ + 1)) :=
  lt_of_sum_mpv_eq_smul_wIndicator h.blocks h.dim_pos h.unital h.dualFixedPoint_transferMap
    h.isIrreducibleFamily_blocks hL₀ hC1 hDistinct (fun k => (h.weight k : ℂ) ^ N)
    (fun k => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h.weight_pos k).ne')) hc
    (fun σ => by rw [← hW, h.mpv_eq_sum])

/-- The block count and block sizes of a canonical form of bond dimension `D` are at most
`D`. -/
private theorem PGVWC07CanonicalFormData.r_le_and_dim_le {d D : ℕ} {A : MPSTensor d D}
    (h : PGVWC07CanonicalFormData A) : h.r ≤ D ∧ ∀ k, h.dim k ≤ D := by
  classical
  have hcard : ∑ k, h.dim k = D := by
    simpa [Fintype.card_sigma] using Fintype.card_congr h.index
  refine ⟨?_, fun k => ?_⟩
  · calc h.r = ∑ _k : Fin h.r, 1 := by simp
      _ ≤ ∑ k, h.dim k := Finset.sum_le_sum fun k _ => h.dim_pos k
      _ = D := hcard
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (h.dim j)) (Finset.mem_univ k)).trans
      hcard.le

/-- Project result: an explicit cubic single-length bound in terms of the bond dimension,
replacing the source's Conjecture 2 (`L₀ = O(D²)`, arXiv:quant-ph/0608197, lines 2109–2111) by
Shitov's quadratic quantum Wielandt bound `L₀ = max 1 (D² + 2D - 3)`
(Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6). Assume that `A` is a periodic
tensor of bond dimension `D` in the canonical form of PGVWC07 with pairwise distinct blocks
(in the stricter sense of `PGVWC07CanonicalFormData.wordTupleSpanTop_of_ge`), and that the dual
channel `X ↦ ∑_i A^{j†}_i X A^j_i` of every block is primitive, that is, has no peripheral
eigenvalue other than `1`. If the periodic vector of `A` on `N` sites is `c W_N`, `c ≠ 0`, then
`N < 2 max(L₀, 3(D-1)(L₀+1))` with `L₀ = max 1 (D² + 2D - 3)`, so `D = Ω(N^{1/3})`, strictly
sharper than the review's `D³ log D = Ω(N)`. Irreducibility of the dual channel, which primitivity
uses to yield normality, follows from the canonical form
(`PGVWC07CanonicalFormData.isIrreducibleMap_mapLM_blocks_conjTranspose`).

Primitivity of the blocks remains a hypothesis (the source removes peripheral eigenvalues by
blocking, lines 2092–2096). -/
theorem PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator_of_isPrimitive {D : ℕ}
    {A : MPSTensor 2 D} (h : PGVWC07CanonicalFormData A)
    (hPrim : ∀ k, IsPrimitive (Kraus.mapLM fun i => (h.blocks k i)ᴴ))
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) h.blocks)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * max (max 1 (D ^ 2 + 2 * D - 3))
      (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1)) := by
  classical
  obtain ⟨hrD, hdimD⟩ := h.r_le_and_dim_le
  have hC1 : ∀ k, Kraus.IsNBlkInjective (h.blocks k) (max 1 (D ^ 2 + 2 * D - 3)) := by
    intro k
    have : NeZero (h.dim k) := ⟨(h.dim_pos k).ne'⟩
    have hTP : Kraus.IsTP fun i => (h.blocks k i)ᴴ := by
      simpa [Kraus.IsTP, Matrix.conjTranspose_conjTranspose] using h.unital k
    have hIrr := h.isIrreducibleMap_mapLM_blocks_conjTranspose k
    have hNorm := Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive _ hTP hIrr (hPrim k)
    exact Kraus.isNBlkInjective_of_isNBlkInjective_conjTranspose
      (isNBlkInjective_of_isNormal_of_bondDim_le_shitov _ hNorm (hdimD k) (le_max_right 1 _))
  refine (h.lt_of_mpv_eq_smul_wIndicator (by omega) hC1 hDistinct hc hW).trans_le ?_
  gcongr

/-- Project result: the source's `D = Ω(N^{1/3})` when the first matrix of every block is
invertible. The source proves that condition C1 then holds at `L₀ = D²`
(arXiv:quant-ph/0608197, Proposition in Appendix "An open problem", lines 2115–2118); the
formal counterpart used here is Wolf, Theorem 6.9(2): for a trace-preserving family with
eventually full word span and an invertible element among its letters, the words of length
`D_j² - k + 1` span the full matrix algebra. Assume that `A` is a periodic tensor of bond
dimension `D` in the canonical form of PGVWC07 whose blocks satisfy condition C1 at some
positive length (lines 1314–1323), with pairwise distinct blocks (in the stricter sense of
`PGVWC07CanonicalFormData.wordTupleSpanTop_of_ge`), and with `A^j_0` invertible for every
block. If the periodic vector of `A` on `N` sites is `c W_N`, `c ≠ 0`, then
`N < 2 max(D²+1, 3(D-1)(D²+2))`, so `D = Ω(N^{1/3})`. -/
theorem PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator_of_isUnit {D : ℕ}
    {A : MPSTensor 2 D} (h : PGVWC07CanonicalFormData A)
    (hC1 : ∀ k, ∃ L, 0 < L ∧ Kraus.IsNBlkInjective (h.blocks k) L)
    (hA0 : ∀ k, IsUnit (h.blocks k 0))
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) h.blocks)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * max (D ^ 2 + 1) (3 * (D - 1) * (D ^ 2 + 2)) := by
  classical
  obtain ⟨hrD, hdimD⟩ := h.r_le_and_dim_le
  have hC1' : ∀ k, Kraus.IsNBlkInjective (h.blocks k) (D ^ 2 + 1) := by
    intro k
    obtain ⟨L, hL, hinj⟩ := hC1 k
    have hTP : Kraus.IsTP fun i => (h.blocks k i)ᴴ := by
      simpa [Kraus.IsTP, Matrix.conjTranspose_conjTranspose] using h.unital k
    have hinj' : Kraus.IsNBlkInjective (fun i => (h.blocks k i)ᴴ) L :=
      Kraus.isNBlkInjective_of_isNBlkInjective_conjTranspose (K := fun i => (h.blocks k i)ᴴ)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hinj)
    have hFull : Kraus.IsNormal fun i => (h.blocks k i)ᴴ := ⟨L, hL, hinj'⟩
    have hq := Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit _ hFull
      (Kraus.apply_mem_wordSpan_one _ 0) (isUnit_star.mpr (hA0 k))
    refine Kraus.isNBlkInjective_of_isNBlkInjective_conjTranspose
      (Kraus.wordSpan_eq_top_of_ge_of_isTP _ hTP hq ?_)
    have hd : h.dim k ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (hdimD k) 2
    omega
  refine (h.lt_of_mpv_eq_smul_wIndicator (by positivity) hC1' hDistinct hc hW).trans_le ?_
  have : 3 * (h.r - 1) * (D ^ 2 + 1 + 1) ≤ 3 * (D - 1) * (D ^ 2 + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) le_rfl
  exact Nat.mul_le_mul_left _ (max_le_max le_rfl this)

private theorem isNBlkInjective_one_of_unital_of_dim_eq_one {d D : ℕ}
    (A : MPSTensor d D) (hD : D = 1) (hU : ∑ i, A i * (A i)ᴴ = 1) :
    Kraus.IsNBlkInjective A 1 := by
  subst D
  apply Kraus.isNBlkInjective_one_of_isInjective
  apply Submodule.eq_top_of_finrank_eq
  have hne : Submodule.span ℂ (Set.range A) ≠ ⊥ := by
    intro hbot
    have hzero : ∀ i, A i = 0 := fun i ↦ by
      have hmem : A i ∈ Submodule.span ℂ (Set.range A) := Submodule.subset_span ⟨i, rfl⟩
      simpa [hbot] using hmem
    simp [hzero] at hU
  have hpos : 0 < Module.finrank ℂ (Submodule.span ℂ (Set.range A)) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have hle := Submodule.finrank_le (Submodule.span ℂ (Set.range A))
  have hdim : Module.finrank ℂ (Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    simp [Module.finrank_matrix]
  omega

/-- Project refinement of the W-state argument of arXiv:quant-ph/0608197,
lines 2193--2225, using cuts of different lengths. Put
`F = max L₀ (3 * (r - 1) * (L₀ + 1))`. Individual block injectivity at the
short cut and simultaneous spanning at the long cut force every block to be
one-dimensional. Reapplying the original bound at injectivity length one gives
`N < max (L₀ + F) (12 * (r - 1))`, which is never weaker than `N < 2 * F`.

The canonical-block and distinctness restrictions in the module docstring apply. -/
theorem lt_of_sum_mpv_eq_smul_wIndicator_asymmetric {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor 2 (dim k)) (hdim : ∀ k, 0 < dim k)
    (hUnital : ∀ k, ∑ i, B k i * (B k i)ᴴ = 1)
    (hDual : ∀ k, ∃ Λ : Matrix (Fin (dim k)) (Fin (dim k)) ℂ, Λ.PosDef ∧
      Kraus.transferMap (ι := Fin 2) (n := Fin (dim k)) (fun a => (B k a)ᴴ) Λ = Λ)
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (B k))
    {L₀ : ℕ} (hL₀ : 0 < L₀) (hC1 : ∀ k, Kraus.IsNBlkInjective (B k) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) B)
    (coef : Fin r → ℂ) (hcoef : ∀ k, coef k ≠ 0)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, ∑ k, coef k * mpv (B k) σ = c * wIndicator N σ) :
    N < max (L₀ + max L₀ (3 * (r - 1) * (L₀ + 1))) (12 * (r - 1)) := by
  classical
  by_contra hN
  push Not at hN
  obtain ⟨R', rfl⟩ : ∃ R', N = L₀ + R' := ⟨N - L₀, by omega⟩
  have hSpan : WordTupleSpanTop B R' :=
    wordTupleSpanTop_of_ge_of_isNBlkInjective
      B hdim hUnital hDual hIrr hL₀ hC1 hDistinct (by omega)
  have hdim1 : ∀ k, dim k = 1 := fun k ↦ by
    have hsq : dim k ^ 2 ≤ 2 := by
      refine le_trans (sq_dim_le_finrank_of_forall_mem B coef hcoef k (hC1 k) hSpan
        (Submodule.span ℂ (Set.range ![weightIndicator L₀ 1, weightIndicator L₀ 0]))
        (fun τ ↦ ?_)) (finrank_span_wIndicator_append_le_two L₀)
      have hfun : (fun σ : Cfg 2 L₀ ↦ ∑ k, coef k *
          Matrix.trace (Kraus.evalWord (B k) (List.ofFn σ) *
            Kraus.evalWord (B k) (List.ofFn τ))) =
          c • fun σ : Cfg 2 L₀ ↦ wIndicator (L₀ + R') (Fin.append σ τ) := by
        funext σ
        rw [Pi.smul_apply, smul_eq_mul, ← hW]
        simp [List.ofFn_fin_append, Kraus.evalWord_append]
      rw [hfun]
      exact Submodule.smul_mem _ _ (wIndicator_append_mem_span τ)
    have := hdim k
    nlinarith
  have hC1' : ∀ k, Kraus.IsNBlkInjective (B k) 1 := fun k ↦
    isNBlkInjective_one_of_unital_of_dim_eq_one (B k) (hdim1 k) (hUnital k)
  have hshort := lt_of_sum_mpv_eq_smul_wIndicator B hdim hUnital hDual hIrr
    (by omega) hC1' hDistinct coef hcoef hc hW
  omega

/-- The asymmetric-cut W-state estimate for a canonical form, with coefficients
`λ_j^N`. This is the project refinement of arXiv:quant-ph/0608197,
lines 2193--2225, proved for arbitrary nonzero block coefficients above. -/
theorem PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator_asymmetric
    {D : ℕ} {A : MPSTensor 2 D} (h : PGVWC07CanonicalFormData A)
    {L₀ : ℕ} (hL₀ : 0 < L₀) (hC1 : ∀ k, Kraus.IsNBlkInjective (h.blocks k) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) h.blocks)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < max (L₀ + max L₀ (3 * (h.r - 1) * (L₀ + 1))) (12 * (h.r - 1)) :=
  lt_of_sum_mpv_eq_smul_wIndicator_asymmetric h.blocks h.dim_pos h.unital
    h.dualFixedPoint_transferMap h.isIrreducibleFamily_blocks hL₀ hC1 hDistinct
    (fun k ↦ (h.weight k : ℂ) ^ N)
    (fun k ↦ pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h.weight_pos k).ne')) hc
    (fun σ ↦ by rw [← hW, h.mpv_eq_sum])

/-- Project refinement of the conditional cubic W-state bound in
arXiv:quant-ph/0608197, lines 2115--2118 and 2182--2225. Each block need only have
an element of its one-letter span with a nonzero eigenvalue, rather than an
invertible first letter. Wolf, Theorem 6.9(3), gives injectivity at `D_j²`.

The maximum with one preserves the zero-dimensional case; for positive bond
dimension the common length is exactly `D²`. The canonical-block and distinctness
restrictions in the module docstring apply. -/
theorem PGVWC07CanonicalFormData.lt_of_mpv_eq_smul_wIndicator_of_nonzero_eigenvalue
    {D : ℕ} {A : MPSTensor 2 D} (h : PGVWC07CanonicalFormData A)
    (hC1 : ∀ k, ∃ L, 0 < L ∧ Kraus.IsNBlkInjective (h.blocks k) L)
    (hEigen : ∀ k, ∃ (X : Matrix (Fin (h.dim k)) (Fin (h.dim k)) ℂ)
      (μ : ℂ) (φ : Fin (h.dim k) → ℂ), X ∈ Kraus.wordSpan (h.blocks k) 1 ∧
        μ ≠ 0 ∧ φ ≠ 0 ∧ X *ᵥ φ = μ • φ)
    (hDistinct : BlocksNotGaugePhaseEquiv (α := Fin 2) h.blocks)
    {N : ℕ} {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    let L₀ := max 1 (D ^ 2)
    N < max (L₀ + max L₀ (3 * (D - 1) * (L₀ + 1))) (12 * (D - 1)) := by
  classical
  dsimp only
  obtain ⟨hrD, hdimD⟩ := h.r_le_and_dim_le
  have hC1' : ∀ k, Kraus.IsNBlkInjective (h.blocks k) (max 1 (D ^ 2)) := by
    intro k
    have : NeZero (h.dim k) := ⟨(h.dim_pos k).ne'⟩
    obtain ⟨L, hL, hinj⟩ := hC1 k
    have hFull : Kraus.IsNormal (h.blocks k) := ⟨L, hL, hinj⟩
    obtain ⟨X, μ, φ, hX, hμ, hφ, heig⟩ := hEigen k
    have hq := Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue
      (h.blocks k) hFull hX hμ hφ heig
    exact Kraus.isNBlkInjective_of_le (Nat.pow_pos (h.dim_pos k)) hq
      ((Nat.pow_le_pow_left (hdimD k) 2).trans (le_max_right 1 (D ^ 2)))
  refine (h.lt_of_mpv_eq_smul_wIndicator_asymmetric
    (by omega) hC1' hDistinct hc hW).trans_le ?_
  gcongr

end WStateCanonicalBound

section WStatePrimeLengthBound

/-!
## W-state bounds at lengths without small divisors

The periodic decomposition in Pérez-García, Verstraete, Wolf, and Cirac
(arXiv:quant-ph/0608197, Theorem 5) makes a period-\(m\) block vanish at length \(N\)
whenever \(m\nmid N\). Nonzero cyclic sectors give \(m\le D\), so a length with no divisor
between \(2\) and \(D\) receives contributions only from primitive blocks. Applying the
canonical-block W-state argument and Shitov's quadratic quantum Wielandt bound gives
\(N<2\max(L_D,3(D-1)(L_D+1))\) where \(L_D=\max(1,D^2+2D-3)\), hence \(D=\Omega(N^{1/3})\),
strictly sharper than the review's \(D^3\log D=\Omega(N)\).

This includes composite lengths whose prime factors exceed the bond dimension. The
prime-length theorem follows as a corollary, using the direct numerical bound when
\(N\le D\).

**Scope restriction (lengths without small divisors):** the cubic bound \(D=\Omega(N^{1/3})\)
proved here applies whenever no integer between \(2\) and \(D\) divides \(N\) (in particular at
every prime length). Lengths with a divisor between \(2\) and \(D\) are handled unconditionally
at rate \(D=\Omega(N^{1/5})\) in `WStatePolynomialBound`; closing the remaining exponent gap at
smooth composite lengths remains open in `docs/paper-gaps/rmp_w_state_ti_bound.tex`.

### Main results

* `MPSTensor.lt_of_mpv_eq_smul_wIndicator_of_no_small_divisor` — the cubic bound when no integer
  between two and the bond dimension divides the chain length.
* `MPSTensor.lt_of_mpv_eq_smul_wIndicator_of_prime` — the prime-length consequence.

### References

* arXiv:quant-ph/0608197, Theorem 5, Appendix "An open problem", and the W-state corollary;
  `Papers/quant-ph_0608197/MPSarchive.tex`, lines 849–858, 2090–2097, and 2182–2225.
* arXiv:2011.12127, Appendix A, "The W state";
  `Papers/2011.12127/TN-Review-main.tex`, line 2362.
* Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete,
  Wolf and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

/-- Project result: the cubic (`D = Ω(N^{1/3})`) W-state bound when no integer between two and
the bond dimension divides the chain length.

The canonical reduction of arXiv:quant-ph/0608197, Appendix "An open problem", removes a
periodic block whenever its period does not divide the chain length (Theorem 5). The linear
period bound therefore suffices for this divisor hypothesis. The surviving normal blocks
satisfy injectivity after \(\max(1, D^2 + 2D - 3)\) sites by Shitov's quadratic quantum Wielandt
bound (Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6). Grouping phase-equivalent
blocks gives the hypotheses of the canonical W-state bound. -/
theorem lt_of_mpv_eq_smul_wIndicator_of_no_small_divisor {D : ℕ}
    (A : MPSTensor 2 D) {N : ℕ} (hN : 2 ≤ N)
    (hdiv : ∀ m : ℕ, 2 ≤ m → m ≤ D → ¬m ∣ N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * max (max 1 (D ^ 2 + 2 * D - 3))
      (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1)) := by
  obtain ⟨r, dim, B, γ, hdim, hdimD, hrD, hunital, hDual, hIrr,
      hC1, hDistinct, hγ, hdecomp⟩ := exists_normal_blocks_of_no_small_divisor A hN hdiv
  have hC1' : ∀ j, Kraus.IsNBlkInjective (B j) (max 1 (D ^ 2 + 2 * D - 3)) := fun j =>
    isNBlkInjective_of_isNormal_of_bondDim_le_shitov (B j)
      ⟨(D ^ 2 + 1) ^ 2, by positivity, hC1 j⟩ (hdimD j) (le_max_right 1 _)
  have hW' : ∀ σ : Cfg 2 N, ∑ j, γ j * mpv (B j) σ = c * wIndicator N σ := by
    intro σ
    rw [← hdecomp, hW]
  refine (lt_of_sum_mpv_eq_smul_wIndicator B hdim hunital hDual hIrr (by omega)
    hC1' hDistinct γ hγ hc hW').trans_le ?_
  gcongr

/-- At prime chain length, every translation-invariant periodic representation of a nonzero
multiple of the W state satisfies the cubic bond-dimension bound `D = Ω(N^{1/3})`.

This is the prime-length reduction of arXiv:quant-ph/0608197, Appendix "An open problem",
with Shitov's quadratic quantum Wielandt estimate in place of its Conjecture 2 (strictly
sharper than the review's `D³ log D = Ω(N)`). For \(N>D\), primality implies the hypothesis
of `lt_of_mpv_eq_smul_wIndicator_of_no_small_divisor`; for \(N\le D\), the numerical bound is
immediate since \(2 \le N \le D\). -/
theorem lt_of_mpv_eq_smul_wIndicator_of_prime {D : ℕ} (A : MPSTensor 2 D) {N : ℕ}
    (hN : N.Prime) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * max (max 1 (D ^ 2 + 2 * D - 3))
      (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1)) := by
  rcases le_or_gt N D with hND | hND
  · have hD2 : 2 ≤ D := hN.two_le.trans hND
    have hsq : 2 * D ≤ D ^ 2 := by nlinarith
    have hle1 : D ^ 2 + 2 * D - 3 ≤ max 1 (D ^ 2 + 2 * D - 3) := le_max_right _ _
    have hle2 : max 1 (D ^ 2 + 2 * D - 3) ≤
        max (max 1 (D ^ 2 + 2 * D - 3))
          (3 * (D - 1) * (max 1 (D ^ 2 + 2 * D - 3) + 1)) := le_max_left _ _
    omega
  · exact lt_of_mpv_eq_smul_wIndicator_of_no_small_divisor A hN.two_le
      (fun m hm2 hmD hdvd ↦ (hN.eq_one_or_self_of_dvd m hdvd).elim (by omega) (by omega)) hc hW

end WStatePrimeLengthBound

end MPSTensor
