/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Renyi.SchmidtRankMixture
public import QICLean.ManyBody.Sites.CutMatrix
public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant
import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.ChainBootstrap
import QICLean.Entropy.Classical.TailEntropy

/-!
# The Rényi form of Hastings' bootstrap lemma

Hastings (arXiv:0705.2024v4, lines 392–410) extends the bootstrap estimate
to Rényi entropy when `exp(-2α/ξ') * (q²)^(1-α) < 1`. For `0 < α < 1`,
the remainder is `4 log q - log(1-(q²)^(1-α)*exp(-2α/ξ'))/(1-α)`.
For `α > 1`, the inequality `S_α ≤ S` gives the von Neumann remainder.
This file proves these statements from approximate factorization and then
supplies the latter from the Hamiltonian assumptions.

**Scope restriction (auxiliary velocity):** the Hamiltonian endpoints here
use `ζ = lemmaOneEndpointLength R J ΔE` and `ξ' = 6ζ`. The physical
Lieb–Robinson velocity `10ΔE * chainLRVelocity R (J/ΔE)` includes a term
proportional to the gap, rather than being expressed as a fixed multiple of `J`. These
valid auxiliary estimates are complemented by the common order-`J`
source-parameter conclusions in `TNLean/MPS/AreaLaw/ProjectorFactorization/SourceConsequences.lean`.
The distinction and the reciprocal-length convention are recorded in
`docs/paper-gaps/hastings07_lemma1_decay_length.tex`.
-/

@[expose] public section

open ManyBody (interval ChainInteraction)
open ManyBody (cutMatrix)

namespace TNLean.MPS.AreaLaw.Hastings

open TNLean.MPS.AreaLaw Matrix

open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

variable {L q : ℕ}

/-- **The Rényi bootstrap bound from Lemma 1 at one cut.** Let `Ω` be a unit vector on the chain
of `L` sites with local dimension `q ≥ 2`, and suppose that at the cut `j` and every length `m`
with `j + m ≤ L` there is a factorization `IsFactorizationAt Ω j m (C₁ e^{-m/ξ'})`, with
`ξ' > 0` and `C₁ ≥ 1`. Let `ρ = ∑ wᵢ |ψᵢ⟩⟨ψᵢ|` be a mixture of unit trace
of vectors of cut rank at most `k` with overlap
`P > 0` with `Ω`. For `0 < α < 1` with `(q²)^{1−α} e^{−2α/ξ'} < 1`, the Rényi entropy of order
`α` of the first `j` sites is at most
`ln k + ξ' ln(2 C₁²/P) ln q + 4 ln q − ln(1 − (q²)^{1−α} e^{−2α/ξ'}) / (1 − α)`.
Hastings, arXiv:0705.2024v4, Lemma 2 (`ble`), the Rényi extension at lines 392–410. -/
theorem renyiEntropy_le_of_overlap_schmidtRank_mixture_of_isFactorizationAt (hq : 2 ≤ q)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) (j : ℕ) {ξ' C₁ α : ℝ} (hξ : 0 < ξ')
    (hC₁ : 1 ≤ C₁) (hα0 : 0 < α) (hα1 : α < 1)
    (hconv : ((q : ℝ) ^ 2) ^ (1 - α) * Real.exp (-(2 * α / ξ')) < 1)
    (hfact : ∀ m : ℕ, j + m ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω j m (C₁ * Real.exp (-(m / ξ'))) OB OL OR)
    {k r : ℕ} (hk : 1 ≤ k) (w : Fin r → ℝ) (ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q))
    (hw : ∀ i, 0 ≤ w i) (hrank : ∀ i, (cutMatrix (interval L 0 j) (ψ i)).rank ≤ k)
    (hnorm : ∑ i, w i * ‖ψ i‖ ^ 2 = 1) {P : ℝ} (hP : 0 < P)
    (hPdef : ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 = P) :
    renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
        (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
      Real.log k + ξ' * Real.log (2 * C₁ ^ 2 / P) * Real.log q + 4 * Real.log q -
        Real.log (1 - ((q : ℝ) ^ 2) ^ (1 - α) * Real.exp (-(2 * α / ξ'))) / (1 - α) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hfact' : ∀ m : ℕ, j + m ≤ L → ∃ (OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (SB SL SR : Finset (Fin L)),
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OB SB ∧ SB ⊆ interval L 0 (j + m) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL SL ∧ SL ⊆ interval L 0 j ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OR SR ∧ Disjoint SR (interval L 0 j) ∧
      ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
        C₁ * Real.exp (-(m / ξ')) := fun m hm ↦ by
    obtain ⟨OB, OL, OR, hF⟩ := hfact m hm
    obtain ⟨SB, SL, SR, h⟩ := exists_factorization_of_isFactorizationAt hF
    exact ⟨OB, OL, OR, SB, SL, SR, h⟩
  set cv : EuclideanSpace ℂ (Fin L → Fin q) → _ := fun x ↦
    WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) x) with hcv
  have hdot : ∀ x y, star (cv x) ⬝ᵥ cv y = ⟪x, y⟫_ℂ := fun x y ↦ star_cutVector_dotProduct j x y
  have hnormsq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), (star (cv x) ⬝ᵥ cv x).re = ‖x‖ ^ 2 := by
    intro x
    rw [hdot, inner_self_eq_norm_sq_to_K]
    norm_cast
  set Ψ := cv Ω with hΨdef
  have hΨ : star Ψ ⬝ᵥ Ψ = 1 := by
    rw [hdot, inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have hP1 : P ≤ 1 := by
    rw [← hPdef, ← hnorm]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
    calc ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 ≤ (‖ψ i‖ * ‖Ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖ψ i‖ ^ 2 := by rw [hΩ, mul_one]
  have hc : 1 ≤ 2 * C₁ ^ 2 / P := by
    rw [le_div_iff₀ hP]; nlinarith only [hC₁, hP1]
  exact Matrix.renyiEntropy_le_of_schmidtRank_mixtures Ψ hΨ hk hq hξ hc hα0 hα1 hconv (fun s hs ↦ by
    obtain ⟨r', w', ψ', hw', hrank', hpos', hov'⟩ :=
      exists_mixture_rank_cutMatrix_le_overlap_of_factorization hq1 hΩ j hfact' hk w ψ hw
        hrank hnorm hP hPdef hs
    refine ⟨r', w', fun i ↦ cv (ψ' i), hw', hrank', ?_, ?_⟩
    · simp only [hnormsq]; exact hpos'
    · simp only [hnormsq]; simp only [hΨdef, hdot]; exact hov')

/-- For local dimension `q = 1` the Rényi entropy of order `0 < α < 1` of the first `j` sites of a
unit vector is at most zero: the reduced density matrix acts on a space of dimension one. -/
theorem renyiEntropy_cutMatrix_nonpos_of_one {Ω : EuclideanSpace ℂ (Fin L → Fin 1)} (hΩ : ‖Ω‖ = 1)
    (j : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
        (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
          0 := by
  set Ψ := WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin 1) (interval L 0 j) Ω)
  have hΨ : star Ψ ⬝ᵥ Ψ = 1 := by
    rw [star_cutVector_dotProduct, inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  obtain ⟨hp0, hpsum⟩ := Matrix.eigenvalues₀_nonneg_and_sum_eq_one Ψ hΨ
  change renyiEntropy (schmidtCoeffMatrix Ψ * (schmidtCoeffMatrix Ψ)ᴴ)
    (posSemidef_self_mul_conjTranspose (schmidtCoeffMatrix Ψ)).isHermitian α ≤ 0
  rw [Matrix.renyiEntropy_eq_log_sum_eigenvalues₀_rpow _ hα0.ne' hα1.ne]
  have hsum :=
    Entropy.sum_rpow_le_card_rpow_mul_sum_rpow Finset.univ _ (fun a _ ↦ hp0 a) hα0.le hα1.le
  rw [hpsum, Real.one_rpow, mul_one, Finset.card_univ, Fintype.card_fin] at hsum
  have hc : ((Fintype.card ((interval L 0 j) → Fin 1) : ℕ) : ℝ) ^ (1 - α) = 1 := by simp
  have hsum' := hsum.trans hc.le
  have hlog : Real.log (∑ a, (posSemidef_self_mul_conjTranspose
      (schmidtCoeffMatrix Ψ)).isHermitian.eigenvalues₀ a ^ α) ≤ 0 :=
    Real.log_nonpos (Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hp0 a) _) hsum'
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) hlog

/-- For `α > 1` the Rényi entropy of order `α` of the first `j` sites of a unit vector is at most
its von Neumann entropy. -/
theorem renyiEntropy_cutMatrix_le_regionEntropy_of_one_lt {Ω : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Ω‖ = 1) (j : ℕ) {α : ℝ} (hα : 1 < α) :
    renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
        (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j) := by
  set Ψ := WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) Ω)
  have hΨ : star Ψ ⬝ᵥ Ψ = 1 := by
    rw [star_cutVector_dotProduct, inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  obtain ⟨hp0, hpsum⟩ := Matrix.eigenvalues₀_nonneg_and_sum_eq_one Ψ hΨ
  rw [regionEntropy_interval_eq]
  change renyiEntropy (schmidtCoeffMatrix Ψ * (schmidtCoeffMatrix Ψ)ᴴ)
      (posSemidef_self_mul_conjTranspose (schmidtCoeffMatrix Ψ)).isHermitian α ≤
    vonNeumannEntropy (schmidtCoeffMatrix Ψ * (schmidtCoeffMatrix Ψ)ᴴ)
      (posSemidef_self_mul_conjTranspose (schmidtCoeffMatrix Ψ)).isHermitian
  rw [Matrix.renyiEntropy_eq_log_sum_eigenvalues₀_rpow _ (by linarith) hα.ne',
    vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀]
  exact Entropy.inv_one_sub_mul_log_sum_rpow_le_probabilityEntropy _ hp0 hpsum hα

end TNLean.MPS.AreaLaw.Hastings

namespace TNLean.MPS.AreaLaw

open Hastings Matrix
open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

/-- **Hastings' bootstrap lemma for Rényi entropies (Lemma 2, lines 392–410).** There is a constant
`K ≥ 1`, depending only on the range `R`, with the following property. Let `H` be a chain
Hamiltonian of range `R` and term norm at most `J ≥ 0` with a unique ground state `Ω` and gap
`ΔE > 0`, on `L` sites with local dimension `q`, and let `ζ = lemmaOneEndpointLength R J ΔE`,
`ξ' = 6ζ` and `C₁ = K ζ³`. Let `0 < α < 1` with `(q²)^{1−α} e^{−2α/ξ'} < 1`. For every cut `j`
and every mixture `ρ = ∑ wᵢ |ψᵢ⟩⟨ψᵢ|` of unit trace of vectors of Schmidt rank at most `k ≥ 1`
across the cut with `⟨Ω, ρ Ω⟩ = P > 0`, the Rényi entropy of order `α` of the first `j` sites
is at most `ln k + ξ' ln(2 C₁²/P) ln q + 4 ln q − ln(1 − (q²)^{1−α} e^{−2α/ξ'}) / (1 − α)`.
Hastings, arXiv:0705.2024v4, Lemma 2 (`ble`), lines 280–311 and 392–410, at the printed rate
`ξ' = 6ξ` (lines 139–142) for `ξ = ζ`, with `C₁` polynomial in the length (lines 258–262) and
the restrictions of the module docstring. -/
theorem exists_renyiEntropy_le_of_overlap_schmidtRank_mixture (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ {α : ℝ}, 0 < α → α < 1 →
      ((q : ℝ) ^ 2) ^ (1 - α) * Real.exp (-(2 * α / (6 * lemmaOneEndpointLength R J ΔE))) < 1 →
      ∀ (j : ℕ) {k r : ℕ}, 1 ≤ k → ∀ (w : Fin r → ℝ)
        (ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q)), (∀ i, 0 ≤ w i) →
        (∀ i, (cutMatrix (interval L 0 j) (ψ i)).rank ≤ k) →
        ∑ i, w i * ‖ψ i‖ ^ 2 = 1 →
        ∀ {P : ℝ}, 0 < P → ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 = P →
        renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
            (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
          Real.log k + 6 * lemmaOneEndpointLength R J ΔE *
            Real.log (2 * (K * lemmaOneEndpointLength R J ΔE ^ 3) ^ 2 / P) * Real.log q +
            4 * Real.log q -
            Real.log (1 - ((q : ℝ) ^ 2) ^ (1 - α) *
              Real.exp (-(2 * α / (6 * lemmaOneEndpointLength R J ΔE)))) / (1 - α) := by
  obtain ⟨K, -, hF⟩ := exists_projectorFactorization_endpoint R
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan α hα0 hα1 hconv j k r hk w ψ hw hrank
      hnorm P hP hPdef
  have h16 := (sixteen_le_lemmaOneLength_and_le R (div_nonneg hJ hΔ.le)).1
  have hζ : 20 ≤ lemmaOneEndpointLength R J ΔE := by
    rw [lemmaOneEndpointLength_eq]; linarith
  have hξ : 0 < 6 * lemmaOneEndpointLength R J ΔE := by linarith
  have hC₁ : 1 ≤ max K 1 * lemmaOneEndpointLength R J ΔE ^ 3 :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by linarith))
  rcases lt_or_ge q 2 with hq | hq
  · -- For `q = 1` the Rényi entropy is at most zero and the right side is nonnegative.
    have hq1 : q = 1 := by have := NeZero.one_le (n := q); omega
    subst hq1
    refine (renyiEntropy_cutMatrix_nonpos_of_one hΩ j hα0 hα1).trans ?_
    have hk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    simp only [Nat.cast_one, one_pow, Real.one_rpow, one_mul, Real.log_one, mul_zero,
      add_zero] at hconv ⊢
    have hx0 := Real.exp_pos (-(2 * α / (6 * lemmaOneEndpointLength R J ΔE)))
    have hlog : Real.log (1 - Real.exp (-(2 * α / (6 * lemmaOneEndpointLength R J ΔE)))) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    have h2 : Real.log (1 - Real.exp (-(2 * α / (6 * lemmaOneEndpointLength R J ΔE)))) /
        (1 - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (by linarith)
    linarith
  · exact renyiEntropy_le_of_overlap_schmidtRank_mixture_of_isFactorizationAt hq hΩ j hξ hC₁
      hα0 hα1 hconv (fun m _ ↦ by
        obtain ⟨OB, OL, OR, hFm⟩ := hF hJ hΔ h hh hhJ hΩ hgap hspan j m
        exact ⟨OB, OL, OR, hFm.mono (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (by linarith) 3).le)
          (Real.exp_pos _).le)⟩) hk w ψ hw hrank hnorm hP hPdef

/-- **Hastings' bootstrap lemma for Rényi entropies of order above one.** With the constant `K`
of `exists_entropy_le_of_overlap_schmidtRank_mixture`, under the same hypotheses, the Rényi
entropy of every order `α > 1` of the first `j` sites is at most
`ln k + ξ' ln(2 C₁²/P) ln q + F(ξ', q)`, the von Neumann bound, since `S_α ≤ S` for `α > 1`.
Here the convergence condition of line 406 holds for every `α > 1`, and the function replacing
`F(ξ', q)` is `F(ξ', q)` itself. Hastings, arXiv:0705.2024v4, Lemma 2 (`ble`), lines 392–410,
with the restrictions of the module docstring. -/
theorem exists_renyiEntropy_le_of_overlap_schmidtRank_mixture_of_one_lt (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ {α : ℝ}, 1 < α →
      ∀ (j : ℕ) {k r : ℕ}, 1 ≤ k → ∀ (w : Fin r → ℝ)
        (ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q)), (∀ i, 0 ≤ w i) →
        (∀ i, (cutMatrix (interval L 0 j) (ψ i)).rank ≤ k) →
        ∑ i, w i * ‖ψ i‖ ^ 2 = 1 →
        ∀ {P : ℝ}, 0 < P → ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 = P →
        renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
            (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
          Real.log k + 6 * lemmaOneEndpointLength R J ΔE *
            Real.log (2 * (K * lemmaOneEndpointLength R J ΔE ^ 3) ^ 2 / P) * Real.log q +
            Entropy.tailEntropyRemainder (6 * lemmaOneEndpointLength R J ΔE) q := by
  obtain ⟨K, hK, hL2⟩ := exists_entropy_le_of_overlap_schmidtRank_mixture R
  refine ⟨K, hK, fun hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan α hα j k r hk w ψ hw hrank
      hnorm P hP hPdef ↦
    ?_⟩
  exact (renyiEntropy_cutMatrix_le_regionEntropy_of_one_lt hΩ j hα).trans
    (hL2 hJ hΔ h hh hhJ hΩ hgap hspan j hk w ψ hw hrank hnorm hP hPdef)

end TNLean.MPS.AreaLaw
