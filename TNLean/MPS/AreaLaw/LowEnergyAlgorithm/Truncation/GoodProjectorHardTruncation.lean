/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.Chain.TwoCutEdgeSupports
public import QICLean.Analysis.FunctionalCalculus.ViableSubspaceSpectralProjector
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Analysis.Order.LowEnergyPerturbation
import QICLean.Spectral.LowEnergy.RelativeLowEnergyCloseness
import QICLean.Algebra.Hermitian.MatrixScalarIdentity
import QICLean.ManyBody.Replica.Symbol.CoherentSymbolFunction
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual
import QICLean.Spectral.Filter.ChebyshevSpectralProjector
import TNLean.MPS.AreaLaw.Spectral.TwoWindowPolynomialCutRank
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.Spectral.Filter.EnergyTruncation
import TNLean.MPS.AreaLaw.Spectral.TwoWindowPolynomialRank
import QICLean.Analysis.Order.WeylMonotonicity
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp
import QICLean.Algebra.OperatorSchmidt.Bounds

/-!
# A good spectral projector after hard truncation of three regions

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Corollary `c:goodagsphardtrunc`
(lines 979–1005), combine hard truncation (Definition `def:hard-trunc`, Lemma `lem:hard-trunc`)
with the Chebyshev projector at two cuts (Theorem `thm:Cheby-AGSP`). They cut a chain of
positive contractions `0 ≤ hᵢ ≤ 1` into five consecutive regions: three bulks and two windows
of `2ℓ` bonds about the cuts. Truncating the three bulks at height `t` above their ground
energies and taking `k = ℓ²` gives `D = (dℓ)^{O(ℓ)}` and
`Δ = e^{−Ω(ℓ² √(η₁ − η₀) / √(t + ℓ))}`. It also gives eigenvalue shifts exponentially small
in `t − η` (eq. `e:specclose`) and closeness `δ` of the low-energy spaces (eq. `e:setclose`).

This file states that corollary for the actual truncated chain. The regional
minima, the common unit regional ground vector and the centred ground energy are constructed,
not assumed, and the ground space may be degenerate.
* `exists_hard_truncation_good_projector` is the corollary, for every division of the chain into
  three contiguous regions. Eqs. `e:specclose` and `e:setclose` follow from the residual of the
  three-bulk truncation
  (`TNLean.MPS.AreaLaw.exists_five_region_independent_truncation_residual`), and the same truncated
  Hamiltonian, of norm at most `3t + 4ℓ`, has the projector.
* `exists_two_window_chebyshev_projector_degree_sq` applies
  `exists_two_window_chebyshev_spectral_projector` to any Hamiltonian of that form, at degree
  `ℓ²` and with any upper bound `u` on `‖H‖`.

**Local fix (explicit constants, cutoff, spectral conditions):**
* The `O`- and `Ω`-constants are explicit:
  * the cutoff is `19 + η ≤ t`;
  * the eigenvalue and residual error is `ξ = 288 e^{11/8} e^{−(t−η)/8}`;
  * the window count of the closeness enlargement is the ceiling;
  * the contraction is `Δ = 4 exp(−4ℓ² √((η₁ − η₀)/(3t + 4ℓ − η₀)))`;
  * the two-cut rank is `(qℓ²)^{17(ℓ + ⌊ℓ²/(2ℓ)⌋)}`.
* The explicit cutoff corrects the printed condition rather than adding a hypothesis. With
  `t > η` alone the truncated-side estimate of Proposition 4.4 is false: the qubit chain of
  `TNLean.MPS.AreaLaw.HardTruncationCutoff.exists_truncated_low_discrepancy_gt`
  (`TNLean/MPS/Examples/HardTruncationCutoff.lean`) has no length-independent bound. See
  https://sirui-lu.com/QICLean/paper-gaps/alvv16_hard_truncation_windows.pdf.
* The spectral conditions are the closed ones, and positivity of the filter is not asserted.
* The slope near `η₀` and the additional `+1` of the word count are those of Theorem 4.2:
  https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf,
  https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf,
  https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_near_ground_slope.pdf and
  https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf.
* The two-window form needs `a + 2ℓ ≤ b` and `b + 2ℓ ≤ L − 1`, so both windows consist of `2ℓ`
  bonds of the chain; the corollary has no such condition.
* Applies to `exists_two_window_chebyshev_projector_degree_sq`
  (contraction, two-cut rank, closed spectral conditions, slope near `η₀`, filter sign,
  two-window form), and `exists_hard_truncation_good_projector` (all but the last).
-/

@[expose] public section

noncomputable section SpectralProjector

/-!
## The Chebyshev spectral projector at two cuts

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`
(lines 809–853), apply the degree-`k` Chebyshev polynomial of Definition `def:Cheby-AGSP`
(lines 789–803) to a Hamiltonian of the form `eq:H-mid-cut` (lines 813–821): two windows of
`2ℓ` nearest-neighbour terms about two cuts and three bulk operators. The theorem asserts four
things about the resulting operator `K`: it has the eigenvectors of `H` (item 1), it keeps the
eigenvalues near `η₀` close to `1` and shrinks those above `η₁` to at most `√Δ` with
`Δ = 4 exp (-4 k √(γ / (‖H‖ - η₀)))` (items 2–3), its operator Schmidt rank across the two
cuts is `(dk)^{O(ℓ + k/ℓ)}`, and at a cut inside a bulk region it is `B^{O(k)}`, where `B` bounds
the rank of that bulk operator (item 4).

This file joins the existing spectral statement for an abstract self-adjoint operator
(`Submodule.exists_isSpectralProjector_chebyshev_one_sub_le`) and the rank estimates for every
polynomial of degree at most `k` in a two-window family
(`operatorSchmidtRank_aeval_two_window_le_pow` and the bulk-cut estimate), for one and
the same polynomial applied to the actual two-window Hamiltonian.

**Local fix (closed spectral conditions, positivity, slope, bulk constant):** the spectral
conditions are the closed ones `λ ≤ η₀ → 1 ≤ p(λ)` and `η₁ ≤ λ → p(λ)² ≤ Δ`; positivity of
`K` is not asserted, because the unsquared filter need not be positive; the printed slope
`O(k |λ - η₀| √Δ / (γ ‖H‖))` of item 2 is replaced by `k |λ - η₀| / √(γ (u - η₀))`, which holds
on the whole range `λ ≤ η₁`; and the bulk-cut bound is `(B + 2) ^ (k + 1)`. The upper spectral
bound `u` replaces `‖H‖`, which is one admissible choice of `u`. See the companion notes
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf,
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_near_ground_slope.pdf.

**Local fix (word count):** the two-cut rank retains the additional `+1` in the ordered-gap
count, https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf.

The matrix-product-operator bond dimensions and the running time of the construction
(Proposition `prop:Cheby-AGSP-eff`, lines 1311–1333) are separate assertions.
-/

open ManyBody (interval)

open Polynomial Matrix

namespace TNLean.MPS.AreaLaw.ALVV

/-- The squared Chebyshev contraction in the printed form `4 exp (-4 k √x)`. -/
private theorem two_mul_exp_sq_eq (k x : ℝ) :
    (2 * Real.exp (-2 * k * Real.sqrt x)) ^ 2 = 4 * Real.exp (-4 * k * Real.sqrt x) := by
  rw [mul_pow, ← Real.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  ring_nf

open Classical in
/-- **Theorem 4.2: the Chebyshev projector of a two-window Hamiltonian** (ALVV,
arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`, lines 809–853, for `H` of the form
`eq:H-mid-cut`, lines 813–821).

Let `H = ∑ α, F α` on `(ℂ^q)^{⊗ L}` be Hermitian, with two windows of `2ℓ` terms, each supported
on two consecutive sites starting at `a + r` and `b + r`, and three bulk operators supported on
`[0, a]`, `[a + 2ℓ, b]` and `[b + 2ℓ, L)`. Let all eigenvalues of `H` be at most `u`, let
`η₀ < η₁ ≤ u`, `γ = η₁ - η₀`, and `k ≥ 1`. Then there is one real polynomial `p` of degree `k`
with `p(η₀) = 1` such that `K = p(H)`
* is a spectral projector for `(H, η₀, η₁)` relative to the eigenbasis of `H`, with
  `Δ = 4 exp (-4 k √(γ / (u - η₀)))` (items 1 and 3);
* has eigenvalue `p(λ) ≥ 1 - k |λ - η₀| / √(γ (u - η₀))` for every eigenvalue `λ ≤ η₁` of `H`
  (item 2);
* has operator Schmidt rank at most `(q k) ^ (17 (ℓ + ⌊k / (2ℓ)⌋))` across the middle region
  `[a + ℓ + δ, b + ℓ + 1)` for `δ ∈ {0, 1}` (the rank `D` at the two cuts);
* has operator Schmidt rank at most `(B + 2) ^ (k + 1)` at any cut inside one bulk region at which
  that bulk operator has rank at most `B` (item 4). -/
theorem exists_two_window_chebyshev_spectral_projector
    {L q ℓ a b : ℕ} {F : TwoWindowLabel ℓ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hF : IsTwoWindowFamily a b F) (hab : a + 2 * ℓ ≤ b) (hb : b + 2 * ℓ ≤ L - 1)
    (hℓ : 1 ≤ ℓ)
    (hH : (∑ α, F α).IsHermitian)
    (k : ℕ) (hk : 1 ≤ k) {η₀ η₁ u : ℝ} (h01 : η₀ < η₁) (h1u : η₁ ≤ u)
    (hupper : ∀ j, (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues
      finrank_euclideanSpace j ≤ u) :
    let H := ∑ α, F α
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    let eig := hS.eigenvalues finrank_euclideanSpace
    let Δ := 4 * Real.exp (-4 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (u - η₀)))
    ∃ p : ℝ[X], p.natDegree = k ∧ p.eval η₀ = 1 ∧
      let K := aeval H (p.map (algebraMap ℝ ℂ))
      Submodule.IsSpectralProjector (Matrix.toEuclideanCLM (𝕜 := ℂ) K)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) H) (hS.eigenvectorBasis finrank_euclideanSpace) eig
        (fun j ↦ p.eval (eig j)) η₀ η₁ Δ ∧
      (∀ j, eig j ≤ η₁ →
        1 - k * |eig j - η₀| / √((η₁ - η₀) * (u - η₀)) ≤ p.eval (eig j)) ∧
      (∀ δ : Fin 2,
        let J := interval L (a + ℓ + δ.val) (b + ℓ + 1)
        operatorSchmidtRank (K.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) J)
            (ManyBody.cutEquiv (fun _ ↦ Fin q) J)) ≤
          (q * k) ^ (17 * (ℓ + k / (2 * ℓ)))) ∧
      (∀ c B : ℕ,
        let S := interval L 0 c
        ((c ≤ a ∧ operatorSchmidtRank
            ((F (Sum.inr 0)).reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) S)
                (ManyBody.cutEquiv (fun _ ↦ Fin q) S)) ≤ B) ∨
          (a + 2 * ℓ + 1 ≤ c ∧ c ≤ b ∧ operatorSchmidtRank
            ((F (Sum.inr 1)).reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) S)
                (ManyBody.cutEquiv (fun _ ↦ Fin q) S)) ≤ B) ∨
          (b + 2 * ℓ + 1 ≤ c ∧ operatorSchmidtRank
            ((F (Sum.inr 2)).reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) S)
                (ManyBody.cutEquiv (fun _ ↦ Fin q) S)) ≤ B)) →
        operatorSchmidtRank (K.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) S)
            (ManyBody.cutEquiv (fun _ ↦ Fin q) S)) ≤
          (B + 2) ^ (k + 1)) := by
  intro H hS eig Δ
  have hupper' : ∀ j, hS.eigenvalues finrank_euclideanSpace j ≤ u := hupper
  obtain ⟨p, hdeg, hp0, hK, hnear⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev_one_sub_le
      (Matrix.toEuclideanCLM (𝕜 := ℂ) H) hS finrank_euclideanSpace k h01 h1u hupper'
  have hΔ : (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (u - η₀)))) ^ 2 = Δ :=
    two_mul_exp_sq_eq _ _
  have hmapdeg : (p.map (algebraMap ℝ ℂ)).natDegree ≤ k := by
    rw [natDegree_map]
    exact hdeg.le
  refine ⟨p, hdeg, hp0, ?_, hnear, ?_, ?_⟩
  · have hcomm : Matrix.toEuclideanCLM (𝕜 := ℂ) (aeval H (p.map (algebraMap ℝ ℂ))) =
        aeval (Matrix.toEuclideanCLM (𝕜 := ℂ) H) (p.map (algebraMap ℝ ℂ)) :=
      (aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) H
        (p.map (algebraMap ℝ ℂ))).symm
    rw [hcomm, ← hΔ]
    exact hK
  · intro δ
    exact operatorSchmidtRank_aeval_two_window_le_pow hF hab hb hℓ k hk _ hmapdeg δ
  · intro c B S hcase
    exact operatorSchmidtRank_aeval_two_window_bulk_cut_le hF (by omega) hcase k _ hmapdeg

end TNLean.MPS.AreaLaw.ALVV

end SpectralProjector

section GoodProjectorHardTruncationSection

open ManyBody (interval)
open Matrix Polynomial
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section GoodProjectorHardTruncation

noncomputable section

namespace TNLean.MPS.AreaLaw.ALVV

/-- The bonds inside the second and the fourth region and the crossing bonds are the bonds at
distance less than `ell` from the two cuts. -/
private theorem sum_two_window_bonds_eq {L q a b ell k1 k2 k3 k4 : ℕ}
    (hell : 1 ≤ ell) (hab : a + 2 * ell < b) (hbL : b ≤ L)
    (h1 : k1 = a + 1 - ell) (h2 : k2 = a + ell) (h3 : k3 = b - ell)
    (h4 : k4 = min (b + ell - 1) L) (Φ : ManyBody.BondInteraction L q) :
    (∑ i with a ≤ i.val + ell ∧ i.val + ell < a + 2 * ell, Φ.term i) +
        (∑ i with b - 1 ≤ i.val + ell ∧ i.val + ell < b - 1 + 2 * ell, Φ.term i) =
      (∑ i with k1 ≤ i.val ∧ i.val + 1 < k2, Φ.term i) +
        (∑ i with k3 ≤ i.val ∧ i.val + 1 < k4, Φ.term i) +
          ∑ i with i.val + 1 ∈ ({k1, k2, k3, k4} : Finset ℕ), Φ.term i := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Hermiticity of the three-bulk hard-truncated Hamiltonian. -/
private theorem isHermitian_three_bulk_truncated {L q : ℕ}
    (A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (e : Fin 5 → ℝ) (t : ℝ) (K : Finset (Fin 5))
    (hAh : ∀ j, (A j).IsHermitian) (hY : Y.IsHermitian) :
    ((∑ j, ((if j ∈ K then cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
      (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ))) + Y).IsHermitian := by
  have hterm (j : Fin 5) : ((if j ∈ K then cfc (fun r : ℝ ↦ min r (e j + t)) (A j)
      else A j) - (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)).IsHermitian := by
    have hc : ((e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)).IsHermitian := by
      simp [IsHermitian, conjTranspose_smul]
    refine IsHermitian.sub ?_ hc
    split_ifs
    · exact isHermitian_energyTruncation (A j) (e j + t)
    · exact hAh j
  have hsum : (∑ j, ((if j ∈ K then cfc (fun r : ℝ ↦ min r (e j + t)) (A j)
      else A j) - (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ))).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_sum Finset.univ fun j _ ↦
      isHermitian_iff_isSelfAdjoint.mp (hterm j))
  exact hsum.add hY

/-- The two-cut rank `(qℓ²)^{17(ℓ + ⌊ℓ²/(2ℓ)⌋)}` is at most `(qℓ)^{68ℓ}`, the form
`D = (dℓ)^{O(ℓ)}` of ALVV, arXiv:1602.08828v2, `c:goodagsphardtrunc`, lines 979–1005. -/
theorem two_cut_rank_degree_sq_le {q ℓ : ℕ} (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) :
    (q * (ℓ * ℓ)) ^ (17 * (ℓ + ℓ * ℓ / (2 * ℓ))) ≤ (q * ℓ) ^ (68 * ℓ) := by
  have hbase : q * (ℓ * ℓ) ≤ (q * ℓ) ^ 2 := by
    have : q * (ℓ * ℓ) ≤ q * q * (ℓ * ℓ) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left q (by omega))
    calc q * (ℓ * ℓ) ≤ q * q * (ℓ * ℓ) := this
      _ = (q * ℓ) ^ 2 := by ring
  have hdiv : ℓ * ℓ / (2 * ℓ) ≤ ℓ := Nat.div_le_of_le_mul (by nlinarith)
  have hexp : 17 * (ℓ + ℓ * ℓ / (2 * ℓ)) ≤ 34 * ℓ := by omega
  have hpos : 1 ≤ (q * ℓ) ^ 2 := Nat.one_le_pow _ _ (Nat.mul_pos hq hℓ)
  calc (q * (ℓ * ℓ)) ^ (17 * (ℓ + ℓ * ℓ / (2 * ℓ)))
      ≤ ((q * ℓ) ^ 2) ^ (17 * (ℓ + ℓ * ℓ / (2 * ℓ))) := Nat.pow_le_pow_left hbase _
    _ ≤ ((q * ℓ) ^ 2) ^ (34 * ℓ) := Nat.pow_le_pow_right hpos hexp
    _ = (q * ℓ) ^ (68 * ℓ) := by rw [← pow_mul]; ring_nf

/-- **Corollary 4.6, projector part: the Chebyshev projector at degree `ℓ²`** (ALVV,
arXiv:1602.08828v2, Corollary `c:goodagsphardtrunc`, lines 979–1005, applying
Theorem `thm:Cheby-AGSP`, lines 809–853, with `k = ℓ²`).

Let `H = ∑ α, F α` be a Hermitian Hamiltonian of the two-window form `eq:H-mid-cut`, with
`‖H‖ ≤ u` and `η₀ < η₁ ≤ u`.
Then there is one real polynomial `p` of degree `ℓ²` with `p(η₀) = 1` such that `K = p(H)`:
* is a spectral projector for `(H, η₀, η₁)` with
  `Δ = 4 exp(−4ℓ² √((η₁ − η₀)/(u − η₀)))`. For `u = 3t + 4ℓ` this is
  `Δ = e^{−Ω(ℓ² √(η₁ − η₀)/√(t + ℓ))}`.
* keeps every eigenvalue `λ ≤ η₁` at least `1 − ℓ² |λ − η₀| / √((η₁ − η₀)(u − η₀))`;
* has operator Schmidt rank across both middle cuts at most `(qℓ²)^{17(ℓ + ⌊ℓ²/(2ℓ)⌋)}`, and
  hence at most `(qℓ)^{68ℓ}`. This is the bound `D = (dℓ)^{O(ℓ)}`.

The spectral conditions, the slope and the word count are those of the module's local fix. -/
theorem exists_two_window_chebyshev_projector_degree_sq
    {L q ℓ a b : ℕ} {F : TwoWindowLabel ℓ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hF : IsTwoWindowFamily a b F) (hab : a + 2 * ℓ ≤ b) (hb : b + 2 * ℓ ≤ L - 1)
    (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q)
    (hH : (∑ α, F α).IsHermitian) {u η₀ η₁ : ℝ} (hnorm : ‖∑ α, F α‖ ≤ u)
    (h01 : η₀ < η₁) (h1u : η₁ ≤ u) :
    let H := ∑ α, F α
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    let eig := hS.eigenvalues finrank_euclideanSpace
    let Δ := 4 * Real.exp (-4 * ((ℓ * ℓ : ℕ) : ℝ) * Real.sqrt ((η₁ - η₀) / (u - η₀)))
    ∃ p : Polynomial ℝ, p.natDegree = ℓ * ℓ ∧ p.eval η₀ = 1 ∧
      let K := aeval H (p.map (algebraMap ℝ ℂ))
      Submodule.IsSpectralProjector (Matrix.toEuclideanCLM (𝕜 := ℂ) K)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) H) (hS.eigenvectorBasis finrank_euclideanSpace) eig
        (fun j ↦ p.eval (eig j)) η₀ η₁ Δ ∧
      (∀ j, eig j ≤ η₁ →
        1 - ((ℓ * ℓ : ℕ) : ℝ) * |eig j - η₀| / √((η₁ - η₀) * (u - η₀)) ≤ p.eval (eig j)) ∧
      (∀ δ : Fin 2,
        let J := interval L (a + ℓ + δ.val) (b + ℓ + 1)
        operatorSchmidtRank (K.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) J)
            (ManyBody.cutEquiv (fun _ ↦ Fin q) J)) ≤
            (q * (ℓ * ℓ)) ^ (17 * (ℓ + ℓ * ℓ / (2 * ℓ))) ∧
          operatorSchmidtRank (K.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) J)
              (ManyBody.cutEquiv (fun _ ↦ Fin q) J)) ≤
            (q * ℓ) ^ (68 * ℓ)) := by
  intro H hS eig Δ
  have hupper : ∀ j, (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues
      finrank_euclideanSpace j ≤ u := by
    intro j
    have habs := hH.abs_eigenvalues_le (Fintype.equivOfCardEq (Fintype.card_fin _) j)
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at habs
    exact (le_abs_self _).trans (habs.trans hnorm)
  have hk : 1 ≤ ℓ * ℓ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨p, hdeg, hp0, hK, hnear, hrank, -⟩ :=
    exists_two_window_chebyshev_spectral_projector hF hab hb hℓ hH
      (ℓ * ℓ) hk h01 h1u hupper
  refine ⟨p, hdeg, hp0, hK, hnear, fun δ ↦ ⟨hrank δ, (hrank δ).trans ?_⟩⟩
  exact two_cut_rank_degree_sq_le hq hℓ

end TNLean.MPS.AreaLaw.ALVV

end

end GoodProjectorHardTruncation

section GoodProjectorHardTruncationCorollary

/-!
## Corollary 4.6 as one statement

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Corollary `c:goodagsphardtrunc`
(lines 979–1005), hard-truncate the three bulks of a chain cut into five regions at height `t`
and apply the Chebyshev projector of Theorem 4.2 (`thm:Cheby-AGSP`, lines 809–853) to the
truncated Hamiltonian at degree `k = ℓ²`. The corollary asserts, for the same truncated
Hamiltonian, the spectral comparisons `e:specclose` and `e:setclose` with the original chain and
a projector with `D = (dℓ)^{O(ℓ)}` and `Δ = e^{−Ω(ℓ² √(η₁ − η₀) / √(t + ℓ))}`.

The corollary is one statement about the truncated Hamiltonian `Ht` of the chain: its spectral
comparison with `H`, and for every `η₀ < η₁` a real polynomial `p` of degree `ℓ²` with `p(η₀) = 1`
such that `p(Ht)` is a spectral projector for `(Ht, η₀, η₁)` with
`Δ = 4 exp(−4ℓ² √((η₁ − η₀)/(3t + 4ℓ − η₀)))` and operator Schmidt rank at most `(qℓ)^{68ℓ}`
between the middle region and its complement.

The three regions may lie at any distance from the ends of the chain and from each other. If the
middle region has more than `2ℓ` sites, `ℓ` spectator sites on each side of the chain give the
two-window form of Theorem 4.2; otherwise its matrix units already bound the rank.

The printed statement, lines 981–997, is quoted in
`docs/paper-gaps/alvv16_approximation_parameters.tex`, subsection "The window range of
Corollary 4.6".

Every upper window `η₁ > η₀` is covered, as in the source. For `η₁ ≤ 3t + 4ℓ`, the norm bound
of `Ht`, the polynomial is the Chebyshev projector; above it no eigenvalue of `Ht` reaches `η₁`,
the contraction condition is vacuous, and the polynomial is `(η₀ + 1 - x)^{ℓ²}`,
with the same rank bound.
-/

noncomputable section

namespace TNLean.MPS.AreaLaw.ALVV

/-- A projector of degree `k` for every upper window: the Chebyshev projector when `η₁` is at most
the norm bound `u`, and `(η₀ + 1 - x) ^ k` above it, where no eigenvalue reaches `η₁`.
Auxiliary to ALVV, arXiv:1602.08828v2, `c:goodagsphardtrunc`, lines 979–1005. -/
private theorem exists_projector_of_norm_le {L q : ℕ}
    {M : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hM : M.IsHermitian) (k : ℕ)
    {u η₀ η₁ : ℝ} (hnorm : ‖M‖ ≤ u) (h01 : η₀ < η₁) :
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
    ∃ p : Polynomial ℝ, p.natDegree = k ∧ p.eval η₀ = 1 ∧
      Submodule.IsSpectralProjector
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (aeval M (p.map (algebraMap ℝ ℂ))))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M) (hS.eigenvectorBasis finrank_euclideanSpace)
        (hS.eigenvalues finrank_euclideanSpace)
        (fun j ↦ p.eval (hS.eigenvalues finrank_euclideanSpace j)) η₀ η₁
        (4 * Real.exp (-4 * (k : ℝ) * Real.sqrt ((η₁ - η₀) / (u - η₀)))) := by
  intro hS
  have hupper : ∀ j, hS.eigenvalues finrank_euclideanSpace j ≤ u := by
    intro j
    have habs := hM.abs_eigenvalues_le (Fintype.equivOfCardEq (Fintype.card_fin _) j)
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at habs
    exact (le_abs_self _).trans (habs.trans hnorm)
  have hcomm (p : Polynomial ℝ) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (aeval M (p.map (algebraMap ℝ ℂ))) =
        aeval (Matrix.toEuclideanCLM (𝕜 := ℂ) M) (p.map (algebraMap ℝ ℂ)) :=
    (aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) M _).symm
  by_cases h1u : η₁ ≤ u
  · obtain ⟨p, hdeg, hp0, hK, -⟩ := Submodule.exists_isSpectralProjector_chebyshev_one_sub_le
      (Matrix.toEuclideanCLM (𝕜 := ℂ) M) hS finrank_euclideanSpace k h01 h1u hupper
    refine ⟨p, hdeg, hp0, ?_⟩
    rw [hcomm, ← TNLean.MPS.AreaLaw.ALVV.two_mul_exp_sq_eq]
    exact hK
  · obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, p = (C (η₀ + 1) - X) ^ k := ⟨_, rfl⟩
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [hp, natDegree_pow, show C (η₀ + 1) - X = -(X - C (η₀ + 1)) by ring, natDegree_neg,
        natDegree_X_sub_C, mul_one]
    · rw [hp, eval_pow, eval_sub, eval_C, eval_X, add_sub_cancel_left, one_pow]
    · rw [hcomm]
      refine Submodule.isSpectralProjector_aeval _ hS finrank_euclideanSpace p (fun x hx ↦ ?_)
        fun j hj ↦ absurd (hj.trans (hupper j)) h1u
      simp only [hp, eval_pow, eval_sub, eval_C, eval_X]
      exact one_le_pow₀ (by linarith only [hx])

/-- **Corollary 4.6: a good projector after hard truncation of three regions** (ALVV,
arXiv:1602.08828v2, Corollary `c:goodagsphardtrunc`, lines 979–1005, eqs. `e:specclose` and
`e:setclose`).

Let `0 ≤ hᵢ ≤ 1` be nearest-neighbour terms of a chain of `L` qudits of dimension `q`, and let
`0 ≤ a ≤ b ≤ L`, so that the chain is the union of the contiguous regions `[0, a)`, `[a, b)` and
`[b, L)`. Any of them may be short or empty. The bulks are the sites at distance at least `ℓ` from
the cuts, `[0, a + 1 - ℓ)`, `[a + ℓ, b - ℓ)` and `[b + ℓ - 1, L)`, as far as they exist.
* The original Hamiltonian `H` and its hard truncation `Ht` are both centred at the sum of the
  five actual regional minima. `Ht` truncates the three bulks at height `t ≥ 0` above their own
  minima.
* Constructed, not assumed: the regional minima, a common unit regional ground vector, and the
  centred ground energy `E₀ ∈ [0, 4]` of `H`.

Then:
* `Ht ≤ H` and `‖Ht‖ ≤ 3t + 4ℓ`.
* For every `η ≥ 0` with `19 + η ≤ t`, put `ξ = 288 e^{11/8} e^{−(t−η)/8}`:
  * the ordered eigenvalues of `Ht` below `E₀ + η` lie at most `ξ` below those of `H`
    (eq. `e:specclose`);
  * the ground energies satisfy `E₀′ ≤ E₀ ≤ E₀′ + ξ`;
  * if `η > 0`, then for every `δ > 0` the low-energy spaces are `δ`-close in both directions
    after the window is enlarged to `η′ = η + ξ + 2ξ √(⌈η/(2ξ)⌉/δ)` (eq. `e:setclose`).
* For every `η₀ < η₁` there is a real polynomial `p` of degree `ℓ²` with `p(η₀) = 1` such that
  `p(Ht)` is a spectral projector for `(Ht, η₀, η₁)` with
  `Δ = 4 exp(−4ℓ² √((η₁ − η₀)/(3t + 4ℓ − η₀)))` and operator Schmidt rank at most `(qℓ)^{68ℓ}`
  between `[a, b)` and its complement. This is the form `D = (dℓ)^{O(ℓ)}`,
  `Δ = e^{−Ω(ℓ² √(η₁ − η₀)/√(t + ℓ))}` of the source.

The constants and the cutoff are those of the module's local fix. -/
theorem exists_hard_truncation_good_projector
    (L q a b ell : ℕ) (t : ℝ) (hq : 0 < q) (hell : 1 ≤ ell) (ht0 : 0 ≤ t)
    (hab : a ≤ b) (hbL : b ≤ L) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k2 : ℕ := min (a + ell) L
    let k3 : ℕ := max k2 (b - ell)
    let k4 : ℕ := max k3 (min (b + ell - 1) L)
    let k : Fin 6 → ℕ := ![0, a + 1 - ell, k2, k3, k4, L]
    let I : Fin 5 → Finset (Fin (L - 1)) := fun j ↦
      Finset.univ.filter (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
      fun j ↦ ∑ i ∈ I j, Φ.term i
    let J : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈ ({a + 1 - ell, k2, k3, k4} : Finset ℕ))
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let jmin : Fin (Fintype.card (Fin L → Fin q)) :=
      ⟨Fintype.card (Fin L → Fin q) - 1,
        Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨fun _ ↦ (Fin.mk (0 : ℕ) hq : Fin q)⟩) one_pos⟩
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x : (Fin L → Fin q) → ℂ),
      let S := ∑ j, e j
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian - (S : ℂ) • 1
      let Ht : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        (∑ j, ((if j ∈ K then cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
          (e j : ℂ) • 1)) + Y
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      ∃ (hH : H.IsHermitian) (hHt : Ht.IsHermitian),
        let bH := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
          finrank_euclideanSpace
        let bHt := (isSymmetric_toEuclideanLin_iff.mpr hHt).eigenvectorBasis
          finrank_euclideanSpace
        let E0' := hHt.eigenvalues₀ jmin
        let eigHt := (isSymmetric_toEuclideanLin_iff.mpr hHt).eigenvalues finrank_euclideanSpace
        hH.eigenvalues₀ jmin = E0 ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧ Ht ≤ H ∧
        ‖Ht‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
        (∀ η : ℝ, 0 ≤ η → 19 + η ≤ t →
          let ξ : ℝ := (288 * Real.exp (11 / 8)) * Real.exp (-(t - η) / 8)
          (∀ i, hHt.eigenvalues₀ i ≤ E0 + η →
            hHt.eigenvalues₀ i ≤ hH.eigenvalues₀ i ∧
              hH.eigenvalues₀ i ≤ hHt.eigenvalues₀ i + ξ) ∧
          E0' ≤ E0 ∧ E0 ≤ E0' + ξ ∧
          (0 < η → ∀ δ : ℝ, 0 < δ →
            let η' : ℝ := η + ξ + 2 * ξ * Real.sqrt ((⌈η / (2 * ξ)⌉₊ : ℝ) / δ)
            Submodule.IsCloseTo δ
              (Submodule.spectralSpanLE bHt hHt.eigenvalues₀ (E0' + η'))
              (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E0 + η)) ∧
            Submodule.IsCloseTo δ
              (Submodule.spectralSpanLE bH hH.eigenvalues₀ (E0 + η'))
              (Submodule.spectralSpanLE bHt hHt.eigenvalues₀ (E0' + η)))) ∧
        ∀ η₀ η₁ : ℝ, η₀ < η₁ →
          ∀ Δ : ℝ, Δ = 4 * Real.exp (-4 * ((ell * ell : ℕ) : ℝ) *
            Real.sqrt ((η₁ - η₀) / (3 * t + 4 * (ell : ℝ) - η₀))) →
          ∃ p : Polynomial ℝ, p.natDegree = ell * ell ∧ p.eval η₀ = 1 ∧
            Submodule.IsSpectralProjector
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (aeval Ht (p.map (algebraMap ℝ ℂ))))
              (Matrix.toEuclideanCLM (𝕜 := ℂ) Ht)
              bHt eigHt (fun j ↦ p.eval (eigHt j)) η₀ η₁
              Δ ∧
            operatorSchmidtRank ((aeval Ht (p.map (algebraMap ℝ ℂ))).reindex
              (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L a b))
              (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L a b))) ≤ (q * ell) ^ (68 * ell) := by
  intro k2 k3 k4 k I A J Y K jmin
  have h12 : a + 1 - ell ≤ k2 := by omega
  have h23 : k2 ≤ k3 := le_max_left _ _
  have h34 : k3 ≤ k4 := le_max_left _ _
  have h4L : k4 ≤ L := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨e, E0, x, z, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low, hE0ge, hE0le4,
      hnorm, -, hBle, hres⟩ :=
    TNLean.MPS.AreaLaw.exists_five_region_independent_truncation_residual
      L q (a + 1 - ell) k2 k3 k4 ell t hq hell ht0 h12 (by omega) h23 h34 (by omega) h4L Φ h0 h1
  with_reducible_and_instances
    obtain ⟨_, _, hAs, hApos, hYpos, _, _, hHsum⟩ :=
      ManyBody.BondInteraction.five_region_original_bond_data L q (a + 1 - ell) k2 k3 k4
        h12 h23 h34 h4L Φ h0 h1
  refine ⟨e, E0, x, ?_⟩
  intro S H Ht
  let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
  have hAh (j : Fin 5) : (A j).IsHermitian := (hApos j).1.isHermitian
  have hHB : H = (∑ j, (A j - (e j : ℂ) • 1)) + Y := by
    change Φ.hamiltonian - ((∑ j, e j : ℝ) : ℂ) • 1 = _
    rw [← hcenter]
    simp only [Finset.notMem_empty, ite_false]
    rfl
  have hle : Ht ≤ H := (hBle K).trans_eq hcenter
  have hH : H.IsHermitian := by
    rw [hHB]
    exact isHermitian_of_posSemidef_sub_smul (by simpa only [Finset.notMem_empty, ite_false]
      using hE0low)
  have hHt : Ht.IsHermitian :=
    isHermitian_three_bulk_truncated A Y e t K hAh hYpos.isHermitian
  have hBH : (∑ j, ((if j ∈ (∅ : Finset (Fin 5)) then cfc (fun r : ℝ ↦ min r (e j + t)) (A j)
      else A j) - (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ))) + Y = H := by
    simp only [Finset.notMem_empty, ite_false]
    exact hHB.symm
  have hlastH : hH.eigenvalues₀ jmin = E0 := by
    have hz' : H *ᵥ z = (E0 : ℂ) • z := by rw [← hBH]; exact hz
    have hlow' : (H - (E0 : ℂ) • 1).PosSemidef := by rw [← hBH]; exact hE0low
    have hmin : minEigenvalue hH = E0 := by
      simpa using hH.minEigenvalue_eq_add_of_centered_ground 0 E0 z hzunit
        (by simpa using hz') (by simpa using hlow')
    exact hH.eigenvalues₀_last_eq_minEigenvalue.trans hmin
  have hresidual (η : ℝ) (hη : 0 ≤ η) (ht : 19 + η ≤ t) :
      ‖(ι H - ι Ht).domRestrict
          (Submodule.spectralSpanLE
            ((isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis finrank_euclideanSpace)
            hH.eigenvalues₀ (E0 + η))‖ ≤
          (288 * Real.exp (11 / 8)) * Real.exp (-(t - η) / 8) ∧
      ‖(ι H - ι Ht).domRestrict
          (Submodule.spectralSpanLE
            ((isSymmetric_toEuclideanLin_iff.mpr hHt).eigenvectorBasis finrank_euclideanSpace)
            hHt.eigenvalues₀ (E0 + η))‖ ≤
          (288 * Real.exp (11 / 8)) * Real.exp (-(t - η) / 8) := by
    have r1 := hres ∅ η hη ht hH.eigenvectorBasis hH.eigenvalues (fun j ↦ by
      beta_reduce; rw [hBH]; exact hH.toEuclideanCLM_eigenvectorBasis j)
    have r2 := hres K η hη ht hHt.eigenvectorBasis hHt.eigenvalues (fun j ↦
      hHt.toEuclideanCLM_eigenvectorBasis j)
    beta_reduce at r1 r2
    rw [hBH, map_sub, hH.spectralSpanLE_eigenvectorBasis_eq] at r1
    rw [hBH, map_sub, hHt.spectralSpanLE_eigenvectorBasis_eq] at r2
    exact ⟨r1, r2⟩
  have hbulk (j : Fin 5) (c : ℝ) (lo hi : ℕ)
      (hR : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (A j) (interval L lo hi)) :
      cfc (fun r : ℝ ↦ min r (e j + t)) (A j) - (c : ℂ) • 1 ∈
        ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L lo hi : Finset (Fin L)) :=
    sub_mem (ManyBody.cfc_mem_supportedOperators _ hR)
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
  have hrank (P : Polynomial ℂ) (hP : P.natDegree ≤ ell * ell) :
      operatorSchmidtRank ((aeval Ht P).reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L a b))
        (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L a b))) ≤ (q * ell) ^ (68 * ell) := by
    by_cases hlong : a + 2 * ell < b
    · have hdecomp : Ht = (∑ i with a ≤ i.val + ell ∧ i.val + ell < a + 2 * ell, Φ.term i) +
          (∑ i with b - 1 ≤ i.val + ell ∧ i.val + ell < b - 1 + 2 * ell, Φ.term i) +
          (cfc (fun r : ℝ ↦ min r (e 0 + t)) (A 0) - ((e 0 + e 1 + e 3 : ℝ) : ℂ) • 1) +
          (cfc (fun r : ℝ ↦ min r (e 2 + t)) (A 2) - (e 2 : ℂ) • 1) +
          (cfc (fun r : ℝ ↦ min r (e 4 + t)) (A 4) - (e 4 : ℂ) • 1) := by
        rw [sum_two_window_bonds_eq hell hlong hbL rfl (show k2 = a + ell by omega)
          (show k3 = b - ell by omega) (show k4 = _ by omega) Φ]
        simp only [Ht, Fin.sum_univ_five, K]
        simp (config := { decide := true }) only [ite_true, ite_false]
        push_cast
        simp only [add_smul]
        change _ = A 1 + A 3 + Y + _ + _ + _
        abel
      rw [hdecomp]
      refine (AKLV.operatorSchmidtRank_aeval_middle_interval_le_pow Φ _ _ _
        (hbulk 0 _ _ _ (hAs 0)) (hbulk 2 _ _ _ ?_) (hbulk 4 _ _ _ ?_) hell hlong hbL ⟨0, hq⟩
        (ell * ell) (Nat.mul_pos hell hell) P hP).trans (two_cut_rank_degree_sq_le hq hell)
      · exact (hAs 2).mono fun i hi ↦ by
          have hi' := ManyBody.mem_interval.mp hi
          exact ManyBody.mem_interval.mpr (show a + ell ≤ i.val ∧ i.val < b - ell from by
            change k2 ≤ i.val ∧ i.val < k3 at hi'; omega)
      · exact (hAs 4).mono fun i hi ↦ by
          have hi' := ManyBody.mem_interval.mp hi
          exact ManyBody.mem_interval.mpr (show b + ell - 1 ≤ i.val ∧ i.val < L from by
            change k4 ≤ i.val ∧ i.val < L at hi'; omega)
    · -- A region of at most `2ℓ` sites has at most `q ^ (4ℓ)` matrix units.
      refine (operatorSchmidtRank_le_card_sq _).trans ?_
      have hcard : (interval L a b).card ≤ 2 * ell :=
        (ManyBody.card_interval_le _ _).trans (by omega)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
      calc q ^ ((interval L a b).card * 2) ≤ q ^ (68 * ell) :=
            Nat.pow_le_pow_right hq (by omega)
        _ ≤ (q * ell) ^ (68 * ell) := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hell) _
  beta_reduce at hnorm
  refine ⟨hxunit, hx, hlo, hH, hHt, ?_⟩
  intro bH bHt E0' eigHt
  refine ⟨hlastH, hE0ge, hE0le4, hle, hnorm, ?_, fun η₀ η₁ h01 Δ hΔ ↦ ?_⟩
  swap
  · obtain ⟨p, hdeg, hp0, hK⟩ :=
      exists_projector_of_norm_le hHt (ell * ell) hnorm h01
    exact ⟨p, hdeg, hp0, hΔ ▸ hK, hrank _ ((natDegree_map _).trans hdeg).le⟩
  intro η hη ht ξ
  obtain ⟨hrH, hrF⟩ := hresidual η hη ht
  have hξ : 0 < ξ := by positivity
  have hg1 : E0' ≤ E0 := hlastH ▸ hHt.eigenvalues₀_mono hH hle jmin
  have hg2 : E0 ≤ E0' + ξ := by
    have := hH.eigenvalues₀_le_add_of_norm_domRestrict_low_le hHt (E0 + η) ξ hrF jmin
      (by linarith only [hHt, hη, hg1])
    rwa [hlastH] at this
  refine ⟨fun i hi ↦ ⟨hHt.eigenvalues₀_mono hH hle i,
    hH.eigenvalues₀_le_add_of_norm_domRestrict_low_le hHt (E0 + η) ξ hrF i hi⟩, hg1, hg2, ?_⟩
  intro hη0 δ hδ
  have hgen := hH.groundEnergy_compare_and_isCloseTo_spectralSpanLE_of_norm_domRestrict_le
    hHt hle η ξ δ hη0 hξ hδ
  dsimp only at hgen
  rw [hlastH] at hgen
  obtain ⟨_, _, c1, c2⟩ := hgen hrH hrF
  exact ⟨c1, c2⟩

end TNLean.MPS.AreaLaw.ALVV

end

end GoodProjectorHardTruncationCorollary

end GoodProjectorHardTruncationSection
