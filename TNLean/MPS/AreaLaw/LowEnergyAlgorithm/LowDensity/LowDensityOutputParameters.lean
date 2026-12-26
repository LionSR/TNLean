/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Buffer shortening and state-count obstruction for the low-density algorithm

ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878, outputs states of energy at most
`E₀ + η - μ + δ`. This file proves the buffer-shortening inequalities for the source's buffer
`w = μ / (3 log L)` and records the two-qubit counterexample refuting the printed full-window
state count `r = dim G(η_LD)` (lines 1869–1870).

* `TNLean.MPS.AreaLaw.ALVV.source_buffer_le_window_shortening`,
  `TNLean.MPS.AreaLaw.ALVV.shortened_window_le_source_window`: window shortening for the source
  buffer `w = μ / (3 log L)`.
* `TNLean.MPS.AreaLaw.ALVV.exists_chain_no_orthonormal_full_window_energy_le`: two-qubit
  obstruction showing that the printed state count `r = dim G(η_LD)` cannot in general hold.
-/

@[expose] public section

section LowDensityOutputParameters

namespace TNLean.MPS.AreaLaw.ALVV

/-- The source's buffer `w = μ / (3 log L)`, with the natural logarithm, shortens the window by
at least `μ` over `⌈log₂ L⌉ + 1` levels: `μ ≤ 3w (⌈log₂ L⌉ + 1)` for `L ≥ 2` and `μ ≥ 0`.
Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:alg2`, lines 1869–1878. -/
theorem source_buffer_le_window_shortening {L : ℕ} (hL : 2 ≤ L) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ≤ 3 * (μ / (3 * Real.log L)) * ((Nat.clog 2 L : ℝ) + 1) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log L ≤ clog₂ L · log 2 ≤ clog₂ L + 1`
  have hpow : (L : ℝ) ≤ 2 ^ Nat.clog 2 L := by exact_mod_cast Nat.le_pow_clog (by norm_num) L
  have hlogpow : Real.log L ≤ (Nat.clog 2 L : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hpow
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hc : 0 ≤ (Nat.clog 2 L : ℝ) := Nat.cast_nonneg _
  have hkey : Real.log L ≤ (Nat.clog 2 L : ℝ) + 1 := by nlinarith
  rw [show 3 * (μ / (3 * Real.log L)) = μ / Real.log L by field_simp]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  nlinarith

/-- The energy bound of the low-density output, `E₀ + (η - 3w) + δ` with
`η = η_LD - 3w ⌈log₂ L⌉`, is at most the printed `E₀ + η_LD - μ + δ` for the source's buffer
`w = μ / (3 log L)`, `L ≥ 2` and `μ ≥ 0`. ALVV, arXiv:1602.08828v2, Theorem `t:alg2`,
lines 1869–1870. -/
theorem shortened_window_le_source_window {L : ℕ} (hL : 2 ≤ L) {μ : ℝ} (hμ : 0 ≤ μ)
    (etaLD E₀ δ : ℝ) :
    let w := μ / (3 * Real.log L)
    E₀ + ((etaLD - 3 * w * Nat.clog 2 L) - 3 * w) + δ ≤ E₀ + (etaLD - μ) + δ := by
  intro w
  have h := source_buffer_le_window_shortening hL hμ
  linarith

end TNLean.MPS.AreaLaw.ALVV

end LowDensityOutputParameters

section LowDensityStateCountObstruction

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw.ALVV

open Matrix

/-- **Obstruction to the printed state count `r = dim G(η_LD)` in ALVV Theorem `t:alg2`.**
On a two-qubit nearest-neighbour chain (`L = 2, q = 2`) with `0 ≤ h₀ ≤ 1` and eigenvalues
`{0, 9/10, 9/10, 9/10}`, the window `[E₀, E₀ + 1]` is the entire 4-dimensional space (`r = 4`).
For `μ = 1/2` and `δ = 1/100`, the energy cap `E₀ + η_LD - μ + δ = 51/100` cannot hold for 4
orthonormal states: any orthonormal basis sums to `Tr(H) = 27/10 > 4 · (51/100) = 51/25`.
Thus the printed full-window count `r = dim G(η_LD)` of ALVV, arXiv:1602.08828v2,
Theorem `t:alg2`, lines 1869–1870, is false-source; exact-margin Ritz extraction provides the
guaranteed shortened-window count `dim G(η_LD - μ)`. See
`docs/paper-gaps/alvv16_low_energy_family_scope.tex`. -/
theorem exists_chain_no_orthonormal_full_window_energy_le :
    ∃ (Φ : ManyBody.BondInteraction 2 2) (h0 : ∀ i, 0 ≤ Φ.term i),
      (∀ i, Φ.term i ≤ 1) ∧
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      Module.finrank ℂ (G 1) = 4 ∧
      ¬ ∃ (ψ : Fin (Module.finrank ℂ (G 1)) → EuclideanSpace ℂ (Fin 2 → Fin 2)),
        Orthonormal ℂ ψ ∧
        ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
          minEigenvalue hRaw + 1 - 1 / 2 + 1 / 100 := by
  classical
  let z0 : Fin 2 → Fin 2 := fun _ ↦ 0
  let d : (Fin 2 → Fin 2) → ℂ := fun x ↦ if x = z0 then 0 else (9 / 10 : ℂ)
  let M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := Matrix.diagonal d
  have hM0 : 0 ≤ M := by
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro x
    dsimp only [d]
    split_ifs
    · exact le_rfl
    · rw [Complex.le_def]
      norm_num
  have hM1 : M ≤ 1 := by
    rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) - M =
        Matrix.diagonal (fun x ↦ 1 - d x) := by
      ext x y
      by_cases hxy : x = y <;> simp [M, hxy]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro x
    dsimp only [d]
    split_ifs
    · rw [sub_zero, Complex.le_def]; norm_num
    · rw [Complex.le_def]; norm_num
  let Φ : ManyBody.BondInteraction 2 2 :=
    { term := fun _ ↦ M
      mem := fun i ↦ by
        have hi : ManyBody.interval 2 i.val (i.val + 2) = Finset.univ := by
          ext v
          simp only [ManyBody.mem_interval, Finset.mem_univ, iff_true]
          omega
        rw [hi, ManyBody.supportedOperators_univ]
        trivial }
  have h0 : ∀ i, 0 ≤ Φ.term i := fun _ ↦ hM0
  have h1 : ∀ i, Φ.term i ≤ 1 := fun _ ↦ hM1
  refine ⟨Φ, h0, h1, ?_⟩
  dsimp only
  set H := Φ.hamiltonian
  have hH_eq : H = M := by
    change ∑ i : Fin 1, Φ.term i = M
    simp [Φ]
  let hRaw : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  -- The spectrum of `H` is `{0, 9/10}`.
  have hspec : ∀ z : ℝ, z ∈ spectrum ℝ H ↔ ∃ x, d x = (z : ℂ) := by
    intro z
    rw [← spectrum.algebraMap_mem_iff ℂ, hH_eq, _root_.spectrum_diagonal]
    rfl
  have hspec_bounds : ∀ z ∈ spectrum ℝ H, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    obtain ⟨x, hx⟩ := (hspec z).mp hz
    dsimp only [d] at hx
    split_ifs at hx
    · have : z = 0 := by exact_mod_cast hx.symm
      norm_num [this]
    · have : z = 9 / 10 := Complex.ofReal_injective (by rw [← hx]; norm_num)
      norm_num [this]
  have hmin_eq : minEigenvalue hRaw = 0 :=
    hRaw.minEigenvalue_eq_of_mem_spectrum_of_le 0 ((hspec 0).mpr ⟨z0, by simp [d]⟩)
      fun z hz ↦ (hspec_bounds z hz).1
  -- Therefore `G 1 = ⊤`, so `finrank (G 1) = 4`.
  have hdim : Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1)) = 4 := by
    have hG_top : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [← hRaw.eigenvectorBasis.sum_repr' x]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, ?_, rfl⟩)
      rw [hmin_eq, zero_add]
      exact (hspec_bounds _ (hRaw.eigenvalues_mem_spectrum_real j)).2
    rw [hG_top, finrank_top]
    simp
  with_reducible refine ⟨hdim, fun hex ↦ ?_⟩
  obtain ⟨ψ, hψ, hE⟩ : ∃ ψ : Fin (Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1))) → EuclideanSpace ℂ (Fin 2 → Fin 2),
      Orthonormal ℂ ψ ∧ ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
        minEigenvalue hRaw + 1 - 1 / 2 + 1 / 100 := by
    with_reducible exact hex
  -- The four states form an orthonormal basis, so their energies sum to `Tr H = 27/10`.
  let b : OrthonormalBasis _ ℂ (EuclideanSpace ℂ (Fin 2 → Fin 2)) :=
    OrthonormalBasis.mk hψ (hψ.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, hdim]; simp)).ge
  have hsum : ∑ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re = 27 / 10 := by
    have htr : LinearMap.trace ℂ _ (Matrix.toEuclideanLin H) = 27 / 10 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, hH_eq]
      simp only [M, Matrix.trace_diagonal, d, Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.sum_const, Finset.filter_ne', nsmul_eq_mul]
      rw [Finset.card_erase_of_mem (Finset.mem_univ z0)]
      norm_num
    have h := congrArg Complex.re ((LinearMap.trace_eq_sum_inner _ b).symm.trans htr)
    rw [Complex.re_sum] at h
    norm_num [b] at h ⊢
    exact h
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hE i
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, hmin_eq] at hle
  norm_num at hle

end TNLean.MPS.AreaLaw.ALVV

end LowDensityStateCountObstruction
