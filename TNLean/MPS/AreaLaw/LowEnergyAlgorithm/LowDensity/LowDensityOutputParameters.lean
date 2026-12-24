/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.LowEnergy.WindowExtraction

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
  have hH0 : 0 ≤ H := by rw [hH_eq]; exact hM0
  have hH1 : H ≤ 1 := by rw [hH_eq]; exact hM1
  have hH0_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hH0
  have h1H_psd : (1 - H).PosSemidef := Matrix.le_iff.mp hH1
  -- Every eigenvalue of `H` lies in `[0, 1]`.
  have heig_nonneg : ∀ j, 0 ≤ hRaw.eigenvalues j :=
    fun j ↦ hH0_psd.eigenvalues_nonneg j
  have heig_le_one : ∀ j, hRaw.eigenvalues j ≤ 1 := by
    intro j
    let v := hRaw.eigenvectorBasis j
    let vf : (Fin 2 → Fin 2) → ℂ := fun x ↦ v.ofLp x
    have hv_norm : ‖v‖ = 1 := hRaw.eigenvectorBasis.orthonormal.1 j
    have hv_inner : star vf ⬝ᵥ vf = 1 := by
      have h1 : inner ℂ v v = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    have hv_eig : H *ᵥ vf = (hRaw.eigenvalues j : ℂ) • vf :=
      hRaw.mulVec_eigenvectorBasis j
    have hq := h1H_psd.dotProduct_mulVec_nonneg vf
    have hval : star vf ⬝ᵥ (1 - H) *ᵥ vf = 1 - (hRaw.eigenvalues j : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
        hv_inner, smul_eq_mul, mul_one]
    rw [hval] at hq
    have hre : 0 ≤ (1 - (hRaw.eigenvalues j : ℂ)).re := (RCLike.nonneg_iff.mp hq).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  -- `minEigenvalue hRaw = 0`, attained at `e0 = Pi.single z0 1`.
  have hmin_ge : 0 ≤ minEigenvalue hRaw := by
    obtain ⟨j, hj⟩ := minEigenvalue_achieved hRaw
    rw [← hj]
    exact heig_nonneg j
  have hmin_le : minEigenvalue hRaw ≤ 0 := by
    have hsub := sub_minEigenvalue_smul_one_posSemidef hRaw
    let e0 : ManyBody.Config (fun _ : Fin 2 ↦ Fin 2) → ℂ := Pi.single z0 1
    have hHe0 : H *ᵥ e0 = 0 := by
      ext x
      rw [hH_eq]
      simp only [M, e0, d, Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hxz : x = z0
      · subst hxz; simp
      · simp [hxz]
    have hq := hsub.dotProduct_mulVec_nonneg e0
    have hval : star e0 ⬝ᵥ (H - (minEigenvalue hRaw : ℂ) • 1) *ᵥ e0 =
        -(minEigenvalue hRaw : ℂ) := by
      rw [Matrix.sub_mulVec, hHe0, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
      have hdot : star e0 ⬝ᵥ e0 = 1 := by
        simp [e0, dotProduct, Pi.single_apply]
      rw [hdot, mul_one]
    rw [hval] at hq
    have hre : 0 ≤ (-(minEigenvalue hRaw : ℂ)).re := (RCLike.nonneg_iff.mp hq).1
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  have hmin_eq : minEigenvalue hRaw = 0 := le_antisymm hmin_le hmin_ge
  -- Therefore `G 1 = ⊤`, so `finrank (G 1) = 4`.
  have hG_top : Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← hRaw.eigenvectorBasis.sum_repr' x]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, by rw [hmin_eq, zero_add]; exact heig_le_one j, rfl⟩
  have hdim : Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1)) = 4 := by
    rw [hG_top, finrank_top]
    simp
  with_reducible refine ⟨hdim, fun hex ↦ ?_⟩
  obtain ⟨ψ, hψ, hE⟩ : ∃ ψ : Fin (Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1))) → EuclideanSpace ℂ (Fin 2 → Fin 2),
      Orthonormal ℂ ψ ∧ ∀ i, (inner ℂ (ψ i) (Matrix.toEuclideanLin H (ψ i))).re ≤
        minEigenvalue hRaw + 1 - 1 / 2 + 1 / 100 := by
    with_reducible exact hex
  -- Build the unitary matrix `U` whose columns are `ψ ∘ e`, where `e : (Fin 2 → Fin 2) ≃ Fin 4`.
  let e : (Fin 2 → Fin 2) ≃ Fin (Module.finrank ℂ
      (Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
        (minEigenvalue hRaw + 1))) :=
    Fintype.equivOfCardEq (by simp [hdim])
  let U : Matrix (ManyBody.Config (fun _ : Fin 2 ↦ Fin 2))
      (ManyBody.Config (fun _ : Fin 2 ↦ Fin 2)) ℂ := fun x y ↦ (ψ (e y)).ofLp x
  have hUHU : Uᴴ * U = 1 := by
    ext y₁ y₂
    change (∑ x : Fin 2 → Fin 2, star ((ψ (e y₁)).ofLp x) * (ψ (e y₂)).ofLp x) =
      if y₁ = y₂ then 1 else 0
    have hinner : ∑ x : Fin 2 → Fin 2, star ((ψ (e y₁)).ofLp x) * (ψ (e y₂)).ofLp x =
        inner ℂ (ψ (e y₁)) (ψ (e y₂)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp hψ]
    simp
  have hUUH : U * Uᴴ = 1 := mul_eq_one_comm.mp hUHU
  have htrace_eq : ∑ y : Fin 2 → Fin 2, inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y))) =
      H.trace := by
    have h1 : ∑ y : Fin 2 → Fin 2, inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y))) =
        (Uᴴ * H * U).trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      calc inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))
          = ∑ x : Fin 2 → Fin 2, star ((ψ (e y)).ofLp x) *
              ∑ z : Fin 2 → Fin 2, H x z * (ψ (e y)).ofLp z := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [mul_comm]
            rfl
        _ = ∑ z : Fin 2 → Fin 2, (∑ x : Fin 2 → Fin 2, star ((ψ (e y)).ofLp x) * H x z) *
              (ψ (e y)).ofLp z := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            ring
        _ = (Uᴴ * H * U) y y := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Matrix.mul_apply]
            rfl
    rw [h1, Matrix.trace_mul_cycle, hUUH, Matrix.one_mul]
  have hH_trace : H.trace = (27 / 10 : ℂ) := by
    rw [hH_eq]
    simp only [M, Matrix.trace_diagonal, d]
    have hcard : (Finset.univ : Finset (Fin 2 → Fin 2)).card = 4 := by simp
    have hsum : ∑ x : Fin 2 → Fin 2, (if x = z0 then (0 : ℂ) else 9 / 10) =
        ((Finset.univ.erase z0).card : ℂ) * (9 / 10 : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      simp only [↓reduceIte, zero_add]
      have hconst : ∑ x ∈ Finset.univ.erase z0, (if x = z0 then (0 : ℂ) else 9 / 10) =
          ∑ _x ∈ Finset.univ.erase z0, (9 / 10 : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ z0), hcard]
    norm_num
  have hsum_re : ∑ y : Fin 2 → Fin 2,
      (inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))).re = 27 / 10 := by
    have h := congrArg Complex.re htrace_eq
    rw [Complex.re_sum, hH_trace] at h
    norm_num at h
    exact h
  have hsum_le : ∑ y : Fin 2 → Fin 2,
      (inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))).re ≤ 4 * (51 / 100 : ℝ) := by
    calc ∑ y : Fin 2 → Fin 2,
            (inner ℂ (ψ (e y)) (Matrix.toEuclideanLin H (ψ (e y)))).re
        ≤ ∑ _y : Fin 2 → Fin 2, (51 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hEy := hE (e y)
            linarith only [hEy, hmin_eq]
      _ = 4 * (51 / 100 : ℝ) := by simp
  linarith only [hsum_re, hsum_le]

end TNLean.MPS.AreaLaw.ALVV

end LowDensityStateCountObstruction
