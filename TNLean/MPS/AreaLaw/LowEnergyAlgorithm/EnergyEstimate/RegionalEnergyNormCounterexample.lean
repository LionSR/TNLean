/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.RestrictedRegionalEnergyCounterexample

/-!
# The regional energy estimate and the norm bound are incompatible

ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`
(lines 1360–1457), assert that `Generate` returns an operator `Htilde_M` on the middle interval
`M` whose norm is `O(γ⁻¹ log γ⁻¹)`, respectively `Õ(log(n) / μ)`, and whose least energy on a
nonzero subspace is within `1 / 2` of the least energy `ε_M` of `H_M`. The two assertions
contradict each other: a matrix with a Rayleigh quotient within `1 / 2` of `ε_M` has norm above
`ε_M - 1 / 2`, and `ε_M` can grow linearly with `n` at a constant spectral gap.

The chain used here has `n` qubits and the diagonal bond terms
`h_0 = (1 + (1 - |00⟩⟨00|)) / 2` and `h_i = (1 + 1 ⊗ |1⟩⟨1|) / 2` for `i ≥ 1`. The unique ground
state is `|0…0⟩`, the gap is `1 / 2`, and the bonds internal to `M = {1, …, n - 2}` have least
energy `(n - 3) / 2`.

The remedy is to centre the operator at the energy estimate, as in
`TNLean.MPS.AreaLaw.ALVV.exists_centered_regional_energy_mpo`; see
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.regionalEnergyChain`: the bond interaction.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.regionalEnergyChain_spectral_properties`: the bounds
  `0 ≤ h_i ≤ 1`, the unique gapped ground state, and the regional least energy.
* `TNLean.MPS.AreaLaw.ALVV.regionalEnergyChain_norm_gt`: every matrix satisfying the energy
  assertion on this chain has norm above `C (log n)^a`, for all `C`, `a` and all large `n`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-- The energy of the bond `{i, i + 1}` in a configuration of `n` qubits: `1 / 2` if the site
`i + 1`, and for `i = 0` also the site `0`, is in the state `0`, and `1` otherwise. -/
noncomputable def regionalEnergyDiag {n : ℕ} (i : Fin (n - 1)) (σ : Fin n → Fin 2) : ℝ :=
  if σ ⟨i.val + 1, by omega⟩ = 0 ∧ (i.val = 0 → σ ⟨i.val, by omega⟩ = 0) then 1 / 2 else 1

private theorem regionalEnergyDiag_bounds {n : ℕ} (i : Fin (n - 1)) (σ : Fin n → Fin 2) :
    1 / 2 ≤ regionalEnergyDiag i σ ∧ regionalEnergyDiag i σ ≤ 1 := by
  unfold regionalEnergyDiag; split_ifs <;> constructor <;> norm_num

/-- The bond terms `(1 + (1 - |00⟩⟨00|)) / 2` on the first bond and `(1 + 1 ⊗ |1⟩⟨1|) / 2` on
every other bond of a chain of `n` qubits. -/
noncomputable def regionalEnergyChain (n : ℕ) : ManyBody.BondInteraction n 2 where
  term i := Matrix.diagonal fun σ ↦ (regionalEnergyDiag i σ : ℂ)
  mem i := by
    refine isSupportedOn_diagonal_of_depends_only fun σ τ h ↦ ?_
    have h1 : σ ⟨i.val + 1, by omega⟩ = τ ⟨i.val + 1, by omega⟩ :=
      h _ (mem_interval.mpr ⟨by simp, by simp⟩)
    have h0 : σ ⟨i.val, by omega⟩ = τ ⟨i.val, by omega⟩ :=
      h _ (mem_interval.mpr ⟨le_rfl, by simp⟩)
    simp only [regionalEnergyDiag, h0, h1]

private theorem partialHamiltonian_regionalEnergyChain {n : ℕ} (s : Finset (Fin (n - 1))) :
    (regionalEnergyChain n).partialHamiltonian s =
      Matrix.diagonal fun σ ↦ ((∑ i ∈ s, regionalEnergyDiag i σ : ℝ) : ℂ) := by
  ext σ τ
  change (∑ i ∈ s, Matrix.diagonal fun σ ↦ (regionalEnergyDiag i σ : ℂ)) σ τ = _
  rw [Matrix.sum_apply]
  by_cases h : σ = τ
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

/-- The chain has bond terms between `0` and `1` and a diagonal Hamiltonian whose value is
`(n - 1) / 2` at `|0…0⟩` and at least `1 / 2` more at every other configuration, so the ground
state is unique with gap `1 / 2`. The internal bonds of `{1, …, n - 2}` have least energy
`(n - 3) / 2`, attained at `|0…0⟩`. -/
theorem regionalEnergyChain_spectral_properties (n : ℕ) (hn : 3 ≤ n) :
    let Φ := regionalEnergyChain n
    let HM := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin (n - 1) ↦ 1 ≤ i.val ∧ i.val + 1 < n - 1))
    let epsM : ℝ := ((n : ℝ) - 3) / 2
    (∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1) ∧
    Φ.hamiltonian = Matrix.diagonal (fun σ ↦ ((∑ i, regionalEnergyDiag i σ : ℝ) : ℂ)) ∧
    (∑ i : Fin (n - 1), regionalEnergyDiag i (fun _ : Fin n ↦ 0) = ((n : ℝ) - 1) / 2) ∧
    (∀ σ : Fin n → Fin 2, σ ≠ (fun _ ↦ 0) →
      ((n : ℝ) - 1) / 2 + 1 / 2 ≤ ∑ i : Fin (n - 1), regionalEnergyDiag i σ) ∧
    (HM - (epsM : ℂ) • 1).PosSemidef ∧
    HM *ᵥ Pi.single (fun _ ↦ 0) 1 = (epsM : ℂ) • Pi.single (fun _ ↦ 0) 1 := by
  intro Φ HM epsM
  have hzero (i : Fin (n - 1)) : regionalEnergyDiag i (fun _ : Fin n ↦ 0) = 1 / 2 := by
    simp [regionalEnergyDiag]
  have hcard : ((Finset.univ.filter
      (fun i : Fin (n - 1) ↦ 1 ≤ i.val ∧ i.val + 1 < n - 1)).card : ℝ) = (n : ℝ) - 3 := by
    have h : (Finset.univ.filter
        (fun i : Fin (n - 1) ↦ 1 ≤ i.val ∧ i.val + 1 < n - 1)).card = n - 3 := by
      rw [← Finset.card_map Fin.valEmbedding, show (Finset.univ.filter
        (fun i : Fin (n - 1) ↦ 1 ≤ i.val ∧ i.val + 1 < n - 1)).map Fin.valEmbedding =
          Finset.Ico 1 (n - 2) by
        ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro hj; exact ⟨⟨j, by omega⟩, by simp only; omega, rfl⟩]
      rw [Nat.card_Ico]; omega
    rw [h, Nat.cast_sub hn]; norm_num
  refine ⟨fun i ↦ ⟨?_, ?_⟩, partialHamiltonian_regionalEnergyChain Finset.univ, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonneg_iff_posSemidef]
    change (Matrix.diagonal fun σ ↦ (regionalEnergyDiag i σ : ℂ)).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro σ
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (regionalEnergyDiag_bounds i σ).1
  · rw [Matrix.le_iff]
    change (1 - Matrix.diagonal fun σ ↦ (regionalEnergyDiag i σ : ℂ)).PosSemidef
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro σ
    exact_mod_cast sub_nonneg.mpr (regionalEnergyDiag_bounds i σ).2
  · simp only [hzero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · intro σ hσ
    obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), regionalEnergyDiag i σ = 1 := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hσ
      by_cases hv0 : v.val = 0
      · refine ⟨⟨0, by omega⟩, ite_eq_right ?_⟩
        rintro ⟨-, h⟩
        exact hv (by rw [← h rfl]; congr 1; exact Fin.ext hv0)
      · refine ⟨⟨v.val - 1, by omega⟩, ite_eq_right ?_⟩
        rintro ⟨h, -⟩
        exact hv (by rw [← h]; congr 1; exact Fin.ext (by simp only; omega))
    have hrest : ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, regionalEnergyDiag j σ :=
      Finset.sum_le_sum fun j _ ↦ (regionalEnergyDiag_bounds j σ).1
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hrest
    push_cast at hrest
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
    linarith only [hrest]
  · change ((regionalEnergyChain n).partialHamiltonian _ - _).PosSemidef
    rw [partialHamiltonian_regionalEnergyChain, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro σ
    have h := Finset.sum_le_sum (s := Finset.univ.filter
      (fun i : Fin (n - 1) ↦ 1 ≤ i.val ∧ i.val + 1 < n - 1))
      fun i _ ↦ (regionalEnergyDiag_bounds i σ).1
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h
    rw [← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr
      ((by ring : epsM = ((n : ℝ) - 3) * (1 / 2)).trans_le h)
  · change (regionalEnergyChain n).partialHamiltonian _ *ᵥ _ = _
    rw [partialHamiltonian_regionalEnergyChain, Matrix.diagonal_mulVec_single]
    simp only [hzero, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
    ext σ
    by_cases h : σ = fun _ ↦ 0
    · subst h; simp [epsM]; ring
    · simp [Pi.single_eq_of_ne h]

/-- **The energy assertion forces a norm linear in `n`.** For all `C` and `a` and all
sufficiently large `n`, a matrix `X` with a unit vector `ψ` whose energy `Re ⟨ψ, X ψ⟩` lies
within `1 / 2` of the least energy `(n - 3) / 2` of the middle interval `{1, …, n - 2}` of
`regionalEnergyChain n` has norm greater than `C (log n)^a`. This refutes the second item of ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437), where the bound is
`Õ(log(n) / μ)` at fixed `μ`, and of Theorem `t:aisefficient` (lines 1360–1369), where the bound
does not depend on `n`; see `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. -/
theorem regionalEnergyChain_norm_gt (C : ℝ) (a : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ)
      (ψ : EuclideanSpace ℂ κ), ‖ψ‖ = 1 →
      |((n : ℝ) - 3) / 2 - (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) X ψ)).re| < 1 / 2 →
      C * Real.log n ^ a < ‖X‖ := by
  have hlog : ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ^ a ≤ x / 4 := by
    have h := ((Real.isLittleO_pow_log_id_atTop (n := a)).const_mul_left C).def
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [h, Filter.eventually_ge_atTop 0] with x hx hx0
    rw [id, Real.norm_of_nonneg hx0] at hx
    linarith only [(Real.le_norm_self _).trans hx]
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hlog)
  refine ⟨max n₁ 9, fun n hn κ _ _ X ψ hψ hX ↦ ?_⟩
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hle : (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) X ψ)).re ≤ ‖X‖ :=
    calc (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) X ψ)).re
        ≤ ‖ψ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X ψ‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖X‖ := by rw [hψ, one_mul, mul_one]; exact (Matrix.l2_opNorm_def _).symm
  linarith only [hn₁ n ((le_max_left _ _).trans hn), hn9, hle, (abs_lt.mp hX).2]

end TNLean.MPS.AreaLaw.ALVV
