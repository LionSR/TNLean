/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation
public import QICLean.Analysis.Real.SoftTruncation
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.HardTruncationResidual
import Mathlib.Topology.GDelta.MetrizableSpace
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Spectral.Filter.EnergyTruncation

/-!
# Counterexample to the literal restricted regional energy estimate of ALVV Theorem 5.9

In Arad, Landau, Vazirani, and Vidick (ALVV), arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`
(lines 1424–1437) asks for an operator `Htilde_M` whose minimal energy `eM_tilde` "restricted to
`T_-`" satisfies `|ε_M - eM_tilde| < 1 / 2`, where `ε_M` is the unrestricted minimal energy of
`H_M` on `ℋ_M`.

Whereas the unrestricted minimum of the soft-truncated regional operator on `ℋ_M` determines
`ε_M` to within `1 / 2` (`exists_centered_regional_energy_mpo`), the literal
restricted-to-`T_-` (or `T`) reading is **false** even for a gapped, diagonal, frustrated
nearest-neighbour Hamiltonian on four qubits with `0 ≤ h_i ≤ 1`:

On `Fin 4` qubits partitioned into `L = {0}`, `M = {1, 2}`, `R = {3}`, take
* `h₀ = I - |01⟩⟨01|_{0,1}`,
* `h₁ = (4 / 5) (|01⟩⟨01|_{1,2} + |10⟩⟨10|_{1,2})`,
* `h₂ = I - |01⟩⟨01|_{2,3}`.

Then `0 ≤ h_i ≤ 1`, the global Hamiltonian `H = h₀ + h₁ + h₂` has unique gapped ground state
`|Ω⟩ = |0101⟩` with energy `E₀ = 4 / 5` and spectral gap `γ = 1 / 5` (every other basis state has
energy at least `1`), and `H_M = h₁` has unrestricted minimum energy `ε_M = 0` (attained at
`|0000⟩`). For EVERY subspace `T` such that `G = span{|Ω⟩}` is `δ`-close to `T` (`0 ≤ δ ≤ 1/200`),
every unit vector `ψ ∈ T_- ⊆ T` satisfies
`⟨ψ, H_M ψ⟩ ≥ (4 / 5) (1 - δ) ≥ 199 / 250 = 0.796 > 1 / 2`.
Hence:
1. For any operator `Htilde_M` with `‖Htilde_M - H_M‖ ≤ ρ` (`ρ ≤ 1 / 4`), every unit `ψ ∈ T_-`
   satisfies `⟨ψ, Htilde_M ψ⟩ ≥ 199 / 250 - ρ > 1 / 2`, so `|⟨ψ, Htilde_M ψ⟩ - ε_M| > 1 / 2`.
2. For any soft truncation `Htilde_M = cfc (Real.softTruncation t m) H_M` (`t ≥ 2, m ≥ 2`), every
   unit `ψ ∈ T_-` satisfies `⟨ψ, Htilde_M ψ⟩ ≥ 159 / 250 = 0.636 > 1 / 2`.

By contrast, on the true ground space `G`, the sharp general restricted regional energy interval
for every nearest-neighbour chain `0 ≤ h_i ≤ 1` is `ε_M - ρ ≤ ⟨g, Htilde_M g⟩ ≤ ε_M + 2 + ρ`
(`ground_restricted_regional_energy_bounds`).

See `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.restrictedEnergyCounterexample`: the 4-qubit diagonal bond interaction.
* `TNLean.MPS.AreaLaw.ALVV.restrictedEnergyGroundConfig`: the unique ground configuration `|0101⟩`.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.restrictedEnergyCounterexample_spectral_properties`: `0 ≤ h_i ≤ 1`,
  unrestricted middle minimum `ε_M = 0`, unique gapped ground state `|0101⟩` with energy `4 / 5`
  and gap `1 / 5`.
* `TNLean.MPS.AreaLaw.ALVV.restrictedEnergyCounterexample_approx_gt_half`: refutation of
  `|eM_tilde - ε_M| < 1 / 2` on every `1 / 200`-close subspace `T_- ⊆ T` for every `Htilde_M`
  within `1 / 4` of `H_M`.
* `TNLean.MPS.AreaLaw.ALVV.restrictedEnergyCounterexample_soft_gt_half`: refutation for every
  soft-truncated middle operator `cfc (Real.softTruncation t m) H_M` (`t ≥ 2, m ≥ 2`).
* `TNLean.MPS.AreaLaw.ALVV.ground_restricted_regional_energy_bounds`: sharp general restricted
  regional energy bounds `ε_M - ρ ≤ ⟨g, Htilde_M g⟩ ≤ ε_M + 2 + ρ` for unit ground vectors `g ∈ G`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

/-! ## Four-qubit diagonal counterexample -/

/-- The unique ground configuration `|0101⟩` of `restrictedEnergyCounterexample`. -/
def restrictedEnergyGroundConfig : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- The diagonal energy profile of bond `i : Fin 3` in the 4-qubit counterexample. -/
noncomputable def restrictedEnergyDiag (i : Fin 3) (σ : Fin 4 → Fin 2) : ℝ :=
  match i with
  | ⟨0, _⟩ => if σ 0 = 0 ∧ σ 1 = 1 then 0 else 1
  | ⟨1, _⟩ => if σ 1 ≠ σ 2 then (4 / 5 : ℝ) else 0
  | ⟨2, _⟩ => if σ 2 = 0 ∧ σ 3 = 1 then 0 else 1

private theorem restrictedEnergyDiag_bounds (i : Fin 3) (σ : Fin 4 → Fin 2) :
    0 ≤ restrictedEnergyDiag i σ ∧ restrictedEnergyDiag i σ ≤ 1 := by
  fin_cases i <;> dsimp only [restrictedEnergyDiag] <;> split_ifs <;> constructor <;> norm_num

/-- A diagonal matrix whose entries depend only on the sites of `D` is supported on `D`. -/
theorem isSupportedOn_diagonal_of_depends_only {L q : ℕ} {D : Finset (Fin L)}
    {f : (Fin L → Fin q) → ℂ}
    (hdep : ∀ σ τ : Fin L → Fin q, (∀ v ∈ D, σ v = τ v) → f σ = f τ) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (Matrix.diagonal f) D := by
  refine ⟨fun σ τ ⟨v, _, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · exact Matrix.diagonal_apply_ne f fun h ↦ hne (congrFun h v)
  · have hiff : σ = τ ↔ σ' = τ' := by
      constructor <;> intro heq <;> funext v
      · by_cases hv : v ∈ D
        · rw [← h1 v hv, ← h2 v hv, heq]
        · exact h4 v hv
      · by_cases hv : v ∈ D
        · rw [h1 v hv, h2 v hv, heq]
        · exact h3 v hv
    by_cases hστ : σ = τ
    · subst hστ
      have hστ' : σ' = τ' := hiff.mp rfl
      subst hστ'
      simp [Matrix.diagonal_apply_eq, hdep σ σ' h1]
    · rw [Matrix.diagonal_apply_ne f hστ, Matrix.diagonal_apply_ne f (mt hiff.mpr hστ)]

/-- The 4-qubit nearest-neighbour diagonal bond interaction refuting the literal restricted
regional energy estimate of ALVV Theorem 5.9 (`t:aisgaplessefficient`). -/
noncomputable def restrictedEnergyCounterexample : ManyBody.BondInteraction 4 2 where
  term i := Matrix.diagonal fun σ ↦ (restrictedEnergyDiag i σ : ℂ)
  mem i := by
    change ManyBody.IsSupportedOn (X := fun _ ↦ Fin 2) _ (interval 4 i.val (i.val + 2))
    refine isSupportedOn_diagonal_of_depends_only fun σ τ h ↦ ?_
    have hm : ∀ v : Fin 4, i.val ≤ v.val → v.val < i.val + 2 → σ v = τ v := fun v h1 h2 ↦
      h v (mem_interval.mpr ⟨h1, h2⟩)
    fin_cases i
    · have h0 := hm 0 (by decide) (by decide)
      have h1 := hm 1 (by decide) (by decide)
      simp [restrictedEnergyDiag, h0, h1]
    · have h1 := hm 1 (by decide) (by decide)
      have h2 := hm 2 (by decide) (by decide)
      simp [restrictedEnergyDiag, h1, h2]
    · have h2 := hm 2 (by decide) (by decide)
      have h3 := hm 3 (by decide) (by decide)
      simp [restrictedEnergyDiag, h2, h3]

/-- The 4-qubit counterexample satisfies `0 ≤ h_i ≤ 1`, its global Hamiltonian is diagonal with
unique ground state `|0101⟩` of energy `4 / 5` and spectral gap at least `1 / 5`, and its middle
regional Hamiltonian `H_M = h₁` has unrestricted minimum energy `0`. -/
theorem restrictedEnergyCounterexample_spectral_properties :
    let Φ := restrictedEnergyCounterexample
    let H := Φ.hamiltonian
    let HM := Φ.term 1
    let Ω := restrictedEnergyGroundConfig
    (∀ i : Fin 3, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1) ∧
    H = Matrix.diagonal (fun σ ↦ ((∑ i : Fin 3, restrictedEnergyDiag i σ : ℝ) : ℂ)) ∧
    (∑ i : Fin 3, restrictedEnergyDiag i Ω = 4 / 5) ∧
    (∀ σ : Fin 4 → Fin 2, σ ≠ Ω → (1 : ℝ) ≤ ∑ i : Fin 3, restrictedEnergyDiag i σ) ∧
    HM.PosSemidef ∧
    HM *ᵥ (Pi.single (fun _ : Fin 4 ↦ (0 : Fin 2)) (1 : ℂ)) = 0 ∧
    HM *ᵥ (Pi.single Ω (1 : ℂ)) = ((4 / 5 : ℝ) : ℂ) • Pi.single Ω (1 : ℂ) := by
  intro Φ H HM Ω
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [Matrix.nonneg_iff_posSemidef]
      change (Matrix.diagonal fun σ ↦ (restrictedEnergyDiag i σ : ℂ)).PosSemidef
      rw [Matrix.posSemidef_diagonal_iff]
      intro σ
      exact_mod_cast (restrictedEnergyDiag_bounds i σ).1
    · rw [Matrix.le_iff]
      have hsub : (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) - Φ.term i =
          Matrix.diagonal fun σ ↦ ((1 - restrictedEnergyDiag i σ : ℝ) : ℂ) := by
        ext σ τ
        by_cases h : σ = τ
        · subst h; simp [Φ, restrictedEnergyCounterexample]
        · simp [Φ, restrictedEnergyCounterexample, Matrix.one_apply_ne h,
            Matrix.diagonal_apply_ne _ h]
      rw [hsub, Matrix.posSemidef_diagonal_iff]
      intro σ
      exact_mod_cast sub_nonneg.mpr (restrictedEnergyDiag_bounds i σ).2
  · ext σ τ
    change (∑ i : Fin 3, Φ.term i) σ τ = _
    rw [Matrix.sum_apply]
    by_cases h : σ = τ
    · subst h; simp [Φ, restrictedEnergyCounterexample]
    · simp [Φ, restrictedEnergyCounterexample, Matrix.diagonal_apply_ne _ h]
  · simp [Fin.sum_univ_three, restrictedEnergyDiag, Ω, restrictedEnergyGroundConfig]
  · intro σ hne
    rw [Fin.sum_univ_three]
    have h1 := (restrictedEnergyDiag_bounds 1 σ).1
    by_cases h0 : σ 0 = 0 ∧ σ 1 = 1
    · by_cases h2 : σ 2 = 0 ∧ σ 3 = 1
      · exfalso
        apply hne
        funext j
        fin_cases j
        · exact h0.1
        · exact h0.2
        · exact h2.1
        · exact h2.2
      · have hv0 : 0 ≤ restrictedEnergyDiag 0 σ := (restrictedEnergyDiag_bounds 0 σ).1
        have hv2 : restrictedEnergyDiag 2 σ = 1 := by simp [restrictedEnergyDiag, h2]
        linarith only [hv0, h1, hv2]
    · have hv0 : restrictedEnergyDiag 0 σ = 1 := by simp [restrictedEnergyDiag, h0]
      have hv2 : 0 ≤ restrictedEnergyDiag 2 σ := (restrictedEnergyDiag_bounds 2 σ).1
      linarith only [hv0, h1, hv2]
  · change (Matrix.diagonal fun σ ↦ (restrictedEnergyDiag 1 σ : ℂ)).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro σ
    exact_mod_cast (restrictedEnergyDiag_bounds 1 σ).1
  · ext σ
    simp only [HM, Φ, restrictedEnergyCounterexample, Matrix.mulVec_diagonal, Pi.single_apply,
      Pi.zero_apply]
    split_ifs with h
    · subst h
      change ((restrictedEnergyDiag ⟨1, by decide⟩ fun _ ↦ 0 : ℝ) : ℂ) * 1 = 0
      simp [restrictedEnergyDiag]
    · simp
  · ext σ
    simp only [HM, Φ, restrictedEnergyCounterexample, Matrix.mulVec_diagonal, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      change ((restrictedEnergyDiag ⟨1, by decide⟩ Ω : ℝ) : ℂ) * 1 = ((4 / 5 : ℝ) : ℂ) * 1
      simp [restrictedEnergyDiag, Ω, restrictedEnergyGroundConfig]
    · simp

private theorem norm_sq_ground_entry_ge_of_isCloseTo
    {δ : ℝ} {T : Submodule ℂ (EuclideanSpace ℂ (Fin 4 → Fin 2))}
    (hclose : Submodule.IsCloseTo δ
      (Submodule.span ℂ ({EuclideanSpace.single restrictedEnergyGroundConfig (1 : ℂ)} :
        Set (EuclideanSpace ℂ (Fin 4 → Fin 2)))) T)
    {ψ : EuclideanSpace ℂ (Fin 4 → Fin 2)} (hψT : ψ ∈ T) (hψ1 : ‖ψ‖ = 1) :
    1 - δ ≤ ‖ψ restrictedEnergyGroundConfig‖ ^ 2 := by
  let Ω := restrictedEnergyGroundConfig
  let u : EuclideanSpace ℂ (Fin 4 → Fin 2) := EuclideanSpace.single Ω (1 : ℂ)
  let G : Submodule ℂ (EuclideanSpace ℂ (Fin 4 → Fin 2)) := Submodule.span ℂ {u}
  have hu1 : ‖u‖ = 1 := by simp [u]
  have hproj_ge : 1 - δ ≤ ‖G.starProjection ψ‖ ^ 2 := by
    have h := (Submodule.isCloseTo_iff.mp hclose) ψ hψT
    simpa [hψ1] using h
  have hproj_eq : G.starProjection ψ = (inner ℂ u ψ) • u := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (G.starProjection_apply_mem ψ)
    have hinner : inner ℂ u (G.starProjection ψ) = inner ℂ u ψ := by
      rw [← G.inner_starProjection_left_eq_right,
        G.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton u))]
    have hc_eq : c = inner ℂ u ψ := by
      rw [← hinner, ← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu1]
      simp
    rw [← hc, hc_eq]
  have hnorm_proj : ‖G.starProjection ψ‖ = ‖ψ Ω‖ := by
    rw [hproj_eq, norm_smul, hu1, mul_one]
    have hi : inner ℂ u ψ = ψ Ω := by
      simp [u, EuclideanSpace.inner_single_left]
    rw [hi]
  rwa [hnorm_proj] at hproj_ge

private theorem diagonal_quadForm_ge_ground_term
    (d : (Fin 4 → Fin 2) → ℝ) (hd : ∀ σ, 0 ≤ d σ)
    (ψ : EuclideanSpace ℂ (Fin 4 → Fin 2)) :
    d restrictedEnergyGroundConfig * ‖ψ restrictedEnergyGroundConfig‖ ^ 2 ≤
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun σ ↦ (d σ : ℂ)) ψ)).re := by
  have hsum :
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun σ ↦ (d σ : ℂ)) ψ)).re =
        ∑ σ : Fin 4 → Fin 2, d σ * ‖ψ σ‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hmv : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun τ ↦ (d τ : ℂ)) ψ) σ =
        (d σ : ℂ) * ψ σ := Matrix.mulVec_diagonal (fun τ ↦ (d τ : ℂ)) ψ.ofLp σ
    rw [hmv, Pi.star_apply]
    have hmul : (d σ : ℂ) * ψ σ * star (ψ σ) =
        (d σ : ℂ) * ((starRingEnd ℂ) (ψ σ) * ψ σ) := by
      rw [Complex.star_def]; ring
    rw [hmul, Complex.conj_mul']
    norm_cast
  rw [hsum]
  exact Finset.single_le_sum (f := fun σ ↦ d σ * ‖ψ σ‖ ^ 2)
    (fun σ _ ↦ mul_nonneg (hd σ) (sq_nonneg _)) (Finset.mem_univ restrictedEnergyGroundConfig)

private theorem toEuclideanCLM_apply_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A + B) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A v + Matrix.toEuclideanCLM (𝕜 := ℂ) B v := by
  ext σ
  exact congrFun (Matrix.add_mulVec A B v.ofLp) σ

/-- **Refutation of the literal restricted regional energy estimate of ALVV Theorem 5.9 for every
operator `Htilde` close to `H_M`:** for every `0 ≤ δ ≤ 1/200`, every subspace `T` such that the
unique ground space `G = span{|0101⟩}` is `δ`-close to `T`, every subspace `Tminus ≤ T`, every
unit vector `ψ ∈ Tminus`, and every operator `Htilde` with `‖Htilde - H_M‖ ≤ ρ` (`ρ ≤ 1/4`), the
restricted Rayleigh quotient exceeds `ε_M + 1/2 = 1/2` by at least `199/250 - ρ - 1/2 > 0`.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437;
see `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. -/
theorem restrictedEnergyCounterexample_approx_gt_half
    {δ ρ : ℝ} (hδ : δ ≤ 1 / 200) (hρ : ρ ≤ 1 / 4)
    {T Tminus : Submodule ℂ (EuclideanSpace ℂ (Fin 4 → Fin 2))}
    (hclose : Submodule.IsCloseTo δ
      (Submodule.span ℂ ({EuclideanSpace.single restrictedEnergyGroundConfig (1 : ℂ)} :
        Set (EuclideanSpace ℂ (Fin 4 → Fin 2)))) T)
    (hsub : Tminus ≤ T)
    {ψ : EuclideanSpace ℂ (Fin 4 → Fin 2)} (hψ : ψ ∈ Tminus) (hψ1 : ‖ψ‖ = 1)
    (Htilde : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ)
    (happrox : ‖Htilde - restrictedEnergyCounterexample.term 1‖ ≤ ρ) :
    (199 / 250 : ℝ) - ρ ≤ (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde ψ)).re ∧
    (1 / 2 : ℝ) < |(inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde ψ)).re - 0| := by
  have hprob := norm_sq_ground_entry_ge_of_isCloseTo hclose (hsub hψ) hψ1
  have hHM : (199 / 250 : ℝ) ≤
      (inner ℂ ψ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (restrictedEnergyCounterexample.term 1) ψ)).re := by
    have hdiag := diagonal_quadForm_ge_ground_term (restrictedEnergyDiag 1)
      (fun σ ↦ (restrictedEnergyDiag_bounds 1 σ).1) ψ
    have hval : restrictedEnergyDiag 1 restrictedEnergyGroundConfig = 4 / 5 := by
      change restrictedEnergyDiag ⟨1, by decide⟩ restrictedEnergyGroundConfig = 4 / 5
      simp [restrictedEnergyDiag, restrictedEnergyGroundConfig]
    rw [hval] at hdiag
    change (4 / 5 : ℝ) * ‖ψ restrictedEnergyGroundConfig‖ ^ 2 ≤
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (restrictedEnergyCounterexample.term 1) ψ)).re
      at hdiag
    linarith only [hdiag, hprob, hδ]
  have hdiff :
      |(inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Htilde - restrictedEnergyCounterexample.term 1) ψ)).re| ≤ ρ := by
    calc |(inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Htilde - restrictedEnergyCounterexample.term 1) ψ)).re|
        ≤ ‖inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Htilde - restrictedEnergyCounterexample.term 1) ψ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Htilde - restrictedEnergyCounterexample.term 1) ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Htilde - restrictedEnergyCounterexample.term 1)‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖Htilde - restrictedEnergyCounterexample.term 1‖ := by
          rw [hψ1, one_mul, mul_one]; exact Matrix.l2_opNorm_def _
      _ ≤ ρ := happrox
  have hsplit : (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde ψ)).re =
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (restrictedEnergyCounterexample.term 1) ψ)).re +
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Htilde - restrictedEnergyCounterexample.term 1) ψ)).re := by
    have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde ψ =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (restrictedEnergyCounterexample.term 1) ψ +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - restrictedEnergyCounterexample.term 1) ψ := by
      rw [← toEuclideanCLM_apply_add, add_sub_cancel]
    rw [hlin, inner_add_right, Complex.add_re]
  have habs := abs_le.mp hdiff
  have hge : (199 / 250 : ℝ) - ρ ≤
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde ψ)).re := by
    linarith only [hsplit, hHM, habs.1]
  refine ⟨hge, ?_⟩
  rw [sub_zero, abs_of_pos (by linarith only [hge, hρ])]
  linarith only [hge, hρ]

/-- **Refutation for soft-truncated middle operators `h_{m, t}(H_M)` (`t ≥ 2, m ≥ 2`):**
on the same 4-qubit counterexample, every unit vector `ψ ∈ Tminus ⊆ T` for any `1 / 200`-close
subspace `T` has soft-truncated middle energy at least `159 / 250 = 0.636 > 1 / 2 = ε_M + 1 / 2`.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437;
see `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. -/
theorem restrictedEnergyCounterexample_soft_gt_half
    {δ t : ℝ} {m : ℕ} (hδ : δ ≤ 1 / 200) (ht : 2 ≤ t) (hm : 2 ≤ m)
    {T Tminus : Submodule ℂ (EuclideanSpace ℂ (Fin 4 → Fin 2))}
    (hclose : Submodule.IsCloseTo δ
      (Submodule.span ℂ ({EuclideanSpace.single restrictedEnergyGroundConfig (1 : ℂ)} :
        Set (EuclideanSpace ℂ (Fin 4 → Fin 2)))) T)
    (hsub : Tminus ≤ T)
    {ψ : EuclideanSpace ℂ (Fin 4 → Fin 2)} (hψ : ψ ∈ Tminus) (hψ1 : ‖ψ‖ = 1) :
    (159 / 250 : ℝ) ≤
      (inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (cfc (Real.softTruncation t m) (restrictedEnergyCounterexample.term 1)) ψ)).re ∧
    (1 / 2 : ℝ) < |(inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (cfc (Real.softTruncation t m) (restrictedEnergyCounterexample.term 1)) ψ)).re - 0| := by
  have hht : 0 < t := by linarith only [ht]
  have hdiff_le : ‖cfc (Real.softTruncation t m) (restrictedEnergyCounterexample.term 1) -
      restrictedEnergyCounterexample.term 1‖ ≤ 4 / 25 := by
    have hdiag_cfc : cfc (Real.softTruncation t m) (restrictedEnergyCounterexample.term 1) =
        Matrix.diagonal fun σ ↦
          ((Real.softTruncation t m (restrictedEnergyDiag 1 σ) : ℝ) : ℂ) := by
      change cfc (Real.softTruncation t m)
          (Matrix.diagonal fun σ ↦ (restrictedEnergyDiag 1 σ : ℂ)) = _
      exact Matrix.cfc_diagonal (restrictedEnergyDiag 1) (Real.softTruncation t m)
        ((Set.finite_range _).continuousOn _)
    rw [hdiag_cfc]
    have hsubM :
        Matrix.diagonal (fun σ ↦ ((Real.softTruncation t m (restrictedEnergyDiag 1 σ) : ℝ) : ℂ)) -
        restrictedEnergyCounterexample.term 1 =
        Matrix.diagonal fun σ ↦
          ((Real.softTruncation t m (restrictedEnergyDiag 1 σ) -
            restrictedEnergyDiag 1 σ : ℝ) : ℂ) := by
      ext σ τ
      by_cases h : σ = τ
      · subst h; simp [restrictedEnergyCounterexample]
      · simp [restrictedEnergyCounterexample, Matrix.diagonal_apply_ne _ h]
    rw [hsubM, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanLin
          (Matrix.diagonal fun σ ↦
            ((Real.softTruncation t m (restrictedEnergyDiag 1 σ) -
              restrictedEnergyDiag 1 σ : ℝ) : ℂ))
          x‖ ^ 2 ≤ ((4 / 25 : ℝ) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      have hmv :
          (Matrix.toEuclideanLin
            (Matrix.diagonal fun τ ↦
              ((Real.softTruncation t m (restrictedEnergyDiag 1 τ) -
                restrictedEnergyDiag 1 τ : ℝ) : ℂ)) x) σ =
          ((Real.softTruncation t m (restrictedEnergyDiag 1 σ) -
            restrictedEnergyDiag 1 σ : ℝ) : ℂ) * x σ :=
        Matrix.mulVec_diagonal _ x.ofLp σ
      rw [hmv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hxb := restrictedEnergyDiag_bounds 1 σ
      have hst := Real.softTruncation_bounds t m (restrictedEnergyDiag 1 σ) hht (by omega) hxb.1
      have hxle : restrictedEnergyDiag 1 σ ≤ 4 / 5 := by
        change restrictedEnergyDiag ⟨1, by decide⟩ σ ≤ 4 / 5
        dsimp only [restrictedEnergyDiag]; split_ifs <;> norm_num
      have hdiv : restrictedEnergyDiag 1 σ / t ≤ 2 / 5 := by
        rw [div_le_iff₀ hht]; linarith only [hxle, ht]
      have hpow : (restrictedEnergyDiag 1 σ / t) ^ m ≤ (restrictedEnergyDiag 1 σ / t) ^ 2 :=
        pow_le_pow_of_le_one (div_nonneg hxb.1 hht.le) (by linarith only [hdiv]) hm
      have herr : restrictedEnergyDiag 1 σ - Real.softTruncation t m (restrictedEnergyDiag 1 σ) ≤
          4 / 25 := by
        calc restrictedEnergyDiag 1 σ - Real.softTruncation t m (restrictedEnergyDiag 1 σ)
            ≤ (t / (m : ℝ)) * (restrictedEnergyDiag 1 σ / t) ^ m := hst.2.2.1
          _ ≤ (t / 2) * (restrictedEnergyDiag 1 σ / t) ^ 2 := by
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              exact mul_le_mul (div_le_div_of_nonneg_left hht.le (by norm_num) hm2) hpow
                (pow_nonneg (div_nonneg hxb.1 hht.le) m) (by positivity)
          _ = (restrictedEnergyDiag 1 σ) ^ 2 / (2 * t) := by field_simp [hht.ne']
          _ ≤ (4 / 5 : ℝ) ^ 2 / (2 * 2) := by
              refine div_le_div₀ (by positivity) (pow_le_pow_left₀ hxb.1 hxle 2) (by norm_num)
                (by linarith only [ht])
          _ = 4 / 25 := by norm_num
      have habs : |Real.softTruncation t m (restrictedEnergyDiag 1 σ) - restrictedEnergyDiag 1 σ| ≤
          4 / 25 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst.2.1)]
        exact herr
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact le_of_sq_le_sq hsq (by positivity)
  have hres := restrictedEnergyCounterexample_approx_gt_half hδ (by norm_num : (4 / 25 : ℝ) ≤ 1 / 4)
    hclose hsub hψ hψ1 (cfc (Real.softTruncation t m) (restrictedEnergyCounterexample.term 1))
    hdiff_le
  exact ⟨by linarith only [hres.1], hres.2⟩

/-! ## Sharp general restricted regional energy bounds on the true ground space -/

/-- **Sharp general restricted regional energy bounds:** for every nearest-neighbour bond
interaction `0 ≤ h_i ≤ 1` on `L` qudits (`q > 0`) and every middle interval `M = [l, r)`,
the middle regional Hamiltonian `H_M` has unrestricted minimum `ε_M`, and for every unit ground
vector `g ∈ G` of `H` and every operator `Htilde` with `‖Htilde - H_M‖ ≤ ρ`,
`ε_M - ρ ≤ Re ⟨g, Htilde g⟩ ≤ ε_M + 2 + ρ`.
Sharp replacement for the restricted energy clause of ALVV Theorem 5.9 (`t:aisgaplessefficient`);
see `docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`. -/
theorem ground_restricted_regional_energy_bounds {L q l r : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let H := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    let HM := ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1
    ∃ (eM : ℝ) (xM : (Fin L → Fin q) → ℂ),
      star xM ⬝ᵥ xM = 1 ∧ HM *ᵥ xM = (eM : ℂ) • xM ∧ (HM - (eM : ℂ) • 1).PosSemidef ∧
      ∀ (g : EuclideanSpace ℂ (Fin L → Fin q)), g ∈ G → ‖g‖ = 1 →
        ∀ (Htilde : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (ρ : ℝ),
          ‖Htilde - HM‖ ≤ ρ →
          eM - ρ ≤ (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde g)).re ∧
          (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde g)).re ≤ eM + 2 + ρ := by
  intro config H hH G HM
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨eM, xM, hxM, hHMxM, hCpos, _, hGupper, _⟩ :=
    exists_regional_ground_energy_bound hq hlr hrL Φ h0 h1
  refine ⟨eM, xM, hxM, hHMxM, hCpos, ?_⟩
  intro g hg hg1 Htilde ρ happrox
  have hClow : 0 ≤ (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (HM - (eM : ℂ) • 1) g) g).re :=
    hCpos.isPositive_toEuclideanCLM.re_inner_nonneg_left g
  have hCupp : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (HM - (eM : ℂ) • 1) g) g).re ≤ 2 := by
    simpa [hg1] using hGupper g (by convert hg using 0)
  have hshift :
      (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (HM - (eM : ℂ) • 1) g) g).re =
        (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) HM g)).re - eM := by
    have hsub : Matrix.toEuclideanCLM (𝕜 := ℂ) (HM - (eM : ℂ) • 1) g =
        Matrix.toEuclideanCLM (𝕜 := ℂ) HM g - (eM : ℂ) • g := by
      ext σ
      change ((HM - (eM : ℂ) • 1) *ᵥ g.ofLp) σ = (HM *ᵥ g.ofLp) σ - (eM : ℂ) * g.ofLp σ
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hsub, inner_sub_left, inner_smul_left, Complex.sub_re, inner_self_eq_norm_sq_to_K, hg1]
    have hsym : (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) HM g) g).re =
        (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) HM g)).re := by
      rw [← Complex.conj_re, inner_conj_symm]
    rw [hsym]
    simp
  have hHM_bounds :
      eM ≤ (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) HM g)).re ∧
      (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) HM g)).re ≤ eM + 2 :=
    ⟨by linarith only [hClow, hshift], by linarith only [hCupp, hshift]⟩
  have hdiff : |(inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM) g)).re| ≤ ρ := by
    calc |(inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM) g)).re|
        ≤ ‖inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM) g)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖g‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM) g‖ := norm_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM)‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖Htilde - HM‖ := by rw [hg1, one_mul, mul_one]; exact Matrix.l2_opNorm_def _
      _ ≤ ρ := happrox
  have hsplit : (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde g)).re =
      (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) HM g)).re +
      (inner ℂ g (Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM) g)).re := by
    have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) Htilde g =
        Matrix.toEuclideanCLM (𝕜 := ℂ) HM g +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Htilde - HM) g := by
      rw [← toEuclideanCLM_apply_add, add_sub_cancel]
    rw [hlin, inner_add_right, Complex.add_re]
  have habs := abs_le.mp hdiff
  exact ⟨by linarith only [hsplit, hHM_bounds.1, habs.1],
    by linarith only [hsplit, hHM_bounds.2, habs.2]⟩

end TNLean.MPS.AreaLaw.ALVV
