/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Entropy.Classical.ProbabilityEntropyRankTails
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.Analysis.Subspace.ViableSubspace
import QICLean.Analysis.Parameter.LowDensityCountParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGViability
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.FrustrationFreeLargeGap
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensity
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensityParameters

/-!
# Mixed-state regional entropy and mutual-information area laws

Every density matrix supported on `G` diagonalizes into a convex combination of pure states in `G`.
Any `δ`-viable regional subspace `S` of dimension at most `R` captures at least `1 - δ` of the
reduced trace mass, whence Ky Fan's principle bounds the spectral tail beyond `R` by `δ`.
Combining the general QICLean mixed-state spectral-tail, maximally-mixed subspace entropy, and
regional subadditivity theorems (`QICLean.ManyBody.Entropy.MixedRegionEntropy`) with the physical
dyadic viable-subspace families yields degenerate ground-space mixed-state regional entropy and
sharp maximally-mixed mutual-information area laws (capped and frustration-free uncapped), and
bandwidth-uniform low-density mixed-state entropy and mutual-information area laws with one
universal constant `K > 0` quantified before `etaLD > 0`.

Supporting ALVV, arXiv:1602.08828v2, Theorems 4.9 (`thm:al-dg`, lines 1048–1099) and 4.11
(`thm:al-ld`, lines 1096–1105).

**Local fix (ground-space cutoff):** Closed spectral cutoffs are retained; see
`https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf`.

**Scope restriction (gap dependence):** General gapped statements use `min gamma 1`;
frustration-free statements eliminate the cap via `gamma ≤ 2`.
See `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (interval)
open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix Kronecker

namespace TNLean.MPS.AreaLaw

section MixedViableSpectralTail

private lemma ne_bot_of_trace_one_range_le {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} {G : Submodule ℂ (EuclideanSpace ℂ α)} (hρ1 : ρ.trace = 1)
    (hsupp : LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G) : G ≠ ⊥ := fun hbot ↦ by
  have hρ0 : ρ = 0 := Matrix.toEuclideanLin.injective (by
    rw [map_zero]; exact LinearMap.ext fun x ↦ (Submodule.mem_bot ℂ).mp (hbot ▸ hsupp ⟨x, rfl⟩))
  rw [hρ0, Matrix.trace_zero] at hρ1; exact zero_ne_one hρ1

private noncomputable def actualRegionSplit
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)] (J : Finset V) :
    EuclideanSpace ℂ ((v : V) → β v) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (ManyBody.RegionConfig β J) ⊗[ℂ]
        EuclideanSpace ℂ (ManyBody.ComplConfig β J)) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _))).trans
    ((EuclideanSpace.basisFun (ManyBody.ComplConfig β J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig β J) ℂ)).repr.symm).trans
    (TensorProduct.commIsometry ℂ (EuclideanSpace ℂ (ManyBody.ComplConfig β J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig β J)))

private theorem actualRegionSplit_symm_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (β : V → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]
    (J : Finset V) (ψ : EuclideanSpace ℂ ((v : V) → β v)) :
    (Submodule.euclideanTensorEquiv (ManyBody.RegionConfig β J) (ManyBody.ComplConfig β J)).symm
      (actualRegionSplit β J ψ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β J) ψ := by
  let σ := ManyBody.RegionConfig β J; let γ := ManyBody.ComplConfig β J
  change (Submodule.euclideanTensorEquiv σ γ).symm (TensorProduct.commIsometry ℂ
    (EuclideanSpace ℂ γ) (EuclideanSpace ℂ σ) (Submodule.euclideanTensorEquiv γ σ _)) = _
  rw [Submodule.euclideanTensorEquiv_symm_comm]; ext ⟨a, b⟩; rfl

private theorem maximallyMixed_mutualInformation_of_interval_bound {L q : ℕ}
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hG : G ≠ ⊥) (M : ℝ)
    (hInt : ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 →
      LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G → ∀ p r' : ℕ, p ≤ r' → r' ≤ L →
        vonNeumannEntropy (ManyBody.regionMatrix ρ (interval L p r'))
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ (interval L p r')).isHermitian ≤
            M) :
    let r := Module.finrank ℂ G
    let ρG : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
    ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧ vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) ∧
      let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρG R)
        (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG R).isHermitian
      (∀ k : ℕ, k ≤ L → S (interval L 0 k) + S (interval L k L) -
          vonNeumannEntropy ρG hρG.isHermitian ≤ 2 * M - Real.log (r : ℝ)) ∧
      (∀ p r' : ℕ, p ≤ r' → r' ≤ L → S (interval L p r') + S (interval L p r')ᶜ -
          vonNeumannEntropy ρG hρG.isHermitian ≤ 3 * M - Real.log (r : ℝ)) := by
  intro r ρG
  have hρG : ρG.PosSemidef := G.maximallyMixedState_posSemidef
  have hρG1 : ρG.trace = 1 := G.trace_maximallyMixedState hG
  have hsupp : LinearMap.range (Matrix.toEuclideanLin ρG) ≤ G :=
    (G.range_toEuclideanLin_maximallyMixedState hG).le
  have hentG : vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) :=
    G.vonNeumannEntropy_maximallyMixedState hG
  refine ⟨hρG, hρG1, hentG, ?_, ?_⟩
  · intro k hkL; rw [hentG]
    linarith only [hInt ρG hρG hρG1 hsupp 0 k (Nat.zero_le k) hkL,
      hInt ρG hρG hρG1 hsupp k L hkL le_rfl]
  · intro p r' hpr hrL
    have hcomplEq : (interval L p r')ᶜ = interval L 0 p ∪ interval L r' L := by
      ext i; simp only [Finset.mem_compl, Finset.mem_union, ManyBody.mem_interval]
      have := i.isLt; omega
    have hcongr := ManyBody.regionMatrix_vonNeumannEntropy_congr_region
      (fun _ : Fin L ↦ Fin q) hρG.isHermitian hcomplEq
    dsimp only; rw [hcongr, hentG]
    linarith only [hInt ρG hρG hρG1 hsupp p r' hpr hrL,
      hInt ρG hρG hρG1 hsupp 0 p (Nat.zero_le p) (hpr.trans hrL),
      hInt ρG hρG hρG1 hsupp r' L hrL le_rfl,
      ManyBody.regionMatrix_vonNeumannEntropy_union_le (fun _ : Fin L ↦ Fin q) hρG hρG1
        (interval L 0 p) (interval L r' L)
        (Finset.disjoint_left.mpr fun i hp hr ↦ by rw [ManyBody.mem_interval] at hp hr; omega)]
end MixedViableSpectralTail
section DGMixedStateEntropy

/-- **Mixed-state regional entropy area law for a degenerate ground space (capped gap).**
One universal constant `C > 0` bounds `S(ρ_J)` for every density matrix `ρ` supported on the full
degenerate ground space `G` and every interval `J = [p, r)`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (`thm:al-dg`, lines 1048–1099). -/
theorem exists_physical_dg_interval_mixed_entropy_bound :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1; let J := interval L p r
      ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef),
        ρ.trace = 1 → LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G →
      vonNeumannEntropy (ManyBody.regionMatrix ρ J)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
        Real.log (Module.finrank ℂ G : ℝ) +
          Cbound / g * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  classical
  obtain ⟨A, hA, _hA21, hphysical⟩ := exists_accuracy_physical_interval_family_and_bootstrap
  let cA : ℝ := 6 + 2 * Real.log (A + 1)
  have hcA : 0 < cA := by
    have := Real.log_nonneg (by linarith only [hA] : 1 ≤ A + 1)
    dsimp only [cA]; linarith only [this]
  have hAp : 0 < A + 1 := by linarith only [hA]
  refine ⟨14872 * (A + 1) * cA + 54, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ρ hρ hρ1 hsupp
  let beta := fun _ : Fin L ↦ Fin q; let Tm := actualRegionSplit beta J
  let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  obtain ⟨_hDq, _hlogDq, W0, hWdim, hW0, haccuracy⟩ :=
    hphysical L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  replace hWdim : Module.finrank ℂ W0 < Module.finrank ℂ G *
      ((q * ⌈A * u ^ 2 / g⌉₊ ^ 2) ^ (22 * ⌈A * u ^ 2 / g⌉₊)) ^ 24 := by
    convert hWdim using 0
  have hq : 2 ≤ q := hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hq1 : 1 ≤ q := Nat.le_trans (by decide) hq
  have hg : 0 < g := lt_min hgamma zero_lt_one; have hg1 : g ≤ 1 := min_le_right _ _
  have hu : 1 ≤ u := by
    have h1 := Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ q)
    have h2 := Real.log_nonneg ((one_le_div hg).2 hg1); dsimp only [u]; linarith only [h1, h2]
  have hrG : 1 ≤ Module.finrank ℂ G :=
    Submodule.one_le_finrank_iff.mpr (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
  let D : ℕ → ℕ := fun i ↦ let m := q * 2 ^ i; let ui := 1 + Real.log (m : ℝ) + Real.log (1 / g)
    (m * ⌈A * ui ^ 2 / g⌉₊ ^ 2) ^ (22 * ⌈A * ui ^ 2 / g⌉₊)
  have hqm (i : ℕ) : q ≤ q * 2 ^ i := Nat.le_mul_of_pos_right q (pow_pos (by decide) i)
  with_reducible_and_instances
    obtain ⟨hp, hsum, hentropy, htailOfViable⟩ := Submodule.mixed_cut_spectral_probability
      (ManyBody.cutEquiv beta J) Tm (actualRegionSplit_symm_eq beta J) G hρ hρ1 hsupp
  let hρJ := ManyBody.regionMatrix_posSemidef beta hρ J
  have htail (i : ℕ) (_ : i < Fintype.card (ManyBody.RegionConfig beta J)) :
      (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (ManyBody.RegionConfig beta J)) ↦
        Module.finrank ℂ G * D 0 ^ 24 * D i ^ 2 ≤ a.val), hρJ.isHermitian.eigenvalues₀ a) ≤
        1 / (2 : ℝ) ^ (i + 1) := by
    let m := q * 2 ^ i
    obtain ⟨_hell, hmD, _hDi, _hlog, Fops, T, Delta, hTG, hGT,
      _hdimT, _hDelta, hbudget, himprove⟩ := haccuracy m (hqm i)
    obtain ⟨hspanDim, hspanViable⟩ := Submodule.viable_enlargement_of_close_improving_target
      Tm G T W0 (Module.finrank ℂ G * D 0 ^ 24) m (D i) Delta (hq1.trans (hqm i)) hmD hW0
      (by simpa only [D, pow_zero, mul_one, u] using hWdim.le) hGT hTG Fops
      (by simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget)
      (fun delta hdelta S hS ↦ himprove S delta hS hdelta)
    have hdenom : (2 : ℝ) ^ (i + 1) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show 2 ^ (i + 1) ≤ 2 * (q * 2 ^ i) by
        rw [pow_succ]; have := Nat.mul_le_mul_right (2 ^ i) hq1; nlinarith only [this])
    exact (htailOfViable (1 / (2 * (m : ℝ))) (⨆ j : Fin (D i ^ 2), W0.map (Fops j).toLinearMap)
      (Module.finrank ℂ G * D 0 ^ 24 * D i ^ 2) hspanDim hspanViable).2.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom)
  exact dg_entropy_coefficient_bound A g u
    (vonNeumannEntropy (ManyBody.regionMatrix ρ J) hρJ.isHermitian) (Module.finrank ℂ G) hg hg1 hu
    (hentropy.symm ▸ Entropy.probabilityEntropy_le_of_logarithmic_rank_tail_bounds q
      (Module.finrank ℂ G) g (22 * (A + 1) * cA / g) D hq hrG hg hg1 (by positivity)
      (fun i ↦ Nat.le_trans (by decide : 1 ≤ 2) (haccuracy (q * 2 ^ i) (hqm i)).2.2.1)
      (fun i ↦ (haccuracy (q * 2 ^ i) (hqm i)).2.2.2.1) _ hp hsum htail)

/-- **Mixed-state regional entropy area law for frustration-free chains (uncapped gap).**
Uses `gap_le_two_of_isFrustrationFree` to replace `min gamma 1` by the uncapped gap `gamma`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (`thm:al-dg`, lines 1085–1099). -/
theorem exists_physical_dg_interval_mixed_entropy_bound_of_isFrustrationFree :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1; let J := interval L p r
      ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef),
        ρ.trace = 1 → LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G →
      vonNeumannEntropy (ManyBody.regionMatrix ρ J)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
        Real.log (Module.finrank ℂ G : ℝ) +
          Cbound / gamma * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  obtain ⟨Cbound, hC, hent⟩ := exists_physical_dg_interval_mixed_entropy_bound
  refine ⟨2 * Cbound, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ρ hρ hρ1 hsupp
  have hγ2 := ALVV.gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  have hinv : 1 / g ≤ 2 / gamma := by
    dsimp only [g]; rcases le_or_gt gamma 1 with h | h
    · rw [min_eq_left h]; exact div_le_div_of_nonneg_right (by norm_num) hgamma.le
    · rw [min_eq_right h.le, div_one]; exact (le_div_iff₀ hgamma).mpr (by linarith only [hγ2])
  have hcoeff : Cbound / g ≤ 2 * Cbound / gamma :=
    ((div_eq_mul_one_div _ _).trans_le (mul_le_mul_of_nonneg_left hinv hC.le)).trans_eq (by ring)
  have hbound : vonNeumannEntropy (ManyBody.regionMatrix ρ J)
      (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
      Real.log (Module.finrank ℂ G : ℝ) +
        Cbound / g * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
    convert hent L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap ρ hρ hρ1
      (by convert hsupp using 0) using 0
  exact hbound.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg
      (by linarith only [Real.log_natCast_nonneg q, log_one_div_min_one_nonneg hgamma]) 3)) _)

/-- **Sharp mutual-information area law for the maximally mixed ground-space projector.**
For `ρ_G = (dim G)⁻¹ • P_G` (`S(ρ_G) = log r`), prefix/suffix cuts obey
`I(A : B)_{ρ_G} ≤ log r + 2 C / g · u³` (coefficient `1` on `log r`) and interior intervals obey
`I(J : Jᶜ)_{ρ_G} ≤ 2 log r + 3 C / g · u³`. Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9. -/
theorem exists_physical_dg_maximallyMixed_mutualInformation_bound :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
        (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G; let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ρG : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
      ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧
        vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) ∧
        let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρG R)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG R).isHermitian
        (∀ k : ℕ, k ≤ L →
          S (interval L 0 k) + S (interval L k L) - vonNeumannEntropy ρG hρG.isHermitian ≤
            Real.log (r : ℝ) + 2 * Cbound / g * u ^ 3) ∧
        (∀ p r' : ℕ, p ≤ r' → r' ≤ L →
          S (interval L p r') + S (interval L p r')ᶜ - vonNeumannEntropy ρG hρG.isHermitian ≤
            2 * Real.log (r : ℝ) + 3 * Cbound / g * u ^ 3) := by
  obtain ⟨Cbound, hC, hmix⟩ := exists_physical_dg_interval_mixed_entropy_bound
  refine ⟨Cbound, hC, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u ρG
  obtain ⟨hρG, hρG1, hentG, hpref, hinter⟩ :=
    maximallyMixed_mutualInformation_of_interval_bound G
      (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl) (Real.log (r : ℝ) + Cbound / g * u ^ 3)
      (fun ρ hρ hρ1 hsupp p r' hpr hrL ↦ by
        convert hmix L q p r' hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap ρ hρ hρ1
          (by convert hsupp using 0) using 0)
  with_reducible_and_instances
    exact ⟨hρG, hρG1, hentG, fun k hkL ↦ (hpref k hkL).trans_eq (by ring),
      fun p r' hpr hrL ↦ (hinter p r' hpr hrL).trans_eq (by ring)⟩

/-- **Sharp mutual-information area law for a frustration-free maximally mixed ground space
(uncapped gap).** Uses `gap_le_two_of_isFrustrationFree` to remove the gap cap from both the
prefix/suffix and interior-interval mutual-information bounds. -/
theorem exists_physical_dg_maximallyMixed_mutualInformation_bound_of_isFrustrationFree :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
        (_h1 : ∀ i, Φ.term i ≤ 1) (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ), 0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G; let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ρG : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ((r : ℂ)⁻¹) • G.starProjectionMatrix
      ∃ hρG : ρG.PosSemidef, ρG.trace = 1 ∧
        vonNeumannEntropy ρG hρG.isHermitian = Real.log (r : ℝ) ∧
        let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρG R)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρG R).isHermitian
        (∀ k : ℕ, k ≤ L →
          S (interval L 0 k) + S (interval L k L) - vonNeumannEntropy ρG hρG.isHermitian ≤
            Real.log (r : ℝ) + 2 * Cbound / gamma * u ^ 3) ∧
        (∀ p r' : ℕ, p ≤ r' → r' ≤ L →
          S (interval L p r') + S (interval L p r')ᶜ - vonNeumannEntropy ρG hρG.isHermitian ≤
            2 * Real.log (r : ℝ) + 3 * Cbound / gamma * u ^ 3) := by
  obtain ⟨Cbound, hC, hmix⟩ :=
    exists_physical_dg_interval_mixed_entropy_bound_of_isFrustrationFree
  refine ⟨Cbound, hC, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u ρG
  obtain ⟨hρG, hρG1, hentG, hpref, hinter⟩ :=
    maximallyMixed_mutualInformation_of_interval_bound G
      (hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
      (Real.log (r : ℝ) + Cbound / gamma * u ^ 3)
      (fun ρ hρ hρ1 hsupp p r' hpr hrL ↦ by
        convert hmix L q p r' hpr hrL Φ h0 h1 hff mu nu gamma hgamma hmu hnu hmunu hgap ρ hρ hρ1
          (by convert hsupp using 0) using 0)
  with_reducible_and_instances
    exact ⟨hρG, hρG1, hentG, fun k hkL ↦ (hpref k hkL).trans_eq (by ring),
      fun p r' hpr hrL ↦ (hinter p r' hpr hrL).trans_eq (by ring)⟩
end DGMixedStateEntropy
section UniformBandwidthLDMixedStateEntropy

/-- **Bandwidth-uniform mixed-state regional entropy area law.**
One universal constant `K > 0`, quantified before `etaLD > 0`, bounds `S(ρ_J)` for every density
matrix `ρ` supported on the inner low-energy band `G (etaLD - v)` on every interval `J = [p, r)`,
in every positive local dimension `q ≥ 1`. Supporting ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`,
lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_mixed_regional_entropy :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q p r : ℕ) (v : ℝ) (hq : 0 < q), p ≤ r → r ≤ L → 0 < v →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let J := interval L p r
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      ∀ (ρ : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hρ : ρ.PosSemidef),
        ρ.trace = 1 → LinearMap.range (Matrix.toEuclideanLin ρ) ≤ G (etaLD - v) →
        vonNeumannEntropy (ManyBody.regionMatrix ρ J)
            (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρ J).isHermitian ≤
          Real.log (Module.finrank ℂ (G etaLD) : ℝ) + K * ((1 + 1 / v) * V ^ 3 + etaLD * V) := by
  classical
  obtain ⟨K, hK, hbound⟩ := exists_uniform_bandwidth_low_density_probability_entropy
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q p r v hq hpr hrL hv Φ h0 h1 config H hRaw J G V ρ hρ hρ1 hsupp
  let : Nonempty (Fin L → Fin q) := config
  by_cases hq2 : 2 ≤ q
  · by_cases hveta : v ≤ etaLD
    · let beta := fun _ : Fin L ↦ Fin q
      obtain ⟨hp, hsum, hentropy, htailOfViable⟩ := Submodule.mixed_cut_spectral_probability
        (ManyBody.cutEquiv beta J) (actualRegionSplit beta J) (actualRegionSplit_symm_eq beta J)
        (G (etaLD - v)) hρ hρ1 hsupp
      exact hentropy.trans_le (hbound etaLD hLD L q p r v hq2 hpr hrL hv hveta Φ h0 h1
        (ne_bot_of_trace_one_range_le hρ1 hsupp) _ hp hsum
        fun delta S R _ hR hS ↦ (htailOfViable delta S R hR hS).2)
    · exact False.elim (ne_bot_of_trace_one_range_le hρ1 hsupp
        (Submodule.span_eq_bot.mpr fun _ ⟨i, hi, _⟩ ↦ False.elim (by
          change hRaw.eigenvalues i ≤ minEigenvalue hRaw + (etaLD - v) at hi
          linarith only [hi, minEigenvalue_le hRaw i, lt_of_not_ge hveta])))
  · obtain rfl : q = 1 := by omega
    rw [vonNeumannEntropy_eq_zero_of_rank_le_one
      (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin 1) hρ J)
      (by rw [ManyBody.trace_regionMatrix, hρ1])
      ((Matrix.rank_le_card_width _).trans_eq (by simp [ManyBody.RegionConfig]))]
    have hVnn : 0 ≤ V := by
      simp only [V, Nat.cast_one, Real.log_one, add_zero]
      linarith only [Real.log_nonneg (by linarith only [one_div_pos.mpr hv] : 1 ≤ 1 + 1 / v),
        Real.log_nonneg (by linarith only [hLD] : 1 ≤ 1 + etaLD)]
    exact add_nonneg (Real.log_natCast_nonneg _) (by positivity)

/-- **Bandwidth-uniform mutual-information area law for the maximally mixed inner low-energy band.**
One universal constant `K > 0` before `etaLD > 0` bounds prefix/suffix and interior-interval
mutual information of `ρ_in = (dim G(etaLD - v))⁻¹ • P_{G(etaLD - v)}` for `q ≥ 1, 0 < v ≤ etaLD`.
Supporting ALVV, arXiv:1602.08828v2, Theorem `thm:al-ld`, lines 1096–1105. -/
theorem exists_uniform_bandwidth_low_density_maximallyMixed_mutualInformation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (etaLD : ℝ), 0 < etaLD →
      ∀ (L q : ℕ) (v : ℝ) (hq : 0 < q), 0 < v → v ≤ etaLD →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j), (∀ j, Φ.term j ≤ 1) →
      let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
      let H := Φ.hamiltonian
      let hRaw : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
      let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
        hRaw.eigenvectorBasis hRaw.eigenvalues (minEigenvalue hRaw + eta)
      let rInner := Module.finrank ℂ (G (etaLD - v)); let rOuter := Module.finrank ℂ (G etaLD)
      let V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / v) + Real.log (1 + etaLD)
      let ρIn : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        ((rInner : ℂ)⁻¹) • (G (etaLD - v)).starProjectionMatrix
      ∃ hρIn : ρIn.PosSemidef, ρIn.trace = 1 ∧
        vonNeumannEntropy ρIn hρIn.isHermitian = Real.log (rInner : ℝ) ∧
        let S := fun R ↦ vonNeumannEntropy (ManyBody.regionMatrix ρIn R)
          (ManyBody.regionMatrix_posSemidef (fun _ ↦ Fin q) hρIn R).isHermitian
        (∀ k : ℕ, k ≤ L → S (interval L 0 k) + S (interval L k L) -
            vonNeumannEntropy ρIn hρIn.isHermitian ≤ 2 * Real.log (rOuter : ℝ) -
              Real.log (rInner : ℝ) + 2 * K * ((1 + 1 / v) * V ^ 3 + etaLD * V)) ∧
        (∀ p r' : ℕ, p ≤ r' → r' ≤ L → S (interval L p r') + S (interval L p r')ᶜ -
            vonNeumannEntropy ρIn hρIn.isHermitian ≤ 3 * Real.log (rOuter : ℝ) -
              Real.log (rInner : ℝ) + 3 * K * ((1 + 1 / v) * V ^ 3 + etaLD * V)) := by
  obtain ⟨K, hK, hmix⟩ := exists_uniform_bandwidth_low_density_mixed_regional_entropy
  refine ⟨K, hK, ?_⟩
  intro etaLD hLD L q v hq hv hveta Φ h0 h1 config H hRaw G rInner rOuter V ρIn
  let : Nonempty (Fin L → Fin q) := config
  have hGinne : G (etaLD - v) ≠ ⊥ := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hRaw
    exact hRaw.spectralSpanLE_ne_bot_of_mem_spectrum
      (by simpa only [hi] using hRaw.eigenvalues_mem_spectrum_real i) (by linarith only [hveta])
  with_reducible_and_instances
    obtain ⟨hρIn, hρIn1, hentIn, hpref, hinter⟩ :=
      maximallyMixed_mutualInformation_of_interval_bound (G (etaLD - v)) hGinne
        (Real.log (rOuter : ℝ) + K * ((1 + 1 / v) * V ^ 3 + etaLD * V))
        (fun ρ hρ hρ1 hsupp p r' hpr hrL ↦ by
          convert hmix etaLD hLD L q p r' v hq hpr hrL hv Φ h0 h1 ρ hρ hρ1
            (by convert hsupp using 0) using 0)
  with_reducible_and_instances
    exact ⟨hρIn, hρIn1, hentIn, fun k hkL ↦ (hpref k hkL).trans_eq (by ring),
      fun p r' hpr hrL ↦ (hinter p r' hpr hrL).trans_eq (by ring)⟩
end UniformBandwidthLDMixedStateEntropy
end TNLean.MPS.AreaLaw
