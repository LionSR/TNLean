/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.ManyBody.Hamiltonian.Models
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Probability.Sampling.ViableSubspaceBootstrap
import QICLean.Entropy.Classical.ProbabilityEntropyRankTails
import QICLean.ManyBody.Entropy.ViableSubspaceEntropy
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.IndependentPhysicalDGPower
import TNLean.Algebra.RegionTensorCoordinates
import TNLean.Algebra.SpectralGapWindow
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLowDensity

/-!
# A common viable-space enlargement for a gapped chain

For an actual nearest-neighbour Hamiltonian, a universal scalar choice gives a fixed operator
family on any prescribed interval. The target is mutually close to the full original ground
space, and the family improves every viable subspace with error below one. Long intervals use
a clipped spectral cluster; short intervals use configuration matrix units.

These results support ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, Theorem `t:ais`, lines 1010–1024, and
`thm:al-dg`, lines 1048–1099.

**Local fix (ground-space cutoff and viability boundary):** The original
comparison space is the full ground space, following the proof of `t:ais`,
line 1020 (its statement at line 1012 prints an extra ground-energy shift),
and the improvement formula is used for viability error below one. Both
readings are documented at
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.
Applies to `exists_physical_dg_viable_family`,
`exists_physical_interval_viable_subspace`,
`exists_accuracy_physical_interval_family_and_bootstrap`,
`exists_physical_dg_interval_probability_entropy_bound`, and
`exists_physical_dg_interval_entropy_bound`.
-/

@[expose] public section

open ManyBody (card_interval_le interval)

section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw

/-- One universal choice of scale gives viable families of every numerical
accuracy on every actual interval of a gapped nearest-neighbour chain. The
integer `m` is at least the physical on-site dimension and controls only the
count and error bounds; configurations and the tensor identification remain
those of the original chain. The full ground space is used. Supporting the
accuracy refinement in ALVV, arXiv:1602.08828v2, `thm:al-dg`, lines 1048–1099,
through `t:ais`, lines 1010–1024. No tail or regional spectral estimate is an
input, and no efficient construction is asserted. -/
private theorem exists_accuracy_physical_dg_viable_family :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (L q m p r : ℕ), q ≤ m → p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (m : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (m * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      let J := interval L p r
      let Tm := Entropy.regionTensorCoordinates q J
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      21 ≤ ell ∧ m ≤ D ∧ 2 ≤ D ∧
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∃ (W : Fin (D ^ 2) → EM →L[ℂ] EM)
        (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
        Submodule.IsCloseTo (1 / (200 * (m : ℝ)) : ℝ) T G ∧
        Submodule.IsCloseTo (1 / (200 * (m : ℝ)) : ℝ) G T ∧
        Module.finrank ℂ T = Module.finrank ℂ G ∧
        0 < Delta ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∀ (S : Submodule ℂ EM) (delta : ℝ),
          Submodule.IsViable (F := EE) delta S
            (T.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
          Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ (2 : ℕ))
            (⨆ j, S.map (W j : EM →ₗ[ℂ] EM))
            (T.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨A, hA, hA21, hall⟩ := exists_accuracy_long_middle_actual_dg_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q m p r hqm hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J Tm EM EE
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hggamma : g ≤ gamma := min_le_left gamma 1
  have hgapg : ∀ z ∈ spectrum ℝ H, z = mu ∨ mu + g ≤ z := by
    intro z hz
    rcases hgap z hz with hzmu | hzlower
    · exact Or.inl hzmu
    · exact Or.inr (by linarith only [hggamma, hzlower])
  obtain ⟨hell, hmD, hD, hlogD, hlong⟩ := hall m q g hq hqm hg hg1
  refine ⟨hell, hmD, hD, hlogD, ?_⟩
  by_cases hshort : r - p ≤ 4 * ell
  · have hJ : J.card ≤ 4 * ell :=
      (card_interval_le (L := L) p r).trans hshort
    obtain ⟨W, Delta, hDelta, hbudget, himprove⟩ :=
      exists_short_actual_region_improving_family_of_count_base (F := EE)
        L q m ell J hq hqm (Nat.le_trans (by decide : 1 ≤ 21) hell) hJ
    have hGG : Submodule.IsCloseTo (1 / (200 * (m : ℝ)) : ℝ) G G :=
      Submodule.isCloseTo_of_le (by positivity) le_rfl
    refine ⟨W, G, Delta, hGG, hGG, rfl, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    exact himprove (G.map Tm.toLinearEquiv.toLinearMap) S delta hS hdelta
  · obtain ⟨T, Delta, W, hTG, hGT, hdim, hDelta, hbudget, himprove⟩ :=
      hlong L p r hpr hrL (Nat.lt_of_not_ge hshort) Φ h0 h1 mu hmu hgapg
    refine ⟨W, T, Delta, by convert hTG using 0, by convert hGT using 0,
      by convert hdim using 0, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    exact (himprove S delta hS hdelta).2
/-- A fixed family on any prescribed middle interval improves viability
for a subspace mutually close to the full original ground space. The scalar
constant is chosen before every chain, Hamiltonian, gap and interval.
A ground spectral value and any strictly higher spectral value are supplied by ALVV,
arXiv:1602.08828v2, Assumption (DG), lines 273–280; the conclusion is the
operator-family assertion of Theorem `t:ais`, lines 1010–1024, with an
explicit logarithmic bound. The gap is normalized internally by its minimum
with one. No upper bound on the original gap, on-site dimension condition,
trace core, canonical spectral basis or boundary margin is assumed.
This assertion concerns existence and the viability estimate; the efficient
MPO construction is a separate result of the source. -/
theorem exists_physical_dg_viable_family :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (q * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      let J := interval L p r
      let Tm := Entropy.regionTensorCoordinates q J
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∃ (W : Fin (D ^ 2) → EM →L[ℂ] EM)
        (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
        Submodule.IsCloseTo (1 / 200 : ℝ) T G ∧
        Submodule.IsCloseTo (1 / 200 : ℝ) G T ∧
        0 < Delta ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∀ (S : Submodule ℂ EM) (delta : ℝ),
          Submodule.IsViable (F := EE) delta S
            (T.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
          Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ (2 : ℕ))
            (⨆ j, S.map (W j : EM →ₗ[ℂ] EM))
            (T.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨A, hA, hA21, hall⟩ := exists_accuracy_physical_dg_viable_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J Tm EM EE
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  obtain ⟨_hell, _hqD, _hD, hlogD, W, T, Delta, hTG, hGT, _hdim, hDelta, hbudget, himprove⟩ :=
    hall L q q p r le_rfl hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by decide : 1 ≤ 2).trans hq
  have herror : 1 / (200 * (q : ℝ)) ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hq1])
  refine ⟨hlogD, W, T, Delta, hTG.of_le herror, hGT.of_le herror, hDelta, hbudget, ?_⟩
  exact himprove

/-- The accuracy-dependent physical families and a bootstrap subspace share
one universal scale. The bootstrap family is obtained by setting the numerical
count base equal to the original on-site dimension, before choosing the
families at other accuracies. Consequently its dimension is bounded using
that same scale, rather than an independently chosen constant. Supporting
ALVV, arXiv:1602.08828v2, `prop:albootstrap-dg`, lines 1062–1075, and the
entropy argument of `thm:al-dg`, lines 1080–1099. All tensor coordinates are
those of the actual interval. -/
theorem exists_accuracy_physical_interval_family_and_bootstrap :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (q * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      let J := interval L p r
      let Tm := Entropy.regionTensorCoordinates q J
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      2 ≤ D ∧
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∃ W0 : Submodule ℂ EM,
        Module.finrank ℂ W0 < Module.finrank ℂ G * D ^ 24 ∧
        Submodule.IsViable (F := EE) 0.015 W0
          (G.map Tm.toLinearEquiv.toLinearMap) ∧
        ∀ (m : ℕ), q ≤ m →
          let um : ℝ := 1 + Real.log (m : ℝ) + Real.log (1 / g)
          let ellm : ℕ := ⌈A * um ^ 2 / g⌉₊
          let Dm : ℕ := (m * ellm ^ 2) ^ (22 * ellm)
          21 ≤ ellm ∧ m ≤ Dm ∧ 2 ≤ Dm ∧
          Real.log (Dm : ℝ) ≤ 22 * (A + 1) * cA / g * um ^ 3 ∧
          ∃ (W : Fin (Dm ^ 2) → EM →L[ℂ] EM)
            (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
            Submodule.IsCloseTo (1 / (200 * (m : ℝ)) : ℝ) T G ∧
            Submodule.IsCloseTo (1 / (200 * (m : ℝ)) : ℝ) G T ∧
            Module.finrank ℂ T = Module.finrank ℂ G ∧
            0 < Delta ∧ (Dm : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
            ∀ (S : Submodule ℂ EM) (delta : ℝ),
              Submodule.IsViable (F := EE) delta S
                (T.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
              Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ (2 : ℕ))
                (⨆ j, S.map (W j : EM →ₗ[ℂ] EM))
                (T.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨A, hA, hA21, hfamily⟩ := exists_accuracy_physical_dg_viable_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J Tm EM EE
  obtain ⟨_hell, _hqD, hD, hlogD, Fops, T, Delta, hTG, hGT,
    hdimT, _hDelta0, hbudget, himprove⟩ :=
    hfamily L q q p r le_rfl hpr hrL Φ h0 h1 mu nu gamma
      hgamma hmu hnu hmunu hgap
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have herror : (1 / (200 * (q : ℝ)) : ℝ) ≤ 1 / 200 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [hqR]
  have hGTsmall : Submodule.IsCloseTo (1 / 200 : ℝ) G T := hGT.of_le herror
  have hTGsmall : Submodule.IsCloseTo (1 / 200 : ℝ) T G := hTG.of_le herror
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  have hbudget' : (D : ℝ) ^ 12 * Delta ≤ 0.00001 := by
    simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget
  have hsmall : (1 / 200 : ℝ) = 0.005 := by norm_num
  have hbootstrap := Submodule.exists_isViable_finrank_lt_rank_mul_pow (Delta := Delta)
    (hA := fun delta hdelta S hS ↦ himprove S delta hS hdelta)
    (hTT' := (Submodule.isCloseTo_map_iff _).mpr (hsmall ▸ hGTsmall))
    (hT'T := (Submodule.isCloseTo_map_iff _).mpr (hsmall ▸ hTGsmall)) (hD := hD)
    (hDelta := hbudget')
    (hr := by rw [LinearEquiv.finrank_map_eq]; exact hrG.trans_eq hdimT.symm)
  rw [LinearEquiv.finrank_map_eq, hdimT] at hbootstrap
  obtain ⟨W0, hWdim, hWviable⟩ := hbootstrap
  refine ⟨hD, hlogD, W0, ?_, hWviable, ?_⟩
  · exact hWdim
  · intro m hqm um ellm Dm
    convert hfamily L q m p r hqm hpr hrL Φ h0 h1 mu nu gamma
      hgamma hmu hnu hmunu hgap using 0

/-- A gapped nearest-neighbour chain has a small viable subspace on every
interval, with the full ground-space dimension as a linear factor. The
improving family and sampling threshold are derived internally. This is
the interval form used at line 1080 in the area-law argument of ALVV,
arXiv:1602.08828v2, supporting Proposition `prop:albootstrap-dg`, lines 1062–1075.

**Scope restriction (contiguous regions):** The physical bootstrap statements
in this module concern intervals. The printed proposition permits arbitrary
subsets, whereas its proof invokes the contiguous-block family.
Disconnected regions do not satisfy the asserted uniform dimension bound,
as a product of adjacent Bell pairs shows. The interval statement suffices
for the area-law theorem. The scope and numerical corrections belong to
https://sirui-lu.com/QICLean/paper-gaps/alvv16_bootstrap_constants.pdf.
This theorem is not the unrestricted-subset proposition. -/
theorem exists_physical_interval_viable_subspace :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (q * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      let J := interval L p r
      let Tm := Entropy.regionTensorCoordinates q J
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∃ W : Submodule ℂ EM,
        Module.finrank ℂ W < Module.finrank ℂ G * D ^ 24 ∧
        Submodule.IsViable (F := EE) 0.015 W
          (G.map Tm.toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨A, hA, hA21, hall⟩ := exists_accuracy_physical_interval_family_and_bootstrap
  refine ⟨A, hA, hA21, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J Tm EM EE
  obtain ⟨_hD, hlogD, W, hdim, hviable, _⟩ :=
    hall L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  refine ⟨hlogD, W, hdim, ?_⟩
  exact hviable

/-- Absorb the finite dyadic entropy remainder into a uniform gap-dependent
coefficient. Auxiliary to ALVV, arXiv:1602.08828v2, entropy conclusion of
`thm:al-dg`, lines 1085–1087. -/
theorem dg_entropy_coefficient_bound
    (A g u S : ℝ) (r : ℕ) (hg : 0 < g) (hg1 : g ≤ 1) (hu : 1 ≤ u)
    (hS : S ≤ Real.log (r : ℝ) +
      676 * (22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g) * u ^ 3 +
        54 * Real.log 2) :
    S ≤ Real.log (r : ℝ) +
      ((14872 * (A + 1) * (6 + 2 * Real.log (A + 1)) + 54) / g) * u ^ 3 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hu3 : 1 ≤ u ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu 3
  have hscale : 1 ≤ u ^ 3 / g := (le_div_iff₀ hg).2 (by linarith)
  have hsmall : 54 * Real.log 2 ≤ (54 : ℝ) / g * u ^ 3 := by
    calc
      54 * Real.log 2 ≤ 54 * 1 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      _ ≤ 54 * (u ^ 3 / g) := mul_le_mul_of_nonneg_left hscale (by norm_num)
      _ = 54 / g * u ^ 3 := by ring
  calc
    S ≤ Real.log (r : ℝ) +
        676 * (22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g) * u ^ 3 +
          54 * Real.log 2 := hS
    _ ≤ Real.log (r : ℝ) +
        676 * (22 * (A + 1) * (6 + 2 * Real.log (A + 1)) / g) * u ^ 3 +
          54 / g * u ^ 3 := add_le_add_right hsmall _
    _ = Real.log (r : ℝ) +
        ((14872 * (A + 1) * (6 + 2 * Real.log (A + 1)) + 54) / g) * u ^ 3 := by ring

/-- The entropy estimate behind the regional entropy laws of a gapped chain, for an arbitrary
probability vector on the coordinates of the interval: if every subspace that is viable for the
full ground space controls the tail of the vector beyond its dimension, the entropy of the vector
is bounded with coefficient one on the logarithm of the ground-space dimension. Pure and mixed
states enter only through their regional spectra. Supporting the entropy conclusion of ALVV,
arXiv:1602.08828v2, `thm:al-dg`, lines 1048–1099. The accuracy-dependent families and the bootstrap
base use the same universal scale. -/
theorem exists_physical_dg_interval_probability_entropy_bound :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let J := interval L p r
      let Tm := Entropy.regionTensorCoordinates q J
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      ∀ probability : Fin (Fintype.card (J → Fin q)) → ℝ,
        (∀ a, 0 ≤ probability a) → ∑ a, probability a = 1 →
        (∀ (delta : ℝ) (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (R : ℕ), delta < 1 →
          Module.finrank ℂ S ≤ R →
          Submodule.IsViable (F := EE) delta S (G.map Tm.toLinearEquiv.toLinearMap) →
          (∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card (J → Fin q)) ↦ R ≤ a.val),
            probability a) ≤ delta) →
        Entropy.probabilityEntropy probability ≤ Real.log (Module.finrank ℂ G : ℝ) +
          Cbound / g * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  classical
  obtain ⟨K, hK, hld⟩ := exists_uniform_bandwidth_low_density_probability_entropy
  refine ⟨196 * K, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J Tm EE
    probability hp hsum htail
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, two_pos.trans_le hq⟩⟩
  have hwin (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ g / 2) :
      Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + c) = G :=
    Submodule.spectralSpanLE_minEigenvalue_add_eq_of_gap hH hmu hgamma hc0
      (by linarith only [hc, hg, min_le_left gamma 1]) hgap
  have hG0 := hwin (g / 2 - g / 2) (by rw [sub_self]) (by linarith only [hg])
  have hGe := hwin (g / 2) (by positivity) le_rfl
  have hent := hld (g / 2) (by positivity) L q p r (g / 2) hq hpr hrL (by positivity) Φ h0 h1
    (by beta_reduce; rw [hG0]; exact hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl)
    probability hp hsum
    (fun delta S R hdelta hS hviable ↦ htail delta S R hdelta hS (hG0 ▸ hviable))
  -- the low-density rate at window `g / 2` is at most `196 / g` times the cube of the gapped one
  set u := 1 + Real.log (q : ℝ) + Real.log (1 / g) with hu_def
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hinv : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
  have hu1 : 1 ≤ u := by linarith only [hlogq, hinv, hu_def]
  have hv : 1 + 1 / (g / 2) ≤ 3 / g := by
    rw [show 1 / (g / 2) = 2 / g by field_simp, show 3 / g = 1 / g + 2 / g by ring]
    linarith only [(one_le_div hg).2 hg1]
  have hlogv : Real.log (1 + 1 / (g / 2)) ≤ 2 + Real.log (1 / g) := by
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    calc Real.log (1 + 1 / (g / 2)) ≤ Real.log (3 * (1 / g)) :=
          Real.log_le_log (by positivity) (by rw [mul_one_div]; exact hv)
      _ = Real.log 3 + Real.log (1 / g) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 + Real.log (1 / g) := by linarith only [h3]
  have heta : Real.log (1 + g / 2) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [hg1])
  have heta0 : 0 ≤ Real.log (1 + g / 2) := Real.log_nonneg (by linarith only [hg])
  have hlogv0 : 0 ≤ Real.log (1 + 1 / (g / 2)) := Real.log_nonneg (by
    have : 0 ≤ 1 / (g / 2) := by positivity
    linarith only [this])
  set V := 1 + Real.log (q : ℝ) + Real.log (1 + 1 / (g / 2)) + Real.log (1 + g / 2) with hV_def
  have hV0 : 0 ≤ V := by linarith only [hlogq, hlogv0, heta0, hV_def]
  have hV : V ≤ 4 * u := by linarith only [hlogv, heta, hu1, hV_def, hu_def, hinv, hlogq]
  have hu3 : u ≤ u ^ 3 / g := by
    rw [le_div_iff₀ hg]
    calc u * g ≤ u * 1 := mul_le_mul_of_nonneg_left hg1 (by linarith only [hu1])
      _ ≤ u ^ 3 := by
        simpa only [mul_one, pow_one] using pow_le_pow_right₀ hu1 (by norm_num : 1 ≤ 3)
  have hrate : (1 + 1 / (g / 2)) * V ^ 3 + g / 2 * V ≤ 196 / g * u ^ 3 := by
    have hcube : V ^ 3 ≤ (4 * u) ^ 3 := pow_le_pow_left₀ hV0 hV 3
    have h1 : (1 + 1 / (g / 2)) * V ^ 3 ≤ 3 / g * (4 * u) ^ 3 :=
      mul_le_mul hv hcube (pow_nonneg hV0 3) (by positivity)
    have h2 : g / 2 * V ≤ 4 * (u ^ 3 / g) := by
      have : g / 2 * V ≤ V := by nlinarith only [hg1, hV0, hg]
      linarith only [this, hV, hu3]
    have : 3 / g * (4 * u) ^ 3 + 4 * (u ^ 3 / g) = 196 / g * u ^ 3 := by ring
    linarith only [h1, h2, this]
  calc Entropy.probabilityEntropy probability
      ≤ Real.log (Module.finrank ℂ G : ℝ) + K * ((1 + 1 / (g / 2)) * V ^ 3 + g / 2 * V) := by
        rw [← hGe]; exact hent
    _ ≤ Real.log (Module.finrank ℂ G : ℝ) + K * (196 / g * u ^ 3) := by gcongr
    _ = Real.log (Module.finrank ℂ G : ℝ) + 196 * K / g * u ^ 3 := by ring

/-- Every unit vector in the full original ground space has a uniform entropy
bound at every actual interval. One universal constant is chosen before the
chain, Hamiltonian, gap, interval and vector. The entropy is that of the
original physical regional state; the proof uses its Schmidt coefficient
matrix in the fixed actual tensor coordinates.
Supporting the entropy conclusion of ALVV, arXiv:1602.08828v2,
`thm:al-dg`, lines 1048–1099. The accuracy-dependent families and the bootstrap
base use the same universal scale. No algorithmic or efficient matrix product
representation is asserted. -/
theorem exists_physical_dg_interval_entropy_bound :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let J := interval L p r
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ManyBody.regionEntropy ψ J ≤ Real.log (Module.finrank ℂ G : ℝ) +
        Cbound / g * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_physical_dg_interval_probability_entropy_bound
  refine ⟨C, hC, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g J ψ hψG hψ
  let Tm := Entropy.regionTensorCoordinates q J
  obtain ⟨hp, hsum, hentropy, htail_of_viable⟩ :=
    Submodule.unit_cut_spectral_probability
      (σ := J → Fin q) (β := {v // v ∉ J} → Fin q) Tm G ψ hψG hψ
  rw [← Entropy.vonNeumannEntropy_regionTensorCoordinates J ψ, hentropy]
  exact hbound L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap _ hp hsum
    htail_of_viable

end TNLean.MPS.AreaLaw
end
