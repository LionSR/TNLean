/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Probability.Sampling.ViableSubspaceBootstrap
import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
import QICLean.Analysis.Subspace.ViableSubspace
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ActualClippedPolynomialFamily
import QICLean.ManyBody.Sites.Lattice.Chain
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.FiveRegionTruncationResidual
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import TNLean.MPS.AreaLaw.Spectral.PolynomialFilterParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGLongMiddleFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.IndependentPhysicalDGPower
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpApproximationParameters
import QICLean.Channel.Schmidt.ViableSubspaceSchmidtRank
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.SharpRankCount

/-!
# A common viable-space enlargement for a gapped chain

For an actual nearest-neighbour Hamiltonian, a universal scalar choice gives a fixed operator
family on any prescribed interval. The target is mutually close to the full original ground
space, and the family improves every viable subspace with error below one. Long intervals use
a clipped spectral cluster; short intervals use configuration matrix units.

These results support ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, and Theorem `t:ais`, lines 1010–1024.

## Normalized approximations from the full physical ground space

A fixed viable subspace is enlarged using the independently chosen
truncation and polynomial scales. The approximating vectors are normalized
in the original Hilbert space, and their Schmidt ranks have the full original
ground-space dimension as a linear factor. This supports the fixed-cut
conclusion of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1085.

**Local fix (parameter choice):** The printed prescription is replaced by
independent scales as documented in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Scope restriction (gap dependence):** The bound uses `min gamma 1`.
Comparison with the printed quantitative dependence is established for
`0 < gamma ≤ 1`; the larger-gap comparison remains as recorded in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.

## The explicit sharp logarithmic-rank estimate

The physical normalized approximation retains one logarithm of the full
ground-space dimension. Its remaining rank cost has inverse-gap cubic local
logarithms and a quarter-power gap, three-quarter-power accuracy term, with
an explicit logarithmic correction. This supports the fixed-cut conclusion
of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1048–1085.

**Local fix (parameter choice):** Independent scales replace the printed
nonuniform prescription; see `docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Scope restriction (gap dependence):** The bound uses `min gamma 1`.
For `0 < gamma ≤ 1` this is the printed quantitative dependence; for larger
gaps it costs the factor `max gamma 1 ≤ 1 + log r / log q` in the exponent,
as proved in `TNLean.MPS.AreaLaw.ALVV.LargeGapComparison` and recorded in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.

The distinct spectral values express Assumption (DG) of the source,
lines 275–279, which requires a second smallest eigenvalue.
-/

section

open ManyBody (card_interval_le interval)

section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- A fixed family on any prescribed middle interval improves viability
for a subspace mutually close to the full original ground space. The scalar
constant is chosen before every chain, Hamiltonian, gap and interval.
A ground spectral value and any strictly higher spectral value are supplied by ALVV,
arXiv:1602.08828v2, Assumption (DG), lines 273–280; the conclusion is the
operator-family assertion of Theorem `t:ais`, lines 1010–1024, with an
explicit logarithmic bound. The gap is normalized internally by its minimum
with one. No upper bound on the original gap, on-site dimension condition,
trace core, canonical spectral basis or boundary margin is assumed.

**Local fix (ground-space cutoff and viability boundary):** The original
comparison space is the full ground space, following the proof of `t:ais`,
line 1020. Its statement at line 1012 prints an extra ground-energy shift.
The improvement formula is used for viability error below one. Both readings
are documented in the companion note
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.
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
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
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
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EM ⊗[ℂ] EE))) → delta < 1 →
          Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ (2 : ℕ))
            (⨆ j, S.map (W j : EM →ₗ[ℂ] EM))
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EM ⊗[ℂ] EE))) := by
  classical
  obtain ⟨A, hA, hA21, hall⟩ := exists_long_middle_actual_dg_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J beta tau U Phi Tm EM EE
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
  obtain ⟨hell, _hD, hlogD, hlong⟩ := hall q g hq hg hg1
  refine ⟨hlogD, ?_⟩
  by_cases hshort : r - p ≤ 4 * ell
  · have hJ : J.card ≤ 4 * ell :=
      (card_interval_le (L := L) p r).trans hshort
    obtain ⟨W, Delta, hDelta, hbudget, himprove⟩ :=
      exists_short_actual_region_improving_family (F := EE) L q ell J hq
        (Nat.le_trans (by decide : 1 ≤ 21) hell) hJ
    have hGG : Submodule.IsCloseTo (1 / 200 : ℝ) G G :=
      Submodule.isCloseTo_of_le (by norm_num) le_rfl
    refine ⟨W, G, Delta, hGG, hGG, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    exact himprove (G.map (Tm.toLinearEquiv :
      EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ] (EM ⊗[ℂ] EE))) S delta hS hdelta
  · obtain ⟨T, Delta, W, hTG, hGT, hDelta, hbudget, himprove⟩ :=
      hlong L p r hpr hrL (Nat.lt_of_not_ge hshort) Φ h0 h1 mu hmu hgapg
    refine ⟨W, T, Delta, hTG, hGT, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    exact (himprove S delta hS hdelta).2
end TNLean.MPS.AreaLaw
end

section

section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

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
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∃ W : Submodule ℂ EM,
        Module.finrank ℂ W < Module.finrank ℂ G * D ^ 24 ∧
        Submodule.IsViable (F := EE) 0.015 W
          (G.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
            (EM ⊗[ℂ] EE))) := by
  classical
  obtain ⟨A, hA, hA21, hfamily⟩ := exists_physical_dg_viable_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J beta tau U Phi Tm EM EE
  obtain ⟨hlogD, Fops, T, Delta, hTG, hGT, _hDelta0, hbudget, himprove⟩ :=
    hfamily L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  refine ⟨hlogD, ?_⟩
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hq)
  have hu1 : 1 ≤ u := by
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
    have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 hg1)
    dsimp only [u]
    linarith only [hlogq, hlogg]
  have hApos : 0 < A := by linarith only [hA]
  have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hellpos : 0 < ell := Nat.ceil_pos.mpr (by positivity)
  have hell1 : 1 ≤ ell := hellpos
  have hbase : 2 ≤ q * ell ^ 2 := by
    calc
      2 ≤ q := hq
      _ = q * 1 := (mul_one q).symm
      _ ≤ q * ell ^ 2 := Nat.mul_le_mul_left q (Left.one_le_pow_of_le hell1 2)
  have hD : 2 ≤ D := hbase.trans
    (le_self_pow (Nat.le_trans (by decide : 1 ≤ 2) hbase)
      (Nat.mul_ne_zero (by decide : (22 : ℕ) ≠ 0) hellpos.ne'))
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  have hdimT : Module.finrank ℂ T = Module.finrank ℂ G :=
    Nat.le_antisymm (hGT.finrank_le (by norm_num)) (hTG.finrank_le (by norm_num))
  have hdimMap : Module.finrank ℂ
      (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
        (EM ⊗[ℂ] EE))) = Module.finrank ℂ G :=
    (LinearEquiv.finrank_map_eq Tm.toLinearEquiv T).trans hdimT
  have hrMap : 1 ≤ Module.finrank ℂ
      (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
        (EM ⊗[ℂ] EE))) := by
    rw [hdimMap]
    exact hrG
  have hGTmap : Submodule.IsCloseTo 0.005
      (G.map Tm.toLinearEquiv.toLinearMap) (T.map Tm.toLinearEquiv.toLinearMap) := by
    rw [show (0.005 : ℝ) = 1 / 200 by norm_num]
    exact (Submodule.isCloseTo_map_iff Tm).mpr hGT
  have hTGmap : Submodule.IsCloseTo 0.005
      (T.map Tm.toLinearEquiv.toLinearMap) (G.map Tm.toLinearEquiv.toLinearMap) := by
    rw [show (0.005 : ℝ) = 1 / 200 by norm_num]
    exact (Submodule.isCloseTo_map_iff Tm).mpr hTG
  have hbudget' : (D : ℝ) ^ 12 * Delta ≤ 0.00001 := by
    simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget
  obtain ⟨W, hWdim, hWviable⟩ :=
    Submodule.exists_isViable_finrank_lt_rank_mul_pow hGTmap hTGmap Fops
      (fun delta hdelta S hS ↦ himprove S delta hS hdelta) hD hbudget' hrMap
  refine ⟨W, ?_, hWviable⟩
  simpa only [hdimMap] using hWdim
end TNLean.MPS.AreaLaw
end
end

section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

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
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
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
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EM ⊗[ℂ] EE))) → delta < 1 →
          Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ (2 : ℕ))
            (⨆ j, S.map (W j : EM →ₗ[ℂ] EM))
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EM ⊗[ℂ] EE))) := by
  classical
  obtain ⟨A, hA, hA21, hall⟩ := exists_accuracy_long_middle_actual_dg_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q m p r hqm hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J beta tau U Phi Tm EM EE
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
    exact himprove (G.map (Tm.toLinearEquiv :
      EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ] (EM ⊗[ℂ] EE))) S delta hS hdelta
  · obtain ⟨T, Delta, W, hTG, hGT, hdim, hDelta, hbudget, himprove⟩ :=
      hlong L p r hpr hrL (Nat.lt_of_not_ge hshort) Φ h0 h1 mu hmu hgapg
    refine ⟨W, T, Delta, hTG, hGT, hdim, hDelta, hbudget, ?_⟩
    intro S delta hS hdelta
    exact (himprove S delta hS hdelta).2
end TNLean.MPS.AreaLaw
end

section

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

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
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let EM := EuclideanSpace ℂ (J → Fin q)
      let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
      2 ≤ D ∧
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∃ W0 : Submodule ℂ EM,
        Module.finrank ℂ W0 < Module.finrank ℂ G * D ^ 24 ∧
        Submodule.IsViable (F := EE) 0.015 W0
          (G.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
            (EM ⊗[ℂ] EE))) ∧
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
                (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
                  (EM ⊗[ℂ] EE))) → delta < 1 →
              Submodule.IsViable (F := EE) (Delta / (1 - delta) ^ (2 : ℕ))
                (⨆ j, S.map (W j : EM →ₗ[ℂ] EM))
                (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
                  (EM ⊗[ℂ] EE))) := by
  classical
  obtain ⟨A, hA, hA21, hfamily⟩ := exists_accuracy_physical_dg_viable_family
  refine ⟨A, hA, hA21, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH
    hmu hnu hmunu hgap G g u ell D cA J beta tau U Phi Tm EM EE
  obtain ⟨_hell, _hqD, hD, hlogD, Fops, T, Delta, hTG, hGT,
    hdimT, _hDelta0, hbudget, himprove⟩ :=
    hfamily L q q p r le_rfl hpr hrL Φ h0 h1 mu nu gamma
      hgamma hmu hnu hmunu hgap
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have herror : (1 / (200 * (q : ℝ)) : ℝ) ≤ 1 / 200 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith only [hqR]
  have hGTsmall : Submodule.IsCloseTo (1 / 200 : ℝ) G T := hGT.of_le herror
  have hTGsmall : Submodule.IsCloseTo (1 / 200 : ℝ) T G := hTG.of_le herror
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  have hdimMap : Module.finrank ℂ
      (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
        (EM ⊗[ℂ] EE))) = Module.finrank ℂ G :=
    (LinearEquiv.finrank_map_eq Tm.toLinearEquiv T).trans hdimT
  have hrMap : 1 ≤ Module.finrank ℂ
      (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
        (EM ⊗[ℂ] EE))) := by
    rw [hdimMap]
    exact hrG
  have hGTmap : Submodule.IsCloseTo 0.005
      (G.map Tm.toLinearEquiv.toLinearMap) (T.map Tm.toLinearEquiv.toLinearMap) := by
    rw [show (0.005 : ℝ) = 1 / 200 by norm_num]
    exact (Submodule.isCloseTo_map_iff Tm).mpr hGTsmall
  have hTGmap : Submodule.IsCloseTo 0.005
      (T.map Tm.toLinearEquiv.toLinearMap) (G.map Tm.toLinearEquiv.toLinearMap) := by
    rw [show (0.005 : ℝ) = 1 / 200 by norm_num]
    exact (Submodule.isCloseTo_map_iff Tm).mpr hTGsmall
  have hbudget' : (D : ℝ) ^ 12 * Delta ≤ 0.00001 := by
    simpa only [show (0.00001 : ℝ) = 1 / 100000 by norm_num] using hbudget
  obtain ⟨W0, hWdim, hWviable⟩ :=
    Submodule.exists_isViable_finrank_lt_rank_mul_pow hGTmap hTGmap Fops
      (fun delta hdelta S hS ↦ himprove S delta hS hdelta) hD hbudget' hrMap
  refine ⟨hD, hlogD, W0, ?_, hWviable, ?_⟩
  · simpa only [hdimMap] using hWdim
  · intro m hqm um ellm Dm
    exact hfamily L q m p r hqm hpr hrL Φ h0 h1 mu nu gamma
      hgamma hmu hnu hmunu hgap
end TNLean.MPS.AreaLaw
end

end

section

open ManyBody (card_interval_le interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- Every original unit ground vector has a normalized approximation at an
actual interval cut. The integer rank budget retains a single factor equal
to the full ground-space dimension. Both universal constants precede the
Hamiltonian, interval and error. Supporting ALVV, arXiv:1602.08828v2,
Theorem 4.9, fixed-cut conclusion, source lines 1048–1085. -/
theorem exists_physical_dg_normalized_approximation_of_independent_scales :
    ∃ A C : ℝ, 1 ≤ A ∧ 21 ≤ C ∧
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
      let D0 : ℕ := (q * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      2 ≤ D0 ∧
      Real.log (D0 : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∃ ell1 : ℕ, 1 ≤ ell1 ∧
      (ell1 : ℝ) ≤ 8 / (4 * g / 5) +
        (7 * C) ^ (1 / 4 : ℝ) * (1 / (4 * g / 5)) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) ∧
      let D1 : ℕ := (q * ell1 ^ 2) ^ (22 * ell1)
      let e := Tm.trans
        (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)).symm
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Matrix.schmidtRank (WithLp.ofLp (e φ)) ≤ Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := by
  classical
  obtain ⟨A, hA, _hA21, hphysical⟩ := exists_accuracy_physical_interval_family_and_bootstrap
  obtain ⟨C, hC, hscalar⟩ := Real.exists_sharp_approximation_scalar_parameters
  refine ⟨A, C, hA, hC, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u ell D0 cA J beta tau U Phi Tm
  let EM := EuclideanSpace ℂ (J → Fin q)
  let EE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
  obtain ⟨hD0, hlogD0, W0, hWdim, hW0, _hcoarse⟩ :=
    hphysical L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hgapg : ∀ x ∈ spectrum ℝ H, x = mu ∨ mu + g ≤ x := by
    intro x hx
    rcases hgap x hx with heq | hge
    · exact Or.inl heq
    · have hgg : g ≤ gamma := min_le_left gamma 1
      exact Or.inr (by linarith only [hgg, hge])
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  refine ⟨hD0, hlogD0, ?_⟩
  intro delta hdelta hdelta1 a
  let t := C * a
  obtain ⟨ell1, hell1, hbound, ht, htail, hfilter⟩ := hscalar g delta hg hg1 hdelta hdelta1
  refine ⟨ell1, hell1, hbound, ?_⟩
  intro D1 e ψ hψG hψ
  have hD02 : 2 ≤ D0 := hD0
  have hD0pos : 0 < D0 := Nat.lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hD02
  have hbasepos : 0 < Module.finrank ℂ G * D0 ^ 24 :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hrG) (pow_pos hD0pos 24)
  by_cases hshort : r - p ≤ 4 * ell1
  · have hJ : J.card ≤ 4 * ell1 := (card_interval_le (L := L) p r).trans hshort
    have hell2 : 1 ≤ ell1 ^ 2 :=
      hell1.trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) ell1)
    have hbase : q ≤ q * ell1 ^ 2 := by
      simpa only [mul_one] using Nat.mul_le_mul_left q hell2
    have hcount : Fintype.card (J → Fin q) ≤ D1 ^ 2 := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      calc
        q ^ J.card ≤ q ^ (4 * ell1) := Nat.pow_le_pow_right (by omega) hJ
        _ ≤ (q * ell1 ^ 2) ^ (4 * ell1) := Nat.pow_le_pow_left hbase _
        _ ≤ (q * ell1 ^ 2) ^ ((22 * ell1) * 2) :=
          Nat.pow_le_pow_right ((by omega : 0 < q).trans_le hbase) (by omega)
        _ = D1 ^ 2 := pow_mul _ _ _
    have hbaseone : 1 ≤ Module.finrank ℂ G * D0 ^ 24 := Nat.succ_le_iff.mpr hbasepos
    have hbudget : D1 ^ 2 ≤ Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := by
      simpa only [one_mul] using (Nat.mul_le_mul_right (D1 ^ 2) hbaseone)
    refine ⟨ψ, hψ, ?_, (Matrix.schmidtRank_le_left _).trans (hcount.trans hbudget)⟩
    have hinner : ‖⟪ψ, ψ⟫_ℂ‖ = 1 := by norm_num [inner_self_eq_norm_sq_to_K, hψ]
    rw [hinner]
    linarith only [hdelta]
  · obtain ⟨T, Fops, hTG, hGT, _hdim, himprove⟩ :=
      exists_independent_long_middle_actual_dg_family q q ell1 t g delta (delta / 8)
        hq le_rfl hell1 ht hg hg1 hdelta hdelta1 htail hfilter
        L p r hpr hrL (Nat.lt_of_not_ge hshort) Φ h0 h1 mu hmu hgapg
    have hGTmap := (Submodule.isCloseTo_map_iff Tm).mpr hGT
    have hTGmap := (Submodule.isCloseTo_map_iff Tm).mpr hTG
    have hstart : Submodule.IsViable (F := EE) 0.04 W0
        (T.map Tm.toLinearEquiv.toLinearMap) :=
      (Submodule.IsCloseTo.trans hW0 hGTmap (by norm_num)).of_le (by linarith only [hdelta1])
    obtain ⟨hdimension, hraw⟩ := himprove W0 0.04 hstart (by norm_num)
    let V : Submodule ℂ EM := ⨆ j : Fin (D1 ^ 2), W0.map (Fops j).toLinearMap
    have herr : (delta / 8) / (1 - (0.04 : ℝ)) ^ 2 ≤ delta / 5 := by
      norm_num
      linarith only [hdelta]
    have hsmall : Submodule.IsViable (F := EE) (delta / 5) V
        (T.map Tm.toLinearEquiv.toLinearMap) := Submodule.IsCloseTo.of_le hraw herr
    have hV : Submodule.IsViable (F := EE) (delta / 2) V
        (G.map Tm.toLinearEquiv.toLinearMap) :=
      (Submodule.IsCloseTo.trans hsmall hTGmap (by positivity)).of_le (by linarith)
    have hcomp : e.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)) =
        Tm := by
      ext x
      simp only [e, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    have hV' : Submodule.IsViable (F := EE) (delta / 2) V
        (G.map (e.trans (Submodule.euclideanTensorEquiv
          (J → Fin q) ({v // v ∉ J} → Fin q))).toLinearEquiv.toLinearMap) := by
      rw [hcomp]
      exact hV
    obtain ⟨φ, hφ, _hφV, hoverlap, hrank⟩ :=
      hV'.exists_unit_schmidtRank_le_of_equiv e (by linarith only [hdelta1]) hψG hψ
    refine ⟨φ, hφ, ?_, hrank.trans ?_⟩
    · nlinarith [norm_nonneg ⟪φ, ψ⟫_ℂ]
    · calc
        Module.finrank ℂ V ≤ D1 ^ 2 * Module.finrank ℂ W0 := hdimension
        _ ≤ D1 ^ 2 * (Module.finrank ℂ G * D0 ^ 24) :=
          Nat.mul_le_mul_left _ hWdim.le
        _ = Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 := Nat.mul_comm _ _

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- A normalized approximation to every original unit ground vector satisfies
the explicit logarithmic Schmidt-rank estimate at each actual interval cut.
No rank, overlap or approximation premise is supplied. The universal constant
precedes the chain, Hamiltonian, gap, interval, accuracy and ground vector.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9, fixed-cut conclusion,
source lines 1048–1085. -/
theorem exists_physical_dg_interval_normalized_approximation :
    ∃ K : ℝ, 0 < K ∧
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
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)).symm
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ G : ℝ) +
          K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  classical
  obtain ⟨A, C, hA, hC, hraw⟩ :=
    exists_physical_dg_normalized_approximation_of_independent_scales
  let cA : ℝ := 6 + 2 * Real.log (A + 1)
  let K0 : ℝ := 22 * (A + 1) * cA
  let b : ℝ := (7 * C) ^ (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (1 / 4 : ℝ)
  have hlogA : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith only [hA])
  have hK0 : 0 ≤ K0 := by dsimp only [K0, cA]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hlogb : 0 ≤ Real.log (11 + b) := Real.log_nonneg (by linarith only [hb])
  let K := 24 * K0 + 88 * (1 + Real.log (11 + b)) * (11 + b)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J beta tau U Phi Tm e
  let ell0 : ℕ := ⌈A * u ^ 2 / g⌉₊
  let D0 : ℕ := (q * ell0 ^ 2) ^ (22 * ell0)
  obtain ⟨hD0, hlogD0, happrox⟩ :=
    hraw L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hD02 : 2 ≤ D0 := hD0
  have hbootstrap : Real.log (D0 : ℝ) ≤ K0 / g * u ^ 3 := hlogD0
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hnu (ne_of_lt hmunu)
  have hg : 0 < g := lt_min hgamma (by norm_num)
  have hg1 : g ≤ 1 := min_le_right gamma 1
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hrG : 1 ≤ Module.finrank ℂ G := Submodule.one_le_finrank_iff.mpr hGne
  intro delta hdelta hdelta1 a ψ hψG hψ
  obtain ⟨ell1, hell1, hwindow, hvectors⟩ := happrox delta hdelta hdelta1
  let D1 : ℕ := (q * ell1 ^ 2) ^ (22 * ell1)
  obtain ⟨φ, hφ, hoverlap, hrank⟩ := hvectors ψ hψG hψ
  have hfrac : 1 / (4 * g / 5) = (5 / 4 : ℝ) * (1 / g) := by field_simp
  have hten : 8 / (4 * g / 5) = 10 / g := by
    field_simp
    norm_num
  have hwindow' : (ell1 : ℝ) ≤
      10 / g + b * (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) := by
    rw [hten, hfrac, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      (by positivity : (0 : ℝ) ≤ 1 / g)] at hwindow
    simpa only [b, mul_assoc] using hwindow
  have ha : 1 ≤ a := by
    have hlogg := Real.log_nonneg ((one_le_div hg).2 hg1)
    have hlogdelta := Real.log_nonneg ((one_le_div hdelta).2 hdelta1)
    dsimp only [a]
    linarith only [hlogg, hlogdelta]
  have hbudget : Real.log ((Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2 : ℕ) : ℝ) ≤
      Real.log (Module.finrank ℂ G : ℝ) +
        K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) :=
    Real.sharp_approximation_log_rank_budget (Module.finrank ℂ G) D0 q ell1 g a K0 b
      hrG (by omega) (by omega) hell1 hg hg1 ha hK0 hb hwindow' hbootstrap
  refine ⟨φ, hφ, hoverlap, ?_⟩
  by_cases hzero : Matrix.schmidtRank (WithLp.ofLp (e φ)) = 0
  · rw [hzero, Nat.cast_zero, Real.log_zero]
    exact (Real.log_natCast_nonneg (Module.finrank ℂ G * D0 ^ 24 * D1 ^ 2)).trans hbudget
  · have hpos : (0 : ℝ) < (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    exact (Real.log_le_log hpos (by exact_mod_cast hrank)).trans hbudget

end TNLean.MPS.AreaLaw

end
