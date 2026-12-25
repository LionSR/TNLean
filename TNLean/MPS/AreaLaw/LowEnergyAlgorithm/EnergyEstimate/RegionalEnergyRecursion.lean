/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation
public import QICLean.Spectral.Eigenvalue.RitzCompression
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftRegionalEnergy
import QICLean.Analysis.Order.QuadraticScalarShift
import QICLean.Analysis.Projection.ProjectedPositiveEnergy
import QICLean.Spectral.Eigenvalue.CompressionEnergyBounds
import QICLean.Spectral.LowEnergy.Coordinates
import TNLean.Algebra.MinEigenvalueOrder
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftWordNodeEnergy
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.HardTruncationResidual
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The energy estimates along the merge tree

At every node of the merge tree the algorithm of ALVV, arXiv:1602.08828v2, Figure `fig:algo1`
(lines 1620–1645) adds the energy estimates of the two children, forms from the sum an operator
`H̃_M`, and takes as the new estimate the least eigenvalue of its compression to the space `V`
found so far. The estimate must stay within `10` of the energy `ε_M` of the interval for the next
step to make sense.

It does, with room to spare. The energy of `M` in a ground state of the whole chain exceeds `ε_M`
by at most `2`, the two bonds leaving `M`. If `V` is viable for the ground space with error
`1 / 1000`, projecting a ground state into `V` therefore finds a vector of energy below
`ε_M + 9 / 2`, and no vector has energy below `ε_M - 1 / 2`. Two children contribute at most `9`
in one direction and `1 + 1` in the other, the extra unit being the bond that joins them. The
estimates start from `0` at single sites.

The operator may be any approximation of the soft truncation centred at `ε' - 10`, in particular
the matrix product operator of
`TNLean.MPS.AreaLaw.ALVV.exists_isRegionalEnergyOperator_mpo`.

**Local fix (centre and accuracy of the estimate):** the source's operator is not centred and its
compressed energy is claimed to be within `1 / 2`, which is false. The interval
`(ε_M - 1 / 2, ε_M + 9 / 2)` is what holds and what the recursion needs; see
`docs/paper-gaps/alvv16_soft_regional_energy_centering.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.IsMergeTreeEnergyEstimate`: the numbers produced by the recursion.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.IsRegionalEnergyOperator.exists_compressed_energy`: the compressed
  energy on a viable space.
* `TNLean.MPS.AreaLaw.ALVV.IsMergeTreeEnergyEstimate.energy_bounds`: every estimate of the
  recursion lies in `(ε_M - 1 / 2, ε_M + 9 / 2)`.
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator TensorProduct

namespace TNLean.MPS.AreaLaw.ALVV

variable {L q l m r : ℕ} [NeZero q]

/-- The least energy `ε_M` of the restriction of the Hamiltonian to the interval `M = [l, r)`. -/
noncomputable def regionalEnergy (hlr : l ≤ r) (hrL : r ≤ L) {Φ : ManyBody.BondInteraction L q}
    (h0 : ∀ i, 0 ≤ Φ.term i) : ℝ :=
  minEigenvalue (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian

/-- An attained lower bound of the internal Hamiltonian of an interval is its regional energy. -/
theorem eq_regionalEnergy (hlr : l ≤ r) (hrL : r ≤ L) {Φ : ManyBody.BondInteraction L q}
    (h0 : ∀ i, 0 ≤ Φ.term i) {e : ℝ} {x : (Fin L → Fin q) → ℂ} (hx : star x ⬝ᵥ x = 1)
    (hAx : ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 *ᵥ x = (e : ℂ) • x)
    (hlow : (ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 -
      (e : ℂ) • 1).PosSemidef) :
    e = regionalEnergy hlr hrL h0 := by
  have hHM := (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian
  have hA := ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL) hHM
  have heq : ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
        (regionalHamiltonian hlr hrL Φ) :=
    (placeAlong_regionalHamiltonian hlr hrL Φ).symm
  rw [heq] at hAx hlow
  rw [regionalEnergy, ← minEigenvalue_placeAlong (intervalSites hlr hrL) hHM hA]
  exact minEigenvalue_eq_of_attained_lower_bounds _ _ hA e x hx hAx hlow
    (sub_minEigenvalue_smul_one_posSemidef hA)

/-- The operator on the sites of an interval, viewed as a set of sites of the chain, that
corresponds to an operator on its increasing coordinates. -/
noncomputable abbrev onInterval (hlr : l ≤ r) (hrL : r ≤ L)
    (Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ) :
    Matrix (interval L l r → Fin q) (interval L l r → Fin q) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalShiftOrderIso hlr hrL).toEquiv.toEmbedding Z

omit [NeZero q] in
theorem place_onInterval (hlr : l ≤ r) (hrL : r ≤ L)
    (Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ) :
    ManyBody.place (X := fun _ ↦ Fin q) (interval L l r) (onInterval hlr hrL Z) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL) Z := by
  rw [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong]
  rfl

/-- The numerical budget of the compressed energy: `x = ε_M - p - z` is the error of the
least eigenvalue `z` of the energy operator. -/
private theorem compressed_energy_budget {x delta : ℝ} (hx0 : -(1 / 2) < x) (hx : x < 1 / 2)
    (hdelta : delta ≤ 1 / 1000) :
    ((1 + 1 / 3) * (x + 17 / 8) + (1 + 3) * 288 * delta) / (1 - delta) < x + 9 / 2 := by
  rw [div_lt_iff₀ (by linarith only [hdelta])]
  nlinarith only [hx0, hx, hdelta]

/-- A Hermitian matrix within `1 / 8` of the soft truncation of `A - p ≥ 0` is at most
`A - p + 1 / 8`. -/
private theorem le_of_norm_softTruncation_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A P : Matrix n n ℂ} (hA : A.IsHermitian) (hP : P.IsHermitian) {p : ℝ}
    (hp : p ≤ minEigenvalue hA)
    (h : ‖cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1) - P‖ ≤ 1 / 8) :
    P ≤ (A - (p : ℂ) • 1) + ((1 / 8 : ℝ) : ℂ) • 1 := by
  have hB : (A - (p : ℂ) • 1).IsHermitian :=
    hA.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  have hBmin : minEigenvalue hB = minEigenvalue hA - p := hA.minEigenvalue_sub_smul_one hB
  have hcfc : cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1) ≤ A - (p : ℂ) • 1 := by
    conv_rhs => rw [← cfc_id ℝ (A - (p : ℂ) • 1) hB.isSelfAdjoint]
    refine cfc_mono (fun y hy ↦ ?_)
      (hf := Matrix.finite_real_spectrum.continuousOn _)
      (hg := Matrix.finite_real_spectrum.continuousOn _)
    obtain ⟨i, rfl⟩ := hB.spectrum_real_eq_range_eigenvalues ▸ hy
    have hy0 : 0 ≤ hB.eigenvalues i :=
      (by rw [hBmin]; linarith only [hp]
        : 0 ≤ minEigenvalue hB).trans (minEigenvalue_le hB i)
    exact (Real.softTruncation_bounds 60 4 _ (by norm_num) (by norm_num) hy0).2.1
  have hdiff : P - cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1) ≤
      ((1 / 8 : ℝ) : ℂ) • 1 := by
    have hsa : IsSelfAdjoint (P - cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1)) :=
      hP.isSelfAdjoint.sub IsSelfAdjoint.cfc
    have hle := hsa.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at hle
    refine hle.trans ?_
    have hn : ‖P - cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1)‖ ≤ 1 / 8 :=
      (norm_sub_rev _ _).trans_le h
    rw [Complex.coe_smul, Complex.coe_smul]
    exact smul_le_smul_of_nonneg_right hn zero_le_one
  calc P = cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1) +
        (P - cfc (Real.softTruncation 60 4) (A - (p : ℂ) • 1)) := by abel
    _ ≤ _ := add_le_add hcfc hdiff

/-- Let `K ≥ z` be a Hermitian matrix on the sites `J`, and let `S` be `δ`-viable for a nonzero
space `G` on which `K - z` has energy at most `E`. The least eigenvalue of the compression of `K`
to `S` lies between `z` and `z + ((4 / 3) E + 4 B δ) / (1 - δ)`, where `B` bounds the norm of
`K - z`. -/
private theorem exists_compression_min_of_isViable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (J : Finset V) {K : Matrix (J → Fin q) (J → Fin q) ℂ} (hK : K.IsHermitian) {z E B δ : ℝ}
    (hKz : (K - (z : ℂ) • 1).PosSemidef)
    {G : Submodule ℂ (EuclideanSpace ℂ (V → Fin q))} (hG : G ≠ ⊥) (hE : 0 ≤ E)
    (hCpos : (ManyBody.place (X := fun _ ↦ Fin q) J K - (z : ℂ) • 1).PosSemidef)
    (hCnorm : ‖ManyBody.place (X := fun _ ↦ Fin q) J K - (z : ℂ) • 1‖ ≤ B)
    (hCG : ∀ g ∈ G, (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K - (z : ℂ) • 1) g) g).re ≤ E * ‖g‖ ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q)))
    (hS : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) δ S
      (G.map (Entropy.regionTensorCoordinates q J).toLinearEquiv.toLinearMap)) :
    ∃ (n : ℕ) (hn : Module.finrank ℂ S = n + 1),
      let lam := (S.orthogonalCompression_isSymmetric
        (isSymmetric_toEuclideanLin_iff.mpr hK)).eigenvalues hn (Fin.last n)
      z ≤ lam ∧ lam ≤ z + ((1 + 1 / 3) * E + (1 + 3) * B * δ) / (1 - δ) := by
  classical
  let Tm := Entropy.regionTensorCoordinates q J
  let U := (S.tensorProd (⊤ : Submodule ℂ (EuclideanSpace ℂ ({v // v ∉ J} → Fin q)))).comap
    Tm.toLinearEquiv.toLinearMap
  have hclose : Submodule.IsCloseTo δ U G := by
    apply (Submodule.isCloseTo_map_iff Tm).mp
    rw [Submodule.map_comap_eq_of_surjective Tm.surjective]
    exact hS
  obtain ⟨g, hgG, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG
  have hv0 : U.starProjection g ≠ 0 := hclose.starProjection_ne_zero hδ hgG hg0
  have hproj := hclose.map_starProjection_positive_energy_le hδ0 hδ 3 (by norm_num)
    (toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K - (z : ℂ) • 1)) hCpos.isPositive_toEuclideanCLM
    hE hCG ((Matrix.l2_opNorm_def _).symm.trans_le hCnorm) _ (Submodule.mem_map_of_mem hgG)
  have hvU : U.starProjection g ∈ U := U.starProjection_apply_mem g
  generalize U.starProjection g = v at hv0 hvU hproj
  have hTm : Tm (toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K) v) =
      TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) K)
        (1 : EuclideanSpace ℂ ({v // v ∉ J} → Fin q) →L[ℂ]
          EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (Tm v) := by
    have hh := congrArg (fun f ↦ f (Tm v))
      (Entropy.regionTensorCoordinates_conjugation_localLift q J K)
    change Tm (toEuclideanCLM (𝕜 := ℂ) (n := V → Fin q)
      (ManyBody.place (X := fun _ ↦ Fin q) J K) (Tm.symm (Tm v))) = _ at hh
    rwa [Tm.symm_apply_apply] at hh
  refine hK.exists_compression_min_between_of_tensor_energy S z _ hKz (w := Tm v) hvU
    (fun h ↦ hv0 (Tm.injective (h.trans Tm.map_zero.symm))) ?_
  rw [← hTm, Tm.inner_map_map, Tm.norm_map]
  have hshift := Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one
    (ManyBody.place (X := fun _ ↦ Fin q) J K) z v
  simp only [RCLike.re_to_complex] at hproj
  linarith only [hproj, hshift]

/-- In a ground state of the whole chain the energy of an interval exceeds its least value by at
most `2`. ALVV, arXiv:1602.08828v2, proof of `t:alg1`, lines 1805–1807. -/
theorem re_inner_regionalHamiltonian_le (hlr : l ≤ r) (hrL : r ≤ L)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (g : EuclideanSpace ℂ (Fin L → Fin q)) :
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    g ∈ Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH) →
    (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
        (regionalHamiltonian hlr hrL Φ)) g) g).re ≤ (regionalEnergy hlr hrL h0 + 2) * ‖g‖ ^ 2 := by
  intro hH hg
  obtain ⟨e, x, hx, hAx, hlow, _, hground, _⟩ :=
    exists_regional_ground_energy_bound (Nat.pos_of_neZero q) hlr hrL Φ h0 h1
  have he := eq_regionalEnergy hlr hrL h0 hx hAx hlow
  have hg2 := hground g (by convert hg using 0)
  have hAeq : ManyBody.BondInteraction.threeRegionHamiltonians l r Φ 1 =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
        (regionalHamiltonian hlr hrL Φ) := (placeAlong_regionalHamiltonian hlr hrL Φ).symm
  rw [hAeq, Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one _ e g] at hg2
  rw [← he]
  linarith only [hg2]

/-- If `P ≤ A - p + 1 / 8`, a bound for the energy of `A` gives one for `P - z`. -/
private theorem re_inner_sub_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℂ} {p z c : ℝ} (hPA : P ≤ (A - (p : ℂ) • 1) + ((1 / 8 : ℝ) : ℂ) • 1)
    (g : EuclideanSpace ℂ n)
    (hA : (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := n) A g) g).re ≤ (c + 2) * ‖g‖ ^ 2) :
    (inner ℂ (toEuclideanCLM (𝕜 := ℂ) (n := n) (P - (z : ℂ) • 1) g) g).re ≤
      (c - (p + z) + 17 / 8) * ‖g‖ ^ 2 := by
  have hpos := (Matrix.le_iff.mp hPA).isPositive_toEuclideanCLM.re_inner_nonneg_left g
  have hrew : A - (p : ℂ) • 1 + ((1 / 8 : ℝ) : ℂ) • 1 - P =
      A - ((p - 1 / 8 : ℝ) : ℂ) • 1 - P := by
    push_cast; module
  rw [hrew, map_sub, _root_.sub_apply, inner_sub_left, map_sub] at hpos
  have hshift := Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one A (p - 1 / 8) g
  simp only [RCLike.re_to_complex] at hpos
  rw [Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one P z g]
  rw [hshift] at hpos
  linarith only [hA, hpos]

/-- **The compressed energy on a viable space.** Let `|ε_M - ε'| ≤ 10`, let `Z` be an operator
reading off the energy of `M` from `ε'`, and let `S ⊆ ℋ_M` be `δ`-viable for the ground space of
the whole chain with `δ ≤ 1 / 1000`. The least eigenvalue `λ` of the compression of `Z` to `S`
satisfies `ε_M - 1 / 2 < ε' - 10 + λ < ε_M + 9 / 2`. ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, lines 1631–1632, and the energy argument in the proof of `t:alg1`, lines 1793–1807.
-/
theorem IsRegionalEnergyOperator.exists_compressed_energy {hlr : l ≤ r} {hrL : r ≤ L}
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {epsHat : ℝ} {Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ}
    (hZ : IsRegionalEnergyOperator hlr hrL Φ epsHat Z)
    (hest : |regionalEnergy hlr hrL h0 - epsHat| ≤ 10) {delta : ℝ} (hdelta0 : 0 ≤ delta)
    (hdelta : delta ≤ 1 / 1000)
    (S : Submodule ℂ (EuclideanSpace ℂ (interval L l r → Fin q))) :
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L l r} → Fin q)) delta S
      (G.map (Entropy.regionTensorCoordinates q (interval L l r)).toLinearEquiv.toLinearMap) →
    ∃ (n : ℕ) (hn : Module.finrank ℂ S = n + 1),
      let lam := (S.orthogonalCompression_isSymmetric (isSymmetric_toEuclideanLin_iff.mpr
        (ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q)
          (intervalShiftOrderIso hlr hrL).toEquiv.toEmbedding hZ.isHermitian))).eigenvalues hn
            (Fin.last n)
      regionalEnergy hlr hrL h0 - 1 / 2 < epsHat - 10 + lam ∧
        epsHat - 10 + lam < regionalEnergy hlr hrL h0 + 9 / 2 := by
  classical
  intro hH G hS
  obtain ⟨hnorm, henergy⟩ := hZ.norm_le_and_energy h0 hest
  let J := interval L l r
  let sites := intervalSites hlr hrL
  let A := ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (regionalHamiltonian hlr hrL Φ)
  let P := ManyBody.placeAlong (X := fun _ ↦ Fin q) sites Z
  let p := epsHat - 10
  let z := minEigenvalue hZ.isHermitian
  let eM := regionalEnergy hlr hrL h0
  have hest' := abs_le.mp hest
  have hen := abs_lt.mp henergy
  change -(1 / 2) < eM - (p + z) ∧ eM - (p + z) < 1 / 2 at hen
  have hHM := (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian
  have hA : A.IsHermitian := ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) sites hHM
  have hP : P.IsHermitian :=
    ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) sites hZ.isHermitian
  have hPmin : minEigenvalue hP = z := minEigenvalue_placeAlong sites hZ.isHermitian hP
  have hAmin : minEigenvalue hA = eM := minEigenvalue_placeAlong sites hHM hA
  -- The energy operator is at most the centred regional Hamiltonian, up to `1 / 8`.
  have hPA : P ≤ (A - (p : ℂ) • 1) + ((1 / 8 : ℝ) : ℂ) • 1 :=
    le_of_norm_softTruncation_sub_le hA hP
      (by rw [hAmin]; linarith only [hest'.1, show p = epsHat - 10 from rfl]) hZ.norm_sub_le
  let C := P - (z : ℂ) • 1
  have hC : C.PosSemidef := by
    have h := sub_minEigenvalue_smul_one_posSemidef hP
    rwa [hPmin] at h
  have hGenergy (g) (hg : g ∈ G) := re_inner_sub_smul_one_le (z := z) hPA g
    (re_inner_regionalHamiltonian_le hlr hrL h0 h1 g hg)
  have hCnorm : ‖C‖ ≤ 288 := by
    have hz : |z| ≤ 144 := hZ.isHermitian.abs_minEigenvalue_le_norm.trans hnorm
    have hPn : ‖P‖ ≤ 144 := (ManyBody.norm_placeAlong _ _).trans_le hnorm
    calc ‖C‖ ≤ ‖P‖ + ‖(z : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)‖ :=
          _root_.norm_sub_le _ _
      _ ≤ 144 + 144 := by
          refine add_le_add hPn ?_
          rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hz
      _ = 288 := by norm_num
  have hGne : G ≠ ⊥ := by
    obtain ⟨i, hi⟩ := minEigenvalue_achieved hH
    exact hH.spectralSpanLE_ne_bot_of_mem_spectrum (hi ▸ hH.eigenvalues_mem_spectrum_real i) le_rfl
  have hZi : (onInterval hlr hrL Z).IsHermitian :=
    ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) _ hZ.isHermitian
  have hZlow : (onInterval hlr hrL Z - (z : ℂ) • 1).PosSemidef := by
    have h := sub_minEigenvalue_smul_one_posSemidef hZi
    rwa [minEigenvalue_placeAlong _ hZ.isHermitian hZi] at h
  have hplace : ManyBody.place (X := fun _ ↦ Fin q) J (onInterval hlr hrL Z) = P :=
    place_onInterval hlr hrL Z
  obtain ⟨n, hn, hlo, hhi⟩ := exists_compression_min_of_isViable J
    (E := eM - (p + z) + 17 / 8) (B := 288) hZi hZlow hGne
    (by linarith only [hen.1]) (by rw [hplace]; exact hC) (by rw [hplace]; exact hCnorm)
    (by rw [hplace]; exact hGenergy) hdelta0 (by linarith only [hdelta]) S hS
  have hcb := compressed_energy_budget hen.1 hen.2 hdelta
  refine ⟨n, hn, ?_, ?_⟩
  · change eM - 1 / 2 < p + _
    linarith only [hlo, hen.2]
  · change p + _ < eM + 9 / 2
    linarith only [hhi, hcb]

/-- The energies of two adjacent intervals add up to that of their union, up to the one bond
between them. ALVV, arXiv:1602.08828v2, proof of `t:alg1`, lines 1805–1807. -/
theorem regionalEnergy_add_le (hlm : l ≤ m) (hmr : m ≤ r) (hrL : r ≤ L)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    regionalEnergy hlm (hmr.trans hrL) h0 + regionalEnergy hmr hrL h0 ≤
        regionalEnergy (hlm.trans hmr) hrL h0 ∧
      regionalEnergy (hlm.trans hmr) hrL h0 ≤
        regionalEnergy hlm (hmr.trans hrL) h0 + regionalEnergy hmr hrL h0 + 1 := by
  obtain ⟨eA, eB, eP, x, z, hx, hAx, hBx, hA, hB, hz, hPz, hP, hlo, hhi, -⟩ :=
    exists_adjacent_interval_energy_merge (Nat.pos_of_neZero q) hlm hmr hrL Φ h0 h1
  rw [← eq_regionalEnergy hlm (hmr.trans hrL) h0 hx hAx hA,
    ← eq_regionalEnergy hmr hrL h0 hx hBx hB,
    ← eq_regionalEnergy (hlm.trans hmr) hrL h0 hz hPz hP]
  exact ⟨hlo, hhi⟩

/-- The energy estimates produced along a merge tree by the algorithm of ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1620–1632, for a bond interaction with nonnegative
terms and a given notion of candidate space. An interval of at most one site has the estimate `0`.
If the two halves of an interval have the estimates `ε'₁` and `ε'₂`, if `Z` is an operator reading
off the energy of the union from `ε'₁ + ε'₂`, and if `λ` is the least eigenvalue of the
compression of `Z` to a candidate space, then the union has the estimate
`ε'₁ + ε'₂ - 10 + λ`. -/
inductive IsMergeTreeEnergyEstimate (Φ : ManyBody.BondInteraction L q)
    (Candidate : ∀ l r : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L l r → Fin q)) → Prop) :
    ℕ → ℕ → ℝ → Prop
  /-- Single sites carry no bond. -/
  | leaf {l r : ℕ} (hlr : l ≤ r) (hrL : r ≤ L) (hr : r ≤ l + 1) :
      IsMergeTreeEnergyEstimate Φ Candidate l r 0
  /-- Merging two intervals. -/
  | merge {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) (hrL : r ≤ L) {eps₁ eps₂ : ℝ}
      (h₁ : IsMergeTreeEnergyEstimate Φ Candidate l m eps₁)
      (h₂ : IsMergeTreeEnergyEstimate Φ Candidate m r eps₂)
      {Z : Matrix (Fin (r - l) → Fin q) (Fin (r - l) → Fin q) ℂ}
      (hZ : IsRegionalEnergyOperator (hlm.trans hmr) hrL Φ (eps₁ + eps₂) Z)
      {S : Submodule ℂ (EuclideanSpace ℂ (interval L l r → Fin q))} (hS : Candidate l r S)
      {n : ℕ} (hn : Module.finrank ℂ S = n + 1) :
      IsMergeTreeEnergyEstimate Φ Candidate l r (eps₁ + eps₂ - 10 +
        (S.orthogonalCompression_isSymmetric (isSymmetric_toEuclideanLin_iff.mpr
          (ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q)
            (intervalShiftOrderIso (hlm.trans hmr) hrL).toEquiv.toEmbedding
              hZ.isHermitian))).eigenvalues hn (Fin.last n))

/-- An interval of at most one site has energy zero. -/
theorem regionalEnergy_eq_zero (hlr : l ≤ r) (hrL : r ≤ L) (hr : r ≤ l + 1)
    {Φ : ManyBody.BondInteraction L q} (h0 : ∀ i, 0 ≤ Φ.term i) :
    regionalEnergy hlr hrL h0 = 0 := by
  have hzero : ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL)
      (regionalHamiltonian hlr hrL Φ) = 0 := by
    rw [placeAlong_regionalHamiltonian, Finset.filter_false_of_mem (fun i _ ↦ by omega)]
    exact Finset.sum_empty
  have hHM := (posSemidef_regionalHamiltonian hlr hrL h0).isHermitian
  have hK : regionalHamiltonian hlr hrL Φ = 0 := by
    rw [← norm_eq_zero, ← ManyBody.norm_placeAlong (X := fun _ ↦ Fin q) (intervalSites hlr hrL),
      hzero, norm_zero]
  exact abs_nonpos_iff.mp (hHM.abs_minEigenvalue_le_norm.trans_eq (by rw [hK, norm_zero]))

/-- **The energy estimates stay accurate.** If every candidate space of an interval is
`1 / 1000`-viable for the ground space of the whole chain, every estimate `ε'` that the recursion
produces for an interval `M` satisfies `ε_M - 1 / 2 < ε' < ε_M + 9 / 2`. In particular the sum of
the estimates of two adjacent intervals is within `10` of the energy of their union, the accuracy
that the next step requires. Corrected form of the energy argument of ALVV, arXiv:1602.08828v2,
Figure `fig:algo1`, lines 1631–1632, and the proof of `t:alg1`, lines 1793–1807. -/
theorem IsMergeTreeEnergyEstimate.energy_bounds {Φ : ManyBody.BondInteraction L q}
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {Candidate : ∀ l r : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L l r → Fin q)) → Prop}
    (hC : let hH : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
      ∀ l r S, Candidate l r S →
        Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L l r} → Fin q)) (1 / 1000)
          S (G.map (Entropy.regionTensorCoordinates q (interval L l r)).toLinearEquiv.toLinearMap))
    {epsHat : ℝ} (h : IsMergeTreeEnergyEstimate Φ Candidate l r epsHat) :
    ∃ (hlr : l ≤ r) (hrL : r ≤ L), regionalEnergy hlr hrL h0 - 1 / 2 < epsHat ∧
      epsHat < regionalEnergy hlr hrL h0 + 9 / 2 := by
  induction h with
  | leaf hlr hrL hr =>
    refine ⟨hlr, hrL, ?_⟩
    rw [regionalEnergy_eq_zero hlr hrL hr h0]
    norm_num
  | merge hlm hmr hrL _ _ hZ hS hn ih₁ ih₂ =>
    obtain ⟨_, _, h₁, h₁'⟩ := ih₁
    obtain ⟨_, _, h₂, h₂'⟩ := ih₂
    obtain ⟨hlo, hhi⟩ := regionalEnergy_add_le hlm hmr hrL h0 h1
    refine ⟨hlm.trans hmr, hrL, ?_⟩
    obtain ⟨n', hn', hbounds⟩ := hZ.exists_compressed_energy h0 h1
      (by rw [abs_le]; constructor <;> linarith only [h₁, h₁', h₂, h₂', hlo, hhi])
      (by norm_num) le_rfl _ (hC _ _ _ hS)
    obtain rfl := Nat.succ.inj (hn'.symm.trans hn)
    exact hbounds

end TNLean.MPS.AreaLaw.ALVV
