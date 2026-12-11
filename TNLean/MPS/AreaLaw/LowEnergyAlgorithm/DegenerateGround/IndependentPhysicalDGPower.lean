/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Analysis.Subspace.ViableSubspaceCoordinates
import QICLean.Probability.Sampling.ViableSubspaceBootstrap
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import QICLean.ManyBody.Sites.Lattice.Chain
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import QICLean.Analysis.Parameter.PolynomialFilterParameters

/-!
# Actual operator-word powers at independent physical scales

The actual clipped polynomial family is applied to the physical low cluster
with independent threshold and window scales. The numerical filter condition
is explicit; spectral bases, supported tensor factors and the original ground
space are constructed from the nearest-neighbour terms. This supports ALVV,
arXiv:1602.08828v2, Theorem 4.7 (`t:ais`, from Corollary 4.6 `c:goodagsphardtrunc`).

**Local fix (closed spectral cutoffs):** The full original ground space is
retained as documented at
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.

## Physical improving families at independent scales

The actual clipped polynomial family is applied to the physical low cluster
with independent threshold and window scales. The numerical filter condition
is explicit; spectral bases, supported tensor factors and the original ground
space are constructed from the nearest-neighbour terms. This supports ALVV,
arXiv:1602.08828v2, Theorem 4.7 (`t:ais`, from Corollary 4.6 `c:goodagsphardtrunc`).

**Local fix (closed spectral cutoffs):** The full original ground space is
retained as documented at
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.
-/

section

open ManyBody (interval)

open scoped BigOperators Kronecker TensorProduct ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- The actual physical cluster polynomial supplies its full filter and
complementary tensor factors before all viable input spaces. Minimum gain
one and squared contraction on the actual clipped target are derived from
the nonconstant Chebyshev low-band filter; no identity-on-band premise is
introduced. The same retained factors also give all ordered-word bounds.
This is auxiliary to ALVV, arXiv:1602.08828v2, Corollary 4.6,
Lemma `l:er`, lines 597–622, and Figure `fig:merge-prime`, lines 1668–1670.
The independent truncation, count and scalar filter conditions remain explicit. -/
theorem exists_independent_long_middle_actual_dg_filter_family :
    ∀ (m q ell : ℕ) (t g epsilon Delta : ℝ), 2 ≤ q → q ≤ m →
      1 ≤ ell → 21 ≤ t → 0 < g → g ≤ 1 → 0 < epsilon → epsilon ≤ 1 →
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤
        epsilon * g / 1000000 →
      (∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta) →
      let D : ℕ := (m * ell ^ 2) ^ (22 * ell)
      ∀ (L p r : ℕ), p ≤ r → r ≤ L → 4 * ell < r - p →
      let Jtarget := interval L p r
      let β := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv β Jtarget).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig β Jtarget) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig β Jtarget) ℂ)).repr
      let Tcoord := U.trans Phi.symm
      let Tm := Tcoord.trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig β Jtarget))
        (EuclideanSpace ℂ (ManyBody.RegionConfig β Jtarget)))
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu : ℝ),
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      mu ∈ spectrum ℝ H →
      (∀ x ∈ spectrum ℝ H, x = mu ∨ mu + g ≤ x) →
      ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
        (F : Fin N → EuclideanSpace ℂ (Jtarget → Fin q) →L[ℂ]
          EuclideanSpace ℂ (Jtarget → Fin q)),
        N ≤ D ^ 2 ∧
        Submodule.IsCloseTo (epsilon / 200 : ℝ) T G ∧
        Submodule.IsCloseTo (epsilon / 200 : ℝ) G T ∧
        Module.finrank ℂ T = Module.finrank ℂ G ∧
        ∃ (Kphys : (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
            EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)) →L[ℂ]
          (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
            EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))
          (Rop : Fin N → EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q) →L[ℂ]
            EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)),
        let Tc := T.map Tm.toLinearEquiv.toLinearMap
        Kphys = ∑ i, TensorProduct.mapL (F i) (Rop i) ∧
        (∀ x ∈ Tc, Kphys x ∈ Tc) ∧ (∀ z ∈ Tcᗮ, Kphys z ∈ Tcᗮ) ∧
        (∀ x ∈ Tc, ‖x‖ ≤ ‖Kphys x‖) ∧
        (∀ z ∈ Tcᗮ, ‖Kphys z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2) ∧
        ∀ (power : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (Jtarget → Fin q))) (δ : ℝ),
          Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ (Jtarget → Fin q))
            (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)) δ S
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
                EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))) → δ < 1 →
          let grow := ⨆ w : Fin power → Fin N,
            S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ (D ^ 2) ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ (Jtarget → Fin q))
              (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q))
              (Delta ^ power / (1 - δ) ^ 2) grow
              (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
                (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
                  EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))) := by
  classical
  intro m q ell t g epsilon Delta hq hqm hell ht hg hg1 hepsilon hepsilon1 htail hfilter
    D L p r hpr hrL hlong Jtarget β tau U Phi Tcoord Tm Φ h0 h1 mu H hH G hmu hgap
  let a := max p ell - ell
  let b := min r (L - ell) - ell - 1
  obtain ⟨_haEnd, _hbEnd, hab, hb, _hpp, _hpq, _hqq, _hlen,
    _hleft, _hright, _htotal, hsub, hcollar⟩ :=
    inward_effective_cuts L ell p r hell hpr hrL hlong
  obtain ⟨e, E0, _hground, _horigin, hE0, hE4, hnorm,
    v, lam, heigen, hclosed, _hband, hdim, hTG, hGT, _hnewgap⟩ :=
    exists_five_region_independent_scaled_low_cluster L q a b ell t
      (by omega) hell ht
      (hab.trans (Nat.le_succ b)) (hb.trans (Nat.sub_le L 1))
      Φ h0 h1 mu g (epsilon * g / 1000000) epsilon hg hg1 hepsilon hepsilon1
      htail le_rfl hmu hgap
  let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
  let Areg : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
    ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
  let Cross : Finset (Fin (L - 1)) := Finset.univ.filter
    (fun i ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
  let Y := ∑ i ∈ Cross, Φ.term i
  let K : Finset (Fin 5) := {0, 2, 4}
  let B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    (∑ j, ((if j ∈ K then
      cfc (fun x : ℝ ↦ min x (e j + t)) (Areg j) else Areg j) -
        (e j : ℂ) • 1)) + Y
  let eta0 := E0 + g / 10
  let eta1 := E0 + 9 * g / 10
  let upper := 3 * t + 4 * (ell : ℝ)
  let T := Submodule.spectralSpanLE v lam eta0
  have hellR : 1 ≤ (ell : ℝ) := by exact_mod_cast hell
  have hsep : eta0 < eta1 := by dsimp only [eta0, eta1]; linarith only [hg]
  have hendpoint : eta1 ≤ upper := by
    dsimp only [eta1, upper]
    linarith only [hE4, hg1, ht, hellR]
  have hR0 : 0 < upper - eta0 := by
    dsimp only [eta0, upper]
    linarith only [hE4, hg1, ht, hellR]
  have hRbudget : upper - eta0 ≤ 3 * t + 4 * (ell : ℝ) := by
    dsimp only [eta0, upper]
    linarith only [hE0, hg]
  have hwidth : eta1 - eta0 = 4 * g / 5 := by dsimp only [eta0, eta1]; ring
  have hcontract := hfilter (upper - eta0) hR0 hRbudget
  rw [← hwidth] at hcontract
  have hB : B.IsHermitian := by
    have hterm (j : Fin 5) : IsSelfAdjoint
        ((if j ∈ K then
          cfc (fun x : ℝ ↦ min x (e j + t)) (Areg j) else Areg j) -
            (e j : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) := by
      apply IsSelfAdjoint.sub
      · split_ifs
        · exact IsSelfAdjoint.cfc
        · exact IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)
      · exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (by simp [IsSelfAdjoint])
    exact ((isSelfAdjoint_sum Finset.univ fun j _ ↦ hterm j).add
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i))).isHermitian
  have hdegree : 1 ≤ ell ^ 2 := by
    rw [pow_two]
    simpa only [Nat.one_mul] using Nat.mul_le_mul hell hell
  let J0 := interval L (a + ell) (b + ell + 1)
  let D0 := (q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))
  obtain ⟨N, W, hNraw, hdecomp⟩ :=
    exists_actual_regional_clipped_polynomial_family_fin
      L q a b ell (ell ^ 2) hell hq hdegree hab hb Φ e t Jtarget
  change N ≤ D0 ^ 2 * q ^
    (2 * (J0 \ Jtarget).card + 2 * (Jtarget \ J0).card) at hNraw
  have hdiff : J0 \ Jtarget = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hN : N ≤ D ^ 2 := by
    have hN' : N ≤ D0 ^ 2 * q ^ (2 * (Jtarget \ J0).card) := by
      simpa only [hdiff, Finset.card_empty, Nat.mul_zero, Nat.zero_add] using hNraw
    exact hN'.trans (Nat.collar_card_le_square_of_larger_count_base
      q m ell (Jtarget \ J0).card (D0 ^ 2) hq hqm hell hcollar le_rfl)
  obtain ⟨Kphys, Rop, hdecK, hKT, hKTo, hlow, hhigh, hcheb⟩ :=
    Matrix.exists_chebyshev_tensor_family_of_actual_cluster
    B hB v lam heigen W Tm (by
      intro Q hQ
      obtain ⟨M, _hmatrix, hconj⟩ := hdecomp Q hQ
      exact ⟨M, hconj⟩)
    (D ^ 2) hN eta0 eta1 upper hsep hendpoint hclosed hnorm
  let CW := fun i : Fin N ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
    (n := Jtarget → Fin q) (W i)
  have hcontract' :
      (2 * Real.exp (-2 * ((ell ^ 2 : ℕ) : ℝ) *
        Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2 ≤ Delta := by
    simpa only [Nat.cast_pow] using hcontract
  refine ⟨T, N, CW, hN, hTG, hGT, by convert hdim using 0, Kphys, Rop,
    hdecK, hKT, hKTo, hlow, ?_, ?_⟩
  · intro z hz
    exact (hhigh z hz).trans (mul_le_mul_of_nonneg_right hcontract' (sq_nonneg ‖z‖))
  intro power S δ hS hδ grow
  obtain ⟨hdimension, hviable⟩ := hcheb power S δ hS hδ
  refine ⟨hdimension, ?_⟩
  exact Submodule.IsCloseTo.of_le hviable
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) hcontract' power) (sq_nonneg _))
/-- Actual ordered words in the fixed long-interval polynomial family improve every viable subspace
for the same target at every power, independently of the input space.
The threshold and window scales are independent. The scalar filter
bound is a numerical condition; no rank, overlap, tensor or spectral-basis
hypothesis is supplied. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem 4.7 (`t:ais`, from Corollary 4.6 `c:goodagsphardtrunc`). -/
theorem exists_independent_long_middle_actual_dg_word_family :
    ∀ (m q ell : ℕ) (t g epsilon Delta : ℝ), 2 ≤ q → q ≤ m →
      1 ≤ ell → 21 ≤ t → 0 < g → g ≤ 1 → 0 < epsilon → epsilon ≤ 1 →
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤
        epsilon * g / 1000000 →
      (∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta) →
      let D : ℕ := (m * ell ^ 2) ^ (22 * ell)
      ∀ (L p r : ℕ), p ≤ r → r ≤ L → 4 * ell < r - p →
      let Jtarget := interval L p r
      let β := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv β Jtarget).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig β Jtarget) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig β Jtarget) ℂ)).repr
      let Tcoord := U.trans Phi.symm
      let Tm := Tcoord.trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig β Jtarget))
        (EuclideanSpace ℂ (ManyBody.RegionConfig β Jtarget)))
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu : ℝ),
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      mu ∈ spectrum ℝ H →
      (∀ x ∈ spectrum ℝ H, x = mu ∨ mu + g ≤ x) →
      ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (N : ℕ)
        (F : Fin N → EuclideanSpace ℂ (Jtarget → Fin q) →L[ℂ]
          EuclideanSpace ℂ (Jtarget → Fin q)),
        N ≤ D ^ 2 ∧
        Submodule.IsCloseTo (epsilon / 200 : ℝ) T G ∧
        Submodule.IsCloseTo (epsilon / 200 : ℝ) G T ∧
        Module.finrank ℂ T = Module.finrank ℂ G ∧
        ∀ (power : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (Jtarget → Fin q))) (δ : ℝ),
          Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ (Jtarget → Fin q))
            (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)) δ S
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
                EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))) → δ < 1 →
          let grow := ⨆ w : Fin power → Fin N,
            S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ (D ^ 2) ^ power * Module.finrank ℂ S ∧
            Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ (Jtarget → Fin q))
              (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q))
              (Delta ^ power / (1 - δ) ^ 2) grow
              (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
                (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
                  EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))) := by
  intro m q ell t g epsilon Delta hq hqm hell ht hg hg1 hepsilon hepsilon1
    htail hfilter D L p r hpr hrL hlong Jtarget β tau U Phi Tcoord Tm
    Φ h0 h1 mu H hH G hmu hgap
  obtain ⟨T, N, F, hN, hTG, hGT, hdim, _Kphys, _Rop,
    _hdec, _hKT, _hKTo, _hlow, _hhigh, hwords⟩ :=
    exists_independent_long_middle_actual_dg_filter_family m q ell t g epsilon Delta
      hq hqm hell ht hg hg1 hepsilon hepsilon1 htail hfilter
      L p r hpr hrL hlong Φ h0 h1 mu hmu hgap
  exact ⟨T, N, F, hN, hTG, hGT, by convert hdim using 0, hwords⟩

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open scoped BigOperators Kronecker TensorProduct ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- The actual long-interval polynomial family improves every viable subspace
at the independently chosen threshold and window length. The scalar filter
bound is a numerical condition; no rank, overlap, tensor or spectral-basis
hypothesis is supplied. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem 4.7 (`t:ais`, from Corollary 4.6 `c:goodagsphardtrunc`). -/
theorem exists_independent_long_middle_actual_dg_family :
    ∀ (m q ell : ℕ) (t g epsilon Delta : ℝ), 2 ≤ q → q ≤ m →
      1 ≤ ell → 21 ≤ t → 0 < g → g ≤ 1 → 0 < epsilon → epsilon ≤ 1 →
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - g) / 8) ≤
        epsilon * g / 1000000 →
      (∀ R : ℝ, 0 < R → R ≤ 3 * t + 4 * (ell : ℝ) →
        (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R))) ^ 2 ≤ Delta) →
      let D : ℕ := (m * ell ^ 2) ^ (22 * ell)
      ∀ (L p r : ℕ), p ≤ r → r ≤ L → 4 * ell < r - p →
      let Jtarget := interval L p r
      let β := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv β Jtarget).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig β Jtarget) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig β Jtarget) ℂ)).repr
      let Tcoord := U.trans Phi.symm
      let Tm := Tcoord.trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig β Jtarget))
        (EuclideanSpace ℂ (ManyBody.RegionConfig β Jtarget)))
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu : ℝ),
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      mu ∈ spectrum ℝ H →
      (∀ x ∈ spectrum ℝ H, x = mu ∨ mu + g ≤ x) →
      ∃ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
        (F : Fin (D ^ 2) → EuclideanSpace ℂ (Jtarget → Fin q) →L[ℂ]
          EuclideanSpace ℂ (Jtarget → Fin q)),
        Submodule.IsCloseTo (epsilon / 200 : ℝ) T G ∧
        Submodule.IsCloseTo (epsilon / 200 : ℝ) G T ∧
        Module.finrank ℂ T = Module.finrank ℂ G ∧
        ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Jtarget → Fin q))) (δ : ℝ),
          Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ (Jtarget → Fin q))
            (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)) δ S
            (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
              (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
                EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))) → δ < 1 →
          let grow := ⨆ i : Fin (D ^ 2), S.map (F i : _ →ₗ[ℂ] _)
          Module.finrank ℂ grow ≤ D ^ 2 * Module.finrank ℂ S ∧
            Submodule.IsViable (𝕜 := ℂ) (E := EuclideanSpace ℂ (Jtarget → Fin q))
              (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q))
              (Delta / (1 - δ) ^ 2) grow
              (T.map (Tm.toLinearEquiv : EuclideanSpace ℂ (Fin L → Fin q) →ₗ[ℂ]
                (EuclideanSpace ℂ (Jtarget → Fin q) ⊗[ℂ]
                  EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q)))) := by
  classical
  intro m q ell t g epsilon Delta hq hqm hell ht hg hg1 hepsilon hepsilon1 htail hfilter
    D L p r hpr hrL hlong Jtarget β tau U Phi Tcoord Tm Φ h0 h1 mu H hH G hmu hgap
  obtain ⟨T, N, CW, hN, hTG, hGT, hdim, hpower⟩ :=
    exists_independent_long_middle_actual_dg_word_family m q ell t g epsilon Delta
      hq hqm hell ht hg hg1 hepsilon hepsilon1 htail hfilter
      L p r hpr hrL hlong Φ h0 h1 mu hmu hgap
  obtain ⟨_f, F, _hF, _hzero, hspan⟩ :=
    Submodule.exists_clm_family_extension_of_card_le
      (by simpa only [Fintype.card_fin] using hN) CW
  refine ⟨T, F, hTG, hGT, by convert hdim using 0, ?_⟩
  intro S δ hS hδ grow
  obtain ⟨hdimension, hviable⟩ := hpower 1 S δ hS hδ
  have hwordspan :
      (⨆ w : Fin 1 → Fin N,
        S.map (List.ofFn (fun j ↦ CW (w j))).prod.toLinearMap) =
      ⨆ i : Fin N, S.map (CW i).toLinearMap := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    exact (show Function.Surjective (fun w : Fin 1 → Fin N ↦ w 0) from
      fun i ↦ ⟨fun _ ↦ i, rfl⟩).iSup_comp
        (fun i : Fin N ↦ S.map (CW i).toLinearMap)
  rw [hwordspan] at hdimension hviable
  constructor
  · change Module.finrank ℂ
        (↥((⨆ i : Fin (D ^ 2), S.map (F i).toLinearMap) :
          Submodule ℂ (EuclideanSpace ℂ (Jtarget → Fin q)))) ≤
        D ^ 2 * Module.finrank ℂ S
    rw [hspan S]
    simpa only [pow_one] using hdimension
  · change Submodule.IsViable (𝕜 := ℂ)
      (E := EuclideanSpace ℂ (Jtarget → Fin q))
      (F := EuclideanSpace ℂ ({v // v ∉ Jtarget} → Fin q))
      (Delta / (1 - δ) ^ 2)
      (⨆ i : Fin (D ^ 2), S.map (F i).toLinearMap)
      (T.map Tm.toLinearEquiv.toLinearMap)
    rw [hspan S]
    simpa only [pow_one] using hviable
end TNLean.MPS.AreaLaw

end
