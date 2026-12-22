/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Parameter.SpectralWindowPrecision
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QICLean.Spectral.Filter.EnergyTruncation
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.LowEnergy.Cluster
import QICLean.Analysis.Order.LowEnergyPerturbation
import QICLean.Analysis.Real.ExplicitThresholds
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.Analysis.Parameter.PolynomialFilterParameters
import QICLean.ManyBody.Hamiltonian.Chain.RegionalTruncation

/-!
# Closeness at shifted physical low-energy cutoffs

The actual five-region truncation residual gives one-sided closeness at
shifted spectral cutoffs, in both directions. The energy bandwidth is
arbitrary and no ground-space gap is assumed. These are supporting physical
comparisons for ALVV, arXiv:1602.08828v2, `lem:hard-trunc`, lines 927–969,
and Theorem `t:aisgapless`, lines 1027–1041. The clipping threshold is
selected from the requested accuracy and positive cutoff shift; no numerical
smallness condition is supplied. The low-density bootstrap is separate.

It also contains the following results.

* `TNLean.MPS.AreaLaw.exists_five_region_dg_cluster_parameters`,
  `TNLean.MPS.AreaLaw.exists_five_region_physical_scaled_low_cluster`: the low spectral cluster
  after three-bulk truncation.
-/

open ManyBody (interval)

section FiveRegionTruncationResidual

/-!
## The low spectral cluster after three-bulk truncation

For five consecutive regions, clip the three bulks at one scale and retain both windows.
Original regional minima and a common ground vector determine the centered Hamiltonian.
Residual estimates on the original low space and the current low space identify a full
spectral cluster close to the original ground space.

These results support ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, and Theorem `t:ais`, lines 1010–1024.
-/

section

section

section


open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- Actual three-bulk truncation residual for five consecutive regions.
The original regional minima, joint unit vector and centered original ground
energy are constructed internally. The same original cutoff is used for
every current clipping subset. Auxiliary to ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, `c:goodagsphardtrunc`, lines 979–1005,
and Theorem `t:ais`, lines 1010–1024. -/
private theorem exists_five_region_physical_truncation_residual
    (L q a b ell : ℕ) (hq : 0 < q) (hell : 21 ≤ ell)
    (hab : a + 2 * ell ≤ b + 1) (hbL : b + 2 * ell ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let I : Fin 5 → Finset (Fin (L - 1)) := fun j ↦
      Finset.univ.filter (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
      fun j ↦ ∑ i ∈ I j, Φ.term i
    let J : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let S := ∑ j, e j
      let B : Finset (Fin 5) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        fun T ↦ (∑ j, ((if j ∈ T then
          cfc (fun r : ℝ ↦ min r (e j + (ell : ℝ))) (A j) else A j) -
            (e j : ℂ) • 1)) + Y
      let K : Finset (Fin 5) := {0, 2, 4}
      let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B ∅ = Φ.hamiltonian - (S : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B K‖ ≤ 7 * (ell : ℝ) ∧
      ∀ (T : Finset (Fin 5)) (eta : ℝ), 0 ≤ eta → eta ≤ 1 →
        ∀ (v : OrthonormalBasis (Fin L → Fin q) ℂ
          (EuclideanSpace ℂ (Fin L → Fin q))) (lam : (Fin L → Fin q) → ℝ),
        (∀ j, ι (B T) (v j) = (lam j : ℂ) • v j) →
        ‖(ι (B ∅ - B K)).domRestrict
            (Submodule.spectralSpanLE v lam (E0 + eta))‖ ≤
          (288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - eta) / 8) := by
  intro k I A J Y
  obtain ⟨e, E0, x, z, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0ge, hE0le, hnorm, hres⟩ :=
    exists_five_region_independent_truncation_residual L q a b ell (ell : ℝ) hq
      (by omega) (Nat.cast_nonneg ell) hab hbL Φ h0 h1
  refine ⟨e, E0, x, z, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0ge, hE0le, ?_, ?_⟩
  · convert hnorm using 1
    ring
  · intro T eta heta0 heta1 v lam hEigen
    have hellR : (21 : ℝ) ≤ ell := by exact_mod_cast hell
    exact hres T eta heta0 (by linarith only [hellR, heta1]) v lam hEigen

end TNLean.MPS.AreaLaw
end

section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- The actual three-bulk clipping has a low spectral cluster of the same
dimension as the full original ground space, with no simplicity assumption.
Auxiliary to ALVV, arXiv:1602.08828v2, Assumption (DG), lines 267–280,
and Theorem t:ais, lines 1010–1024. The explicit scalar tail condition is
an intermediate quantitative requirement for the later joint parameter
choice; no complete AGSP operator-family theorem is asserted here. -/
private theorem exists_five_region_physical_low_cluster
    (L q a b ell : ℕ) (hq : 0 < q) (hell : 21 ≤ ell)
    (hab : a + 2 * ell ≤ b + 1) (hbL : b + 2 * ell ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (mu g xi : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (htail : (288 * Real.exp (11 / 8)) *
      Real.exp (-((ell : ℝ) - g) / 8) ≤ xi)
    (hxi : xi ≤ g / 1000000) :
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    mu ∈ spectrum ℝ H →
    (∀ r ∈ spectrum ℝ H, r = mu ∨ mu + g ≤ r) →
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let J : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := ∑ i ∈ J, Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ),
      let S := ∑ j, e j
      let K : Finset (Fin 5) := {0, 2, 4}
      let B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        (∑ j, ((if j ∈ K then
          cfc (fun r : ℝ ↦ min r (e j + (ell : ℝ))) (A j) else A j) -
            (e j : ℂ) • 1)) + Y
      let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (∃ x : (Fin L → Fin q) → ℂ, star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        ∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      E0 + S = mu ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧ ‖B‖ ≤ 7 * (ell : ℝ) ∧
      ∃ (v : OrthonormalBasis (Fin L → Fin q) ℂ
          (EuclideanSpace ℂ (Fin L → Fin q))) (lam : (Fin L → Fin q) → ℝ),
        (∀ j, ι B (v j) = (lam j : ℂ) • v j) ∧
        let T := Submodule.spectralSpanLE v lam (E0 + g / 10)
        T = Submodule.spectralSpanLE v lam (E0 + 9 * g / 10) ∧
        (∀ tau : ℝ, E0 + g / 20 ≤ tau → tau ≤ E0 + 19 * g / 20 →
          Submodule.spectralSpanLE v lam tau = T) ∧
        Module.finrank ℂ T = Module.finrank ℂ G ∧
        Submodule.IsCloseTo (1 / 200 : ℝ) T G ∧
        Submodule.IsCloseTo (1 / 200 : ℝ) G T ∧
        ∀ j, lam j ≤ E0 + g / 10 ∨ E0 + 9 * g / 10 ≤ lam j := by
  intro H hH G hmu hgap k A J Y
  have : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  obtain ⟨e, E0, x, z, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0ge, hE0le, hnorm, hres⟩ :=
    exists_five_region_physical_truncation_residual L q a b ell hq hell hab hbL
      Φ h0 h1
  let S : ℝ := ∑ j, e j
  let K : Finset (Fin 5) := {0, 2, 4}
  let Bcur : Finset (Fin 5) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun T ↦
    (∑ j, ((if j ∈ T then cfc (fun r : ℝ ↦ min r (e j + (ell : ℝ)))
      (A j) else A j) - (e j : ℂ) • 1)) + Y
  let B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Bcur K
  let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
  have hcenter' : Bcur ∅ = H - (S : ℂ) • 1 := hcenter
  have hzeigen : (H - (S : ℂ) • 1) *ᵥ z = (E0 : ℂ) • z := by
    rw [← hcenter']
    exact hz
  have hlow : ((H - (S : ℂ) • 1) - (E0 : ℂ) • 1).PosSemidef := by
    rw [← hcenter']
    exact hE0low
  obtain ⟨hmuE, hOldEigen, hOldGap⟩ := hH.original_basis_centered_gap_data
    mu g S E0 hmu hgap hg z hzunit hzeigen hlow
  let b0 := hH.eigenvectorBasis
  let a0 : (Fin L → Fin q) → ℝ := fun j ↦ hH.eigenvalues j - S
  have h0Eigen (j : Fin L → Fin q) :
      ι (Bcur ∅) (b0 j) = (a0 j : ℂ) • b0 j := by
    rw [hcenter']
    exact hOldEigen j
  have hA (j : Fin 5) : (A j).IsHermitian := by
    have hAj : 0 ≤ A j := Finset.sum_nonneg fun i _ ↦ h0 i
    exact (IsSelfAdjoint.of_nonneg hAj).isHermitian
  have he (j : Fin 5) : (e j : ℂ) •
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ A j :=
    Matrix.le_iff.mpr (hlo j)
  obtain ⟨hXpos, _hXzero⟩ :=
    Matrix.centered_partially_clipped_sum_posSemidef_and_mulVec_eq_zero
      A e (ell : ℝ) K hA he x hx (Nat.cast_nonneg ell)
  have hYnonneg : 0 ≤ Y := Finset.sum_nonneg fun i _ ↦ h0 i
  have hBpos : B.PosSemidef := hXpos.add (Matrix.nonneg_iff_posSemidef.mp hYnonneg)
  have hB : B.IsHermitian := hBpos.isHermitian
  let v := hB.eigenvectorBasis
  let lam := hB.eigenvalues
  have hBEigen (j : Fin L → Fin q) : ι B (v j) = (lam j : ℂ) • v j := by
    apply (WithLp.ofLp_injective 2)
    simpa only [ι, v, lam, ofLp_toEuclideanCLM, WithLp.ofLp_smul,
      Complex.coe_smul] using hB.mulVec_eigenvectorBasis j
  have hC : 0 ≤ (288 : ℝ) * Real.exp (11 / 8) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hxi0 : 0 ≤ xi :=
    (mul_nonneg hC (Real.exp_nonneg _)).trans htail
  have htailEta (eta : ℝ) (heta : eta ≤ g) :
      (288 * Real.exp (11 / 8)) * Real.exp (-((ell : ℝ) - eta) / 8) ≤ xi := by
    have hexp := Real.exp_mul_sub_le_exp_mul_sub
      (v := (1 / 8 : ℝ)) (x := eta) (T := g) (c := (ell : ℝ) / 8)
      (by norm_num) heta
    have harg (r : ℝ) : -((ell : ℝ) - r) / 8 =
        (1 / 8 : ℝ) * r - (ell : ℝ) / 8 := by ring
    rw [← harg eta, ← harg g] at hexp
    exact (mul_le_mul_of_nonneg_left hexp hC).trans htail
  have hsmall (Tcur : Finset (Fin 5)) (eta : ℝ) (heta0 : 0 ≤ eta) (heta : eta ≤ g)
      (w : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
      (d : (Fin L → Fin q) → ℝ)
      (hEigen : ∀ j, ι (Bcur Tcur) (w j) = (d j : ℂ) • w j) :
      ‖(ι (Bcur ∅) - ι B).domRestrict
        (Submodule.spectralSpanLE w d (E0 + eta))‖ ≤ xi := by
    have hr := (hres Tcur eta heta0 (heta.trans hg1) w d hEigen).trans
      (htailEta eta heta)
    simpa only [map_sub] using hr
  have hres0 := hsmall ∅ (g / 40) (by linarith only [hg]) (by linarith only [hg]) b0 a0 h0Eigen
  have hresK := hsmall K (19 * g / 20) (by linarith only [
      hg]) (by linarith only [hg]) v lam hBEigen
  obtain ⟨_hUV, hdim, hUG, hGU, hwindow, hNewGap⟩ :=
    Submodule.low_spectral_cluster_of_restricted_residuals
      (ι (Bcur ∅)) (ι B) b0 v a0 lam h0Eigen hBEigen E0 g xi hg hxi0 hxi
      hOldGap hres0 hresK
  let G0 := Submodule.spectralSpanLE b0 a0 E0
  have hG : G0 = G := by
    ext w
    change w ∈ Submodule.spectralSpanLE b0 a0 E0 ↔
      w ∈ Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    simp only [Submodule.mem_spectralSpanLE_iff]
    constructor
    · intro hw j hj
      apply hw j
      change E0 < hH.eigenvalues j - S
      linarith only [hH, hmuE, hj]
    · intro hw j hj
      apply hw j
      change E0 < hH.eigenvalues j - S at hj
      linarith only [hH, hmuE, hj]
  let U := Submodule.spectralSpanLE v lam (E0 + g / 20)
  let Tlow := Submodule.spectralSpanLE v lam (E0 + g / 10)
  have hTU : Tlow = U :=
    (hwindow (E0 + g / 10) (by linarith only [hg]) (by linarith only [hg])).1
  have hupper : Submodule.spectralSpanLE v lam (E0 + 9 * g / 10) = U :=
    (hwindow (E0 + 9 * g / 10) (by linarith only [hg]) (by linarith only [hg])).1
  refine ⟨e, E0, ⟨x, hxunit, hx, hlo⟩, hmuE.symm, hE0ge, hE0le, hnorm,
    v, lam, hBEigen, hTU.trans hupper.symm, ?_, ?_, ?_, ?_, hNewGap⟩
  · intro tau htaulo htauhi
    exact (hwindow tau htaulo htauhi).1.trans hTU.symm
  · change Module.finrank ℂ Tlow = Module.finrank ℂ G
    rw [hTU, ← hG]
    exact hdim
  · change Submodule.IsCloseTo (1 / 200 : ℝ) Tlow G
    rw [hTU, ← hG]
    exact hUG
  · change Submodule.IsCloseTo (1 / 200 : ℝ) G Tlow
    rw [hTU, ← hG]
    exact hGU
end TNLean.MPS.AreaLaw
end
end

section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- One universal scalar choice supplies the actual five-region low cluster,
its full cutoff band, the count budget, and the squared Chebyshev tradeoff.
The physical gap is normalized to `0 < g ≤ 1`; normalization of an arbitrary
original gap is a separate step. Auxiliary to ALVV, arXiv:1602.08828v2,
Assumption (DG), lines 267–280, and `t:ais`, lines 1010–1024.
No tail, error-scale, or scalar-compatibility hypothesis is supplied. -/
theorem exists_five_region_dg_cluster_parameters :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (q : ℕ) (g : ℝ), 2 ≤ q → 0 < g → g ≤ 1 →
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D : ℕ := (q * ell ^ 2) ^ (22 * ell)
      let cA : ℝ := 6 + 2 * Real.log (A + 1)
      21 ≤ ell ∧ 2 ≤ D ∧
      Real.log (D : ℝ) ≤ 22 * (A + 1) * cA / g * u ^ 3 ∧
      ∀ (L a b : ℕ), a + 2 * ell ≤ b + 1 → b + 2 * ell ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu : ℝ),
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      mu ∈ spectrum ℝ H →
      (∀ r ∈ spectrum ℝ H, r = mu ∨ mu + g ≤ r) →
      let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
      let Areg : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
        ∑ i ∈ Finset.univ.filter
          (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
      let J : Finset (Fin (L - 1)) := Finset.univ.filter
        (fun i ↦ i.val + 1 ∈
          ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
      let Y := ∑ i ∈ J, Φ.term i
      ∃ (e : Fin 5 → ℝ) (E0 : ℝ),
        let S := ∑ j, e j
        let K : Finset (Fin 5) := {0, 2, 4}
        let B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          (∑ j, ((if j ∈ K then
            cfc (fun r : ℝ ↦ min r (e j + (ell : ℝ))) (Areg j) else Areg j) -
              (e j : ℂ) • 1)) + Y
        let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
        let eta0 : ℝ := E0 + g / 10
        let eta1 : ℝ := E0 + 9 * g / 10
        let upper : ℝ := 7 * (ell : ℝ)
        let R : ℝ := upper - eta0
        let Delta : ℝ :=
          (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((eta1 - eta0) / R))) ^ 2
        (∃ x : (Fin L → Fin q) → ℂ, star x ⬝ᵥ x = 1 ∧
          (∀ j, Areg j *ᵥ x = (e j : ℂ) • x) ∧
          ∀ j, (Areg j - (e j : ℂ) • 1).PosSemidef) ∧
        E0 + S = mu ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧ ‖B‖ ≤ upper ∧
        eta0 < eta1 ∧ eta1 ≤ upper ∧ 0 < R ∧ R ≤ 8 * (ell : ℝ) ∧
        0 < Delta ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∃ (v : OrthonormalBasis (Fin L → Fin q) ℂ
            (EuclideanSpace ℂ (Fin L → Fin q))) (lam : (Fin L → Fin q) → ℝ),
          (∀ j, ι B (v j) = (lam j : ℂ) • v j) ∧
          let T := Submodule.spectralSpanLE v lam eta0
          T = Submodule.spectralSpanLE v lam eta1 ∧
          (∀ tau : ℝ, E0 + g / 20 ≤ tau → tau ≤ E0 + 19 * g / 20 →
            Submodule.spectralSpanLE v lam tau = T) ∧
          Module.finrank ℂ T = Module.finrank ℂ G ∧
          Submodule.IsCloseTo (1 / 200 : ℝ) T G ∧
          Submodule.IsCloseTo (1 / 200 : ℝ) G T ∧
          ∀ j, lam j ≤ eta0 ∨ eta1 ≤ lam j := by
  obtain ⟨A, hA, hA21, _hAM, _hAlog, hall⟩ :=
    Real.exists_physical_dg_scalar_parameters
  refine ⟨A, hA, hA21, ?_⟩
  intro q g hq hg hg1 u ell D cA
  obtain ⟨hell, hD, _hlower, _hupper, _hscale, _hcount, hlogD, htrade, htail⟩ :=
    hall q g hq hg hg1
  refine ⟨hell, hD, hlogD, ?_⟩
  intro L a b hab hbL Φ h0 h1 mu H hH G hmu hgap k Areg J Y
  let xi : ℝ := g / 1000000
  obtain ⟨e, E0, hground, horigin, hE0, hE4, hnorm,
    v, lam, heigen, hclosed, hband, hdim, hTG, hGT, hnewgap⟩ :=
    exists_five_region_physical_low_cluster L q a b ell (by omega) hell hab hbL
      Φ h0 h1 mu g xi hg hg1 htail le_rfl hmu hgap
  refine ⟨e, E0, ?_⟩
  intro S K B ι eta0 eta1 upper R Delta
  obtain ⟨hsep, hendpoint, hR0, hR8, _hwidth, hsquare⟩ :=
    Real.physical_chebyshev_endpoints ell E0 g hell hE0 hE4 hg hg1
  have hDelta : Delta =
      4 * Real.exp (-4 * (ell : ℝ) ^ 2 * Real.sqrt ((4 * g / 5) / R)) := hsquare
  have hDelta0 : 0 < Delta := by
    change 0 <
      (2 * Real.exp (-2 * (ell : ℝ) ^ 2 * Real.sqrt ((eta1 - eta0) / R))) ^ 2
    exact sq_pos_of_pos (mul_pos (by norm_num) (Real.exp_pos _))
  have hsmall : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 := by
    rw [hDelta]
    simpa only [neg_mul] using htrade R hR0 hR8
  exact ⟨hground, horigin, hE0, hE4, hnorm, hsep, hendpoint, hR0, hR8,
    hDelta0, hsmall, v, lam, heigen, hclosed, hband, by convert hdim using 0,
    by convert hTG using 0, by convert hGT using 0, hnewgap⟩
end TNLean.MPS.AreaLaw
end
end


section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- An actual three-bulk clipping has an accuracy-scaled low cluster. The
regional minima, clipped operator, spectral basis and restricted residuals
are derived from the original nearest-neighbour terms. Only the displayed
scalar tail condition is assumed in this intermediate lemma; the universal
accuracy parameter choice discharges it in the long-middle theorem.
Auxiliary to ALVV, arXiv:1602.08828v2, `lem:hard-trunc`, lines 955–968,
and `t:ais`, lines 1010–1024. No simple-ground-space assumption is made. -/
theorem exists_five_region_physical_scaled_low_cluster
    (L q a b ell : ℕ) (hq : 0 < q) (hell : 21 ≤ ell)
    (hab : a + 2 * ell ≤ b + 1) (hbL : b + 2 * ell ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (mu g xi tau : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (htau : 0 < tau) (htau1 : tau ≤ 1)
    (htail : (288 * Real.exp (11 / 8)) *
      Real.exp (-((ell : ℝ) - g) / 8) ≤ xi)
    (hxi : xi ≤ tau * g / 1000000) :
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    let hH : H.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
    mu ∈ spectrum ℝ H →
    (∀ r ∈ spectrum ℝ H, r = mu ∨ mu + g ≤ r) →
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let J : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := ∑ i ∈ J, Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ),
      let S := ∑ j, e j
      let K : Finset (Fin 5) := {0, 2, 4}
      let B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        (∑ j, ((if j ∈ K then
          cfc (fun r : ℝ ↦ min r (e j + (ell : ℝ))) (A j) else A j) -
            (e j : ℂ) • 1)) + Y
      let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (∃ x : (Fin L → Fin q) → ℂ, star x ⬝ᵥ x = 1 ∧
        (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        ∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      E0 + S = mu ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧ ‖B‖ ≤ 7 * (ell : ℝ) ∧
      ∃ (v : OrthonormalBasis (Fin L → Fin q) ℂ
          (EuclideanSpace ℂ (Fin L → Fin q))) (lam : (Fin L → Fin q) → ℝ),
        (∀ j, ι B (v j) = (lam j : ℂ) • v j) ∧
        let T := Submodule.spectralSpanLE v lam (E0 + g / 10)
        T = Submodule.spectralSpanLE v lam (E0 + 9 * g / 10) ∧
        (∀ tau : ℝ, E0 + g / 20 ≤ tau → tau ≤ E0 + 19 * g / 20 →
          Submodule.spectralSpanLE v lam tau = T) ∧
        Module.finrank ℂ T = Module.finrank ℂ G ∧
        Submodule.IsCloseTo (tau / 200 : ℝ) T G ∧
        Submodule.IsCloseTo (tau / 200 : ℝ) G T ∧
        ∀ j, lam j ≤ E0 + g / 10 ∨ E0 + 9 * g / 10 ≤ lam j := by
  have hellR : (21 : ℝ) ≤ ell := by exact_mod_cast hell
  simpa only [show 3 * (ell : ℝ) + 4 * (ell : ℝ) = 7 * (ell : ℝ) by ring] using
    exists_five_region_independent_scaled_low_cluster L q a b ell (ell : ℝ)
      hq (by omega) hellR hab hbL Φ h0 h1 mu g xi tau
      hg hg1 htau htau1 htail hxi

end TNLean.MPS.AreaLaw
end

end FiveRegionTruncationResidual

section PhysicalLowEnergyCloseness

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- A physical clipping threshold makes the residual meet any positive
shifted-cutoff accuracy budget. Auxiliary to ALVV, arXiv:1602.08828v2,
`lem:hard-trunc`, lines 955–968. -/
private theorem exists_low_energy_residual_threshold
    (eta w delta : ℝ) (heta : 0 ≤ eta) (hw : 0 < w) (hdelta : 0 < delta) :
    ∃ t : ℝ, t = 21 + eta + 8 * Real.log
        ((288 * Real.exp (11 / 8)) / min 1 (delta * w ^ 2 / (2 * (6 + eta)))) ∧
      21 ≤ t ∧ 19 + eta ≤ t ∧
      let xi := (288 * Real.exp (11 / 8)) * Real.exp (-(t - eta) / 8)
      xi ≤ 1 ∧ 2 * (6 + eta) * xi ≤ delta * w ^ 2 := by
  let C := 288 * Real.exp (11 / 8)
  let z := min 1 (delta * w ^ 2 / (2 * (6 + eta)))
  have hden : 0 < 2 * (6 + eta) := by linarith only [heta]
  have hz : 0 < z := lt_min (by norm_num) (div_pos (by positivity) hden)
  have hz1 : z ≤ 1 := min_le_left _ _
  have hC1 : 1 ≤ C := by
    have he : 1 ≤ Real.exp (11 / 8) := Real.one_le_exp_iff.mpr (by norm_num)
    dsimp only [C]
    linarith only [he]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hquot : 1 ≤ C / z := (one_le_div hz).mpr (hz1.trans hC1)
  have hlog : 0 ≤ Real.log (C / z) := Real.log_nonneg hquot
  let t := 21 + eta + 8 * Real.log (C / z)
  have harg : -(t - eta) / 8 = -21 / 8 - Real.log (C / z) := by
    dsimp only [t]
    ring
  have htail : C * Real.exp (-(t - eta) / 8) ≤ z := by
    rw [harg, Real.exp_sub, Real.exp_log (div_pos hC hz)]
    have he : Real.exp (-21 / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have heq : C * (Real.exp (-21 / 8) / (C / z)) = Real.exp (-21 / 8) * z := by
      field_simp
    rw [heq]
    exact (mul_le_mul_of_nonneg_right he hz.le).trans_eq (one_mul z)
  refine ⟨t, rfl, by dsimp only [t]; linarith only [heta, hlog],
    by dsimp only [t]; linarith only [hlog], htail.trans hz1, ?_⟩
  have hsmall := (le_div_iff₀ hden).mp (min_le_right 1 (delta * w ^ 2 / (2 * (6 + eta))))
  exact (mul_le_mul_of_nonneg_left htail hden.le).trans (by nlinarith only [hsmall])

/-- Actual hard truncation gives closeness at shifted physical low-energy
cutoffs in both directions. The original centered ground energy and the
regional minima are constructed from the nearest-neighbour terms. There
is no spectral-gap, supplied-residual or numerical smallness hypothesis.
The threshold is chosen from the requested accuracy and cutoff shift.
This supports ALVV,
arXiv:1602.08828v2, `lem:hard-trunc`, lines 927–969, and Theorem
`t:aisgapless`, lines 1027–1041. This is not the low-density bootstrap. -/
theorem exists_five_region_physical_low_energy_closeness
    (L q a b ell : ℕ) (eta w delta : ℝ)
    (heta : 0 < eta) (hw : 0 < w) (hdelta : 0 < delta)
    (hq : 0 < q) (hell : 1 ≤ ell)
    (hab : a + 2 * ell ≤ b + 1) (hbL : b + 2 * ell ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let Cross : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ Cross, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let B : ℝ → (Fin 5 → ℝ) → Finset (Fin 5) →
        Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun t e T ↦
      (∑ j, ((if j ∈ T then
        cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
          (e j : ℂ) • 1)) + Y
    ∃ (t : ℝ) (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ)
      (hO : (B t e ∅).IsHermitian) (hC : (B t e K).IsHermitian),
      t = 21 + eta + 8 * Real.log
        ((288 * Real.exp (11 / 8)) / min 1 (delta * w ^ 2 / (2 * (6 + eta)))) ∧
      21 ≤ t ∧ 19 + eta ≤ t ∧
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B t e ∅ = Φ.hamiltonian - (((∑ j, e j) : ℝ) : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B t e ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B t e ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B t e K‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
      Submodule.IsCloseTo delta
          (Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta + w))
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) ∧
        Submodule.IsCloseTo delta
          (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta + w))
          (Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta)) := by
  classical
  intro k A Cross Y K B
  obtain ⟨t, htformula, ht, hcut, hxi1, hsmall⟩ :=
    exists_low_energy_residual_threshold eta w delta heta.le hw hdelta
  let xi := (288 * Real.exp (11 / 8)) * Real.exp (-(t - eta) / 8)
  obtain ⟨e, E0, x, z, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0, hE04, hnorm, hres⟩ :=
    exists_five_region_independent_truncation_residual L q a b ell t
      hq hell (by linarith only [ht]) hab hbL Φ h0 h1
  have hA (j : Fin 5) : (A j).IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have he (j : Fin 5) : (e j : ℂ) •
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ≤ A j :=
    Matrix.le_iff.mpr (hlo j)
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun i _ ↦ h0 i)
  have hpos (T : Finset (Fin 5)) : (B t e T).PosSemidef := by
    obtain ⟨hX, _⟩ := Matrix.centered_partially_clipped_sum_posSemidef_and_mulVec_eq_zero
      A e t T hA he x hx (by linarith only [ht])
    exact hX.add hY
  let hO := (hpos ∅).isHermitian
  let hC := (hpos K).isHermitian
  refine ⟨t, e, E0, x, z, hO, hC, htformula, ht, hcut, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0, hE04, hnorm, ?_⟩
  let I := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
  have hxi : 0 < xi := by dsimp only [xi]; positivity
  have heigen (T : Finset (Fin 5)) (j : Fin L → Fin q) :
      I (B t e T) ((hpos T).isHermitian.eigenvectorBasis j) =
        ((hpos T).isHermitian.eigenvalues j : ℂ) •
          (hpos T).isHermitian.eigenvectorBasis j := by
    apply (WithLp.ofLp_injective 2)
    simpa only [I, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul, Complex.coe_smul]
      using (hpos T).isHermitian.mulVec_eigenvectorBasis j
  have hwindow := Real.spectral_window_budget_bound E0 eta xi w delta hE0 hE04 heta.le
    hxi hxi1 hw.le hdelta.le hsmall
  have hbudget :
      (⌈(E0 + eta - 0) / (2 * xi)⌉₊ : ℝ) * (xi + xi) ^ 2 ≤
        delta * (E0 + eta + w - (E0 + eta) + xi) ^ 2 := by
    simpa only [sub_zero, add_sub_cancel_left] using hwindow
  have hres0 := hres ∅ eta heta.le hcut hO.eigenvectorBasis hO.eigenvalues (heigen ∅)
  have hresC := hres K eta heta.le hcut hC.eigenvectorBasis hC.eigenvalues (heigen K)
  have hpert0 (v : EuclideanSpace ℂ (Fin L → Fin q))
      (hv : v ∈ Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta)) :
      ‖I (B t e ∅) v - I (B t e K) v‖ ≤ xi * ‖v‖ := by
    have hvbound := ((I (B t e ∅ - B t e K)).domRestrict
      (Submodule.spectralSpanLE hO.eigenvectorBasis hO.eigenvalues (E0 + eta))).le_of_opNorm_le
        hres0 ⟨v, hv⟩
    rw [map_sub] at hvbound
    change ‖I (B t e ∅) v - I (B t e K) v‖ ≤ xi * ‖v‖ at hvbound
    exact hvbound
  have hpertC (v : EuclideanSpace ℂ (Fin L → Fin q))
      (hv : v ∈ Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta)) :
      ‖I (B t e K) v - I (B t e ∅) v‖ ≤ xi * ‖v‖ := by
    have hvbound := ((I (B t e ∅ - B t e K)).domRestrict
      (Submodule.spectralSpanLE hC.eigenvectorBasis hC.eigenvalues (E0 + eta))).le_of_opNorm_le
        hresC ⟨v, hv⟩
    rw [map_sub] at hvbound
    change ‖I (B t e ∅) v - I (B t e K) v‖ ≤ xi * ‖v‖ at hvbound
    rwa [norm_sub_rev]
  constructor
  · exact Submodule.isCloseTo_spectralSpanLE_of_perturbation
      hO.eigenvectorBasis hC.eigenvectorBasis hO.eigenvalues hC.eigenvalues
      (heigen ∅) (heigen K) hpert0 hxi
      (fun j _ ↦ (hpos ∅).eigenvalues_nonneg j) (by linarith only [hE0, heta])
      (by linarith only [hw]) hbudget
  · exact Submodule.isCloseTo_spectralSpanLE_of_perturbation
      hC.eigenvectorBasis hO.eigenvectorBasis hC.eigenvalues hO.eigenvalues
      (heigen K) (heigen ∅) hpertC hxi
      (fun j _ ↦ (hpos K).eigenvalues_nonneg j) (by linarith only [hE0, heta])
      (by linarith only [hw]) hbudget

end TNLean.MPS.AreaLaw

end PhysicalLowEnergyCloseness
