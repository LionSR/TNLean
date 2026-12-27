/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Analysis.Order.LowEnergyPerturbation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.ConsecutiveRegionalTruncation
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.Spectral.LowEnergy.Cluster
import QICLean.Analysis.Real.ExplicitThresholds
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Five-region clipping at an independent energy cutoff

For the five consecutive physical regions, the clipping threshold `t ≥ 0`
is independent of the window length. The original regional minima and a
common unit regional ground vector determine the centered Hamiltonians.
The three clipped bulks and two retained windows have norm budget
`3 * t + 4 * ell`. On every current low window of bandwidth `eta ≥ 0`
with `19 + eta ≤ t`, the residual relative to the original centered
Hamiltonian is bounded by `288 * exp (11/8) * exp (-(t-eta)/8)`.

This auxiliary uses the original nearest-neighbour interactions and does
not assume a spectral gap, a spectral decomposition or a residual estimate.
It supports ALVV, arXiv:1602.08828v2, `lem:hard-trunc`, lines 927–969,
and `c:goodagsphardtrunc`, lines 979–1005. The current coupled-cutoff
construction remains separate.

## The physical low cluster with independent clipping and window scales

An independent real clipping threshold gives a full low spectral cluster
of the same dimension as the original physical ground space. The actual
original regional minima, centered energy and clipped Hamiltonian are
constructed from positive nearest-neighbour contractions. The only
additional quantitative premise is the displayed scalar tail bound.

The original full ground space may be degenerate. Its gap is positive
and at most one in this auxiliary; later physical applications may use
the capped gap. This supports ALVV, arXiv:1602.08828v2,
`c:goodagsphardtrunc`, lines 979–1005, and `t:ais`, lines 1010–1024.

**Local fix (closed spectral cutoffs):** The cluster retains the full
original ground space with the closed-cutoff convention documented at
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf.
-/

@[expose] public section

section

open ManyBody (interval)

namespace Real

/-- Clipping three bulks at an independent real threshold `t` and retaining
two windows with at most `2*ell-2` original internal bonds gives a total
centered norm budget at most `3*t + 4*ell`, including all crossing bonds. Auxiliary to ALVV,
arXiv:1602.08828v2, `def:hard-trunc`, lines 873–886, and the spectral
radius estimate in Theorem `t:ais`, lines 1010–1024.
No additional crossing-bond constant is added after this budget. -/
theorem five_region_final_clipping_budget_le
    (ell C : ℕ) (c : Fin 5 → ℕ) (t : ℝ) (hell : 1 ≤ ell)
    (hc1 : c 1 ≤ 2 * ell - 2) (hc3 : c 3 ≤ 2 * ell - 2) (hC : C ≤ 4) :
    (∑ i : Fin 5, if i ∈ ({0, 2, 4} : Finset (Fin 5)) then t
      else (c i : ℝ)) + (C : ℝ) ≤ 3 * t + 4 * (ell : ℝ) := by
  have hnat : c 1 + c 3 + C ≤ 4 * ell := by omega
  have hreal : (c 1 : ℝ) + (c 3 : ℝ) + (C : ℝ) ≤ 4 * (ell : ℝ) := by
    exact_mod_cast hnat
  simp only [Fin.sum_univ_five]
  norm_num
  linarith

end Real

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- Actual three-bulk truncation residual for five consecutive regions, which may be empty; the
second and the fourth have at most `2*ell-1` sites.
The original regional minima, joint unit vector and centered original ground
energy are constructed internally. The real clipping threshold is independent
of the window length; the norm budget is `3*t + 4*ell`, and the residual
decays exponentially in `t`. Every partially clipped operator `B T` is positive semidefinite and
at most `B ∅`.
Every bandwidth `eta ≥ 0` with `19 + eta ≤ t` is allowed, without a gap
assumption. The same original cutoff is used for every current clipping subset.
Auxiliary to ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, `c:goodagsphardtrunc`, lines 979–1005,
and Theorem `t:ais`, lines 1010–1024. -/
theorem exists_five_region_independent_truncation_residual
    (L q k1 k2 k3 k4 ell : ℕ) (t : ℝ) (hq : 0 < q) (hell : 1 ≤ ell) (ht0 : 0 ≤ t)
    (h12 : k1 ≤ k2) (h12' : k2 + 1 ≤ k1 + 2 * ell) (h23 : k2 ≤ k3)
    (h34 : k3 ≤ k4) (h34' : k4 + 1 ≤ k3 + 2 * ell) (h4L : k4 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let k : Fin 6 → ℕ := ![0, k1, k2, k3, k4, L]
    let I : Fin 5 → Finset (Fin (L - 1)) := fun j ↦
      Finset.univ.filter (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ)
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
      fun j ↦ ∑ i ∈ I j, Φ.term i
    let J : Finset (Fin (L - 1)) := Finset.univ.filter
      (fun i ↦ i.val + 1 ∈ ({k1, k2, k3, k4} : Finset ℕ))
    let Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := ∑ i ∈ J, Φ.term i
    ∃ (e : Fin 5 → ℝ) (E0 : ℝ) (x z : (Fin L → Fin q) → ℂ),
      let S := ∑ j, e j
      let B : Finset (Fin 5) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        fun T ↦ (∑ j, ((if j ∈ T then
          cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
            (e j : ℂ) • 1)) + Y
      let K : Finset (Fin 5) := {0, 2, 4}
      let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
      B ∅ = Φ.hamiltonian - (S : ℂ) • 1 ∧
      star z ⬝ᵥ z = 1 ∧ B ∅ *ᵥ z = (E0 : ℂ) • z ∧
      (B ∅ - (E0 : ℂ) • 1).PosSemidef ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧
      ‖B K‖ ≤ 3 * t + 4 * (ell : ℝ) ∧ (∀ T, (B T).PosSemidef) ∧ (∀ T, B T ≤ B ∅) ∧
      ∀ (T : Finset (Fin 5)) (eta : ℝ), 0 ≤ eta → 19 + eta ≤ t →
        ∀ (v : OrthonormalBasis (Fin L → Fin q) ℂ
          (EuclideanSpace ℂ (Fin L → Fin q))) (lam : (Fin L → Fin q) → ℝ),
        (∀ j, ι (B T) (v j) = (lam j : ℂ) • v j) →
        ‖(ι (B ∅ - B K)).domRestrict
            (Submodule.spectralSpanLE v lam (E0 + eta))‖ ≤
          (288 * Real.exp (11 / 8)) * Real.exp (-(t - eta) / 8) := by
  intro k I A J Y
  obtain ⟨hk, -, -, -, -, -, hJ, hH⟩ :=
    ManyBody.BondInteraction.five_region_original_bond_data L q k1 k2 k3 k4 h12 h23 h34 h4L
      Φ h0 h1
  obtain ⟨e, x, hxunit, hx, hlo, hcenter, hBle, hground, hres⟩ :=
    exists_consecutive_regional_truncation_residual hq k hk J 4 hJ Φ h0 h1
  obtain ⟨-, -, E0, z, hzunit, hz, hE0low, hE0ge, hE0le⟩ := hground t ht0 ∅
  have hc1 : (I 1).card ≤ k2 - k1 - 1 :=
    ManyBody.card_internal_bonds_le L k1 k2
  have hc3 : (I 3).card ≤ k4 - k3 - 1 :=
    ManyBody.card_internal_bonds_le L k3 k4
  refine ⟨e, E0, x, z, hxunit, hx, hlo, hH ▸ hcenter t, hzunit, hz, hE0low, hE0ge, hE0le,
    (hground t ht0 {0, 2, 4}).2.1.trans (Real.five_region_final_clipping_budget_le
      ell J.card (fun j ↦ (I j).card) t hell (by omega) (by omega) hJ),
    fun T ↦ (hground t ht0 T).1, hBle t, ?_⟩
  · intro T eta heta0 hcut v lam hEigen
    refine (hres {0, 2, 4} T E0 eta t hE0le heta0 (by push_cast; linarith) v lam hEigen).trans ?_
    have hexp : Real.exp ((3 * (4 : ℕ) - 7) / 8) ≤ Real.exp (11 / 8) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [show ({0, 2, 4} : Finset (Fin 5)).card = 3 from rfl]
    push_cast at hexp ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-(t - eta) / 8)),
      mul_pos (Real.exp_pos (11 / 8)) (Real.exp_pos (-(t - eta) / 8))]

end TNLean.MPS.AreaLaw

end

section

open ManyBody (interval)

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix

/-- The low cluster of the Hamiltonian of a chain clipped on three bulks. If `mu` is the bottom of
the spectrum of `Φ.hamiltonian`, isolated by a gap `g`, then the regional sums of the five
consecutive regions with cuts `a + 1`, `a + 2 * ell`, `b + 1`, `b + 2 * ell` have attained minima
`e`; the operator `B`, in which the first, third and fifth sums are clipped at `e j + t` and each
sum is centred at its minimum, has norm at most `3 * t + 4 * ell`; and its spectrum has a cluster
below `E0 + g / 10`, separated by a gap, with the dimension of the original ground space and
`tau / 200`-close to it in both directions. Each low eigenvalue is within
`tau * g / 1000000` of `E0` by the restricted residual on the clipped cluster.
ALVV, arXiv:1602.08828v2, Corollary 4.6 (`c:goodagsphardtrunc`). -/
abbrev HasClippedLowCluster {L q : ℕ} (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (a b ell : ℕ) (t mu g tau : ℝ) : Prop :=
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
        cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) -
          (e j : ℂ) • 1)) + Y
    let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
    (∃ x : (Fin L → Fin q) → ℂ, star x ⬝ᵥ x = 1 ∧
      (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      ∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧
    E0 + S = mu ∧ 0 ≤ E0 ∧ E0 ≤ 4 ∧ ‖B‖ ≤ 3 * t + 4 * (ell : ℝ) ∧
    ∃ (v : OrthonormalBasis (Fin L → Fin q) ℂ
        (EuclideanSpace ℂ (Fin L → Fin q))) (lam : (Fin L → Fin q) → ℝ),
      (∀ j, ι B (v j) = (lam j : ℂ) • v j) ∧
      let T := Submodule.spectralSpanLE v lam (E0 + g / 10)
      T = Submodule.spectralSpanLE v lam (E0 + 9 * g / 10) ∧
      (∀ c : ℝ, E0 + g / 20 ≤ c → c ≤ E0 + 19 * g / 20 →
        Submodule.spectralSpanLE v lam c = T) ∧
      Module.finrank ℂ T = Module.finrank ℂ G ∧
      Submodule.IsCloseTo (tau / 200 : ℝ) T G ∧
      Submodule.IsCloseTo (tau / 200 : ℝ) G T ∧
      (∀ j, lam j ≤ E0 + g / 10 ∨ E0 + 9 * g / 10 ≤ lam j) ∧
      ∀ j, lam j ≤ E0 + g / 10 → |lam j - E0| ≤ tau * g / 1000000

open Finset in
private theorem eigenvalue_distance_le_of_low_residual
    {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (A B : F →L[ℂ] F) (v w : OrthonormalBasis ι ℂ F) (a b : ι → ℝ)
    (hA : ∀ j, A (v j) = (a j : ℂ) • v j) (hB : ∀ j, B (w j) = (b j : ℂ) • w j)
    {E g ξ : ℝ} (hg : 0 < g) (hs : ∀ j, a j = E ∨ E + g ≤ a j)
    (hres : ‖(A - B).domRestrict (Submodule.spectralSpanLE w b (E + 19 * g / 20))‖ ≤ ξ)
    (j : ι) (hj : b j ≤ E + g / 10) : |b j - E| ≤ ξ := by
  have hw : w j ∈ Submodule.spectralSpanLE w b (E + 19 * g / 20) :=
    Submodule.subset_span ⟨j, by change b j ≤ _; linarith, rfl⟩
  have he : ‖A (w j) - (b j : ℂ) • w j‖ ≤ ξ := by
    have h := ContinuousLinearMap.le_of_opNorm_le _ hres ⟨w j, hw⟩
    change ‖A (w j) - B (w j)‖ ≤ ξ * ‖w j‖ at h
    rwa [hB, w.norm_eq_one, mul_one] at h
  have hsq : |b j - E| ^ 2 ≤ ‖A (w j) - (b j : ℂ) • w j‖ ^ 2 := by
    have hw' : ∑ i, ‖v.repr (w j) i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, w.norm_eq_one, one_pow]
    have hre : A (w j) - (b j : ℂ) • w j =
        v.repr.symm (WithLp.toLp 2 fun i ↦ ((a i - b j : ℝ) : ℂ) * v.repr (w j) i) :=
      v.sub_smul_eq_repr_symm_of_eigen a (H := A.toLinearMap) hA (b j) (w j)
    rw [hre, v.norm_sq_repr_symm]
    calc
      _ = |b j - E| ^ 2 * ∑ i, ‖v.repr (w j) i‖ ^ 2 := by rw [hw', mul_one]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (sq_nonneg _)
        rcases hs i with hi | hi
        · rw [hi, abs_sub_comm]
        · rw [abs_of_nonneg (show 0 ≤ a i - b j by linarith)]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans he

/-- An actual three-bulk clipping at an independent real threshold has an
accuracy-scaled low cluster. The
regional minima, clipped operator, spectral basis and restricted residuals
are derived from the original nearest-neighbour terms. Only the displayed
scalar tail condition is assumed in this intermediate lemma; the universal
accuracy parameter choice discharges it in the long-middle theorem.
Auxiliary to ALVV, arXiv:1602.08828v2, Corollary 4.6 (`c:goodagsphardtrunc`)
and the approximation conclusion of Theorem 4.9 (`thm:al-dg`).
No simple-ground-space assumption is made. -/
theorem exists_five_region_independent_scaled_low_cluster
    (L q a b ell : ℕ) (t : ℝ) (hq : 0 < q) (hell : 1 ≤ ell) (ht : 21 ≤ t)
    (hab : a + 2 * ell ≤ b + 1) (hbL : b + 2 * ell ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (mu g xi tau : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (htau : 0 < tau) (htau1 : tau ≤ 1)
    (htail : (288 * Real.exp (11 / 8)) *
      Real.exp (-(t - g) / 8) ≤ xi)
    (hxi : xi ≤ tau * g / 1000000) :
    HasClippedLowCluster Φ h0 a b ell t mu g tau := by
  unfold HasClippedLowCluster
  intro H hH G hmu hgap k A J Y
  have : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
  obtain ⟨e, E0, x, z, hxunit, hx, hlo, hcenter, hzunit, hz, hE0low,
    hE0ge, hE0le, hnorm, hBpos', -, hres⟩ :=
    exists_five_region_independent_truncation_residual L q (a + 1) (a + 2 * ell) (b + 1)
      (b + 2 * ell) ell t hq hell (by linarith only [ht]) (by omega) (by omega) hab (by omega)
      (by omega) hbL
      Φ h0 h1
  let S : ℝ := ∑ j, e j
  let K : Finset (Fin 5) := {0, 2, 4}
  let Bcur : Finset (Fin 5) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun T ↦
    (∑ j, ((if j ∈ T then cfc (fun r : ℝ ↦ min r (e j + t))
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
  have hBpos : B.PosSemidef := hBpos' K
  have hB : B.IsHermitian := hBpos.isHermitian
  let v := hB.eigenvectorBasis
  let lam := hB.eigenvalues
  have hBEigen (j : Fin L → Fin q) : ι B (v j) = (lam j : ℂ) • v j := by
    exact hB.toEuclideanCLM_eigenvectorBasis j
  have hC : 0 ≤ (288 : ℝ) * Real.exp (11 / 8) :=
    mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hxi0 : 0 ≤ xi :=
    (mul_nonneg hC (Real.exp_nonneg _)).trans htail
  have htailEta (eta : ℝ) (heta : eta ≤ g) :
      (288 * Real.exp (11 / 8)) * Real.exp (-(t - eta) / 8) ≤ xi := by
    have hexp := Real.exp_mul_sub_le_exp_mul_sub
      (v := (1 / 8 : ℝ)) (x := eta) (T := g) (c := t / 8)
      (by norm_num) heta
    have harg (r : ℝ) : -(t - r) / 8 =
        (1 / 8 : ℝ) * r - t / 8 := by ring
    rw [← harg eta, ← harg g] at hexp
    exact (mul_le_mul_of_nonneg_left hexp hC).trans htail
  have hsmall (Tcur : Finset (Fin 5)) (eta : ℝ) (heta0 : 0 ≤ eta) (heta : eta ≤ g)
      (w : OrthonormalBasis (Fin L → Fin q) ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
      (d : (Fin L → Fin q) → ℝ)
      (hEigen : ∀ j, ι (Bcur Tcur) (w j) = (d j : ℂ) • w j) :
      ‖(ι (Bcur ∅) - ι B).domRestrict
        (Submodule.spectralSpanLE w d (E0 + eta))‖ ≤ xi := by
    have hr := (hres Tcur eta heta0 (by linarith only [heta, hg1, ht]) w d hEigen).trans
      (htailEta eta heta)
    simpa only [map_sub] using hr
  have hres0 := hsmall ∅ (g / 40) (by linarith only [hg]) (by linarith only [hg]) b0 a0 h0Eigen
  have hresK := hsmall K (19 * g / 20) (by
      linarith only [hg]) (by linarith only [hg]) v lam hBEigen
  with_reducible_and_instances
    obtain ⟨_hUV, hdim, hUG, hGU, hwindow, hNewGap⟩ :=
      Submodule.low_spectral_cluster_of_scaled_restricted_residuals
        (ι (Bcur ∅)) (ι B) b0 v a0 lam h0Eigen hBEigen E0 g xi tau hg htau htau1 hxi0 hxi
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
    v, lam, hBEigen, hTU.trans hupper.symm, ?_, ?_, ?_, ?_, hNewGap, ?_⟩
  · intro tau htaulo htauhi
    exact (hwindow tau htaulo htauhi).1.trans hTU.symm
  · change Module.finrank ℂ Tlow = Module.finrank ℂ G
    rw [hTU, ← hG]
    exact hdim
  · change Submodule.IsCloseTo (tau / 200 : ℝ) Tlow G
    rw [hTU, ← hG]
    exact hUG
  · change Submodule.IsCloseTo (tau / 200 : ℝ) G Tlow
    rw [hTU, ← hG]
    exact hGU
  · intro j hj
    exact (eigenvalue_distance_le_of_low_residual _ _ b0 v a0 lam h0Eigen hBEigen
      hg hOldGap hresK j hj).trans hxi

end TNLean.MPS.AreaLaw

end
