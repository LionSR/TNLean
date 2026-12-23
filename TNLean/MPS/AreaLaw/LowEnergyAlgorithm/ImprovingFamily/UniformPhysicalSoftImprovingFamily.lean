/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Combinatorics.TwoWindowSum
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.SoftTruncation.SoftClusterPrecision
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.UniformSoftMiddleMPO
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Analysis.Parameter.SoftFamilyCalibration
import QICLean.Analysis.Real.GeometricOrderPolynomialBound

/-!
# An actual soft improving family before all estimated centers

One construction of the original regional minima determines a common native
core and polynomial closing matrices. Their common left family precedes every
estimated center. The same represented approximant supplies its own derived
spectral target and actual Chebyshev filter, including every ordered power.

This is a corrected auxiliary to ALVV, arXiv:1602.08828v2,
`prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1309–1333 and 1373–1420.
**Scope restriction (numerical budgets and geometry):** these theorems use
explicit scalar residual budgets and the natural two-window geometry. They do
not assert the printed fourth-order choice, an adaptive sampling algorithm, or
a running-time estimate. The corrected cluster selector and soft residuals
remain those in `docs/paper-gaps/alvv16_cluster_approximation.tex` and
`docs/paper-gaps/alvv16_soft_regional_residuals.tex`. Applies to
`exists_uniform_physical_soft_improving_family`,
`exists_uniform_physical_soft_filter_family`.

The filter has minimum gain one on its low cluster; positivity or identity
on the whole low band is not asserted. The closed spectral convention and
unsquared filter are documented at:
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.exists_uniform_physical_soft_filter_family`: a physical soft filter
  family without native tensor witnesses.
-/

section UniformPhysicalSoftImprovingFamilySection

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section UniformPhysicalSoftImprovingFamily

open ManyBody.BondInteraction (isSupportedOn_sum_internal_bonds)

namespace TNLean.MPS.AreaLaw.ALVV

/-- Additive identity for replacing three bulks and then the middle one: the two-window
alphabet with the left and right closing terms and a middle replacement `Z` sums to the
three-bulk replacement with the middle bulk exchanged for `Z`. Auxiliary to ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem actual_three_bulk_replacement_sum {M : Type*} [AddCommGroup M]
    (L a b ell : ℕ) (hell : 1 ≤ ell) (hab : a + 2 * ell ≤ b)
    (hb : b + 2 * ell ≤ L - 1) (h : Fin (L - 1) → M)
    (F shifts : Fin 5 → M) (Z U : M) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → M := fun j ↦ ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), h i
    let Y := ∑ i ∈ Finset.univ.filter
      (fun i : Fin (L - 1) ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ)), h i
    let WL : Fin (2 * ell) → M := fun r ↦ h ⟨a + r.val, by omega⟩
    let WR : Fin (2 * ell) → M := fun r ↦ h ⟨b + r.val, by omega⟩
    let PL := F 0 - ∑ j, shifts j + U
    let G := (∑ j, ((if j ∈ ({0, 2, 4} : Finset (Fin 5)) then F j else A j) -
      shifts j)) + Y
    (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Z, F 4] i) = G - F 2 + U + Z := by
  classical
  intro k A Y WL WR PL G
  have htotal : (∑ i, h i) = (∑ j, A j) + Y := by
    have hh := Fin.sum_eq_five_internal_add_crossings
      (A := M) (L := L) (k1 := a + 1) (k2 := a + 2 * ell)
      (k3 := b + 1) (k4 := b + 2 * ell)
      (by omega) (by omega) (by omega) h
    rw [Fin.sum_univ_five]
    exact hh
  have hwin : (∑ i, h i) = A 0 + (∑ r, WL r) + A 2 + (∑ r, WR r) + A 4 :=
    Fin.sum_univ_eq_actual_two_window_alphabet L a b ell hab hb h
  have hbulk : (∑ r, WL r) + (∑ r, WR r) = A 1 + A 3 + Y := by
    apply add_left_cancel (a := A 0 + A 2 + A 4)
    calc
      _ = A 0 + (∑ r, WL r) + A 2 + (∑ r, WR r) + A 4 := by abel
      _ = (∑ j, A j) + Y := hwin.symm.trans htotal
      _ = _ := by rw [Fin.sum_univ_five]; abel
  have hG : G = F 0 + A 1 + F 2 + A 3 + F 4 - (∑ j, shifts j) + Y := by
    simp only [G, Finset.sum_sub_distrib, Fin.sum_univ_five]
    have h0 : (0 : Fin 5) ∈ ({0, 2, 4} : Finset (Fin 5)) := by decide
    have h1 : (1 : Fin 5) ∉ ({0, 2, 4} : Finset (Fin 5)) := by decide
    have h2 : (2 : Fin 5) ∈ ({0, 2, 4} : Finset (Fin 5)) := by decide
    have h3 : (3 : Fin 5) ∉ ({0, 2, 4} : Finset (Fin 5)) := by decide
    have h4 : (4 : Fin 5) ∈ ({0, 2, 4} : Finset (Fin 5)) := by decide
    simp only [h0, h1, h2, h3, h4, ↓reduceIte]
  simp only [Fintype.sum_sumElim, Fin.sum_univ_three]
  change ((∑ r, WL r) + (∑ r, WR r)) + (PL + Z + F 4) = G - F 2 + U + Z
  rw [hbulk, hG]
  dsimp only [PL]
  abel

private theorem contraction_upper_mono {g eta0 upper k : ℝ}
    (hg : 0 < g) (heta : 0 ≤ eta0) (hupper : eta0 < upper) (hk : 0 ≤ k) :
    (2 * Real.exp (-2 * k * Real.sqrt ((g / 2) / (upper - eta0)))) ^ (2 : ℕ) ≤
      (2 * Real.exp (-2 * k * Real.sqrt ((g / 2) / upper))) ^ (2 : ℕ) :=
  pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (div_nonneg hg.le zero_le_two)
          (sub_pos.mpr hupper) (sub_le_self upper heta)))
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hk)))
      zero_le_two) 2

/-- The soft residual budget of the uniform family is positive. Scalar step of the uniform
physical soft improving family below. -/
private theorem soft_residual_budget_pos {t tau g : ℝ} {m ell : ℕ} (ht : 0 < t) (hm : 2 ≤ m)
    (htau : 0 < tau) (hg : 0 < g) :
    0 < min (1 : ℝ) (tau * g ^ (2 : ℕ) /
      (20000 * (3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 + g + 8))) := by
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hMsoft : 0 ≤ 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34 := by positivity
  exact lt_min zero_lt_one (div_pos (mul_pos htau (pow_pos hg 2))
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (add_nonneg hMsoft hg.le) (by norm_num))))

/-- Replacing the middle soft truncation `X` of a Hermitian `G` by a Hermitian `Z` within `xi`
keeps the operator Hermitian, within `xi` of `G`, and of norm at most `M + xi`. -/
private theorem replace_middle_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G X Z : Matrix ι ι ℂ} {s M xi : ℝ} (hG : G.IsHermitian) (hX : X.IsHermitian)
    (hZ : Z.IsHermitian) (hGM : ‖G‖ ≤ M) (hXZ : ‖X - Z‖ ≤ xi) :
    (G - ((s : ℂ) • 1 + X) + (s : ℂ) • 1 + Z).IsHermitian ∧
      ‖G - (G - ((s : ℂ) • 1 + X) + (s : ℂ) • 1 + Z)‖ ≤ xi ∧
      ‖G - ((s : ℂ) • 1 + X) + (s : ℂ) • 1 + Z‖ ≤ M + xi := by
  have hs : ((s : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    isHermitian_one.smul (Complex.conj_ofReal _)
  have hError : ‖G - (G - ((s : ℂ) • 1 + X) + (s : ℂ) • 1 + Z)‖ ≤ xi := by
    rwa [show G - (G - ((s : ℂ) • 1 + X) + (s : ℂ) • 1 + Z) = X - Z by abel]
  exact ⟨((hG.sub (hs.add hX)).add hs).add hZ, hError,
    (norm_le_norm_add_norm_sub G _).trans (add_le_add hGM hError)⟩

/-- A shifted functional calculus `s • 1 + f (A - s • 1)` of an operator supported on a region
is supported on the same region. -/
private theorem shift_cfc_mem_supportedOperators {L q : ℕ} {S : Finset (Fin L)}
    {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (f : ℝ → ℝ) (s : ℂ)
    (hA : A ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S) :
    s • 1 + cfc f (A - s • 1) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S :=
  add_mem (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
    (ManyBody.cfc_mem_supportedOperators _
      (sub_mem hA (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))))

/-- A reindexed Kronecker-sum polynomial decomposition supplies a Chebyshev family with
uniform contraction on a closed cluster of bounded lower endpoint. -/
private theorem exists_uniformly_contracting_tensor_word_family
    {sigma mu nu : Type*} [Fintype sigma] [DecidableEq sigma]
    [Fintype mu] [Fintype nu] [DecidableEq nu] {n k : ℕ}
    (split : sigma ≃ mu × nu) (B : Matrix sigma sigma ℂ) (hB : B.IsHermitian)
    (W : Fin n → Matrix nu nu ℂ)
    (hpoly : ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
      ∃ M : Fin n → Matrix mu mu ℂ,
        Polynomial.aeval B Q = (∑ i, M i ⊗ₖ W i).submatrix split split)
    (D : ℕ) (hn : n ≤ D) (E g M : ℝ) (hg : 0 < g)
    (hE0 : 0 ≤ E) (hE4 : E ≤ 4) (hNorm : ‖B‖ ≤ M)
    (hclosed : Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues (E + g / 4) =
      Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues (E + 3 * g / 4)) :
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun mu ℂ).tensorProduct
      (EuclideanSpace.basisFun nu ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ mu) (EuclideanSpace ℂ nu))
    let A := fun i : Fin n ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := nu) (W i)
    let target := Submodule.spectralSpanLE hB.eigenvectorBasis hB.eigenvalues (E + g / 4)
    let Tc := target.map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / (M + 4 + g)))) ^ (2 : ℕ)
    ∃ (K : (EuclideanSpace ℂ nu ⊗[ℂ] EuclideanSpace ℂ mu) →L[ℂ]
        (EuclideanSpace ℂ nu ⊗[ℂ] EuclideanSpace ℂ mu))
      (Rop : Fin n → EuclideanSpace ℂ mu →L[ℂ] EuclideanSpace ℂ mu),
      K = ∑ i, TensorProduct.mapL (A i) (Rop i) ∧
      (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
      (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
      (∀ v ∈ Tcᗮ, ‖K v‖ ^ (2 : ℕ) ≤ Delta * ‖v‖ ^ (2 : ℕ)) ∧
      ∀ (r : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ nu)) (delta : ℝ),
        Submodule.IsViable delta S Tc → delta < (1 : ℝ) →
        let grow := ⨆ w : Fin r → Fin n,
          S.map ((List.ofFn (fun j ↦ A (w j))).prod : _ →ₗ[ℂ] _)
        Module.finrank ℂ grow ≤ D ^ r * Module.finrank ℂ S ∧
          Submodule.IsViable (Delta ^ r / ((1 : ℝ) - delta) ^ (2 : ℕ)) grow Tc := by
  intro U Phi Tm A target Tc Delta
  let : DecidableEq mu := Classical.decEq mu
  have hTensorDecomp (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ k) :
      ∃ M : Fin n → Matrix mu mu ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := sigma) (Polynomial.aeval B Q) ∘L
          Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            ∑ i, TensorProduct.mapL (A i)
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mu) (M i)) :=
    (hpoly Q hQ).imp fun M hM ↦
      Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
        split M W (Polynomial.aeval B Q) hM
  have hsep : E + g / 4 < E + 3 * g / 4 := by linarith only [hg]
  have hupper : E + 3 * g / 4 ≤ M + 4 + g := by
    have hnonneg := (norm_nonneg B).trans hNorm
    linarith only [hE4, hnonneg, hg]
  have hDelta := contraction_upper_mono (k := (k : ℝ)) hg
    (add_nonneg hE0 (div_nonneg hg.le (by norm_num))) (hsep.trans_le hupper)
    (Nat.cast_nonneg k)
  have hgap : E + 3 * g / 4 - (E + g / 4) = g / 2 := by ring
  have hDeltaBound :
      (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt
        ((E + 3 * g / 4 - (E + g / 4)) / (M + 4 + g - (E + g / 4))))) ^ (2 : ℕ) ≤ Delta := by
    rw [hgap]
    exact hDelta
  have hMupper : ‖B‖ ≤ M + 4 + g := hNorm.trans (by linarith only [hg])
  exact (Matrix.exists_chebyshev_tensor_family_of_actual_cluster B hB
      hB.eigenvectorBasis hB.eigenvalues hB.toEuclideanCLM_eigenvectorBasis
      W Tm hTensorDecomp D hn (E + g / 4) (E + 3 * g / 4) (M + 4 + g)
      hsep hupper hclosed hMupper).elim fun K h1 ↦
    ⟨K, h1.elim fun Rop h2 ↦
      ⟨Rop, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1,
        fun v hv ↦ (h2.2.2.2.2.1 v hv).trans
          (mul_le_mul_of_nonneg_right hDeltaBound (sq_nonneg ‖v‖)),
        fun r S delta hS hdelta ↦
          let h := h2.2.2.2.2.2 r S delta hS hdelta
          ⟨h.1, h.2.of_le (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (sq_nonneg _) hDeltaBound r) (sq_nonneg (1 - delta)))⟩⟩⟩

open Classical in
/-- The original interactions construct one common physical improving family
before every admissible soft center. Each center gives the same native core
with a different closing matrix and its own derived invariant low cluster.
All ordered word families use these same left operators. Auxiliary to ALVV,
arXiv:1602.08828v2, `prop:Cheby-AGSP-eff` and `t:aisefficient`,
lines 1311–1420. -/
theorem exists_uniform_physical_soft_improving_family
    (q ell m k : ℕ) (g tau t T0 T1 : ℝ)
    (hq : 2 ≤ q) (hell : 1 ≤ ell) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hg : 0 < g) (htau : 0 < tau) (htau1 : tau ≤ 1)
    (hscale : 3 * (m : ℝ) ≤ t)
    (hT0 : g / 40 + 24 ≤ T0) (htfloor : 156 + 2 * g ≤ t)
    (hT1 : 156 + 2 * g ≤ T1)
    (hO : 3 * (32 * Real.exp (-(T0 - g / 40 - 24) / 8) +
      (t / m) * (T0 / t) ^ m) ≤ tau * g / 1000000)
    (hR : 3 * (32 * Real.exp (-(T1 - 156 - 2 * g) / 8) +
      (t / m) * (T1 / t) ^ m) ≤ tau * g / 1000000)
    (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
      (Φ : ManyBody.BondInteraction (N + 1) q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min (1 : ℝ) (tau * g ^ (2 : ℕ) / (20000 * (Msoft + g + 8)))
    let upper := Msoft + xi + 4 + g
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / upper))) ^ (2 : ℕ)
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
        fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
      let crossings := Finset.univ.filter
        (fun i : Fin N ↦ i.val + 1 ∈
          ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
      let Y := Φ.partialHamiltonian crossings
      let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
      let eK := intervalShiftOrderIso
        (hab.trans (Nat.le_succ b))
        (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
      let J := interval (N + 1) (a + ell) (b + ell + 1)
      let eJ := intervalShiftOrderIso
        ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
          (Nat.le_succ (b + ell)))
        (Nat.succ_le_succ ((Nat.add_le_add_left
          (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
      let beta := fun _ : Fin (N + 1) ↦ Fin q
      let midConfig := ManyBody.RegionConfig beta J
      let extConfig := ManyBody.ComplConfig beta J
      let HM := EuclideanSpace ℂ midConfig
      let HE := EuclideanSpace ℂ extConfig
      let HT := HM ⊗[ℂ] HE
      let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
      let Phi := ((EuclideanSpace.basisFun (extConfig) ℂ).tensorProduct
        (EuclideanSpace.basisFun (midConfig) ℂ)).repr
      let Tcoord := U.trans Phi.symm
      let Tm := Tcoord.trans (TensorProduct.commIsometry ℂ (HE) (HM))
      let heatWeight := t * (2 : ℝ) ^ (m + 1)
      let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max (1 : ℝ) ((N : ℝ) ^ (2 : ℕ))) -
        Real.log (Real.log ((1 : ℝ) + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
      let bond := ((order ^ (2 : ℕ) * q ^ order) * 2) * (m + 1)
      ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
        ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
          (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
          let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
            (∑ j : Fin (m + 1), z ^ j.val • C j)
          let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
            (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (Z z))
          ∃ (n : ℕ) (W : Fin n → Matrix (midConfig) (midConfig) ℂ),
            let Fops : Fin n → HM →L[ℂ] HM := fun i ↦
              Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)
            n ≤ D ∧
            (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
              ((bond + 2) ^ k) (fun w ↦ W i
                (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
                (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
            ∀ (p : Fin 5 → ℝ),
              (∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j) →
              (∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j) →
              let z := Real.exp ((p 2 - e 2) / t)
              let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                  (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
                cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
              let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                (∑ j, ((if j ∈ Sbulk then Fraw j else A j) -
                (e j : ℂ) • 1)) + Y
              let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
              ∃ hGhat : Ghat.IsHermitian,
                ‖cfc (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1) - Zphys (z : ℂ)‖ ≤ xi ∧
                ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
                let Hraw := Φ.hamiltonian
                let hRaw : Hraw.IsHermitian :=
                  (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
                ∀ mu0 : ℝ, mu0 ∈ spectrum ℝ Hraw →
                  (∀ y ∈ spectrum ℝ Hraw, y = mu0 ∨ mu0 + g ≤ y) →
                  let original := Submodule.spectralSpanLE
                    hRaw.eigenvectorBasis hRaw.eigenvalues mu0
                  let target := Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                    (E + g / 4)
                  let Tc := target.map Tm.toLinearEquiv.toLinearMap
                  E + ∑ j, e j = mu0 ∧
                  target = Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                    (E + 3 * g / 4) ∧
                  Module.finrank ℂ target = Module.finrank ℂ original ∧
                  Submodule.IsCloseTo (3 * tau / 200) target original ∧
                  Submodule.IsCloseTo (3 * tau / 200) original target ∧
                  ∃ (K : HT →L[ℂ] HT) (Rop : Fin n → HE →L[ℂ] HE),
                    K = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
                    (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
                    (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
                    (∀ v ∈ Tcᗮ, ‖K v‖ ^ (2 : ℕ) ≤ Delta * ‖v‖ ^ (2 : ℕ)) ∧
                    ∀ (r : ℕ) (S : Submodule ℂ HM) (delta : ℝ),
                      Submodule.IsViable delta S Tc → delta < (1 : ℝ) →
                      let grow := ⨆ w : Fin r → Fin n,
                        S.map ((List.ofFn (fun j ↦ Fops (w j))).prod : _ →ₗ[ℂ] _)
                      Module.finrank ℂ grow ≤ D ^ r * Module.finrank ℂ S ∧
                        Submodule.IsViable (Delta ^ r / ((1 : ℝ) - delta) ^ (2 : ℕ)) grow Tc := by
  have hexp : (18 * ell + 2 * (k / ell)) * 2 = 36 * ell + 4 * (k / ell) := by omega
  have hWLlt (r : Fin (2 * ell)) : a + r.val < N := by omega
  have hWRlt (r : Fin (2 * ell)) : b + r.val < N := by omega
  have ht : 0 < t := lt_of_lt_of_le
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))) hscale
  have hClusters := exists_five_region_soft_uniform_clusters
    (L := N + 1) (q := q) (ell := ell)
    (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) Φ h0 h1
  intro Msoft xi upper D Delta Sbulk cuts A crossings Y Ksites eK J eJ
    beta midConfig extConfig HM HE HT split U Phi Tcoord Tm heatWeight clusterBase order bond
  have hxi : 0 < xi := soft_residual_budget_pos ht hm htau hg
  refine hClusters.2.elim fun e he1 ↦ ⟨e, he1.elim fun x hx1 ↦ ⟨x, hx1.elim fun E hE1 ↦ ?_⟩⟩
  have hE4 : E ≤ 4 := hE1.2.2.2.2.1.trans (Nat.cast_le.mpr hClusters.1)
  have hlo : (e 2 : ℂ) • 1 ≤ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ a + 2 * ell ≤ i.val ∧ i.val + 1 < b + 1)) :=
    Matrix.le_iff.mpr (hE1.2.2.1 2)
  have hMPO := exists_uniform_native_soft_middle_mpo
    (N := N) (q := q) (l := a + 2 * ell) (r := b + 1) (m := m)
    (by omega) (by omega) (by omega) (by omega) Φ h0 h1 (e 2) t xi hlo hscale hxi
  refine ⟨E, hE1.1, hE1.2.1, hE1.2.2.1, hE1.2.2.2.1, hE4,
    hMPO.elim fun Acore hA1 ↦ ⟨Acore, hA1.elim fun C hC1 ↦ ⟨C, ?_⟩⟩⟩
  intro Z Zphys
  let WL : Fin (2 * ell) → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
    fun r ↦ Φ.term ⟨a + r.val, hWLlt r⟩
  let WR : Fin (2 * ell) → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
    fun r ↦ Φ.term ⟨b + r.val, hWRlt r⟩
  have hWL (r : Fin (2 * ell)) : ManyBody.IsSupportedOn (WL r)
      (interval (N + 1) (a + r.val) (a + r.val + 2)) := Φ.mem ⟨a + r.val, hWLlt r⟩
  have hWR (r : Fin (2 * ell)) : ManyBody.IsSupportedOn (WR r)
      (interval (N + 1) (b + r.val) (b + r.val + 2)) := Φ.mem ⟨b + r.val, hWRlt r⟩
  have hPoly := exists_common_physical_polynomial_closing_family_fin
    (L := N + 1) (q := q) (ell := ell) (a := a) (b := b) (B := bond) (k := k)
    WL WR hWL hWR hab hb hell hq hk Acore C hC1.1
  refine hPoly.elim fun n hn1 ↦ ⟨n, hn1.elim fun W hW1 ↦ ⟨W, ?_⟩⟩
  intro Fops
  have hnD : n ≤ D := hW1.1.trans_eq (by dsimp only [D]; rw [← pow_mul, hexp])
  refine ⟨hnD, hW1.2.1, ?_⟩
  intro p hpl hpu z Fraw G Ghat
  have hfam := hE1.2.2.2.2.2 p t m hpl hpu ht hm
  have hPlacedError :
      ‖cfc (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1) - Zphys (z : ℂ)‖ ≤ xi :=
    (hC1.2.2 (p 2) (hpu 2 (by decide))).2.2.2
  obtain ⟨hGhat, hError, hNorm⟩ : Ghat.IsHermitian ∧ ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi :=
    replace_middle_bounds hfam.1 (cfc_predicate (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1))
      (hC1.2.1 z).2 hfam.2.1 hPlacedError
  let PL := Fraw 0 - ∑ j, (e j : ℂ) • (1 : Matrix (Fin (N + 1) → Fin q)
    (Fin (N + 1) → Fin q) ℂ) + (p 2 : ℂ) • 1
  have hFsupport (j : Fin 5) : ManyBody.IsSupportedOn (Fraw j)
      (interval (N + 1) (cuts j.castSucc) (cuts j.succ)) := by
    change _ ∈ ManyBody.supportedOperators _ _
    exact shift_cfc_mem_supportedOperators _ _
      (isSupportedOn_sum_internal_bonds (N + 1) q (cuts j.castSucc) (cuts j.succ) Φ)
  have hPL : ManyBody.IsSupportedOn PL (interval (N + 1) 0 (a + 1)) := by
    change _ ∈ ManyBody.supportedOperators _ _
    exact add_mem (sub_mem (hFsupport 0) (sum_mem fun j _ ↦
      SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _))))
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
  have hAlphabet :
      (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Zphys (z : ℂ), Fraw 4] i) = Ghat :=
    actual_three_bulk_replacement_sum (N + 1) a b ell hell hab hb Φ.term
      Fraw (fun j ↦ (e j : ℂ) • 1) (Zphys (z : ℂ)) ((p 2 : ℂ) • 1)
  have hpolyDecomp (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ k) :
      ∃ M : Fin n → Matrix extConfig extConfig ℂ,
        Polynomial.aeval Ghat Q = (∑ i, M i ⊗ₖ W i).submatrix split split :=
    (hW1.2.2 (z : ℂ) PL (Fraw 4) hPL (hFsupport 4) Q hQ).imp fun _ hM ↦ hAlphabet ▸ hM.1
  refine ⟨hGhat, hPlacedError, hError, hNorm, ?_⟩
  intro Hraw hRaw mu0 hmu0 hgap original target Tc
  have hcomp := hfam.2.2 mu0 g tau T0 T1 hmu0 hg htau htau1 hgap hT0 htfloor hT1 hO hR
  have happrox : target = Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
        (E + 3 * g / 4) ∧ Module.finrank ℂ target = Module.finrank ℂ original ∧
      Submodule.IsCloseTo (3 * tau / 200) target original ∧
        Submodule.IsCloseTo (3 * tau / 200) original target := by
    convert hcomp.2.2.2 Ghat hGhat hError using 0
  with_reducible_and_instances
    exact ⟨hcomp.2.2.1, happrox.1, happrox.2.1, happrox.2.2.1, happrox.2.2.2,
      exists_uniformly_contracting_tensor_word_family
        (sigma := Fin (N + 1) → Fin q) (mu := extConfig) (nu := midConfig)
        split Ghat hGhat W hpolyDecomp D hnD E g (Msoft + xi) hg hE1.2.2.2.1 hE4 hNorm happrox.1⟩

end TNLean.MPS.AreaLaw.ALVV

end UniformPhysicalSoftImprovingFamily

section UniformPhysicalSoftFilterFamily

/-!
## A physical soft filter family without native tensor witnesses

The original physical construction is used once. Its native tensors and
closing matrices remain private witnesses, while its actual approximant,
own spectral target and filter are retained. This auxiliary supports ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1420.
-/

namespace TNLean.MPS.AreaLaw.ALVV

open Classical in
/-- The same natural physical family, with the native tensor witnesses
hidden and the represented Hermitian approximant retained explicitly.
The original factory is used once. Auxiliary to ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1420. -/
theorem exists_uniform_physical_soft_filter_family
    (q ell m k : ℕ) (g tau t T0 T1 : ℝ)
    (hq : 2 ≤ q) (hell : 1 ≤ ell) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hg : 0 < g) (htau : 0 < tau) (htau1 : tau ≤ 1)
    (hscale : 3 * (m : ℝ) ≤ t)
    (hT0 : g / 40 + 24 ≤ T0) (htfloor : 156 + 2 * g ≤ t)
    (hT1 : 156 + 2 * g ≤ T1)
    (hO : 3 * (32 * Real.exp (-(T0 - g / 40 - 24) / 8) +
      (t / m) * (T0 / t) ^ m) ≤ tau * g / 1000000)
    (hR : 3 * (32 * Real.exp (-(T1 - 156 - 2 * g) / 8) +
      (t / m) * (T1 / t) ^ m) ≤ tau * g / 1000000)
    (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
      (Φ : ManyBody.BondInteraction (N + 1) q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min (1 : ℝ) (tau * g ^ (2 : ℕ) / (20000 * (Msoft + g + 8)))
    let upper := Msoft + xi + 4 + g
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / upper))) ^ (2 : ℕ)
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
    let A := fun j : Fin 5 ↦ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let Y := Φ.partialHamiltonian (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ)))
    let J := interval (N + 1) (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
        (Nat.le_succ (b + ell)))
      (Nat.succ_le_succ ((Nat.add_le_add_left
        (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
    let beta := fun _ : Fin (N + 1) ↦ Fin q
    let midConfig := ManyBody.RegionConfig beta J
    let extConfig := ManyBody.ComplConfig beta J
    let HM := EuclideanSpace ℂ midConfig
    let HE := EuclideanSpace ℂ extConfig
    let split := (ManyBody.cutEquiv beta J).trans
      (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
      (EuclideanSpace.basisFun midConfig ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ HE HM)
    let order := max 1 ⌈(Real.log (max (1 : ℝ) ((N : ℝ) ^ (2 : ℕ))) -
      Real.log (Real.log ((1 : ℝ) + xi / (t * (2 : ℝ) ^ (m + 1))))) /
        (-Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)))⌉₊
    let bond := ((order ^ (2 : ℕ) * q ^ order) * 2) * (m + 1)
    let Hraw := Φ.hamiltonian
    let hRaw : Hraw.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
      ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
        let Fops : Fin n → HM →L[ℂ] HM := fun i ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)
        n ≤ D ∧
        (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
          ((bond + 2) ^ k)
          (fun w ↦ W i
            (fun v ↦ (finProdFinEquiv.symm (w (eJ.symm v))).1)
            (fun v ↦ (finProdFinEquiv.symm (w (eJ.symm v))).2))) ∧
        ∀ (pc : Fin 5 → ℝ),
          (∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ pc j) →
          (∀ j : Fin 5, j ∈ Sbulk → pc j ≤ e j) →
          let Fraw := fun j : Fin 5 ↦ (pc j : ℂ) • 1 +
            cfc (Real.softTruncation t m) (A j - (pc j : ℂ) • 1)
          let G := (∑ j, ((if j ∈ Sbulk then Fraw j else A j) - (e j : ℂ) • 1)) + Y
          ∃ (Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
            (hGhat : Ghat.IsHermitian),
            ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
            ∀ mu0 : ℝ, mu0 ∈ spectrum ℝ Hraw →
              (∀ y ∈ spectrum ℝ Hraw, y = mu0 ∨ mu0 + g ≤ y) →
              let original := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues mu0
              let target := Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                (E + g / 4)
              let Tc := target.map Tm.toLinearEquiv.toLinearMap
              E + ∑ j, e j = mu0 ∧
              target = Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                (E + 3 * g / 4) ∧
              Module.finrank ℂ target = Module.finrank ℂ original ∧
              Submodule.IsCloseTo (3 * tau / 200) target original ∧
              Submodule.IsCloseTo (3 * tau / 200) original target ∧
              ∃ (K : HM ⊗[ℂ] HE →L[ℂ] HM ⊗[ℂ] HE)
                (Rop : Fin n → HE →L[ℂ] HE),
                K = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
                (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
                (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
                (∀ v ∈ Tcᗮ, ‖K v‖ ^ (2 : ℕ) ≤ Delta * ‖v‖ ^ (2 : ℕ)) ∧
                ∀ (power : ℕ) (S : Submodule ℂ HM) (delta : ℝ),
                  Submodule.IsViable delta S Tc → delta < (1 : ℝ) →
                  let grow := ⨆ w : Fin power → Fin n,
                    S.map ((List.ofFn (fun j ↦ Fops (w j))).prod : _ →ₗ[ℂ] _)
                  Module.finrank ℂ grow ≤ D ^ power * Module.finrank ℂ S ∧
                    Submodule.IsViable (Delta ^ power / ((1 : ℝ) - delta) ^ (2 : ℕ)) grow Tc :=
  (exists_uniform_physical_soft_improving_family q ell m k g tau t T0 T1
    hq hell hm hk hg htau htau1 hscale hT0 htfloor hT1 hO hR N a b hab hb Φ h0 h1).elim
    fun e h1 ↦ ⟨e, h1.elim fun x h2 ↦ ⟨x, h2.elim fun E h3 ↦
      ⟨E, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1,
        h3.2.2.2.2.2.elim fun _Acore h4 ↦ h4.elim fun _C h5 ↦
          h5.elim fun n h6 ↦ ⟨n, h6.elim fun W h7 ↦
            ⟨W, h7.1, h7.2.1, fun pc hp0 hp1 ↦
              (h7.2.2 pc hp0 hp1).elim fun hGhat h8 ↦
                ⟨_, hGhat, h8.2.1, h8.2.2.1, h8.2.2.2⟩⟩⟩⟩⟩⟩

end TNLean.MPS.AreaLaw.ALVV

end UniformPhysicalSoftFilterFamily

end UniformPhysicalSoftImprovingFamilySection

section UniformPhysicalSoftCalibration

/-!
## Calibrated physical soft families and a uniform polynomial bond

The soft scale and order, filter degree and precision precede the chain length. The same
actual physical soft family retains its derived spectral target and all word
powers; its individual tensor bonds have one natural polynomial bound.

This is a corrected auxiliary to ALVV, arXiv:1602.08828v2,
`prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1311–1420.
**Scope restriction (parameter dependence):** the construction uses the
corrected residual and cluster estimates in
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_cluster_approximation.tex`. It does not identify the
source's fourth-order choice or assert its running time.
-/

open ManyBody (interval)

open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

private theorem sampling_budgets_of_soft_profile {D M Delta : ℝ}
    (hD : 2 ≤ D) (hM : 34 ≤ M)
    (hDelta : Delta ≤ 1 / (D ^ 12 * M ^ 10)) :
    let tau := 1 / (D ^ 24 * M ^ 10)
    3 * tau / 200 ≤ (((3 / 100 : ℝ) / D ^ 2) ^ 2) / 100 ∧
      3 * tau / 200 ≤ 1 / 200 ∧ D ^ 12 * Delta ≤ 1 / 100000 := by
  intro tau
  have hD0 : 0 < D := by linarith only [hD]
  have hM1 : 1 ≤ M := by linarith only [hM]
  have hD20 : (10000 : ℝ) ≤ D ^ 20 :=
    (by norm_num : (10000 : ℝ) ≤ 2 ^ 20).trans
      (pow_le_pow_left₀ (by norm_num) hD 20)
  have hM10 : 1 ≤ M ^ 10 := one_le_pow₀ hM1
  have hDen : 10000 * D ^ 4 ≤ D ^ 24 * M ^ 10 := by
    calc
      10000 * D ^ 4 ≤ D ^ 20 * D ^ 4 :=
        mul_le_mul_of_nonneg_right hD20 (by positivity)
      _ ≤ (D ^ 20 * D ^ 4) * M ^ 10 :=
        le_mul_of_one_le_right (by positivity) hM10
      _ = _ := by ring
  have htau : tau ≤ 1 / (10000 * D ^ 4) :=
    one_div_le_one_div_of_le (by positivity) hDen
  refine ⟨?_, ?_, ?_⟩
  · calc
      3 * tau / 200 ≤ 3 * (1 / (10000 * D ^ 4)) / 200 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htau (by norm_num))
          (by norm_num)
      _ ≤ _ := by
        field_simp [hD0.ne']
        nlinarith only [pow_pos hD0 4]
  · have hD4 : 1 ≤ D ^ 4 := one_le_pow₀ (by linarith only [hD])
    have hDen3 : 3 ≤ D ^ 24 * M ^ 10 :=
      (by linarith only [hD4] : (3 : ℝ) ≤ 10000 * D ^ 4).trans hDen
    have htauSmall : tau ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hDen3
    linarith only [htauSmall]
  · have hM10large : (100000 : ℝ) ≤ M ^ 10 :=
      (by norm_num : (100000 : ℝ) ≤ 34 ^ 10).trans
        (pow_le_pow_left₀ (by norm_num) hM 10)
    calc
      D ^ 12 * Delta ≤ D ^ 12 * (1 / (D ^ 12 * M ^ 10)) :=
        mul_le_mul_of_nonneg_left hDelta (by positivity)
      _ = 1 / M ^ 10 := by field_simp [hD0.ne']
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hM10large

/-- The corrected soft residuals, sampling losses and tensor-bond polynomial
can be chosen uniformly before the chain length, without an input Hamiltonian
or sampled family. Numerical auxiliary to ALVV, arXiv:1602.08828v2,
`prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1311–1420. -/
theorem exists_uniform_soft_parameters (q : ℕ) (hq : 2 ≤ q)
    (g : ℝ) (hg : 0 < g) :
    ∃ u : ℕ, 2 ≤ u ∧
      let ell := u ^ 8
      let m := u ^ 10
      let t := 3 * (m : ℝ)
      let k := u ^ 16
      let T := (u : ℝ) ^ 9
      let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
      let M := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let tau := 1 / ((D : ℝ) ^ 24 * M ^ 10)
      let xi := min 1 (tau * g ^ 2 / (20000 * (M + g + 8)))
      let Delta := (2 * Real.exp (-2 * (k : ℝ) *
        Real.sqrt ((g / 2) / (M + xi + 4 + g)))) ^ 2
      ∃ Cpoly ppoly : ℕ, 1 ≤ Cpoly ∧
        1 ≤ ell ∧ 2 ≤ m ∧ 1 ≤ k ∧
        156 + 2 * g ≤ t ∧ 156 + 2 * g ≤ T ∧ g / 40 + 24 ≤ T ∧
        2 ≤ D ∧ 34 ≤ M ∧ 0 < tau ∧ tau ≤ 1 ∧ 0 < xi ∧ xi ≤ 1 ∧
        3 * (32 * Real.exp (-(T - g / 40 - 24) / 8) +
          (t / m) * (T / t) ^ m) ≤ tau * g / 1000000 ∧
        3 * (32 * Real.exp (-(T - 156 - 2 * g) / 8) +
          (t / m) * (T / t) ^ m) ≤ tau * g / 1000000 ∧
        Delta ≤ 1 / ((D : ℝ) ^ 12 * M ^ 10) ∧
        3 * tau / 200 ≤ (((3 / 100 : ℝ) / (D : ℝ) ^ 2) ^ 2) / 100 ∧
        3 * tau / 200 ≤ 1 / 200 ∧ (D : ℝ) ^ 12 * Delta ≤ 1 / 100000 ∧
        ∀ N : ℕ,
          let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
          let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
            Real.log (Real.log (1 + xi / (t * 2 ^ (m + 1))))) / (-Real.log base)⌉₊
          let B := ((order ^ 2 * q ^ order) * 2) * (m + 1)
          (B + 2) ^ k ≤ Cpoly * (N + 1) ^ ppoly := by
  obtain ⟨u, hu, hcal⟩ := Real.exists_soft_family_calibration q hq g hg 24 10 10
  refine ⟨u, hu, ?_⟩
  intro ell m t k T D M tau xi Delta
  obtain ⟨hell, hm, hk, htfloor, hTfloor, hT0, hD1, hM1, htau, htau1,
    hxi, hxi1, hO, hR, hDelta⟩ := hcal
  have hD2 : 2 ≤ D := by
    have hqk : 1 ≤ q * k := one_le_mul_of_one_le_of_one_le (by omega) hk
    have hpow : 1 ≤ (q * k) ^ (36 * ell + 4 * (k / ell)) := one_le_pow₀ hqk
    have hprod := Nat.mul_le_mul_left (m * k + 1) hpow
    have hmk : 2 ≤ m * k := by simpa using Nat.mul_le_mul hm hk
    dsimp only [D]
    omega
  have ht : 0 < t := by dsimp only [t]; positivity
  have hM34 : 34 ≤ M := by
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hpart : 0 ≤ 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) := by positivity
    dsimp only [M]
    linarith only [hpart]
  have hSampling := sampling_budgets_of_soft_profile
    (by exact_mod_cast hD2) hM34 hDelta
  have hbase := softHeat_base_bounds
  obtain ⟨Cpoly, ppoly, hCpoly, hGeom⟩ := Real.exists_geometric_order_polynomial_bound
    (2 * (Real.exp (1 / 3 : ℝ) - 1)) (t * 2 ^ (m + 1)) xi hbase.1 hbase.2
    (by positivity) hxi q (by omega) (m + 1) k
  refine ⟨Cpoly, ppoly, hCpoly, hell, hm, hk, htfloor, hTfloor, hT0,
    hD2, hM34, htau, htau1, hxi, hxi1, hO, hR, hDelta,
    hSampling.1, hSampling.2.1, hSampling.2.2, ?_⟩
  intro N base order B
  have hGeomN := hGeom N
  change (2 * (m + 1) * order ^ 2 * q ^ order) ^ (2 * k) ≤
    Cpoly * (N + 1) ^ ppoly at hGeomN
  have horder : 1 ≤ order := le_max_left _ _
  have hB2 : 2 ≤ B := by
    have h1 : 1 ≤ order ^ 2 := one_le_pow₀ horder
    have h2 : 1 ≤ q ^ order := one_le_pow₀ (by omega)
    have h3 : 1 ≤ order ^ 2 * q ^ order := Nat.mul_le_mul h1 h2
    have h4 : 1 ≤ m + 1 := Nat.succ_pos m
    have h5 : 2 ≤ (order ^ 2 * q ^ order) * 2 := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul h5 h4
  have hBform : B = 2 * (m + 1) * order ^ 2 * q ^ order := by
    dsimp only [B]
    ring
  have hBstep : (B + 2) ^ k ≤ B ^ (2 * k) := by
    calc
      (B + 2) ^ k ≤ (B * B) ^ k := Nat.pow_le_pow_left (by nlinarith only [hB2]) k
      _ = (B ^ 2) ^ k := by rw [pow_two]
      _ = B ^ (2 * k) := (pow_mul B 2 k).symm
  exact hBstep.trans (hBform ▸ hGeomN)

open Classical in
/-- Fixed local dimension and positive gap determine the soft parameters
and a natural polynomial bond ceiling before the chain length. The physical
certificate is unchanged, with the same actual family, represented matrices,
spectral targets and word powers. Corrected auxiliary to ALVV,
arXiv:1602.08828v2, `prop:Cheby-AGSP-eff` and `t:aisefficient`, lines 1311–1420. -/
theorem exists_calibrated_uniform_physical_soft_improving_family
    (q : ℕ) (hq : 2 ≤ q) (g : ℝ) (hg : 0 < g) :
  (by
    exact (show Prop from
    let Family := fun (ell m k : ℕ) (tau t : ℝ) (N a b : ℕ)
      (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
      (Φ : ManyBody.BondInteraction (N + 1) q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) ↦
  (by
    exact (show Prop from
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (tau * g ^ (2 : ℕ) / (20000 * (Msoft + g + 8)))
    let upper := Msoft + xi + 4 + g
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / upper))) ^ (2 : ℕ)
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
      let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
      let A : Fin 5 → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
        fun j ↦ Φ.partialHamiltonian (Finset.univ.filter
        (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
      let crossings := Finset.univ.filter
        (fun i : Fin N ↦ i.val + 1 ∈
          ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
      let Y := Φ.partialHamiltonian crossings
      let Ksites := interval (N + 1) (a + 2 * ell) (b + 1)
      let eK := intervalShiftOrderIso
        (hab.trans (Nat.le_succ b))
        (Nat.succ_le_succ ((Nat.le_add_right b (2 * ell)).trans hb))
      let J := interval (N + 1) (a + ell) (b + ell + 1)
      let eJ := intervalShiftOrderIso
        ((Nat.add_le_add_right ((Nat.le_add_right a (2 * ell)).trans hab) ell).trans
          (Nat.le_succ (b + ell)))
        (Nat.succ_le_succ ((Nat.add_le_add_left
          (Nat.le_mul_of_pos_left ell (by decide : 0 < 2)) b).trans hb))
      let beta := fun _ : Fin (N + 1) ↦ Fin q
      let midConfig := ManyBody.RegionConfig beta J
      let extConfig := ManyBody.ComplConfig beta J
      let HM := EuclideanSpace ℂ midConfig
      let HE := EuclideanSpace ℂ extConfig
      let HT := HM ⊗[ℂ] HE
      let split := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
      let Phi := ((EuclideanSpace.basisFun (extConfig) ℂ).tensorProduct
        (EuclideanSpace.basisFun (midConfig) ℂ)).repr
      let Tcoord := U.trans Phi.symm
      let Tm := Tcoord.trans (TensorProduct.commIsometry ℂ
        (HE)
        (HM))
      let heatWeight := t * (2 : ℝ) ^ (m + 1)
      let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
      let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ (2 : ℕ))) -
        Real.log (Real.log (1 + xi / heatWeight))) / (-Real.log clusterBase)⌉₊
      let bond := ((order ^ (2 : ℕ) * q ^ order) * 2) * (m + 1)
      ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
        star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
        (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
        ∃ (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q bond)
          (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
          let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
            (∑ j : Fin (m + 1), z ^ j.val • C j)
          let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
            (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding (Z z))
          ∃ (n : ℕ) (W : Fin n → Matrix (midConfig)
              (midConfig) ℂ),
            let Fops : Fin n → HM →L[ℂ]
                HM := fun i ↦
              Matrix.toEuclideanCLM (𝕜 := ℂ)
              (n := midConfig) (W i)
            n ≤ D ∧
            (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
              ((bond + 2) ^ k) (fun w ↦ W i
                (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
                (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
            ∀ (p : Fin 5 → ℝ)
              (hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ p j)
              (hp1 : ∀ j : Fin 5, j ∈ Sbulk → p j ≤ e j),
              let z := Real.exp ((p 2 - e 2) / t)
              let Fraw : Fin 5 → Matrix (Fin (N + 1) → Fin q)
                  (Fin (N + 1) → Fin q) ℂ := fun j ↦ (p j : ℂ) • 1 +
                cfc (Real.softTruncation t m) (A j - (p j : ℂ) • 1)
              let G : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                (∑ j, ((if j ∈ Sbulk then Fraw j else A j) -
                (e j : ℂ) • 1)) + Y
              let Ghat : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ :=
                G - Fraw 2 + (p 2 : ℂ) • 1 + Zphys (z : ℂ)
              ∃ hGhat : Ghat.IsHermitian,
                ‖cfc (Real.softTruncation t m) (A 2 - (p 2 : ℂ) • 1) - Zphys (z : ℂ)‖ ≤ xi ∧
                ‖G - Ghat‖ ≤ xi ∧ ‖Ghat‖ ≤ Msoft + xi ∧
                let Hraw := Φ.hamiltonian
                let hRaw : Hraw.IsHermitian :=
                  (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
                ∀ mu0 : ℝ, mu0 ∈ spectrum ℝ Hraw →
                  (∀ y ∈ spectrum ℝ Hraw, y = mu0 ∨ mu0 + g ≤ y) →
                  let original := Submodule.spectralSpanLE
                    hRaw.eigenvectorBasis hRaw.eigenvalues mu0
                  let target := Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                    (E + g / 4)
                  let Tc := target.map Tm.toLinearEquiv.toLinearMap
                  E + ∑ j, e j = mu0 ∧
                  target = Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                    (E + 3 * g / 4) ∧
                  Module.finrank ℂ target = Module.finrank ℂ original ∧
                  Submodule.IsCloseTo (3 * tau / 200) target original ∧
                  Submodule.IsCloseTo (3 * tau / 200) original target ∧
                  ∃ (K : HT →L[ℂ] HT) (Rop : Fin n → HE →L[ℂ] HE),
                    K = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
                    (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
                    (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
                    (∀ v ∈ Tcᗮ, ‖K v‖ ^ (2 : ℕ) ≤ Delta * ‖v‖ ^ (2 : ℕ)) ∧
                    ∀ (r : ℕ) (S : Submodule ℂ HM) (delta : ℝ),
                      Submodule.IsViable delta S Tc → delta < 1 →
                      let grow := ⨆ w : Fin r → Fin n,
                        S.map ((List.ofFn (fun j ↦ Fops (w j))).prod : _ →ₗ[ℂ] _)
                      Module.finrank ℂ grow ≤ D ^ r * Module.finrank ℂ S ∧
                        Submodule.IsViable (Delta ^ r / (1 - delta) ^ (2 : ℕ)) grow Tc))
    ∃ u : ℕ, 2 ≤ u ∧
      let ell := u ^ (8 : ℕ)
      let m := u ^ (10 : ℕ)
      let t := 3 * (m : ℝ)
      let k := u ^ (16 : ℕ)
      let T := (u : ℝ) ^ (9 : ℕ)
      let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
      let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
      let tau := 1 / ((D : ℝ) ^ (24 : ℕ) * Msoft ^ (10 : ℕ))
      let xi := min 1 (tau * g ^ (2 : ℕ) / (20000 * (Msoft + g + 8)))
      let upper := Msoft + xi + 4 + g
      let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / upper))) ^ (2 : ℕ)
      ∃ Cpoly ppoly : ℕ, 1 ≤ Cpoly ∧
        156 + 2 * g ≤ t ∧ 156 + 2 * g ≤ T ∧ g / 40 + 24 ≤ T ∧
        3 * (32 * Real.exp (-(T - g / 40 - 24) / 8) +
          (t / m) * (T / t) ^ m) ≤ tau * g / 1000000 ∧
        3 * (32 * Real.exp (-(T - 156 - 2 * g) / 8) +
          (t / m) * (T / t) ^ m) ≤ tau * g / 1000000 ∧
        2 ≤ D ∧ 34 ≤ Msoft ∧ 0 < tau ∧ tau ≤ 1 ∧ 0 < xi ∧ xi ≤ 1 ∧
        Delta ≤ 1 / ((D : ℝ) ^ (12 : ℕ) * Msoft ^ (10 : ℕ)) ∧
        3 * tau / 200 ≤ (((3 / 100 : ℝ) / (D : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) / 100 ∧
        3 * tau / 200 ≤ 1 / 200 ∧ (D : ℝ) ^ (12 : ℕ) * Delta ≤ 1 / 100000 ∧
        ∀ N : ℕ,
          let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
          let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ (2 : ℕ))) -
            Real.log (Real.log (1 + xi / (t * 2 ^ (m + 1))))) / (-Real.log base)⌉₊
          let B := ((order ^ 2 * q ^ order) * 2) * (m + 1)
          (B + 2) ^ k ≤ Cpoly * (N + 1) ^ ppoly ∧
          ∀ (a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
            (Φ : ManyBody.BondInteraction (N + 1) q)
            (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1),
            Family ell m k tau t N a b hab hb Φ h0 h1)) := by
  classical
  intro resultType
  unfold resultType
  intro Family
  have hPhysical (ell m k : ℕ) (tau t T : ℝ)
      (hell : 1 ≤ ell) (hm : 2 ≤ m) (hk : 1 ≤ k)
      (htau : 0 < tau) (htau1 : tau ≤ 1) (hscale : 3 * (m : ℝ) ≤ t)
      (hT0 : g / 40 + 24 ≤ T) (htfloor : 156 + 2 * g ≤ t)
      (hTfloor : 156 + 2 * g ≤ T)
      (hO : 3 * (32 * Real.exp (-(T - g / 40 - 24) / 8) +
        (t / m) * (T / t) ^ m) ≤ tau * g / 1000000)
      (hR : 3 * (32 * Real.exp (-(T - 156 - 2 * g) / 8) +
        (t / m) * (T / t) ^ m) ≤ tau * g / 1000000)
      (N a b : ℕ) (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ N)
      (Φ : ManyBody.BondInteraction (N + 1) q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
      Family ell m k tau t N a b hab hb Φ h0 h1 := by
    exact exists_uniform_physical_soft_improving_family q ell m k g tau t T T
      hq hell hm hk hg htau htau1 hscale hT0 htfloor hTfloor hO hR
      N a b hab hb Φ h0 h1
  obtain ⟨u, hu, hparams⟩ := exists_uniform_soft_parameters q hq g hg
  refine ⟨u, hu, ?_⟩
  intro ell m t k T D Msoft tau xi upper Delta
  obtain ⟨Cpoly, ppoly, hCpoly, hell, hm, hk, htfloor, hTfloor, hT0,
    hD2, hM34, htau, htau1, hxi, hxi1, hO, hR, hDelta,
    hSampling, hCloseSmall, hDeltaSmall, hPoly⟩ := hparams
  refine ⟨Cpoly, ppoly, hCpoly, htfloor, hTfloor, hT0, hO, hR,
    hD2, hM34, htau, htau1, hxi, hxi1,
    hDelta, hSampling, hCloseSmall, hDeltaSmall, ?_⟩
  intro N base order B
  refine ⟨hPoly N, ?_⟩
  intro a b hab hb Φ h0 h1
  exact hPhysical ell m k tau t T hell hm hk htau htau1 (by rfl)
    hT0 htfloor hTfloor hO hR N a b hab hb Φ h0 h1

end TNLean.MPS.AreaLaw.ALVV

end UniformPhysicalSoftCalibration
