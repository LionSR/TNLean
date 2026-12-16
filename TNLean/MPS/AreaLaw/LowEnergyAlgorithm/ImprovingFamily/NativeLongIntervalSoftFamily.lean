/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Entropy.Cut.RegionalViability
import QICLean.Analysis.FunctionalCalculus.ViableSubspaceSpectralProjector
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.UniformPhysicalSoftImprovingFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.IntervalMPOTransfer
import QICLean.Analysis.TensorProduct.OperatorPower

/-!
# A common physical soft family in the native regional coordinates

The same physical family is retained before all three energy estimates.
Its actual filter and target are expressed in the canonical regional
coordinates, and its single-step image is the literal sum of the native
operator images. Supporting ALVV, arXiv:1602.08828v2, Lemma l:er and
Proposition 5.7, lines 597–622 and 1311–1420.

**Scope restriction (numerical budgets and long intervals):** both public
theorems (`exists_uniform_long_interval_soft_improving_family` and
`exists_uniform_native_long_interval_soft_improving_family`) retain explicit
scalar residual budgets and assume the prescribed parent interval has length
greater than four window widths. They assert neither the printed fourth-order
parameter choice nor an adaptive sampling algorithm or running-time bound.
The corrected residual and cluster conventions remain those in
`docs/paper-gaps/alvv16_soft_regional_residuals.tex` and
`docs/paper-gaps/alvv16_cluster_approximation.tex`. The closed spectral
convention and unsquared filter are documented at:
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf

It also contains the following results.

* `TNLean.MPS.AreaLaw.ALVV.exists_uniform_long_interval_soft_improving_family`: one pre-center soft
  improving family on every long parent interval.
-/

noncomputable section CommonCollarFilterFamily

/-!
## The same global improving operator after adding interval collars

One enlarged family precedes every later filter and target. A filter
supplied in the original canonical split is represented by its actual
whole-chain matrix, then expressed through that same enlarged family.
Only the global operator bounds are transported unitarily; viability
for the new interval follows from the derived tensor decomposition.
Supporting ALVV, arXiv:1602.08828v2, Lemma l:er and Proposition 5.7,
lines 597–622 and 1332–1333. No new spectral filter is selected.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Kronecker TensorProduct

namespace TNLean.MPS.AreaLaw

/-- The same actual global filter has a common collar family and all
ordered-word improvement bounds on the larger interval. The original
filter decomposition and its operator bounds are genuine intermediate
inputs; the enlarged decomposition and its viable-family estimates
are derived. Supporting ALVV, arXiv:1602.08828v2, Lemma l:er and
Proposition 5.7, lines 597–622 and 1332–1333. -/
theorem exists_common_collar_filter_family
    {L q c d p r n0 B : ℕ} (hq : 0 < q)
    (hpc : p ≤ c) (hcd : c ≤ d) (hdr : d ≤ r) (hrL : r ≤ L)
    (W0 : Fin n0 → Matrix (interval L c d → Fin q) (interval L c d → Fin q) ℂ)
    (hW0 : ∀ j, let e0 := intervalShiftOrderIso hcd (hdr.trans hrL)
      IsOpenMPS (d - c) (q * q) B (fun x ↦ W0 j
        (fun z ↦ (finProdFinEquiv.symm (x (e0.symm z))).1)
        (fun z ↦ (finProdFinEquiv.symm (x (e0.symm z))).2))) :
    let E := interval L c d
    let J := interval L p r
    let ep := intervalShiftOrderIso (hpc.trans (hcd.trans hdr)) hrL
    let HM := EuclideanSpace ℂ (J → Fin q)
    let HE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
    let tau := (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun ({v // v ∉ J} → Fin q) ℂ).tensorProduct
      (EuclideanSpace.basisFun (J → Fin q) ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ HE HM)
    ∃ (n : ℕ) (W : Fin n → Matrix (J → Fin q) (J → Fin q) ℂ),
      n = n0 * q ^ (2 * (J \ E).card) ∧
      (∀ j, IsOpenMPS (r - p) (q * q) (max 1 B) (fun x ↦ W j
        (fun z ↦ (finProdFinEquiv.symm (x (ep.symm z))).1)
        (fun z ↦ (finProdFinEquiv.symm (x (ep.symm z))).2))) ∧
      ∀ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ)
        (Kwhole : EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ]
          EuclideanSpace ℂ (Fin L → Fin q)),
        let Z := (Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)).symm Kwhole
        0 ≤ Delta →
        (∃ M0 : Fin n0 → Matrix ({v // v ∉ E} → Fin q) ({v // v ∉ E} → Fin q) ℂ,
          Z = (∑ i, M0 i ⊗ₖ W0 i).submatrix
            ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) E).trans (Equiv.prodComm _ _))
            ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) E).trans (Equiv.prodComm _ _))) →
        (∀ t ∈ T, Kwhole t ∈ T) → (∀ z ∈ Tᗮ, Kwhole z ∈ Tᗮ) →
        (∀ t ∈ T, ‖t‖ ≤ ‖Kwhole t‖) →
        (∀ z ∈ Tᗮ, ‖Kwhole z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2) →
        let K := Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv Kwhole
        let Tc := T.map Tm.toLinearEquiv.toLinearMap
        ∃ M : Fin n → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
          Z = (∑ i, M i ⊗ₖ W i).submatrix tau tau ∧
          K = ∑ i, TensorProduct.mapL
            (Matrix.toEuclideanCLM (n := J → Fin q) (𝕜 := ℂ) (W i))
            (Matrix.toEuclideanCLM (n := {v // v ∉ J} → Fin q) (𝕜 := ℂ) (M i)) ∧
          (∀ t ∈ Tc, K t ∈ Tc) ∧ (∀ z ∈ Tcᗮ, K z ∈ Tcᗮ) ∧
          (∀ t ∈ Tc, ‖t‖ ≤ ‖K t‖) ∧
          (∀ z ∈ Tcᗮ, ‖K z‖ ^ 2 ≤ Delta * ‖z‖ ^ 2) ∧
          ∀ (a : ℕ) (S : Submodule ℂ HM) (delta : ℝ),
            Submodule.IsViable delta S Tc → delta < 1 →
            let grow := ⨆ w : Fin a → Fin n,
              S.map ((List.ofFn (fun j ↦ Matrix.toEuclideanCLM (n := J → Fin q) (𝕜 := ℂ)
                (W (w j)))).prod : HM →ₗ[ℂ] HM)
            Module.finrank ℂ grow ≤ n ^ a * Module.finrank ℂ S ∧
              Submodule.IsViable (Delta ^ a / (1 - delta) ^ 2) grow Tc := by
  classical
  intro E J ep HM HE tau U Phi Tm
  have hbase := exists_common_collar_mpo_tensor_family
    (L := L) (q := q) (c := c) (d := d) (p := p) (r := r) (n := n0) (B := B)
    hq hpc hcd hdr hrL W0 hW0
  obtain ⟨n, W, hn, hW, hTransfer⟩ := hbase
  refine ⟨n, W, hn, hW, ?_⟩
  intro T Delta Kwhole Z hDelta hdecomp hKT hKTo hlow hhigh K Tc
  obtain ⟨M, hmatrix, hconj⟩ := hTransfer Z hdecomp
  have hwhole : Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) Z = Kwhole :=
    (Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)).apply_symm_apply Kwhole
  have hdec : K = ∑ i, TensorProduct.mapL
      (Matrix.toEuclideanCLM (n := J → Fin q) (𝕜 := ℂ) (W i))
      (Matrix.toEuclideanCLM (n := {v // v ∉ J} → Fin q) (𝕜 := ℂ) (M i)) := by
    exact (congrArg (fun A : EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ]
        EuclideanSpace ℂ (Fin L → Fin q) ↦
      Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
        Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap) hwhole).symm.trans hconj
  obtain ⟨hKT', hKTo', hlow', hhigh'⟩ :=
    ContinuousLinearMap.invariant_subspace_bounds_conj
      (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin L → Fin q)) (F := HM ⊗[ℂ] HE)
      Tm Kwhole T Delta hKT hKTo hlow hhigh
  refine ⟨M, hmatrix, hdec, hKT', hKTo', hlow', hhigh', ?_⟩
  intro a S delta hS hdelta grow
  simpa only [Fintype.card_fin] using
    Submodule.IsViable.word_power_of_tensor_decomposition K
      (fun i ↦ Matrix.toEuclideanCLM (n := J → Fin q) (𝕜 := ℂ) (W i))
      (fun i ↦ Matrix.toEuclideanCLM (n := {v // v ∉ J} → Fin q) (𝕜 := ℂ) (M i))
      hdec hDelta hKT' hKTo' hlow' hhigh' a S delta hS hdelta

end TNLean.MPS.AreaLaw

end CommonCollarFilterFamily

section NativeLongIntervalSoftFamilySection

open ManyBody (interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker TensorProduct Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

section LongIntervalSoftImprovingFamily

/-!
## One pre-center soft improving family on every long parent interval

The original native construction is used once on the inward core. Its
same matrix family is enlarged once before every estimated center.
The same global filter is then represented on the parent interval;
no viability assertion is transported between different tensor splits.
This is an explicit-budget auxiliary for ALVV, arXiv:1602.08828v2,
Proposition 5.7 and the efficient family, lines 1311–1420.
-/

/-- Unpack one proved old-filter existence in abstract finite spaces,
pull back that same filter, and retain an opaque final conclusion. The
actual collar conclusion is supplied by the previously proved family
transport; no second filter is chosen. -/
private theorem transport_existing_filter
    {Z X Y ι : Type*} [Fintype Z] [Fintype X] [Fintype Y] [Fintype ι]
    [DecidableEq Z] [DecidableEq Y]
    (split0 : Z ≃ X × Y) (W0 : ι → Matrix Y Y ℂ)
    (T : Submodule ℂ (EuclideanSpace ℂ Z)) (Delta : ℝ)
    (P : (EuclideanSpace ℂ Z →L[ℂ] EuclideanSpace ℂ Z) → Prop)
    (finish : ∀ Kwhole : EuclideanSpace ℂ Z →L[ℂ] EuclideanSpace ℂ Z,
      (∃ M0 : ι → Matrix X X ℂ,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Z)).symm Kwhole =
          (∑ i, M0 i ⊗ₖ W0 i).submatrix split0 split0) →
      (∀ v ∈ T, Kwhole v ∈ T) → (∀ v ∈ Tᗮ, Kwhole v ∈ Tᗮ) →
      (∀ v ∈ T, ‖v‖ ≤ ‖Kwhole v‖) →
      (∀ v ∈ Tᗮ, ‖Kwhole v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2) → P Kwhole) :
    let U0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split0
    let Phi0 := ((EuclideanSpace.basisFun X ℂ).tensorProduct
      (EuclideanSpace.basisFun Y ℂ)).repr
    let Tm0 := (U0.trans Phi0.symm).trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ X) (EuclideanSpace ℂ Y))
    let T0 := T.map Tm0.toLinearEquiv.toLinearMap
    (∃ (K0 : EuclideanSpace ℂ Y ⊗[ℂ] EuclideanSpace ℂ X →L[ℂ]
        EuclideanSpace ℂ Y ⊗[ℂ] EuclideanSpace ℂ X)
      (Rop0 : ι → EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X),
      K0 = ∑ i, TensorProduct.mapL
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Y) (W0 i)) (Rop0 i) ∧
      (∀ v ∈ T0, K0 v ∈ T0) ∧ (∀ v ∈ T0ᗮ, K0 v ∈ T0ᗮ) ∧
      (∀ v ∈ T0, ‖v‖ ≤ ‖K0 v‖) ∧
      (∀ v ∈ T0ᗮ, ‖K0 v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2)) →
      ∃ Kwhole, P Kwhole := by
  let : DecidableEq X := Classical.decEq X
  intro U0 Phi0 Tm0 T0 hOld
  obtain ⟨K0, Rop0, hdec, hKT, hKTo, hlow, hhigh⟩ := hOld
  let Kwhole := Tm0.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv K0
  obtain ⟨hmatrix, hKT', hKTo', hlow', hhigh'⟩ :=
    Matrix.global_filter_of_middleFirst_tensor_decomposition split0 W0 K0 Rop0 T Delta
      hdec hKT hKTo hlow hhigh
  exact ⟨Kwhole, finish Kwhole ⟨_, hmatrix⟩ hKT' hKTo' hlow' hhigh'⟩

open Classical in
/-- The same explicit-budget soft approximation and filter give one
family on a prescribed long parent interval, before every estimated
center. The input nearest-neighbour chain determines all minima, native
cores, targets and decompositions. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1420; this is not a
short-interval construction, sharp gap-rate or running-time assertion. -/
theorem exists_uniform_long_interval_soft_improving_family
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
    (N p r : ℕ) (hpr : p ≤ r) (hrN : r ≤ N + 1) (hlong : 4 * ell < r - p)
      (Φ : ManyBody.BondInteraction (N + 1) q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    ∃ (a b : ℕ) (_hab : a + 2 * ell ≤ b) (_hb : b + 2 * ell ≤ N),
      p ≤ a + ell ∧ b + ell + 1 ≤ r ∧
      (interval (N + 1) p r \ interval (N + 1) (a + ell) (b + ell + 1)).card ≤ 2 * ell ∧
      a + 2 * ell - p ≤ 2 * ell ∧ r - (b + 1) ≤ 2 * ell ∧
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (tau * g ^ 2 / (20000 * (Msoft + g + 8)))
    let upper := Msoft + xi + 4 + g
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / upper))) ^ 2
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
    let A := fun j : Fin 5 ↦ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let Y := Φ.partialHamiltonian (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ)))
    let J := interval (N + 1) p r
    let eJ := intervalShiftOrderIso hpr hrN
    let midConfig := J → Fin q
    let extConfig := {v // v ∉ J} → Fin q
    let HM := EuclideanSpace ℂ midConfig
    let HE := EuclideanSpace ℂ extConfig
    let Hfull := EuclideanSpace ℂ (Fin (N + 1) → Fin q)
    let split := (ManyBody.cutEquiv (fun _ : Fin (N + 1) ↦ Fin q) J).trans
      (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun extConfig ℂ).tensorProduct
      (EuclideanSpace.basisFun midConfig ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ HE HM)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ (m + 1)))))/
        (-Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)))⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    let Hraw := Φ.hamiltonian
    let hRaw : Hraw.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
      ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
        let Fops := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)
        n ≤ D ^ 2 ∧
        (∀ i, IsOpenMPS (r - p) (q * q) ((bond + 2) ^ k)
          (fun w ↦ W i
            (fun v ↦ (finProdFinEquiv.symm (w (eJ.symm v))).1)
            (fun v ↦ (finProdFinEquiv.symm (w (eJ.symm v))).2))) ∧
        ∀ (pc : Fin 5 → ℝ)
          (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ pc j)
          (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → pc j ≤ e j),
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
              ∃ (Kwhole : Hfull →L[ℂ] Hfull) (M : Fin n → Matrix extConfig extConfig ℂ),
                let K := Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv Kwhole
                let Rop := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := extConfig) (M i)
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (N + 1) → Fin q)).symm Kwhole =
                  (∑ i, M i ⊗ₖ W i).submatrix split split ∧
                K = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
                (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
                (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
                (∀ v ∈ Tcᗮ, ‖K v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2) ∧
                ∀ (power : ℕ) (S : Submodule ℂ HM) (delta : ℝ),
                  Submodule.IsViable delta S Tc → delta < 1 →
                  let grow := ⨆ w : Fin power → Fin n,
                    S.map ((List.ofFn (fun j ↦ Fops (w j))).prod : _ →ₗ[ℂ] _)
                  Module.finrank ℂ grow ≤ n ^ power * Module.finrank ℂ S ∧
                    Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow Tc := by
  classical
  let a := max p ell - ell
  let b := min r (N + 1 - ell) - ell - 1
  obtain ⟨haEnd, hbEnd, hab, hb0, hpc0, _horder, hrd0, _hlen,
    hleft, hright, _htotal, _hsub, hcard⟩ :=
    inward_effective_cuts (N + 1) ell p r hell hpr hrN hlong
  have hb : b + 2 * ell ≤ N := by
    simpa only [Nat.add_sub_cancel] using hb0
  have hpc : p ≤ a + ell := hpc0.trans_eq haEnd.symm
  have hdr : b + ell + 1 ≤ r := hbEnd.trans_le hrd0
  have hleftMid : a + 2 * ell - p ≤ 2 * ell := by omega
  have hrightMid : r - (b + 1) ≤ 2 * ell := by omega
  refine ⟨a, b, hab, hb, hpc, hdr, hcard, hleftMid, hrightMid, ?_⟩
  intro Msoft xi upper D Delta Sbulk cuts A Y J eJ midConfig extConfig HM HE Hfull
    split U Phi Tm order bond Hraw hRaw
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, n0, W0, hn0, hW0, hcenter0⟩ :=
    exists_uniform_physical_soft_filter_family q ell m k g tau t T0 T1
      hq hell hm hk hg htau htau1 hscale hT0 htfloor hT1 hO hR
      N a b hab hb Φ h0 h1
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hcd0 : a + ell ≤ b + ell + 1 := by omega
  obtain ⟨n, W, hn, hW, hFilter⟩ := exists_common_collar_filter_family
    (L := N + 1) (q := q) (c := a + ell) (d := b + ell + 1)
    (p := p) (r := r) (n0 := n0) (B := (bond + 2) ^ k)
    hq0 hpc hcd0 hdr hrN W0 hW0
  have hnD : n ≤ D ^ 2 := by
    rw [hn]
    exact common_collar_count_le_precenter_square q m k ell n0 _
      hq1 hk (hcard.trans (Nat.mul_le_mul_right ell (by decide : 2 ≤ 4))) hn0
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, n, W, ?_⟩
  intro Fops
  refine ⟨hnD, by simpa only [max_eq_right (one_le_pow₀ (by omega : 1 ≤ bond + 2))] using hW, ?_⟩
  intro pc hp0 hp1 Fraw G
  obtain ⟨Ghat, hGhat, matrixBounds⟩ := hcenter0 pc hp0 hp1
  have hError := matrixBounds.1
  have hNorm := matrixBounds.2.1
  have hOwn0 := matrixBounds.2.2
  refine ⟨Ghat, hGhat, hError, hNorm, ?_⟩
  intro mu0 hmu0 hgap original target Tc
  have spectral := hOwn0 mu0 hmu0 hgap
  have hshift := spectral.1
  have hclosed := spectral.2.1
  have hdim := spectral.2.2.1
  have hTO := spectral.2.2.2.1
  have hOT := spectral.2.2.2.2.1
  refine ⟨hshift, hclosed, by convert hdim using 0, by convert hTO using 0,
    by convert hOT using 0, ?_⟩
  let split0 := (ManyBody.cutEquiv (fun _ : Fin (N + 1) ↦ Fin q)
    (interval (N + 1) (a + ell) (b + ell + 1))).trans
    (Equiv.prodComm _ _)
  unfold Fops Tc target Tm Phi U split Hfull HM HE midConfig extConfig J
    Delta upper xi Msoft
  have oldFilter := spectral.2.2.2.2.2
  have oldBounds := oldFilter.imp (fun _ h ↦ h.imp (fun _ b ↦
    And.intro b.1 (And.intro b.2.1 (And.intro b.2.2.1
      (And.intro b.2.2.2.1 b.2.2.2.2.1)))))
  refine transport_existing_filter split0 W0 target Delta _ ?_ oldBounds
  intro Kwhole hmatrix hKT hKTo hlow hhigh
  exact hFilter target Delta Kwhole (sq_nonneg _) hmatrix hKT hKTo hlow hhigh

end LongIntervalSoftImprovingFamily

section NativeLongIntervalSoftFamily

/-- The same global filter has its native tensor decomposition and directly
improves the literal sum of regional images. Only the existing equality of
coordinate isometries is used; the target is not changed. Supporting ALVV,
arXiv:1602.08828v2, Lemma l:er, lines 606–622. -/
private theorem native_filter_image {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (J : Finset V) (n : ℕ)
    (W : Fin n → Matrix (J → Fin q) (J → Fin q) ℂ)
    (M : Fin n → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ)
    (T : Submodule ℂ (EuclideanSpace ℂ (V → Fin q))) (Delta : ℝ) (hDelta : 0 ≤ Delta)
    (Kwhole : EuclideanSpace ℂ (V → Fin q) →L[ℂ] EuclideanSpace ℂ (V → Fin q)) :
    let HM := EuclideanSpace ℂ (J → Fin q)
    let HE := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)
    let Fops := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W i)
    let Rop := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := {v // v ∉ J} → Fin q) (M i)
    let split := (ManyBody.cutEquiv (fun _ : V ↦ Fin q) J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ split
    let Phi := ((EuclideanSpace.basisFun ({v // v ∉ J} → Fin q) ℂ).tensorProduct
      (EuclideanSpace.basisFun (J → Fin q) ℂ)).repr
    let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ HE HM)
    let K0 := Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv Kwhole
    let T0 := T.map Tm.toLinearEquiv.toLinearMap
    (K0 = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
      (∀ v ∈ T0, K0 v ∈ T0) ∧ (∀ v ∈ T0ᗮ, K0 v ∈ T0ᗮ) ∧
      (∀ v ∈ T0, ‖v‖ ≤ ‖K0 v‖) ∧
      (∀ v ∈ T0ᗮ, ‖K0 v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2)) →
    let coords := Entropy.regionTensorCoordinates q J
    let K := coords.toContinuousLinearEquiv.conjContinuousAlgEquiv Kwhole
    let Tc := T.map coords.toLinearEquiv.toLinearMap
    K = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
      (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
      (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
      (∀ v ∈ Tcᗮ, ‖K v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2) ∧
      ∀ (S : Submodule ℂ HM) (delta : ℝ),
        Submodule.IsViable delta S Tc → delta < 1 →
        let image := ⨆ i : Fin n, S.map (Fops i : HM →ₗ[ℂ] HM)
        Module.finrank ℂ image ≤ n * Module.finrank ℂ S ∧
          Submodule.IsViable (Delta / (1 - delta) ^ 2) image Tc := by
  intro HM HE Fops Rop split U Phi Tm K0 T0 hOld coords K Tc
  let Bounds := fun C : EuclideanSpace ℂ (V → Fin q) ≃ₗᵢ[ℂ] HM ⊗[ℂ] HE ↦
    let A := C.toContinuousLinearEquiv.conjContinuousAlgEquiv Kwhole
    let G := T.map C.toLinearEquiv.toLinearMap
    A = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
      (∀ v ∈ G, A v ∈ G) ∧ (∀ v ∈ Gᗮ, A v ∈ Gᗮ) ∧
      (∀ v ∈ G, ‖v‖ ≤ ‖A v‖) ∧
      (∀ v ∈ Gᗮ, ‖A v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2)
  have hcoords : Tm = coords :=
    (Entropy.regionTensorCoordinates_eq_exteriorFirst q J).symm
  have hNative : Bounds coords := Eq.mp (congrArg Bounds hcoords) hOld
  obtain ⟨hdec, hKT, hKTo, hlow, hhigh⟩ := hNative
  refine ⟨hdec, hKT, hKTo, hlow, hhigh, ?_⟩
  intro S delta hS hdelta image
  simpa only [Fintype.card_fin] using
    hS.map_of_tensor_decomposition Fops Rop hdec hdelta hDelta hKT hKTo hlow hhigh

open Classical in
/-- One actual enlarged physical family precedes all bulk-center estimates.
Its same global filter has a tensor decomposition in the exact native
regional coordinates and improves the literal sum of regional images.
The original attained minima, approximant and own target are retained.
Supporting ALVV, arXiv:1602.08828v2, Lemma l:er and Proposition 5.7,
lines 606–622 and 1311–1420. -/
theorem exists_uniform_native_long_interval_soft_improving_family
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
    (N p r : ℕ) (hpr : p ≤ r) (hrN : r ≤ N + 1) (hlong : 4 * ell < r - p)
      (Φ : ManyBody.BondInteraction (N + 1) q)
      (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    ∃ (a b : ℕ) (_hab : a + 2 * ell ≤ b) (_hb : b + 2 * ell ≤ N),
      p ≤ a + ell ∧ b + ell + 1 ≤ r ∧
      (interval (N + 1) p r \ interval (N + 1) (a + ell) (b + ell + 1)).card ≤ 2 * ell ∧
      a + 2 * ell - p ≤ 2 * ell ∧ r - (b + 1) ≤ 2 * ell ∧
    let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
    let xi := min 1 (tau * g ^ 2 / (20000 * (Msoft + g + 8)))
    let upper := Msoft + xi + 4 + g
    let D := (m * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))
    let Delta := (2 * Real.exp (-2 * (k : ℝ) * Real.sqrt ((g / 2) / upper))) ^ 2
    let Sbulk : Finset (Fin 5) := {0, 2, 4}
    let cuts : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, N + 1]
    let A := fun j : Fin 5 ↦ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ cuts j.castSucc ≤ i.val ∧ i.val + 1 < cuts j.succ))
    let Y := Φ.partialHamiltonian (Finset.univ.filter (fun i : Fin N ↦ i.val + 1 ∈
      ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ)))
    let J := interval (N + 1) p r
    let eJ := intervalShiftOrderIso hpr hrN
    let midConfig := J → Fin q
    let extConfig := {v // v ∉ J} → Fin q
    let HM := EuclideanSpace ℂ midConfig
    let Hfull := EuclideanSpace ℂ (Fin (N + 1) → Fin q)
    let split := (ManyBody.cutEquiv (fun _ : Fin (N + 1) ↦ Fin q) J).trans
      (Equiv.prodComm _ _)
    let coords := Entropy.regionTensorCoordinates q J
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / (t * (2 : ℝ) ^ (m + 1)))))/
        (-Real.log (2 * (Real.exp (1 / 3 : ℝ) - 1)))⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    let Hraw := Φ.hamiltonian
    let hRaw : Hraw.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    ∃ (e : Fin 5 → ℝ) (x : (Fin (N + 1) → Fin q) → ℂ) (E : ℝ),
      star x ⬝ᵥ x = 1 ∧ (∀ j, A j *ᵥ x = (e j : ℂ) • x) ∧
      (∀ j, (A j - (e j : ℂ) • 1).PosSemidef) ∧ 0 ≤ E ∧ E ≤ 4 ∧
      ∃ (n : ℕ) (W : Fin n → Matrix midConfig midConfig ℂ),
        let Fops := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := midConfig) (W i)
        n ≤ D ^ 2 ∧
        (∀ i, IsOpenMPS (r - p) (q * q) ((bond + 2) ^ k)
          (fun w ↦ W i
            (fun v ↦ (finProdFinEquiv.symm (w (eJ.symm v))).1)
            (fun v ↦ (finProdFinEquiv.symm (w (eJ.symm v))).2))) ∧
        ∀ (pc : Fin 5 → ℝ)
          (_hp0 : ∀ j : Fin 5, j ∈ Sbulk → e j - 10 ≤ pc j)
          (_hp1 : ∀ j : Fin 5, j ∈ Sbulk → pc j ≤ e j),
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
              let Tc := target.map coords.toLinearEquiv.toLinearMap
              E + ∑ j, e j = mu0 ∧
              target = Submodule.spectralSpanLE hGhat.eigenvectorBasis hGhat.eigenvalues
                (E + 3 * g / 4) ∧
              Module.finrank ℂ target = Module.finrank ℂ original ∧
              Submodule.IsCloseTo (3 * tau / 200) target original ∧
              Submodule.IsCloseTo (3 * tau / 200) original target ∧
              ∃ (Kwhole : Hfull →L[ℂ] Hfull) (M : Fin n → Matrix extConfig extConfig ℂ),
                let K := coords.toContinuousLinearEquiv.conjContinuousAlgEquiv Kwhole
                let Rop := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := extConfig) (M i)
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (N + 1) → Fin q)).symm Kwhole =
                  (∑ i, M i ⊗ₖ W i).submatrix split split ∧
                K = ∑ i, TensorProduct.mapL (Fops i) (Rop i) ∧
                (∀ v ∈ Tc, K v ∈ Tc) ∧ (∀ v ∈ Tcᗮ, K v ∈ Tcᗮ) ∧
                (∀ v ∈ Tc, ‖v‖ ≤ ‖K v‖) ∧
                (∀ v ∈ Tcᗮ, ‖K v‖ ^ 2 ≤ Delta * ‖v‖ ^ 2) ∧
                ∀ (S : Submodule ℂ HM) (delta : ℝ),
                  Submodule.IsViable delta S Tc → delta < 1 →
                  let image := ⨆ i : Fin n, S.map (Fops i : HM →ₗ[ℂ] HM)
                  Module.finrank ℂ image ≤ n * Module.finrank ℂ S ∧
                    Submodule.IsViable (Delta / (1 - delta) ^ 2) image Tc := by
  obtain ⟨a, b, hab, hb, hpc, hdr, hcard, hleft, hright, hFamily⟩ :=
    exists_uniform_long_interval_soft_improving_family q ell m k g tau t T0 T1
      hq hell hm hk hg htau htau1 hscale hT0 htfloor hT1 hO hR
      N p r hpr hrN hlong Φ h0 h1
  refine ⟨a, b, hab, hb, hpc, hdr, hcard, hleft, hright, ?_⟩
  intro Msoft xi upper D Delta Sbulk cuts A Y J eJ midConfig extConfig HM Hfull
    split coords order bond Hraw hRaw
  obtain ⟨e, x, E, hx, hxe, he, hE0, hE4, n, W, hn, hW, hCenter⟩ := hFamily
  refine ⟨e, x, E, hx, hxe, he, hE0, hE4, n, W, ?_⟩
  intro Fops
  refine ⟨hn, hW, ?_⟩
  intro pc hp0 hp1 Fraw G
  obtain ⟨Ghat, hGhat, matrixBounds⟩ := hCenter pc hp0 hp1
  refine ⟨Ghat, hGhat, matrixBounds.1, matrixBounds.2.1, ?_⟩
  intro mu0 hmu0 hgap original target Tc
  have spectral := matrixBounds.2.2 mu0 hmu0 hgap
  refine ⟨spectral.1, spectral.2.1, by convert spectral.2.2.1 using 0,
    by convert spectral.2.2.2.1 using 0, by convert spectral.2.2.2.2.1 using 0, ?_⟩
  refine (spectral.2.2.2.2.2).imp ?_
  intro Kwhole hExterior
  refine hExterior.imp ?_
  intro M packet K Rop
  refine ⟨packet.1, ?_⟩
  unfold K Rop Fops Tc target coords HM midConfig extConfig J Delta upper xi Msoft
  have oldBounds := And.intro packet.2.1 (And.intro packet.2.2.1
    (And.intro packet.2.2.2.1 (And.intro packet.2.2.2.2.1 packet.2.2.2.2.2.1)))
  exact native_filter_image q (interval (N + 1) p r) n W M target Delta
    (sq_nonneg _) Kwhole oldBounds

end NativeLongIntervalSoftFamily

end TNLean.MPS.AreaLaw.ALVV

end NativeLongIntervalSoftFamilySection
