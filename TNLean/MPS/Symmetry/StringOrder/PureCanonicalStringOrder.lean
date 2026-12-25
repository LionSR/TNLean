/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import TNLean.MPS.Transfer.Correlation.StationaryPhysicalDensity
public import TNLean.MPS.Transfer.Correlation.StringOrderDefs
public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Channel.Irreducible.Basic
import TNLean.MPS.Symmetry.StringOrder.PeriodicFullRingString
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringBlockOrder
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringPhase
import TNLean.MPS.Symmetry.StringOrder.StringOrder
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import TNLean.MPS.Symmetry.StringOrder.PeriodicPhysicalString
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringAsymptotics
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringBlockEndpoints
import TNLean.MPS.Symmetry.StringOrder.PhysicalStringEndpoints
import TNLean.MPS.Symmetry.StringOrder.PureTwistedSpectrum
import TNLean.MPS.Transfer.Correlation.StringOrderAux
import QICLean.Analysis.Order.ComplexPhasePositivity
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap

/-!
# Pure canonical string order: unified equivalences and projective Theorem 1

Under the canonical pure finitely correlated state hypotheses of
Pérez-García–Wolf–Sanz–Verstraete–Cirac (arXiv:0802.0447, lines 147–162),
with no one-site injectivity assumption:

* `MPSTensor.IsPureCanonical` bundles the unital transfer map, faithful
  trace-one stationary dual density `Λ`, and simple peripheral eigenspace of
  `ℰ_A`, and is shown equivalent to `Kraus.IsNormal A` for canonical unital
  tensors.
* Explicit bridges connect finite-support physical string correlators with
  virtual-boundary functionals via `Λ⁻¹ ℰ_x†(Λ)`, relate positive limits to
  uniform lower bounds, and connect fixed-twist criteria to existential
  projective criteria.
* `MPSTensor.IsPureCanonical.stringOrder_tfae` proves the six-way fixed-twist
  equivalence among virtual-boundary nondecay, `D²`-site Hermitian-product
  physical string order, arbitrary finite-support physical string order,
  virtual local covariance (`IsLocalSymmetry`), twisted spectral radius one,
  and Theorem 2 stationary block-density invariance.
* `MPSTensor.IsPureCanonical.projectiveBlockStringOrder_tfae` proves the
  existential projective `D²`-site Theorem 1 (arXiv:0802.0447, lines 278–296,
  dropping the one-site letter-trace condition `tr(V Λ A_n A_m†) ≠ 0`) and
  its equivalence with Theorem 2 over nonscalar unitaries `u ∉ ℂ·I`.
* `MPSTensor.hasStringOrder_of_symmetric_pureCanonical` and
  `MPSTensor.hasStringOrder_iff_of_symmetric_pureCanonical` (together with
  their normal-tensor specializations) lift string-order universality off
  one-site injectivity.

## References

* Pérez-García, Wolf, Sanz, Verstraete, Cirac, *String Order and Symmetries in
  Quantum Spin Lattices*, Phys. Rev. Lett. 100, 167202 (2008),
  arXiv:0802.0447, Lemma 1, Theorem 1, lines 278–296, and Theorem 2.
-/

@[expose] public section

open MPTensor Filter

open scoped Matrix BigOperators ComplexOrder MatrixOrder TNOperatorSpace InnerProductSpace

namespace MPSTensor

variable {d D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-! ### Pure canonical finitely correlated states -/

section PureCanonical

/-- Canonical pure finitely correlated state data of PGWSVC08
(arXiv:0802.0447, display `fixed` and lines 147–162): the transfer map is
unital, `Λ` is a faithful trace-one stationary dual density, and every nonzero
peripheral eigenmatrix of `ℰ_A` is a scalar multiple of the identity with
eigenvalue `1`. -/
structure IsPureCanonical (A : MPSTensor d D) (Λ : Mat) : Prop where
  posDef : Λ.PosDef
  trace_eq_one : Matrix.trace Λ = 1
  adjoint_fixed : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ
  unital : Kraus.mapLM A 1 = 1
  simple_peripheral :
    ∀ (ev : ℂ) (X : Mat),
      X ≠ 0 → ‖ev‖ = 1 → Kraus.mapLM A X = ev • X →
      ev = 1 ∧ ∃ c : ℂ, X = c • 1

/-- A pure canonical tensor has positive bond dimension, since `tr Λ = 1`. -/
lemma IsPureCanonical.neZero {A : MPSTensor d D} {Λ : Mat}
    (h : IsPureCanonical A Λ) : NeZero D :=
  ⟨by rintro rfl; have htr := h.trace_eq_one; simp at htr⟩

/-- Canonical purity implies irreducibility and peripheral primitivity of the
transfer map (arXiv:0802.0447, lines 147–162). -/
lemma IsPureCanonical.isIrreducibleMap_and_isPrimitive {A : MPSTensor d D} {Λ : Mat}
    (h : IsPureCanonical A Λ) :
    IsIrreducibleMap (Kraus.mapLM A) ∧ IsPrimitive (Kraus.mapLM A) := by
  have := h.neZero
  exact pureCanonical_isIrreducibleMap_and_isPrimitive A Λ
    h.posDef h.adjoint_fixed h.unital h.simple_peripheral

/-- Canonical purity implies normality of the MPS tensor without assuming
one-site injectivity (arXiv:0802.0447, lines 155–162 and 289–291). -/
theorem IsPureCanonical.isNormal {A : MPSTensor d D} {Λ : Mat}
    (h : IsPureCanonical A Λ) : Kraus.IsNormal A := by
  have := h.neZero
  exact isNormal_of_pureCanonical A Λ h.posDef h.adjoint_fixed h.unital h.simple_peripheral

/-- A normal unital tensor with a faithful normalized stationary dual density
satisfies the canonical pure-FCS hypotheses of arXiv:0802.0447, lines 147–162. -/
theorem IsPureCanonical.of_isNormal (A : MPSTensor d D) (Λ : Mat)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1) (hA : Kraus.IsNormal A) :
    IsPureCanonical A Λ := by
  have : NeZero D := ⟨by rintro rfl; simp at hΛtr⟩
  let B : MPSTensor d D := fun i => (A i)ᴴ
  have hB : Kraus.IsNormal B := by
    obtain ⟨n, hn, hInj⟩ := hA
    refine ⟨n, hn, Kraus.isNBlkInjective_of_isNBlkInjective_conjTranspose ?_⟩
    simpa only [B, Matrix.conjTranspose_conjTranspose] using hInj
  have hBTP : ∑ i, (B i)ᴴ * B i = 1 := by
    simpa only [B, Matrix.conjTranspose_conjTranspose, Kraus.transferMap_apply,
      Matrix.mul_one] using hNorm
  have hIrrB : IsIrreducibleMap (Kraus.mapLM B) :=
    isIrreducibleMap_transferMap_of_isNormal B hB
  have hPrimB : IsPrimitive (Kraus.mapLM B) :=
    isPrimitive_transferMap_of_isNormal B hBTP hB
  have hIrrA : IsIrreducibleMap (Kraus.mapLM A) := by
    simpa only [B, Matrix.conjTranspose_conjTranspose] using
      Kraus.isIrreducibleMap_mapLM_conjTranspose B hIrrB
  have hPrimA : IsPrimitive (Kraus.mapLM A) := by
    change peripheralEigenvalues (Kraus.mapLM A) = {1}
    have hAeq : A = fun i => (B i)ᴴ := by funext i; simp [B]
    rw [hAeq, Kraus.peripheralEigenvalues_mapLM_conjTranspose,
      show peripheralEigenvalues (Kraus.mapLM B) = {1} from hPrimB]
    simp
  refine ⟨hΛpos, hΛtr, hΛfix, hNorm, fun ev X hX hev hEig => ?_⟩
  have hev1 : ev = 1 := hPrimA.unique_peripheral ev
    (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hEig, hX⟩) hev
  refine ⟨hev1, SchwarzMap.fixed_eq_scalar_of_irreducible_unital
    (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A) hNorm hIrrA ?_⟩
  simpa only [hev1, one_smul] using hEig

/-- For a unital tensor with a faithful normalized stationary dual density,
canonical spectral purity is equivalent to normality
(arXiv:0802.0447, lines 147–162 and 289–291). -/
theorem isPureCanonical_iff_isNormal (A : MPSTensor d D) (Λ : Mat)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1) :
    IsPureCanonical A Λ ↔ Kraus.IsNormal A :=
  ⟨fun h => h.isNormal, IsPureCanonical.of_isNormal A Λ hΛpos hΛtr hΛfix hNorm⟩

end PureCanonical

/-! ### Finite-support physical correlators and virtual-boundary bridges -/

section FiniteSupportBridges

/-- Transfer-form string correlator with finite-support physical endpoint
operators `x` on `p` sites and `y` on `q` sites, separated by `N` individual
sites carrying the twist `u`:
`S_N^{[p,q]}(x, y, u) = tr(Λ ℰ_x^{[p]} ℰ_u^N(ℰ_y^{[q]}(1)))`.
Source: arXiv:0802.0447, displays `SOP` and `SOPMP`, lines 112–122, 176–181,
and 278–291. -/
noncomputable def physicalBlockStringOrderParam (A : MPSTensor d D) (Λ : Mat) {p q : ℕ}
    (x : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)
    (y : Matrix (Fin q → Fin d) (Fin q → Fin d) ℂ)
    (u : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) : ℂ :=
  Matrix.trace
    (Λ * physicalObservableTransfer A p x
      (twistedTransferIter A u N (physicalObservableTransfer A q y 1)))

/-- Fixed-twist `D²`-site Hermitian-product physical string order: there exist
`D²`-site product observables `x = ⨂_j x_j` and `y = ⨂_j y_j` of Hermitian
one-site operators whose string correlator has positive limiting modulus.
Source: arXiv:0802.0447, lines 112–122 and 278–291. -/
def HasPhysicalHermitianProductStringOrder (A : MPSTensor d D) (Λ : Mat)
    (u : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ x y : Fin (D ^ 2) → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, (x i).IsHermitian) ∧ (∀ i, (y i).IsHermitian) ∧ ∃ s : ℝ, 0 < s ∧
      Tendsto (fun N : ℕ =>
        ‖physicalBlockStringOrderParam A Λ
          (Matrix.piKronecker x) (Matrix.piKronecker y) u N‖)
        atTop (nhds s)

/-- Fixed-twist finite-support physical string order: there exist finite block
lengths `p, q` and physical block observables `x, y` whose infinite-chain
string correlator has positive limiting modulus.
Source: arXiv:0802.0447, display `SOP`, lines 112–122, and lines 278–291. -/
def HasFiniteSupportPhysicalStringOrder (A : MPSTensor d D) (Λ : Mat)
    (u : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (p q : ℕ)
    (x : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)
    (y : Matrix (Fin q → Fin d) (Fin q → Fin d) ℂ)
    (s : ℝ), 0 < s ∧
      Tendsto (fun N : ℕ => ‖physicalBlockStringOrderParam A Λ x y u N‖)
        atTop (nhds s)

/-- Left-boundary and finite-support bridge: for any invertible boundary `Λ`,
every finite-support physical string correlator equals a virtual-boundary
functional with left matrix `Λ⁻¹ ℰ_x^{[p]†}(Λ)` and right matrix `ℰ_y^{[q]}(1)`,
at every twist `u` and every middle length `N`.
Source: arXiv:0802.0447, display `SOPMP`, lines 176–181. -/
theorem physicalBlockStringOrderParam_eq_stringOrderBoundaryParam
    (A : MPSTensor d D) (Λ : Mat) (hΛ : IsUnit Λ) {p q : ℕ}
    (x : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)
    (y : Matrix (Fin q → Fin d) (Fin q → Fin d) ℂ)
    (u : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    physicalBlockStringOrderParam A Λ x y u N =
      stringOrderBoundaryParam A u Λ
        (Λ⁻¹ * Matrix.traceAdjointMap (physicalObservableTransfer A p x) Λ)
        (physicalObservableTransfer A q y 1) N := by
  have hΛmul : Λ * Λ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Λ ((Matrix.isUnit_iff_isUnit_det Λ).mp hΛ)
  rw [physicalBlockStringOrderParam, stringOrderBoundaryParam,
    ← Matrix.mul_assoc Λ Λ⁻¹, hΛmul, Matrix.one_mul, Matrix.trace_traceAdjointMap_mul]

/-- Inverse left-boundary bridge: under `IsPureCanonical`, every virtual left
boundary `X` is realized as `Λ⁻¹ ℰ_x^{[D²]†}(Λ)` for a `D²`-site physical
operator `x`. Source: arXiv:0802.0447, lines 278–291. -/
theorem IsPureCanonical.exists_leftBoundary_traceAdjoint_eq
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ) (X : Mat) :
    ∃ x : Matrix (Fin (D ^ 2) → Fin d) (Fin (D ^ 2) → Fin d) ℂ,
      Λ⁻¹ * Matrix.traceAdjointMap (physicalObservableTransfer A (D ^ 2) x) Λ = X := by
  obtain ⟨x, hx⟩ := exists_physicalObservableTransfer_trace_eq A h.isNormal
    Λ h.posDef.isUnit h.adjoint_fixed X
  have hAdj : Matrix.traceAdjointMap (physicalObservableTransfer A (D ^ 2) x) Λ = Λ * X :=
    Matrix.ext_iff_trace_mul_right.mpr fun Z => by
      rw [Matrix.trace_traceAdjointMap_mul, hx Z]
  have hΛinv : Λ⁻¹ * Λ = 1 :=
    Matrix.nonsing_inv_mul Λ ((Matrix.isUnit_iff_isUnit_det Λ).mp h.posDef.isUnit)
  exact ⟨x, by rw [hAdj, ← Matrix.mul_assoc, hΛinv, Matrix.one_mul]⟩

/-- If the twisted transfer map has spectral radius strictly below one, every
finite-support physical string correlator decays to zero.
Source: arXiv:0802.0447, lines 241–244 and 278–291. -/
theorem physicalBlockStringOrderParam_tendsto_zero_of_spectralRadius_lt_one
    (A : MPSTensor d D) (Λ : Mat) {p q : ℕ}
    (x : Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ)
    (y : Matrix (Fin q → Fin d) (Fin q → Fin d) ℂ)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hRad : spectralRadius ℂ
      (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) < 1) :
    Tendsto (physicalBlockStringOrderParam A Λ x y u) atTop (nhds 0) := by
  have hEq : physicalBlockStringOrderParam A Λ x y u =
      stringOrderBoundaryParam A u 1
        (Matrix.traceAdjointMap (physicalObservableTransfer A p x) Λ)
        (physicalObservableTransfer A q y 1) := by
    funext N
    rw [physicalBlockStringOrderParam, stringOrderBoundaryParam, Matrix.one_mul,
      Matrix.trace_traceAdjointMap_mul]
  rw [hEq]
  exact stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one A u 1 _ _ hRad

/-- Under `IsPureCanonical`, for any matrix `u` intertwined with a unitary `V`
and unimodular phase `μ` (`∑ j, u i j • A j = μ • V A_i V†`), every fixed
virtual boundary pair `(X, Y)` has a convergent string-correlator modulus
`‖tr(Λ X ℰ_u^N(Y))‖ → ‖tr(Λ V† Y)‖ · ‖tr(Λ X V)‖`.
Source: arXiv:0802.0447, lines 241–255. -/
theorem IsPureCanonical.virtualBoundary_norm_tendsto
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} {V : Mat} {μ : ℂ}
    (hV : V * Vᴴ = 1) (hμ : ‖μ‖ = 1)
    (hInter : ∀ i, ∑ j, u i j • A j = μ • (V * A i * Vᴴ)) (X Y : Mat) :
    Tendsto (fun N : ℕ => ‖stringOrderBoundaryParam A u Λ X Y N‖) atTop
      (nhds (‖Matrix.trace (Λ * Vᴴ * Y)‖ * ‖Matrix.trace (Λ * X * V)‖)) := by
  have := h.neZero
  obtain ⟨hIrr, hPrim⟩ := h.isIrreducibleMap_and_isPrimitive
  let Φ : Mat →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp (LinearMap.mulLeft ℂ (Λ * X))
  have hlim := twistedTransferIter_phase_adjusted_tendsto
    A hIrr hPrim Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital u V μ hV hμ hInter Y
  have hΦ : Tendsto (fun N : ℕ => Φ ((μ ^ N)⁻¹ • twistedTransferIter A u N Y)) atTop
      (nhds (Φ (Matrix.trace (Λ * Vᴴ * Y) • V))) :=
    ((LinearMap.toContinuousLinearMap Φ).continuous.tendsto _).comp hlim
  simp only [map_smul, Φ, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
    LinearMap.mulLeft_apply, smul_eq_mul] at hΦ
  simpa only [stringOrderBoundaryParam, norm_mul, norm_inv, norm_pow, hμ,
    one_pow, inv_one, one_mul] using hΦ.norm

/-- For a fixed virtual pair `(X, Y)` under `IsPureCanonical` and unitary `u`,
a uniform positive lower bound implies convergence of the modulus to a positive
limit for that same pair `(X, Y)`. -/
theorem IsPureCanonical.virtualBoundary_pos_limit_of_uniform_lower_bound
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1)
    {X Y : Mat} {c : ℝ} (hc : 0 < c)
    (hBound : ∀ N : ℕ, c ≤ ‖stringOrderBoundaryParam A u Λ X Y N‖) :
    ∃ s : ℝ, 0 < s ∧
      Tendsto (fun N : ℕ => ‖stringOrderBoundaryParam A u Λ X Y N‖) atTop (nhds s) := by
  have := h.neZero
  have hSpect := pureCanonical_twistedTransfer_spectral_lemma
    A Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu
  have hRad : spectralRadius ℂ
      (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) = 1 := by
    apply le_antisymm hSpect.1
    by_contra hlt
    have hzero := (stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one
      A u Λ X Y (lt_of_not_ge hlt)).norm
    have hle : c ≤ 0 := by
      simpa only [norm_zero] using ge_of_tendsto' hzero hBound
    linarith
  obtain ⟨V, μ, hV, _, hμ, _, hInter⟩ := hSpect.2.1.mp hRad
  have hlim := h.virtualBoundary_norm_tendsto hV hμ hInter X Y
  exact ⟨_, lt_of_lt_of_le hc (ge_of_tendsto' hlim hBound), hlim⟩

/-- Under `IsPureCanonical` and a unitary twist, existential virtual-boundary
uniform nondecay (`HasStringOrder`), existential positive limit, and
existential nondecay to zero are all equivalent.
Resolves the limit-versus-lower-bound discrepancy in
`docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`, Section 3. -/
theorem IsPureCanonical.virtualBoundary_nondecay_tfae
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    List.TFAE [
      HasStringOrder A u Λ,
      ∃ (X Y : Mat) (s : ℝ), 0 < s ∧
        Tendsto (fun N : ℕ => ‖stringOrderBoundaryParam A u Λ X Y N‖) atTop (nhds s),
      ∃ X Y : Mat,
        ¬ Tendsto (fun N : ℕ => stringOrderBoundaryParam A u Λ X Y N) atTop (nhds 0)
    ] := by
  have := h.neZero
  have hSpect := pureCanonical_twistedTransfer_spectral_lemma
    A Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu
  tfae_have 1 → 2 := fun ⟨X, Y, c, hc, hBound⟩ =>
    let ⟨s, hs, hlim⟩ := h.virtualBoundary_pos_limit_of_uniform_lower_bound hu hc hBound
    ⟨X, Y, s, hs, hlim⟩
  tfae_have 2 → 3 := fun ⟨X, Y, s, hs, hlim⟩ =>
    ⟨X, Y, fun hzero => hs.ne'
      (by simpa only [norm_zero] using tendsto_nhds_unique hlim hzero.norm)⟩
  tfae_have 3 → 1 := fun ⟨X, Y, hnot0⟩ => by
    have hRad : spectralRadius ℂ
        (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) = 1 := by
      apply le_antisymm hSpect.1
      by_contra hlt
      exact hnot0 (stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one
        A u Λ X Y (lt_of_not_ge hlt))
    exact hasStringOrder_of_localSymmetry A u Λ h.trace_eq_one h.unital (hSpect.2.1.mp hRad)
  tfae_finish

end FiniteSupportBridges

/-! ### Six-way fixed-twist equivalence under `IsPureCanonical` -/

section FixedTwistEquivalence

/-- Under `IsPureCanonical`, unit twisted spectral radius is equivalent to
existence of a nonzero peripheral eigenmatrix of `ℰ_u`, and to existence of
a unitary peripheral eigenmatrix (lifting `localSymmetry_iff_spectralRadius_one`
off one-site injectivity). Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem IsPureCanonical.twistedTransfer_spectralRadius_eq_one_iff_exists_peripheral_eigen
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    spectralRadius ℂ
        (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) = 1 ↔
      ∃ (V : Mat) (μ : ℂ),
        V ≠ 0 ∧ ‖μ‖ = 1 ∧ twistedTransferMap A u V = μ • V := by
  have := h.neZero
  have hSpect := pureCanonical_twistedTransfer_spectral_lemma
    A Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu
  constructor
  · intro hRad
    obtain ⟨V, μ, hV, _, hμ, _, hInter⟩ := hSpect.2.1.mp hRad
    have hVne : V ≠ 0 := by
      intro hV0
      rw [hV0, zero_mul] at hV
      exact zero_ne_one hV
    exact ⟨V, μ, hVne, hμ,
      twistedTransfer_eigen_of_virtualUnitary A u V μ h.unital hV hInter⟩
  · rintro ⟨V, μ, hVne, hμ, hEig⟩
    apply le_antisymm hSpect.1
    have hEig' : Module.End.HasEigenvalue (twistedTransferMap A u) μ :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hEig, hVne⟩
    have hspec : μ ∈ spectrum ℂ
        (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) := by
      rw [AlgEquiv.spectrum_eq]
      exact hEig'.mem_spectrum
    have hμnn : ‖μ‖₊ = 1 :=
      NNReal.coe_injective (by simpa only [coe_nnNorm, NNReal.coe_one] using hμ)
    rw [spectralRadius_eq_of_unital]
    simpa only [eNorm_eq_nnNorm, hμnn, ENNReal.coe_one] using
      (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ
        (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u))) =>
          ‖z‖ₑ) μ hspec)

/-- **Six-way fixed-twist equivalence under `IsPureCanonical`:** for a pure
canonical finitely correlated state and a fixed physical unitary `u` (with no
one-site injectivity assumption), the following six conditions are equivalent:
1. Virtual-boundary nondecay (`HasStringOrder A u Λ`);
2. `D²`-site Hermitian-product physical string order;
3. Arbitrary finite-support physical string order;
4. Virtual local covariance with boundary invariance (`IsLocalSymmetry A u Λ`);
5. Twisted transfer spectral radius `ρ(ℰ_u) = 1`;
6. Stationary block-density invariance `u^{⊗N} ϱ_N (u†)^{⊗N} = ϱ_N` for all `N`.

Source: arXiv:0802.0447, Lemma 1, Theorem 1 (lines 278–291), and Theorem 2
(lines 297–323). -/
theorem IsPureCanonical.stringOrder_tfae
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    List.TFAE [
      HasStringOrder A u Λ,
      HasPhysicalHermitianProductStringOrder A Λ u,
      HasFiniteSupportPhysicalStringOrder A Λ u,
      IsLocalSymmetry A u Λ,
      spectralRadius ℂ
        (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) = 1,
      ∀ N, (Matrix.piKronecker fun _ : Fin N ↦ u) * stationaryBlockDensity A Λ N *
        (Matrix.piKronecker fun _ : Fin N ↦ u)ᴴ =
        stationaryBlockDensity A Λ N
    ] := by
  have := h.neZero
  have hSpect := pureCanonical_twistedTransfer_spectral_lemma
    A Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu
  tfae_have 5 → 2 := fun hRad =>
    pureCanonical_exists_isHermitian_physicalStringProductOrder
      A Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu hRad
  tfae_have 2 → 3 := fun ⟨x, y, _, _, s, hs, hlim⟩ =>
    ⟨D ^ 2, D ^ 2, Matrix.piKronecker x, Matrix.piKronecker y, s, hs, hlim⟩
  tfae_have 3 → 5 := fun ⟨p, q, x, y, s, hs, hlim⟩ => by
    apply le_antisymm hSpect.1
    by_contra hlt
    have hzero := (physicalBlockStringOrderParam_tendsto_zero_of_spectralRadius_lt_one
      A Λ x y u (lt_of_not_ge hlt)).norm
    exact hs.ne' (by simpa only [norm_zero] using tendsto_nhds_unique hlim hzero)
  tfae_have 5 ↔ 4 := hSpect.2.1
  tfae_have 4 → 1 := hasStringOrder_of_localSymmetry A u Λ h.trace_eq_one h.unital
  tfae_have 1 → 5 := fun hSO => by
    obtain ⟨X, Y, hnot0⟩ := not_tendsto_zero_of_hasStringOrder A u Λ hSO
    apply le_antisymm hSpect.1
    by_contra hlt
    exact hnot0 (stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one
      A u Λ X Y (lt_of_not_ge hlt))
  tfae_have 6 ↔ 5 := stationaryBlockDensity_invariant_iff_spectralRadius_eq_one
    A Λ h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu
  tfae_finish

/-- Virtual-boundary nondecay is equivalent to virtual local covariance under
`IsPureCanonical`, lifting `stringOrder_iff_localSymmetry` off one-site
injectivity. Source: arXiv:0802.0447, Lemma 1. -/
theorem IsPureCanonical.stringOrder_iff_localSymmetry
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    HasStringOrder A u Λ ↔ IsLocalSymmetry A u Λ :=
  (h.stringOrder_tfae hu).out 1 4

/-- Virtual-boundary nondecay is equivalent to `D²`-site Hermitian-product
physical string order under `IsPureCanonical`.
Source: arXiv:0802.0447, lines 112–122 and 278–291. -/
theorem IsPureCanonical.stringOrder_iff_physicalHermitianProductStringOrder
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    HasStringOrder A u Λ ↔ HasPhysicalHermitianProductStringOrder A Λ u :=
  (h.stringOrder_tfae hu).out 1 2

/-- Virtual-boundary nondecay is equivalent to arbitrary finite-support
physical string order under `IsPureCanonical`.
Source: arXiv:0802.0447, lines 112–122 and 278–291. -/
theorem IsPureCanonical.stringOrder_iff_finiteSupportPhysicalStringOrder
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    HasStringOrder A u Λ ↔ HasFiniteSupportPhysicalStringOrder A Λ u :=
  (h.stringOrder_tfae hu).out 1 3

/-- Virtual-boundary nondecay is equivalent to Theorem 2 stationary
block-density invariance under `IsPureCanonical`.
Source: arXiv:0802.0447, Theorem 2, lines 297–323. -/
theorem IsPureCanonical.stringOrder_iff_stationaryBlockDensity_invariant
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    HasStringOrder A u Λ ↔
      ∀ N, (Matrix.piKronecker fun _ : Fin N ↦ u) * stationaryBlockDensity A Λ N *
        (Matrix.piKronecker fun _ : Fin N ↦ u)ᴴ =
        stationaryBlockDensity A Λ N :=
  (h.stringOrder_tfae hu).out 1 6

/-- Under `IsPureCanonical`, virtual local covariance is equivalent to existence
of a unitary peripheral eigenmatrix of `ℰ_u`, lifting
`localSymmetry_iff_spectralRadius_one` off one-site injectivity.
Source: arXiv:0802.0447, Lemma 1. -/
theorem IsPureCanonical.localSymmetry_iff_exists_unitary_peripheral_eigen
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1) :
    IsLocalSymmetry A u Λ ↔
      ∃ V : Mat, V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
        ∃ μ : ℂ, ‖μ‖ = 1 ∧ twistedTransferMap A u V = μ • V := by
  have := h.neZero
  constructor
  · rintro ⟨V, μ, hV, hV', hμ, _, hInter⟩
    exact ⟨V, hV, hV', μ, hμ,
      twistedTransfer_eigen_of_virtualUnitary A u V μ h.unital hV hInter⟩
  · rintro ⟨V, hV, _, μ, hμ, hEig⟩
    have hVne : V ≠ 0 := by
      intro hV0
      rw [hV0, zero_mul] at hV
      exact zero_ne_one hV
    exact ((h.stringOrder_tfae hu).out 4 5).mpr
      ((h.twistedTransfer_spectralRadius_eq_one_iff_exists_peripheral_eigen hu).mpr
        ⟨V, μ, hVne, hμ, hEig⟩)

end FixedTwistEquivalence

/-! ### Existential projective `D²`-site Theorem 1 -/

section ProjectiveBlockTheorem1

/-- **Existential projective `D²`-site Theorem 1 and equivalence with Theorem 2:**
under `IsPureCanonical`, quantifying over nonscalar physical unitaries
`u ∉ ℂ·I` (explicit projective convention), the following six conditions are
equivalent without the one-site letter-trace hypothesis `tr(V Λ A_n A_m†) ≠ 0`
and without one-site injectivity:
1. `D²`-site Hermitian-product physical string order for some nonscalar unitary `u`;
2. Arbitrary finite-support physical string order for some nonscalar unitary `u`;
3. Virtual-boundary nondecay (`HasStringOrder A u Λ`) for some nonscalar unitary `u`;
4. A nonzero fixed matrix `ℰ_u(V) = V` for some nonscalar unitary `u`;
5. A nonzero unit-modulus eigenmatrix `ℰ_u(V) = μ V` for some nonscalar unitary `u`;
6. Stationary block-density invariance `u^{⊗N} ϱ_N (u†)^{⊗N} = ϱ_N` for all `N`
   and some nonscalar unitary `u`.

**Local fix (projective nontriviality):** `u ∉ ℂ·I` replaces the printed
`u ≠ I` of arXiv:0802.0447, display `SOP` and Theorem 1, which is refuted on
scalar twists in `docs/paper-gaps/pgwsvc08_string_order_scalar_phase.tex`.
Source: arXiv:0802.0447, Theorem 1, lines 278–296, and Theorem 2, lines 297–323. -/
theorem IsPureCanonical.projectiveBlockStringOrder_tfae
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ) :
    List.TFAE [
      ∃ u : Matrix (Fin d) (Fin d) ℂ,
        u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧
          HasPhysicalHermitianProductStringOrder A Λ u,
      ∃ u : Matrix (Fin d) (Fin d) ℂ,
        u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧
          HasFiniteSupportPhysicalStringOrder A Λ u,
      ∃ u : Matrix (Fin d) (Fin d) ℂ,
        u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧ HasStringOrder A u Λ,
      ∃ (u : Matrix (Fin d) (Fin d) ℂ) (V : Mat),
        u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧ V ≠ 0 ∧ twistedTransferMap A u V = V,
      ∃ (u : Matrix (Fin d) (Fin d) ℂ) (V : Mat) (μ : ℂ),
        u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧ V ≠ 0 ∧ ‖μ‖ = 1 ∧
          twistedTransferMap A u V = μ • V,
      ∃ u : Matrix (Fin d) (Fin d) ℂ,
        u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧
          ∀ N, (Matrix.piKronecker fun _ : Fin N ↦ u) * stationaryBlockDensity A Λ N *
        (Matrix.piKronecker fun _ : Fin N ↦ u)ᴴ =
            stationaryBlockDensity A Λ N
    ] := by
  tfae_have 1 ↔ 2 := exists_congr fun u => and_congr_right fun hu =>
    and_congr_right fun _ => (h.stringOrder_tfae hu).out 2 3
  tfae_have 1 ↔ 3 := exists_congr fun u => and_congr_right fun hu =>
    and_congr_right fun _ => (h.stringOrder_tfae hu).out 2 1
  tfae_have 1 ↔ 6 := exists_congr fun u => and_congr_right fun hu =>
    and_congr_right fun _ => (h.stringOrder_tfae hu).out 2 6
  tfae_have 1 ↔ 5 := by
    constructor
    · rintro ⟨u, hu, hnon, hSO⟩
      obtain ⟨V, μ, hV, hμ, hEig⟩ :=
        (h.twistedTransfer_spectralRadius_eq_one_iff_exists_peripheral_eigen hu).mp
          (((h.stringOrder_tfae hu).out 2 5).mp hSO)
      exact ⟨u, V, μ, hu, hnon, hV, hμ, hEig⟩
    · rintro ⟨u, V, μ, hu, hnon, hV, hμ, hEig⟩
      exact ⟨u, hu, hnon, ((h.stringOrder_tfae hu).out 2 5).mpr
        ((h.twistedTransfer_spectralRadius_eq_one_iff_exists_peripheral_eigen hu).mpr
          ⟨V, μ, hV, hμ, hEig⟩)⟩
  tfae_have 4 → 5 := fun ⟨u, V, hu, hnon, hV, hFix⟩ =>
    ⟨u, V, 1, hu, hnon, hV, norm_one, by simpa only [one_smul] using hFix⟩
  tfae_have 5 → 4 := fun ⟨u, V, μ, hu, hnon, hV, hμ, hEig⟩ => by
    have hμne : μ ≠ 0 := Complex.ne_zero_of_norm_eq_one hμ
    refine ⟨μ⁻¹ • u, V,
      phaseShiftedPhysicalUnitary_mul_conjTranspose u μ hu hμ, ?_, hV, ?_⟩
    · intro c hc
      apply hnon (μ * c)
      calc
        u = μ • (μ⁻¹ • u) := by simp [smul_smul, hμne]
        _ = (μ * c) • 1 := by rw [hc, smul_smul]
    · simp only [twistedTransferMap_smul_twist, LinearMap.smul_apply, hEig,
        smul_smul, inv_mul_cancel₀ hμne, one_smul]
  tfae_finish

/-- Direct projective `D²`-site Theorem 1 equivalence: nonscalar `D²`-site
Hermitian-product physical string order holds iff some nonscalar unitary twist
admits a nonzero fixed matrix `ℰ_u(V) = V`, dropping the one-site letter-trace
condition. Source: arXiv:0802.0447, Theorem 1 and lines 278–296. -/
theorem IsPureCanonical.exists_physicalHermitianProductStringOrder_iff_exists_fixed
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ) :
    (∃ u : Matrix (Fin d) (Fin d) ℂ,
      u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧
        HasPhysicalHermitianProductStringOrder A Λ u) ↔
    (∃ (u : Matrix (Fin d) (Fin d) ℂ) (V : Mat),
      u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧ V ≠ 0 ∧ twistedTransferMap A u V = V) :=
  h.projectiveBlockStringOrder_tfae.out 1 4

/-- Direct equivalence between existential projective `D²`-site physical
string order and existential projective local symmetry of all stationary
block densities. Source: arXiv:0802.0447, Theorems 1 and 2, lines 278–323. -/
theorem IsPureCanonical.exists_physicalHermitianProductStringOrder_iff_exists_density_invariant
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ) :
    (∃ u : Matrix (Fin d) (Fin d) ℂ,
      u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧
        HasPhysicalHermitianProductStringOrder A Λ u) ↔
    (∃ u : Matrix (Fin d) (Fin d) ℂ,
      u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧
        ∀ N, (Matrix.piKronecker fun _ : Fin N ↦ u) * stationaryBlockDensity A Λ N *
        (Matrix.piKronecker fun _ : Fin N ↦ u)ᴴ =
          stationaryBlockDensity A Λ N) :=
  h.projectiveBlockStringOrder_tfae.out 1 6

end ProjectiveBlockTheorem1

/-! ### On-site symmetry universality without one-site injectivity -/

section OnSiteSymmetryUniversality

/-- Acting on a periodic matrix product vector by the sitewise Kronecker power
`u^{⊗L}` equals the periodic vector of the physically rotated tensor. -/
private lemma toEuclideanLin_piKronecker_mpvState (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) :
    Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin L => u) (mpvState A L) =
      mpvState (rotatePhysical u A) L := by
  ext σ
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.piKronecker_apply, mpvState_apply, mpv_rotatePhysical]

/-- Under `IsPureCanonical`, if a unitary twist leaves the periodic matrix
product vectors invariant up to unit-modulus phases on an eventual tail of
chain lengths, then the twisted transfer map has spectral radius one.
No one-site injectivity is required. Source: arXiv:0802.0447, Lemma 1 and `RL`. -/
theorem IsPureCanonical.spectralRadius_eq_one_of_eventually_mpv_rotatePhysical_eq_smul
    {A : MPSTensor d D} {Λ : Mat} (h : IsPureCanonical A Λ)
    {u : Matrix (Fin d) (Fin d) ℂ} (hu : u * uᴴ = 1)
    (hSym : ∀ᶠ L : ℕ in atTop, ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ σ : Fin L → Fin d, mpv (rotatePhysical u A) σ = c * mpv A σ) :
    spectralRadius ℂ
      (Module.End.toContinuousLinearMap Mat (twistedTransferMap A u)) = 1 := by
  have := h.neZero
  rcases pureCanonical_mpvExpectation_fullRing_dichotomy A Λ
      h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral u hu with
    ⟨hEq, _⟩ | ⟨_, hZero⟩
  · exact hEq
  · exfalso
    have hOne : Tendsto (fun L : ℕ =>
        ‖mpvExpectation A L (Matrix.piKronecker fun _ : Fin L => u)‖)
        atTop (nhds (1 : ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [pureCanonical_eventually_mpvState_ne_zero A Λ
        h.posDef h.trace_eq_one h.adjoint_fixed h.unital h.simple_peripheral, hSym] with L hL hLsym
      obtain ⟨c, hc, hmpv⟩ := hLsym
      have hvec : mpvState (rotatePhysical u A) L = c • mpvState A L := by
        ext σ
        simpa only [mpvState_apply, PiLp.smul_apply, smul_eq_mul] using hmpv σ
      have hden : ⟪mpvState A L, mpvState A L⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hL
      have hexp : mpvExpectation A L (Matrix.piKronecker fun _ : Fin L => u) = c := by
        rw [mpvExpectation_eq_div, toEuclideanLin_piKronecker_mpvState, hvec,
          inner_smul_right, mul_div_cancel_right₀ _ hden]
      rw [hexp, hc]
    exact one_ne_zero (by simpa only [norm_zero] using tendsto_nhds_unique hOne hZero.norm)

/-- For a pure canonical MPS with a unitary on-site symmetry representation,
`HasStringOrder` (and hence all six fixed-twist conditions of
`IsPureCanonical.stringOrder_tfae`) holds for every element of the symmetry
monoid, lifting `hasStringOrder_of_symmetric_injective` off one-site
injectivity. -/
theorem hasStringOrder_of_symmetric_pureCanonical
    {G : Type*} [Monoid G] (A : MPSTensor d D) (Λ : Mat)
    (hPure : IsPureCanonical A Λ)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U)
    (hUnitary : ∀ g : G, U g * (U g)ᴴ = 1) (g : G) :
    HasStringOrder A (U g) Λ := by
  have hRad : spectralRadius ℂ
      (Module.End.toContinuousLinearMap Mat (twistedTransferMap A (U g))) = 1 :=
    hPure.spectralRadius_eq_one_of_eventually_mpv_rotatePhysical_eq_smul (hUnitary g) <|
      Eventually.of_forall fun L => ⟨1, norm_one, fun σ => by
        change mpv (twistedTensor A U g) σ = 1 * mpv A σ
        rw [one_mul]
        exact (hSymm g L σ).symm⟩
  exact ((hPure.stringOrder_tfae (hUnitary g)).out 1 5).mpr hRad

/-- String-order existence agrees for any two pure canonical symmetric tensors
under the same unitary on-site representation (even with distinct bond
dimensions), lifting `hasStringOrder_iff_of_symmetric_injective` off one-site
injectivity. -/
theorem hasStringOrder_iff_of_symmetric_pureCanonical
    {G : Type*} [Monoid G] {D_A D_B : ℕ}
    (A : MPSTensor d D_A) (B : MPSTensor d D_B)
    (Λ_A : Matrix (Fin D_A) (Fin D_A) ℂ) (Λ_B : Matrix (Fin D_B) (Fin D_B) ℂ)
    (hPureA : IsPureCanonical A Λ_A) (hPureB : IsPureCanonical B Λ_B)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hUnitary : ∀ g : G, U g * (U g)ᴴ = 1)
    (hSymmA : IsOnSiteSymmetric A U) (hSymmB : IsOnSiteSymmetric B U) :
    ∀ g : G, HasStringOrder A (U g) Λ_A ↔ HasStringOrder B (U g) Λ_B := fun g =>
  iff_of_true
    (hasStringOrder_of_symmetric_pureCanonical A Λ_A hPureA U hSymmA hUnitary g)
    (hasStringOrder_of_symmetric_pureCanonical B Λ_B hPureB U hSymmB hUnitary g)

/-- Normal-tensor specialization of `hasStringOrder_of_symmetric_pureCanonical`,
directly lifting `hasStringOrder_of_symmetric_injective` from `Kraus.IsInjective`
to `Kraus.IsNormal`. -/
theorem hasStringOrder_of_symmetric_normal
    {G : Type*} [Monoid G] (A : MPSTensor d D) (hA : Kraus.IsNormal A)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetric A U)
    (hUnitary : ∀ g : G, U g * (U g)ᴴ = 1) (g : G)
    (Λ : Mat) (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (hNorm : Kraus.mapLM A 1 = 1) :
    HasStringOrder A (U g) Λ :=
  hasStringOrder_of_symmetric_pureCanonical A Λ
    (IsPureCanonical.of_isNormal A Λ hΛpos hΛtr hΛfix hNorm hA) U hSymm hUnitary g

/-- Normal-tensor specialization of `hasStringOrder_iff_of_symmetric_pureCanonical`,
directly lifting `hasStringOrder_iff_of_symmetric_injective` from
`Kraus.IsInjective` to `Kraus.IsNormal`. -/
theorem hasStringOrder_iff_of_symmetric_normal
    {G : Type*} [Monoid G] {D_A D_B : ℕ}
    (A : MPSTensor d D_A) (B : MPSTensor d D_B)
    (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B)
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hUnitary : ∀ g : G, U g * (U g)ᴴ = 1)
    (hSymmA : IsOnSiteSymmetric A U) (hSymmB : IsOnSiteSymmetric B U)
    (Λ_A : Matrix (Fin D_A) (Fin D_A) ℂ) (Λ_B : Matrix (Fin D_B) (Fin D_B) ℂ)
    (hΛApos : Λ_A.PosDef) (hΛBpos : Λ_B.PosDef)
    (hΛAtr : Matrix.trace Λ_A = 1) (hΛBtr : Matrix.trace Λ_B = 1)
    (hΛAfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ_A = Λ_A)
    (hΛBfix : Kraus.mapLM (fun i => (B i)ᴴ) Λ_B = Λ_B)
    (hNormA : Kraus.mapLM A 1 = 1) (hNormB : Kraus.mapLM B 1 = 1) :
    ∀ g : G, HasStringOrder A (U g) Λ_A ↔ HasStringOrder B (U g) Λ_B :=
  hasStringOrder_iff_of_symmetric_pureCanonical A B Λ_A Λ_B
    (IsPureCanonical.of_isNormal A Λ_A hΛApos hΛAtr hΛAfix hNormA hA)
    (IsPureCanonical.of_isNormal B Λ_B hΛBpos hΛBtr hΛBfix hNormB hB)
    U hUnitary hSymmA hSymmB

end OnSiteSymmetryUniversality

end MPSTensor
