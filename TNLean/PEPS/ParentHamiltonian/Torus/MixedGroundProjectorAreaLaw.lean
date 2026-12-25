/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import QICLean.Entropy.Renyi.VonNeumannBound
public import TNLean.PEPS.Graph.Plaquette.TwoPlaquetteGeometry
public import TNLean.PEPS.Injectivity.TorusSector.RegularTorusCut
public import TNLean.PEPS.ParentHamiltonian.Region.RegionReducedDensity
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
import QICLean.Entropy.StrongSubadditivity.UnnormalizedStrongSubadditivity
import TNLean.PEPS.ParentHamiltonian.Regular.RegionEntanglementBound
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace
import TNLean.PEPS.ParentHamiltonian.Torus.TorusSectorSupport
import QICLean.Analysis.Norm.MatrixOperatorSpace
import QICLean.Channel.Schmidt.MaximalOverlap
import TNLean.PEPS.Injectivity.TorusSector.TorusIncidentGInjectivity
import TNLean.PEPS.ParentHamiltonian.Regular.RegularRegionSupport
import TNLean.PEPS.ParentHamiltonian.Torus.RegularTorusRectangleEntropyBound
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Support.InverseSandwich
import QICLean.Analysis.Support.ProjectionOrder
import QICLean.Channel.Twirl.ComplementaryWeylTwirl
import QICLean.Analysis.Subspace.FamilyImage

/-!
# Mixed ground-projector area laws and exact Gram-inverse projector

Mixed-state correlation bounds for the maximally mixed ground-space projector
`ρ = P_S / dim S` of finite-graph PEPS spanning families and regular G-injective
torus parent Hamiltonians, plus the exact Gram-inverse identity
`P_S = V (Vᴴ V)⁻¹ Vᴴ` and outer-product expansion for linearly independent bases.

**Scope restriction (regular native interior rectangles):** The degeneracy-free
torus parent-projector theorem assumes both torus periods are at least three, the
left regular representation, and a positive strict interior rectangle; see
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.

Source: `docs/formalization/g-injective-mixed-projector-area-law.md`,
SCP10 (arXiv:1001.3807, Theorems 5.5, 5.7, 5.9, Corollary 6.10), and
CPSV21 (arXiv:2011.12127, Section II.A.3).
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace TNLean.PEPS

/-! ## Fixed-marginal max-information and mutual information -/

section BipartiteInformation

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Fixed-marginal max-information in bits: infimum of `log₂ (Re tr Y_B)` over
positive semidefinite `Y_B` with `ρ ≤ ρ_A ⊗ Y_B`. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
noncomputable def fixedMarginalMaxInformation (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf {t : ℝ | ∃ Y : Matrix β β ℂ,
    Y.PosSemidef ∧ ρ ≤ Matrix.partialTraceRight ρ ⊗ₖ Y ∧ t = Real.logb 2 Y.trace.re}

/-- Quantum mutual information `I(A:B) = S(ρ_A) + S(ρ_B) - S(ρ_AB)` in nats on
arbitrary finite product bases. Source: Wolf, Chapter 8. -/
noncomputable def bipartiteMutualInformation [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  vonNeumannEntropy (Matrix.partialTraceRight ρ) (Matrix.partialTraceRight_isHermitian hρ) +
    vonNeumannEntropy (Matrix.partialTraceLeft ρ) (Matrix.partialTraceLeft_isHermitian hρ) -
    vonNeumannEntropy ρ hρ

private theorem posSemidef_le_one_kronecker_smul_partialTraceLeft
    {s : ℕ} [NeZero s] {γ : Type*} [Finite γ]
    {X : Matrix (Fin s × γ) (Fin s × γ) ℂ} (hX : X.PosSemidef) :
    X ≤ (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ ((s : ℂ) • Matrix.partialTraceLeft X) := by
  classical
  have := Fintype.ofFinite γ
  let e : Fin s ≃ ZMod s := (ZMod.finEquiv s).toEquiv
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  let Xs : Matrix (γ × Fin s) (γ × Fin s) ℂ := X.submatrix Prod.swap Prod.swap
  have hXs : Xs.PosSemidef := hX.submatrix Prod.swap
  let term (a b : ZMod s) := ((1 : Matrix γ γ ℂ) ⊗ₖ Matrix.reindexedWeyl e ζ a b) * Xs *
    ((1 : Matrix γ γ ℂ) ⊗ₖ Matrix.reindexedWeyl e ζ a b)ᴴ
  have htwirl : ∑ a : ZMod s, ∑ b : ZMod s, term a b =
      ((s : ℂ) • Matrix.partialTraceRight Xs) ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ) := by
    have h := congrArg (((s : ℂ) ^ 2) • ·) (Matrix.sum_kronecker_one_reindexedWeyl_conj e
      (Complex.isPrimitiveRoot_exp s (NeZero.ne s)) Xs)
    have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_smul] at h
    refine h.trans ?_
    rw [Matrix.kronecker_smul, smul_smul, Matrix.smul_kronecker]; congr 2; field_simp [hs]
  have hle_swap : Xs ≤ ((s : ℂ) • Matrix.partialTraceRight Xs) ⊗ₖ
      (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [Matrix.le_iff, ← htwirl, show (∑ a : ZMod s, ∑ b : ZMod s, term a b) - Xs =
        (∑ b ∈ Finset.univ.erase (0 : ZMod s), term 0 b) +
          ∑ a ∈ Finset.univ.erase (0 : ZMod s), ∑ b : ZMod s, term a b by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod s)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod s)), show term 0 0 = Xs by
          simp [term, show Matrix.reindexedWeyl e ζ 0 0 = 1 by
            ext i j; simp [Matrix.reindexedWeyl, Matrix.weyl, Matrix.one_apply,
              e.injective.eq_iff]]]; abel]
    exact (Matrix.posSemidef_sum _ fun _ _ => hXs.mul_mul_conjTranspose_same _).add
      (Matrix.posSemidef_sum _ fun _ _ =>
        Matrix.posSemidef_sum _ fun _ _ => hXs.mul_mul_conjTranspose_same _)
  rw [Matrix.le_iff] at hle_swap ⊢
  convert hle_swap.submatrix Prod.swap using 1; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Xs, show Matrix.partialTraceRight Xs = Matrix.partialTraceLeft X from rfl,
    Matrix.kroneckerMap_apply, mul_comm]

omit [Fintype α] in
/-- **Weyl-twirl operator domination.** Every PSD bipartite matrix `ρ` with left
marginal rank `s` satisfies `ρ ≤ ρ_A ⊗ Y_B` for some PSD `Y_B` with `tr Y_B = s^2`.
Source: `docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem exists_posSemidef_le_partialTraceRight_kronecker [Finite α]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : ρ.PosSemidef) :
    ∃ Y : Matrix β β ℂ, Y.PosSemidef ∧ ρ ≤ Matrix.partialTraceRight ρ ⊗ₖ Y ∧
      Y.trace = ((Matrix.partialTraceRight ρ).rank : ℂ) ^ 2 := by
  classical
  have := Fintype.ofFinite α
  let ρA := Matrix.partialTraceRight ρ
  let hA : ρA.PosSemidef := hρ.partialTraceRight
  by_cases hs : ρA.rank = 0
  · have hρA0 : ρA = 0 := Matrix.toLin'.injective <| by
      simpa [Matrix.toLin'_apply'] using LinearMap.range_eq_bot.mp
        (Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin ρA).trans hs))
    have hρ0 : ρ = 0 := hρ.trace_eq_zero_iff.mp <| by
      rw [← Matrix.trace_partialTraceRight, show Matrix.partialTraceRight ρ = ρA from rfl,
        hρA0, Matrix.trace_zero]
    exact ⟨0, Matrix.PosSemidef.zero, by rw [hρ0, Matrix.kronecker_zero],
      by rw [Matrix.trace_zero, show (Matrix.partialTraceRight ρ).rank = 0 from hs]; simp⟩
  · let : NeZero ρA.rank := ⟨hs⟩
    let P := hA.isHermitian.supportProj
    let K := hA.supportInvSqrt
    obtain ⟨k, V, hV, hVV⟩ :=
      hA.isHermitian.isStarProjection_supportProj.exists_matrix_range_isometry
    have hk : k = ρA.rank := Nat.cast_injective <| by
      simpa [hV] using (Matrix.trace_mul_comm Vᴴ V).trans
        (by rw [hVV, hA.isHermitian.supportProj_trace])
    subst hk
    let Iβ : Matrix β β ℂ := 1
    let K1 : Matrix (α × β) (α × β) ℂ := K ⊗ₖ Iβ
    let X : Matrix (α × β) (α × β) ℂ := K1 * ρ * K1
    let V1 : Matrix (α × β) (Fin ρA.rank × β) ℂ := V ⊗ₖ Iβ
    let Xc : Matrix (Fin ρA.rank × β) (Fin ρA.rank × β) ℂ := V1ᴴ * X * V1
    have hXc : Xc.PosSemidef := (by
      simpa only [X, show K1ᴴ = K1 by simp [K1, K, Iβ, Matrix.conjTranspose_kronecker,
        hA.supportInvSqrt_isHermitian.eq]] using
        hρ.mul_mul_conjTranspose_same K1 : X.PosSemidef).conjTranspose_mul_mul_same V1
    have hXc_le := posSemidef_le_one_kronecker_smul_partialTraceLeft hXc
    let Y : Matrix β β ℂ := (ρA.rank : ℂ) • Matrix.partialTraceLeft Xc
    have hV1V1 : V1 * V1ᴴ = P ⊗ₖ Iβ := by
      simp [V1, P, Iβ, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVV]
    have hPX : (P ⊗ₖ Iβ) * X = X := by
      simp only [X, K1, Iβ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        show P * K = K from hA.supportProj_mul_supportInvSqrt]
    have htrY : Y.trace = (ρA.rank : ℂ) ^ 2 := by
      have hptr : Matrix.partialTraceRight X = P := by
        have h := Matrix.partialTraceRight_kronecker_conj_of_right_isometry K Iβ (by simp [Iβ]) ρ
        rw [Matrix.conjTranspose_kronecker, show Iβᴴ = Iβ by simp [Iβ],
          hA.supportInvSqrt_isHermitian.eq] at h
        exact h.trans hA.supportInvSqrt_mul_self_mul_supportInvSqrt
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_partialTraceLeft,
        show Xc.trace = X.trace by rw [show Xc.trace = ((V1 * V1ᴴ) * X).trace by
          rw [← Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc], hV1V1, hPX],
        ← Matrix.trace_partialTraceRight, hptr, hA.isHermitian.supportProj_trace, sq]
    let Q := hA.isHermitian.cfc Real.sqrt
    let Q1 : Matrix (α × β) (α × β) ℂ := Q ⊗ₖ Iβ
    let W : Matrix (α × β) (Fin ρA.rank × β) ℂ := Q1 * V1
    have hW_adj : Wᴴ = V1ᴴ * Q1 := by
      rw [Matrix.conjTranspose_mul]
      simp [Q1, Q, Iβ, Matrix.conjTranspose_kronecker, hA.cfc_sqrt_isHermitian.eq]
    have hle : ρ ≤ ρA ⊗ₖ Y := by
      rw [Matrix.le_iff] at hXc_le ⊢
      let I_s : Matrix (Fin ρA.rank) (Fin ρA.rank) ℂ := 1
      have h : (W * (I_s ⊗ₖ Y - Xc) * Wᴴ).PosSemidef := hXc_le.mul_mul_conjTranspose_same W
      have hW_Xc : W * Xc * Wᴴ = ρ := calc
        W * Xc * Wᴴ = Q1 * ((V1 * V1ᴴ) * X * (V1 * V1ᴴ)) * Q1 := by
            rw [hW_adj]; simp only [W, Xc, Matrix.mul_assoc]
        _ = (Q1 * K1) * ρ * (K1 * Q1) := by
            rw [hV1V1, hPX, show X * (P ⊗ₖ Iβ) = X by
              simp only [X, K1, Iβ, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
                show K * P = K from hA.supportInvSqrt_mul_supportProj]]
            simp only [X, Matrix.mul_assoc]
        _ = (P ⊗ₖ Iβ) * ρ * (P ⊗ₖ Iβ) := by
            simp only [Q1, K1, Iβ, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              show Q * K = P from hA.cfc_sqrt_mul_supportInvSqrt,
              show K * Q = P from hA.supportInvSqrt_mul_cfc_sqrt]
        _ = ρ := by
            simpa only [P, Iβ, Matrix.leftKroneckerEmbed_apply] using
              (congrArg (· * (P ⊗ₖ Iβ)) hρ.leftKroneckerEmbed_supportProj_mul_self).trans
                hρ.mul_leftKroneckerEmbed_supportProj_self
      have hW_Y : W * (I_s ⊗ₖ Y) * Wᴴ = ρA ⊗ₖ Y := calc
        W * (I_s ⊗ₖ Y) * Wᴴ = Q1 * (V1 * (I_s ⊗ₖ Y) * V1ᴴ) * Q1 := by
            rw [hW_adj]; simp only [W, Matrix.mul_assoc]
        _ = (Q * P * Q) ⊗ₖ Y := by
            simp only [Q1, V1, I_s, P, Iβ, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.one_mul, hVV]
        _ = ρA ⊗ₖ Y := by
            rw [show Q * P = Q from hA.cfc_sqrt_mul_supportProj, hA.cfc_sqrt_mul_self]
      simpa only [Matrix.mul_sub, Matrix.sub_mul, hW_Y, hW_Xc] using h
    exact ⟨Y, hXc.partialTraceLeft.smul (Nat.cast_nonneg _), hle, htrY⟩

/-- **Fixed-marginal max-information bounds.** Any bipartite density matrix `ρ`
satisfies `0 ≤ I_max(A:B)_ρ ≤ 2 log₂ (rank ρ_A)` in bits. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem fixedMarginalMaxInformation_bounds
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ fixedMarginalMaxInformation ρ ∧
      fixedMarginalMaxInformation ρ ≤
        2 * Real.logb 2 ((Matrix.partialTraceRight ρ).rank : ℝ) := by
  have hlb : ∀ t ∈ {t : ℝ | ∃ Z : Matrix β β ℂ, Z.PosSemidef ∧
      ρ ≤ Matrix.partialTraceRight ρ ⊗ₖ Z ∧ t = Real.logb 2 Z.trace.re}, 0 ≤ t := by
    rintro _ ⟨Z, _, hle, rfl⟩
    have htr_nn := (Matrix.le_iff.mp hle).re_trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_kronecker, Matrix.trace_partialTraceRight, htr, one_mul,
      Complex.sub_re, Complex.one_re] at htr_nn
    exact Real.logb_nonneg one_lt_two (by linarith)
  obtain ⟨Y, hY, hle, htrY⟩ := exists_posSemidef_le_partialTraceRight_kronecker ρ hρ
  refine ⟨le_csInf ⟨_, Y, hY, hle, rfl⟩ hlb,
    (csInf_le ⟨0, hlb⟩ ⟨Y, hY, hle, rfl⟩).trans_eq ?_⟩
  rw [show Y.trace.re = ((Matrix.partialTraceRight ρ).rank : ℝ) ^ 2 by rw [htrY]; norm_cast,
    Real.logb_pow]; norm_num

/-- **Mutual-information bounds.** For any bipartite density matrix `ρ`,
`0 ≤ I(A:B)_ρ ≤ 2 S(ρ_A) ≤ 2 log (rank ρ_A)` in nats. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem bipartiteMutualInformation_bounds [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ bipartiteMutualInformation ρ hρ.isHermitian ∧
      bipartiteMutualInformation ρ hρ.isHermitian ≤
        2 * vonNeumannEntropy (Matrix.partialTraceRight ρ)
          (Matrix.partialTraceRight_isHermitian hρ.isHermitian) ∧
      bipartiteMutualInformation ρ hρ.isHermitian ≤
        2 * Real.log ((Matrix.partialTraceRight ρ).rank : ℝ) := by
  have hsub := Entropy.vonNeumannEntropy_add_negMulLog_le ρ hρ
  have htri := Entropy.vonNeumannEntropy_partialTraceLeft_add_negMulLog_le ρ hρ
  rw [htr, Complex.one_re, Real.negMulLog_one, add_zero] at hsub htri
  have hS := vonNeumannEntropy_le_log_rank hρ.partialTraceRight
    ((Matrix.trace_partialTraceRight ρ).trans htr)
  unfold bipartiteMutualInformation; exact ⟨by linarith, by linarith, by linarith⟩

end BipartiteInformation

/-! ## Normalized subspace projectors and finite-graph PEPS spanning families -/

section SubspaceProjectorSupport

/-- Normalized orthogonal projector `P_S / dim S` onto a coordinate subspace `S`.
Source: `docs/formalization/g-injective-mixed-projector-area-law.md`, Section 1. -/
noncomputable def normalizedSubspaceProjector
    {ι : Type*} [Fintype ι] (S : Submodule ℂ (ι → ℂ)) : Matrix ι ι ℂ :=
  ((Module.finrank ℂ S : ℂ)⁻¹) • Matrix.coordinateRangeProjector S

/-- Global physical operator in bipartite coordinates across `R : univ \ R`.
Source: arXiv:2011.12127, Section IV.C.1. -/
def regionCutMatrix {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (R : Finset V) (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) :
    Matrix (RegionPhysicalConfig (d := d) R × RegionPhysicalConfig (d := d) (Finset.univ \ R))
      (RegionPhysicalConfig (d := d) R × RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
  ρ.submatrix (regionConfigEquiv (d := d) R).symm (regionConfigEquiv (d := d) R).symm

private theorem range_smul_ne_zero {α : Type*} [Fintype α] (M : Matrix α α ℂ)
    {c : ℂ} (hc : c ≠ 0) : (Matrix.mulVecLin (c • M)).range = (Matrix.mulVecLin M).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; change (c • M) *ᵥ x ∈ (Matrix.mulVecLin M).range
    rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ c ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩; refine ⟨c⁻¹ • x, ?_⟩
    change (c • M) *ᵥ (c⁻¹ • x) = M *ᵥ x
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- For every nonzero coordinate subspace `S`, `P_S / dim S` is PSD of trace one
with range `S`. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 1. -/
theorem normalizedSubspaceProjector_properties {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (ι → ℂ)) (hS : S ≠ ⊥) :
    (normalizedSubspaceProjector S).PosSemidef ∧ (normalizedSubspaceProjector S).trace = 1 ∧
      (Matrix.mulVecLin (normalizedSubspaceProjector S)).range = S := by
  classical
  have hP := Matrix.coordinateRangeProjector_isStarProjection S
  have hP_psd := Matrix.nonneg_iff_posSemidef.mp hP.nonneg
  have hdim_ne : (Module.finrank ℂ S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hS)).ne'
  have htrP : (Matrix.coordinateRangeProjector S).trace = (Module.finrank ℂ S : ℂ) :=
    Complex.ext
      (by rw [← hP_psd.isHermitian.rank_eq_trace_re_of_idem hP.isIdempotentElem.eq,
        show (Matrix.coordinateRangeProjector S).rank = Module.finrank ℂ S from
          (Matrix.finrank_range_mulVecLin _).symm.trans
            (congrArg (fun M : Submodule ℂ (ι → ℂ) => Module.finrank ℂ M)
              (Matrix.range_coordinateRangeProjector S))]; simp)
      (by simp [(Complex.nonneg_iff.mp hP_psd.trace_nonneg).2])
  refine ⟨?_, ?_, ?_⟩
  · rw [show normalizedSubspaceProjector S =
      ((Module.finrank ℂ S : ℝ)⁻¹) • Matrix.coordinateRangeProjector S by
        ext i j; simp [normalizedSubspaceProjector]]
    exact hP_psd.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [normalizedSubspaceProjector, Matrix.trace_smul, smul_eq_mul, htrP,
      inv_mul_cancel₀ hdim_ne]
  · rw [normalizedSubspaceProjector, range_smul_ne_zero _ (inv_ne_zero hdim_ne),
      Matrix.range_coordinateRangeProjector]

private theorem range_sum_posSemidef {α κ : Type*} [Fintype α] [Fintype κ]
    (A : κ → Matrix α α ℂ) (hA : ∀ k, (A k).PosSemidef) :
    (Matrix.mulVecLin (∑ k, A k)).range = ⨆ k, (Matrix.mulVecLin (A k)).range := by
  classical
  let B := ∑ k, A k
  let hB : B.PosSemidef := Matrix.posSemidef_sum Finset.univ fun k _ => hA k
  refine le_antisymm ?_ (iSup_le fun k => ?_)
  · rintro _ ⟨x, rfl⟩; change (∑ k, A k) *ᵥ x ∈ _; rw [Matrix.sum_mulVec]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ⟨x, rfl⟩
  · have hle : A k ≤ B := Matrix.le_iff.mpr <| by
      rw [show B - A k = ∑ j ∈ Finset.univ.erase k, A j by
        rw [show B = A k + ∑ j ∈ Finset.univ.erase k, A j from
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm]; abel]
      exact Matrix.posSemidef_sum _ fun j _ => hA j
    obtain ⟨W, hW⟩ := hB.isHermitian.exists_supportProj_eq_mul
    rintro _ ⟨x, rfl⟩; refine ⟨(W * A k) *ᵥ x, ?_⟩
    change B *ᵥ ((W * A k) *ᵥ x) = A k *ᵥ x
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hW,
      show hB.isHermitian.supportProj * A k = A k from (hA k).supportProj_mul_eq_self_of_le hB hle]

private theorem range_partialTraceRight_vecMulVec_eq_schmidt {α β : Type*}
    [Fintype α] [Fintype β] (φ : α × β → ℂ) :
    (Matrix.mulVecLin (Matrix.partialTraceRight (Matrix.vecMulVec φ (star φ)))).range =
      (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix φ)).range := by
  classical
  rw [Matrix.partialTraceRight_vecMulVec_eq]
  exact Submodule.eq_of_le_of_finrank_eq
    (by rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _)
    (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
        exact Matrix.rank_self_mul_conjTranspose _)

private theorem range_schmidtCoeffMatrix_sum_le {α β κ : Type*} [Fintype β] [Fintype κ]
    (c : κ → ℂ) (ψ : κ → α × β → ℂ) :
    (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix (∑ i, c i • ψ i))).range ≤
      ⨆ i, (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix (ψ i))).range := by
  have hM : Matrix.schmidtCoeffMatrix (∑ i, c i • ψ i) =
      ∑ i, c i • Matrix.schmidtCoeffMatrix (ψ i) := by
    ext a b; simp [Matrix.schmidtCoeffMatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rintro _ ⟨x, rfl⟩; change Matrix.schmidtCoeffMatrix (∑ i, c i • ψ i) *ᵥ x ∈ _
  rw [hM, Matrix.sum_mulVec]
  exact Submodule.sum_mem _ fun i _ => by
    rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)

/-- For any bipartite subspace `S`, the reduced support of `P_S` is the
supremum of the cut-matrix ranges of all vectors in `S`. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem range_partialTraceRight_coordinateRangeProjector_eq_iSup_mem
    {α β : Type*} [Fintype α] [Fintype β] (S : Submodule ℂ (α × β → ℂ)) :
    (Matrix.mulVecLin (Matrix.partialTraceRight (Matrix.coordinateRangeProjector S))).range =
      ⨆ φ : S, (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix φ.val)).range := by
  classical
  obtain ⟨k, Z, hZ, hZZ⟩ :=
    (Matrix.coordinateRangeProjector_isStarProjection S).exists_matrix_range_isometry
  have hptr : Matrix.partialTraceRight (Matrix.coordinateRangeProjector S) =
      ∑ j : Fin k, Matrix.partialTraceRight
        (Matrix.vecMulVec (fun p => Z p j) (star (fun p => Z p j))) := by
    rw [← hZZ]; ext a₁ a₂
    simpa only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def] using
      Finset.sum_comm
  rw [hptr, range_sum_posSemidef _ fun j =>
    (Matrix.posSemidef_vecMulVec_self_star _).partialTraceRight]
  simp_rw [range_partialTraceRight_vecMulVec_eq_schmidt]
  refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun φ => ?_)
  · refine le_iSup (fun φ : S =>
        (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix φ.val)).range) ⟨fun p => Z p j, ?_⟩
    rw [← Matrix.coordinateRangeProjector_mulVec_eq_self_iff,
      show (fun p => Z p j) = Z *ᵥ Pi.single j 1 by
        ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply],
      Matrix.mulVec_mulVec, ← hZZ, Matrix.mul_assoc, hZ, Matrix.mul_one]
  · rw [show φ.val = ∑ j : Fin k, (Zᴴ *ᵥ φ.val) j • (fun p => Z p j) by
      have hfix : (Z * Zᴴ) *ᵥ φ.val = φ.val :=
        hZZ ▸ (Matrix.coordinateRangeProjector_mulVec_eq_self_iff S φ.val).mpr φ.property
      conv_lhs => rw [← hfix]
      rw [← Matrix.mulVec_mulVec]; ext p; simp [Matrix.mulVec, dotProduct, mul_comm]]
    exact range_schmidtCoeffMatrix_sum_le (Zᴴ *ᵥ φ.val) (fun j p => Z p j)

/-- For `S = span {ψ_i}`, the reduced support of `P_S` is `∑_i ran M_i`.
Source: `docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem range_partialTraceRight_coordinateRangeProjector_eq_iSup_span
    {α β κ : Type*} [Fintype α] [Fintype β] [Finite κ] (ψ : κ → α × β → ℂ) :
    (Matrix.mulVecLin (Matrix.partialTraceRight
      (Matrix.coordinateRangeProjector (Submodule.span ℂ (Set.range ψ))))).range =
      ⨆ i : κ, (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix (ψ i))).range := by
  classical
  have := Fintype.ofFinite κ
  rw [range_partialTraceRight_coordinateRangeProjector_eq_iSup_mem]
  refine le_antisymm (iSup_le fun φ => ?_) (iSup_le fun i => le_iSup
    (fun φ : Submodule.span ℂ (Set.range ψ) =>
      (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix φ.val)).range)
    ⟨ψ i, Submodule.subset_span ⟨i, rfl⟩⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp φ.property
  rw [← hc]; exact range_schmidtCoeffMatrix_sum_le c ψ

private theorem finrank_iSup_le_sum {E κ : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Fintype κ] (W : κ → Submodule ℂ E) :
    Module.finrank ℂ (⨆ i : κ, W i : Submodule ℂ E) ≤
      ∑ i : κ, Module.finrank ℂ (W i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup]
  suffices h : ∀ s : Finset κ,
      Module.finrank ℂ ↑(s.sup W) ≤ ∑ i ∈ s, Module.finrank ℂ (W i) from h _
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have := Submodule.finrank_sup_add_finrank_inf_eq (W a) (s.sup W); omega

private theorem range_partialTraceRight_regionCut_normalizedSubspaceProjector
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ} (R : Finset V)
    (S : Submodule ℂ ((V → Fin d) → ℂ)) (hS : S ≠ ⊥) :
    (Matrix.mulVecLin (Matrix.partialTraceRight
      (regionCutMatrix R (normalizedSubspaceProjector S)))).range =
      (Matrix.mulVecLin (Matrix.partialTraceRight
        (Matrix.coordinateRangeProjector (S.map (LinearEquiv.funCongrLeft ℂ ℂ
          (regionConfigEquiv (d := d) R).symm).toLinearMap)))).range := by
  classical
  let e := regionConfigEquiv (d := d) R
  let P := Matrix.coordinateRangeProjector S
  have hcutP : regionCutMatrix R P = Matrix.coordinateRangeProjector
      (S.map (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap) :=
    Matrix.eq_coordinateRangeProjector_of_range
      (by simpa only [regionCutMatrix, Matrix.reindex_apply] using
        Matrix.isStarProjection_reindex e P (Matrix.coordinateRangeProjector_isStarProjection S)) _
      (by rw [show regionCutMatrix R P = Matrix.reindex e e P from rfl, Matrix.mulVecLin_reindex,
        LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
        Matrix.range_coordinateRangeProjector])
  have hdim_ne : (Module.finrank ℂ S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hS)).ne'
  rw [show Matrix.partialTraceRight (regionCutMatrix R (normalizedSubspaceProjector S)) =
      ((Module.finrank ℂ S : ℂ)⁻¹) • Matrix.partialTraceRight (regionCutMatrix R P) by
      ext σ τ; simp [P, normalizedSubspaceProjector, regionCutMatrix,
        Matrix.partialTraceRight_apply, Finset.mul_sum],
    range_smul_ne_zero _ (inv_ne_zero hdim_ne), hcutP]

section FiniteGraphSpanningFamily

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- For a finite PEPS spanning family on any finite graph, the reduced support
of `P_S / dim S` on `R` equals the sum of the reduced-density ranges of the
spanning PEPS. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem range_partialTraceRight_regionCut_normalizedSubspaceProjector_eq_iSup
    {κ : Type*} [Finite κ] (A : κ → Tensor Γ d) (R : Finset V)
    (hS : Submodule.span ℂ (Set.range (fun i => stateCoeff (A i))) ≠ ⊥) :
    let S := Submodule.span ℂ (Set.range (fun i => stateCoeff (A i)))
    (Matrix.mulVecLin
      (Matrix.partialTraceRight (regionCutMatrix R (normalizedSubspaceProjector S)))).range =
      ⨆ i : κ, (Matrix.mulVecLin (regionReducedDensity (A i) R)).range := by
  intro S
  rw [range_partialTraceRight_regionCut_normalizedSubspaceProjector R S hS,
    show S.map (LinearEquiv.funCongrLeft ℂ ℂ (regionConfigEquiv (d := d) R).symm).toLinearMap =
      Submodule.span ℂ (Set.range
        (fun i => stateCoeff (A i) ∘ (regionConfigEquiv (d := d) R).symm)) by
      rw [show S = Submodule.span ℂ (Set.range (fun i => stateCoeff (A i))) from rfl,
        Submodule.map_span, ← Set.range_comp]; rfl,
    range_partialTraceRight_coordinateRangeProjector_eq_iSup_span]
  exact iSup_congr fun i => (range_regionReducedDensity_eq_cutRange (A i) R).symm

variable {κ : Type*} [Fintype κ]

private theorem finrank_iSup_regionReducedDensity_le
    (A : κ → Tensor Γ d) (D : Edge Γ → ℕ)
    (hD : ∀ i e, (A i).bondDim e ≤ D e) (R : Finset V) :
    Module.finrank ℂ (⨆ i : κ, (Matrix.mulVecLin (regionReducedDensity (A i) R)).range :
        Submodule ℂ _) ≤
      Fintype.card κ * ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, D e.val := by
  classical
  refine (finrank_iSup_le_sum _).trans <|
    (Finset.sum_le_sum fun i _ => ((Matrix.finrank_range_mulVecLin _).trans_le
      (rank_regionReducedDensity_le_boundary (A i) R)).trans
      (Finset.prod_le_prod fun e _ => hD i e.val)).trans_eq (by simp [Finset.sum_const])

/-- For a PEPS spanning family with bond dimensions `≤ D`, the reduced density
of `P_S / dim S` on `R` has rank at most `|κ| ∏_{e ∈ ∂R} D_e`. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem rank_partialTraceRight_regionCut_normalizedSubspaceProjector_le
    (A : κ → Tensor Γ d) (D : Edge Γ → ℕ) (hD : ∀ i e, (A i).bondDim e ≤ D e)
    (R : Finset V) (hS : Submodule.span ℂ (Set.range (fun i => stateCoeff (A i))) ≠ ⊥) :
    let S := Submodule.span ℂ (Set.range (fun i => stateCoeff (A i)))
    (Matrix.partialTraceRight (regionCutMatrix R (normalizedSubspaceProjector S))).rank ≤
      Fintype.card κ * ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, D e.val := by
  intro S
  rw [← Matrix.finrank_range_mulVecLin,
    range_partialTraceRight_regionCut_normalizedSubspaceProjector_eq_iSup A R hS]
  exact finrank_iSup_regionReducedDensity_le A D hD R

private theorem log_rank_le_of_pepsSpanningFamily
    (A : κ → Tensor Γ d) (D : Edge Γ → ℕ) (hD : ∀ i e, (A i).bondDim e ≤ D e)
    (R : Finset V) (hS : Submodule.span ℂ (Set.range (fun i => stateCoeff (A i))) ≠ ⊥)
    {m : ℕ} (hm_pos : 0 < m)
    (hm_le : m ≤ Fintype.card κ *
      ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, D e.val) :
    Real.log (m : ℝ) ≤ Real.log (Fintype.card κ : ℝ) +
      ∑ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, Real.log (D e.val : ℝ) := by
  obtain ⟨i, hi⟩ : ∃ i : κ, stateCoeff (A i) ≠ 0 := by
    by_contra h; push Not at h
    exact hS (Submodule.span_eq_bot.mpr <| by rintro _ ⟨i, rfl⟩; exact h i)
  have hD_ne : ∀ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, (D e.val : ℝ) ≠ 0 :=
    fun e => Nat.cast_ne_zero.mpr
      (lt_of_lt_of_le (bondDim_pos_of_stateCoeff_ne_zero (A i) hi e.val) (hD i e.val)).ne'
  have h1 : Real.log (m : ℝ) ≤ Real.log ((Fintype.card κ : ℝ) *
      ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, (D e.val : ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr hm_pos) (by exact_mod_cast hm_le)
  rwa [Real.log_mul (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne')
    (Finset.prod_ne_zero_iff.mpr fun e _ => hD_ne e), Real.log_prod fun e _ => hD_ne e] at h1

/-- **General finite-graph mixed area law from a PEPS spanning family.** For a
nonzero ground space `S` spanned by `|κ|` PEPS tensors with bond dimensions
`≤ D`, `ρ = P_S / dim S` satisfies
`I_max(R : R^c)_ρ ≤ 2 log₂ |κ| + 2 ∑_{e ∈ ∂R} log₂ D_e` (bits) and
`I(R : R^c)_ρ ≤ 2 log |κ| + 2 ∑_{e ∈ ∂R} log D_e` (nats). Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem mixedAreaLaw_of_pepsSpanningFamily
    (A : κ → Tensor Γ d) (D : Edge Γ → ℕ) (hD : ∀ i e, (A i).bondDim e ≤ D e)
    (R : Finset V) (hS : Submodule.span ℂ (Set.range (fun i => stateCoeff (A i))) ≠ ⊥) :
    let S := Submodule.span ℂ (Set.range (fun i => stateCoeff (A i)))
    let ρ := regionCutMatrix R (normalizedSubspaceProjector S)
    0 ≤ fixedMarginalMaxInformation ρ ∧
      fixedMarginalMaxInformation ρ ≤
        2 * Real.logb 2 (Fintype.card κ : ℝ) +
          2 * ∑ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e},
            Real.logb 2 (D e.val : ℝ) ∧
      ∃ hρ : ρ.IsHermitian,
        0 ≤ bipartiteMutualInformation ρ hρ ∧
        bipartiteMutualInformation ρ hρ ≤
          2 * Real.log (Fintype.card κ : ℝ) +
            2 * ∑ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e},
              Real.log (D e.val : ℝ) := by
  classical
  intro S ρ
  obtain ⟨hP_psd, hP_tr, _⟩ := normalizedSubspaceProjector_properties S hS
  have hρ_psd : ρ.PosSemidef := hP_psd.submatrix _
  have hρ_tr : ρ.trace = 1 := (Matrix.trace_submatrix_equiv _ _).trans hP_tr
  have hlog := log_rank_le_of_pepsSpanningFamily A D hD R hS
    (hρ_psd.partialTraceRight.rank_pos_of_trace_one
      (by rw [Matrix.trace_partialTraceRight, hρ_tr]))
    (rank_partialTraceRight_regionCut_normalizedSubspaceProjector_le A D hD R hS)
  have hlogb : Real.logb 2 ((Matrix.partialTraceRight ρ).rank : ℝ) ≤
      Real.logb 2 (Fintype.card κ : ℝ) +
        ∑ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, Real.logb 2 (D e.val : ℝ) := by
    simp only [Real.logb, ← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  have ⟨hImax_nn, hImax_ub⟩ := fixedMarginalMaxInformation_bounds hρ_psd hρ_tr
  have ⟨hI_nn, _, hI_ub⟩ := bipartiteMutualInformation_bounds hρ_psd hρ_tr
  exact ⟨hImax_nn, by linarith, hρ_psd.isHermitian, hI_nn, by linarith⟩

/-- Every nonzero vector in the span of `|κ|` PEPS tensors with bond dimensions
`≤ D`, including coherent superpositions, has regional entanglement entropy at
most `log |κ| + ∑_{e ∈ ∂R} log D_e` (nats) and
`log₂ |κ| + ∑_{e ∈ ∂R} log₂ D_e` (bits). Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 2. -/
theorem entropy_coherentSuperposition_le_of_pepsSpanningFamily
    (A : κ → Tensor Γ d) (D : Edge Γ → ℕ) (hD : ∀ i e, (A i).bondDim e ≤ D e)
    (R : Finset V) {ψ : (V → Fin d) → ℂ} (hψ_ne : ψ ≠ 0)
    (hψ_mem : ψ ∈ Submodule.span ℂ (Set.range (fun i => stateCoeff (A i)))) :
    let ψcut := ψ ∘ (regionConfigEquiv (d := d) R).symm
    let σ := Matrix.partialTraceRight (Matrix.vecMulVec ψcut (star ψcut))
    let ρψ := σ.trace⁻¹ • σ
    ∃ hρ : ρψ.IsHermitian,
      0 ≤ vonNeumannEntropy ρψ hρ ∧
      vonNeumannEntropy ρψ hρ ≤
        Real.log (Fintype.card κ : ℝ) +
          ∑ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, Real.log (D e.val : ℝ) ∧
      vonNeumannEntropy ρψ hρ / Real.log 2 ≤
        Real.logb 2 (Fintype.card κ : ℝ) +
          ∑ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e},
            Real.logb 2 (D e.val : ℝ) := by
  classical
  intro ψcut σ ρψ
  have hS : Submodule.span ℂ (Set.range (fun i => stateCoeff (A i))) ≠ ⊥ := fun h =>
    hψ_ne (by simpa [h] using hψ_mem)
  have hσ_psd : σ.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star ψcut).partialTraceRight
  have htr_pos : 0 < σ.trace := lt_of_le_of_ne hσ_psd.trace_nonneg <| Ne.symm fun h => by
    rw [Matrix.trace_partialTraceRight, Matrix.trace_vecMulVec, dotProduct_comm] at h
    exact hψ_ne <| funext fun x => by
      simpa [ψcut] using congrFun (dotProduct_star_self_eq_zero.mp h) (regionConfigEquiv R x)
  have hρψ_psd : ρψ.PosSemidef := hσ_psd.smul (inv_nonneg.mpr htr_pos.le)
  have hρψ_tr : ρψ.trace = 1 := by simp [ρψ, inv_mul_cancel₀ htr_pos.ne']
  have hrank_le : ρψ.rank ≤ Fintype.card κ *
      ∏ e : {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}, D e.val := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hψ_mem
    have hle : (Matrix.mulVecLin σ).range ≤
        ⨆ i : κ, (Matrix.mulVecLin (regionReducedDensity (A i) R)).range := by
      rw [range_partialTraceRight_vecMulVec_eq_schmidt,
        show ψcut = ∑ i : κ, c i • (stateCoeff (A i) ∘ (regionConfigEquiv R).symm) by
          ext p; simp [ψcut, ← hc]]
      exact (range_schmidtCoeffMatrix_sum_le c _).trans
        (iSup_mono fun i => (range_regionReducedDensity_eq_cutRange (A i) R).symm.le)
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero htr_pos.ne')),
      ← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hle).trans (finrank_iSup_regionReducedDensity_le A D hD R)
  have hS_ub := (vonNeumannEntropy_le_log_rank hρψ_psd hρψ_tr).trans
    (log_rank_le_of_pepsSpanningFamily A D hD R hS
      (hρψ_psd.rank_pos_of_trace_one hρψ_tr) hrank_le)
  refine ⟨hρψ_psd.isHermitian,
    vonNeumannEntropy_nonneg_of_posSemidef_trace_one hρψ_psd hρψ_tr, hS_ub, ?_⟩
  simp only [Real.logb, ← Finset.sum_div, ← add_div]
  exact div_le_div_of_nonneg_right hS_ub (Real.log_pos one_lt_two).le

end FiniteGraphSpanningFamily

end SubspaceProjectorSupport

/-! ## Regular G-injective torus strict interior rectangle: no degeneracy term -/

section RegularTorusInteriorRectangle

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]

local notation "X" => TorusVertex width height
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **Support, rank, and degeneracy-free mixed area law on strict interior
rectangles.** For a regular G-injective native torus parent Hamiltonian on a
strict interior rectangle `R` of sides `w, h`, `ρ = P_{ker H} / dim ker H` has
`supp ρ_R = G_R`, `rank ρ_R = |G|^(2w + 2h - 1)`,
`I_max(R : R^c)_ρ ≤ 2(2w + 2h - 1) log₂ |G|`,
`I(R : R^c)_ρ ≤ 2(2w + 2h - 1) log |G|`, `S(ρ_R) ≤ (2w + 2h - 1) log |G|`, and
`S_0(ρ_R) = (2w + 2h - 1) log |G|`, without assuming isometry. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 3;
SCP10, Theorems 5.5, 5.7, and Corollary 6.10. -/
theorem IsGInjective.mixedAreaLaw_torusParentProjector_interior_rectangle
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (v : X) → Matrix (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v))
      (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction (groupBondTensor (torusIncidentSite a))
      (torusPlaquetteRegion v) (P v))
    (xStart yStart xLen yLen : ℕ) (hxStart : 0 < xStart) (hyStart : 0 < yStart)
    (hxPos : 0 < xLen) (hyPos : 0 < yLen)
    (hxEnd : xStart + xLen < width) (hyEnd : yStart + yLen < height) :
    let R : Finset X := torusContiguousRectangle xStart yStart xLen yLen
    let S := (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusPlaquetteRegion P).hamiltonian).ker
    let ρ := regionCutMatrix R (normalizedSubspaceProjector S)
    let ρR := Matrix.partialTraceRight ρ
    (Matrix.mulVecLin ρR).range = regionGroundSpace (groupBondTensor (torusIncidentSite a)) R ∧
      ρR.rank = Fintype.card G ^ (2 * xLen + 2 * yLen - 1) ∧
      0 ≤ fixedMarginalMaxInformation ρ ∧
      fixedMarginalMaxInformation ρ ≤
        2 * (2 * xLen + 2 * yLen - 1 : ℕ) * Real.logb 2 (Fintype.card G : ℝ) ∧
      (∃ hρ : ρ.IsHermitian,
        0 ≤ bipartiteMutualInformation ρ hρ ∧
        bipartiteMutualInformation ρ hρ ≤
          2 * (2 * xLen + 2 * yLen - 1 : ℕ) * Real.log (Fintype.card G : ℝ)) ∧
      (∃ hρR : ρR.IsHermitian,
        0 ≤ vonNeumannEntropy ρR hρR ∧
        vonNeumannEntropy ρR hρR ≤
          (2 * xLen + 2 * yLen - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
        renyiEntropy ρR hρR 0 =
          (2 * xLen + 2 * yLen - 1 : ℕ) * Real.log (Fintype.card G : ℝ)) := by
  classical
  intro R S ρ ρR
  have hSne : S ≠ ⊥ := by
    have : Nonempty (CommutingPairConjugacyClass G) :=
      ⟨⟨pairConjugacyClass G (1, 1), Commute.one_left 1⟩⟩
    exact Submodule.nontrivial_iff_ne_bot.mp
      (Module.finrank_pos_iff.mp (ha.finrank_torusParentKernel P hP ▸ Nat.card_pos))
  have hmem_range : ∀ φ : S, φ.val ≠ 0 →
      (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix
        (φ.val ∘ (regionConfigEquiv (d := d) R).symm))).range =
          regionGroundSpace (groupBondTensor (torusIncidentSite a)) R := fun φ hφ0 => by
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (by rw [← ha.torusParentKernel_eq_commutingClosureSpan P hP]; exact φ.property)
    have hsup := ha.range_torusClosureSuperpositionCut_eq_regionGroundSpace_interior_rectangle
      (fun p : {p : G × G // Commute p.1 p.2} => p.val) (fun p => p.property) μ (by rwa [hμ])
      xStart yStart xLen yLen hxStart hyStart hxPos hyPos hxEnd hyEnd
    exact (by ext σ τ; change φ.val (assembleRegionσ R σ τ) = _; rw [← hμ]; rfl :
      Matrix.schmidtCoeffMatrix (φ.val ∘ (regionConfigEquiv (d := d) R).symm) =
        fun σ τ => torusClosureSuperpositionCut a
          (fun p : {p : G × G // Commute p.1 p.2} => p.val) μ R (σ, τ)) ▸ hsup
  have hrange : (Matrix.mulVecLin ρR).range =
      regionGroundSpace (groupBondTensor (torusIncidentSite a)) R := by
    rw [range_partialTraceRight_regionCut_normalizedSubspaceProjector R S hSne,
      range_partialTraceRight_coordinateRangeProjector_eq_iSup_mem]
    refine le_antisymm (iSup_le fun ⟨ψ, φ, hφS, hψ⟩ => ?_) ?_
    · dsimp only
      by_cases hφ0 : φ = 0
      · rw [show Matrix.schmidtCoeffMatrix ψ = 0 by
          ext σ τ; simp [Matrix.schmidtCoeffMatrix_apply, ← hψ, hφ0]]; simp
      · rw [← hψ]; exact (hmem_range ⟨φ, hφS⟩ hφ0).le
    · obtain ⟨φ₀, hφ₀S, hφ₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
      exact (hmem_range ⟨φ₀, hφ₀S⟩ hφ₀ne).symm.le.trans (le_iSup (fun ψ : S.map
        (LinearEquiv.funCongrLeft ℂ ℂ (regionConfigEquiv R).symm).toLinearMap =>
          (Matrix.mulVecLin (Matrix.schmidtCoeffMatrix ψ.val)).range)
        ⟨_, ⟨φ₀, hφ₀S, rfl⟩⟩)
  have hrank : ρR.rank = Fintype.card G ^ (2 * xLen + 2 * yLen - 1) := by
    rw [← Matrix.finrank_range_mulVecLin, hrange]
    exact finrank_regionGroundSpace_of_regular_connected (torusIncidentSite a)
      (fun v => ha.isGInjective_torusIncidentSite v) R
      (torusGraph_rectangle_connected xStart yStart xLen yLen hxPos hyPos hxEnd.le hyEnd.le) _
      (torusRectangleBoundaryEquiv xStart yStart xLen yLen hxPos hyPos hxEnd.le hyEnd.le
        (by omega) (by omega))
  obtain ⟨hP_psd, hP_tr, _⟩ := normalizedSubspaceProjector_properties S hSne
  have hρ_psd : ρ.PosSemidef := hP_psd.submatrix _
  have hρ_tr : ρ.trace = 1 := (Matrix.trace_submatrix_equiv _ _).trans hP_tr
  have hρR_tr : ρR.trace = 1 := (Matrix.trace_partialTraceRight ρ).trans hρ_tr
  have hlog : Real.log (ρR.rank : ℝ) =
      (2 * xLen + 2 * yLen - 1 : ℕ) * Real.log (Fintype.card G : ℝ) := by
    rw [hrank, Nat.cast_pow, Real.log_pow]
  have ⟨hImax_nn, hImax_ub⟩ := fixedMarginalMaxInformation_bounds hρ_psd hρ_tr
  have ⟨hI_nn, _, hI_ub⟩ := bipartiteMutualInformation_bounds hρ_psd hρ_tr
  exact ⟨hrange, hrank, hImax_nn,
    hImax_ub.trans_eq (by rw [hrank, Nat.cast_pow, Real.logb_pow, mul_assoc]),
    ⟨hρ_psd.isHermitian, hI_nn, hI_ub.trans_eq (by rw [hlog, mul_assoc])⟩,
    ⟨hρ_psd.partialTraceRight.isHermitian,
      vonNeumannEntropy_nonneg_of_posSemidef_trace_one hρ_psd.partialTraceRight hρR_tr,
      (vonNeumannEntropy_le_log_rank hρ_psd.partialTraceRight hρR_tr).trans_eq hlog,
      by simpa only [renyiEntropy, ↓reduceIte] using hlog⟩⟩

end RegularTorusInteriorRectangle

/-! ## Exact Gram-inverse projector identity -/

section GramInverseProjector

/-- The Gram matrix `Vᴴ V` of linearly independent columns is positive definite.
Source: `docs/formalization/g-injective-mixed-projector-area-law.md`, Section 4. -/
theorem gramMatrix_posDef_of_linearIndependent {α κ : Type*} [Fintype α] [Finite κ]
    {ψ : κ → α → ℂ} (hψ : LinearIndependent ℂ ψ) :
    let V : Matrix α κ ℂ := fun x i => ψ i x
    (Vᴴ * V).PosDef := by
  classical
  have := Fintype.ofFinite κ
  intro V
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_conjTranspose_mul_self V)
    fun c hc => ?_
  have hVc : V *ᵥ c ≠ 0 := fun h0 => hc <| funext fun i =>
    Fintype.linearIndependent_iff.mp hψ c
      (funext fun x => by simpa [V, Matrix.mulVec, dotProduct, mul_comm] using congrFun h0 x) i
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  exact lt_of_le_of_ne (dotProduct_star_self_nonneg _)
    fun h => hVc (dotProduct_star_self_eq_zero.mp h.symm)

/-- **Exact Gram-inverse projector identity.** For linearly independent basis
columns `V`, the orthogonal projector onto `span {ψ_i}` equals `V (Vᴴ V)⁻¹ Vᴴ`.
Source: `docs/formalization/g-injective-mixed-projector-area-law.md`, Section 4. -/
theorem coordinateRangeProjector_eq_mul_inv_gram_mul_conjTranspose
    {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {ψ : κ → α → ℂ} (hψ : LinearIndependent ℂ ψ) :
    let V : Matrix α κ ℂ := fun x i => ψ i x
    Matrix.coordinateRangeProjector (Submodule.span ℂ (Set.range ψ)) =
      V * (Vᴴ * V)⁻¹ * Vᴴ := by
  intro V
  have hG : (Vᴴ * V).PosDef := gramMatrix_posDef_of_linearIndependent hψ
  let Q : Matrix α α ℂ := V * (Vᴴ * V)⁻¹ * Vᴴ
  have hQV : Q * V = V := by
    rw [show Q * V = V * ((Vᴴ * V)⁻¹ * (Vᴴ * V)) by simp only [Q, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.mul_one]
  have hQ_proj : IsStarProjection Q := by
    rw [isStarProjection_iff']
    refine ⟨?_, by simp only [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
        hG.isHermitian.eq, Matrix.mul_assoc]⟩
    rw [show Q * Q = (Q * V) * (Vᴴ * V)⁻¹ * Vᴴ by simp only [Q, Matrix.mul_assoc], hQV]
  have hQ_range : Q.mulVecLin.range = Submodule.span ℂ (Set.range ψ) := by
    rw [show Submodule.span ℂ (Set.range ψ) = V.mulVecLin.range by
      rw [Matrix.range_mulVecLin]; rfl]
    refine le_antisymm ?_ ?_
    · rw [show Q = V * ((Vᴴ * V)⁻¹ * Vᴴ) by simp only [Q, Matrix.mul_assoc],
        Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro y ⟨c, rfl⟩; refine ⟨V *ᵥ c, ?_⟩
      change Q *ᵥ (V *ᵥ c) = V *ᵥ c; rw [Matrix.mulVec_mulVec, hQV]
  exact (Matrix.eq_coordinateRangeProjector_of_range hQ_proj _ hQ_range).symm

/-- **Outer-product expansion of `P_S / r`.** For a linearly independent family
`{ψ_i}`, `P_S / r = r⁻¹ ∑_{i,j} (G₀⁻¹)_{ij} |ψ_i⟩⟨ψ_j|`. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 4. -/
theorem normalizedSubspaceProjector_eq_sum_inv_gram_vecMulVec
    {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    {ψ : κ → α → ℂ} (hψ : LinearIndependent ℂ ψ) :
    let V : Matrix α κ ℂ := fun x i => ψ i x
    normalizedSubspaceProjector (Submodule.span ℂ (Set.range ψ)) =
      ((Fintype.card κ : ℂ)⁻¹) •
        ∑ i : κ, ∑ j : κ, (Vᴴ * V)⁻¹ i j • Matrix.vecMulVec (ψ i) (star (ψ j)) := by
  intro V
  rw [normalizedSubspaceProjector, finrank_span_eq_card hψ,
    coordinateRangeProjector_eq_mul_inv_gram_mul_conjTranspose hψ]
  congr 1; ext x y
  let Ginv : Matrix κ κ ℂ := (Vᴴ * V)⁻¹
  change (V * Ginv * Vᴴ) x y = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by dsimp only [V, Ginv]; ring

/-- Exact Gram-inverse projector and outer-product expansion for a linearly
independent PEPS basis `A : κ → Tensor Γ d`. Source:
`docs/formalization/g-injective-mixed-projector-area-law.md`, Section 4. -/
theorem normalizedSubspaceProjector_pepsBasis_eq_sum_inv_gram
    {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → Tensor Γ d)
    (hlin : LinearIndependent ℂ (fun i => stateCoeff (A i))) :
    let M : Matrix (V → Fin d) κ ℂ := fun σ i => stateCoeff (A i) σ
    Matrix.coordinateRangeProjector (Submodule.span ℂ (Set.range (fun i => stateCoeff (A i)))) =
        M * (Mᴴ * M)⁻¹ * Mᴴ ∧
      normalizedSubspaceProjector (Submodule.span ℂ (Set.range (fun i => stateCoeff (A i)))) =
        ((Fintype.card κ : ℂ)⁻¹) • ∑ i : κ, ∑ j : κ,
          (Mᴴ * M)⁻¹ i j • Matrix.vecMulVec (stateCoeff (A i)) (star (stateCoeff (A j))) :=
  ⟨coordinateRangeProjector_eq_mul_inv_gram_mul_conjTranspose hlin,
    normalizedSubspaceProjector_eq_sum_inv_gram_vecMulVec hlin⟩

end GramInverseProjector

end TNLean.PEPS
