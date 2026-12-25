/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QICLean.Analysis.TraceInequality.RootFidelity
public import QICLean.Channel.KrausMap.SupportCompletion
public import QICLean.Channel.Recovery.PetzRecovery
public import QICLean.Channel.Schmidt.MaximalOverlap
public import TNLean.Algebra.ComplexOfInt
public import TNLean.MPS.Examples.AKLT.AKLTRotation
public import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Analysis.Order.PosSemidefCommute
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import QICLean.Channel.Twirl.ComplementaryWeylTwirl
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.CfcKronecker
import QICLean.Analysis.Norm.MatrixOperatorSpace
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Analysis.TraceNorm.TraceNormAbs
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption
import QICLean.Kraus.Transfer
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Commuting-projector recovery area law and open-box AKLT collar lower bound

Formalizes `docs/formalization/degenerate-ground-projector-recovery.md`: fixed-marginal `I_max`
and its recovery area law, support-completed Petz recovery for commuting projectors
`P = (E ⊗ I_D)(I_A ⊗ F)`, the open AKLT transfer channel, `8/9` cap-compression identity, and
Bell-basis cap spectrum, the `b`-row cap optimum `g_N^b` and CPTP upper bound `F² ≤ g_N^b`,
and the collar-width lower bound `N = Ω(log_9 b)`.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix
noncomputable section
namespace MPSTensor

/-! ### Fixed-marginal max-information and recovery area law -/

/-- Fixed-marginal max-information `I_max(A:B)_ρ = log₂ inf {Tr Y : Y ≥ 0, ρ ≤ ρ_A ⊗ Y}`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 5–8. -/
def fixedMarginalMaxInfo {A B : Type*} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  Real.logb 2 (sInf { t : ℝ | ∃ Y : Matrix B B ℂ, Y.PosSemidef ∧
    ρ ≤ partialTraceRight ρ ⊗ₖ Y ∧ t = (Y.trace).re })

/-- Marginal on `A × C` obtained by tracing out `D` from a matrix on `A × (C × D)`. -/
def marginalAC {A C D : Type*} [Fintype D] (ρ : Matrix (A × (C × D)) (A × (C × D)) ℂ) :
    Matrix (A × C) (A × C) ℂ :=
  partialTraceRight (ρ.submatrix (Equiv.prodAssoc A C D) (Equiv.prodAssoc A C D))

/-- **Weyl-twirl domination**: any PSD `ρ` on `A × C` satisfies `ρ ≤ d_C (ρ_A ⊗ 1_C)`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 9–10. -/
theorem posSemidef_le_card_smul_partialTraceRight_kronecker_one
    {A C : Type*} [Finite A] [Fintype C] [DecidableEq C] [Nonempty C]
    {ρ : Matrix (A × C) (A × C) ℂ} (hρ : ρ.PosSemidef) :
    ρ ≤ (Fintype.card C : ℝ) • (partialTraceRight ρ ⊗ₖ (1 : Matrix C C ℂ)) := by
  classical
  have : Fintype A := Fintype.ofFinite A; let dC := Fintype.card C
  have : NeZero dC := ⟨Fintype.card_ne_zero⟩
  let e : C ≃ ZMod dC := (Fintype.equivFin C).trans (ZMod.finEquiv dC).toEquiv
  let W : ZMod dC → ZMod dC → Matrix (A × C) (A × C) ℂ := fun a b =>
    (1 : Matrix A A ℂ) ⊗ₖ
      reindexedWeyl e (Complex.exp (2 * Real.pi * Complex.I / (dC : ℂ))) a b
  have hsum : ∑ a, ∑ b, W a b * ρ * (W a b)ᴴ =
      (dC : ℝ) • (partialTraceRight ρ ⊗ₖ (1 : Matrix C C ℂ)) := by
    have hdC : (dC : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne dC
    have h := congrArg (((dC : ℂ) ^ 2) • ·) (sum_kronecker_one_reindexedWeyl_conj (S := A) e
      (Complex.isPrimitiveRoot_exp dC (NeZero.ne dC)) ρ)
    simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hdC), one_smul] at h
    rw [h, kronecker_smul, smul_smul, ← Complex.coe_smul]; congr 1; push_cast; field_simp
  have hnn : ∀ a b, 0 ≤ W a b * ρ * (W a b)ᴴ := fun a b =>
    nonneg_iff_posSemidef.mpr (hρ.mul_mul_conjTranspose_same _)
  have h00 : W 0 0 * ρ * (W 0 0)ᴴ = ρ := by simp [W, reindexedWeyl, weyl]
  rw [← hsum]; exact h00.symm.trans_le <| (Finset.single_le_sum (fun b _ => hnn 0 b)
    (Finset.mem_univ 0)).trans (Finset.single_le_sum (fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ 0))

/-- **Recovery-channel area law for `I_max`**: if CPTP `R : M_C → M_{C × D}` recovers density
matrix `ρ` on `A × (C × D)` from `ρ_{AC}`, then `I_max(A : C D)_ρ ≤ 2 log₂ d_C`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 9–12. -/
theorem fixedMarginalMaxInfo_le_two_mul_logb_of_recovery
    {A C D : Type*} [Fintype A] [Fintype C] [Fintype D]
    [Nonempty C] {ρ : Matrix (A × (C × D)) (A × (C × D)) ℂ} (hρ : ρ.PosSemidef)
    (hρtr : ρ.trace = 1) {R : Matrix C C ℂ →ₗ[ℂ] Matrix (C × D) (C × D) ℂ}
    (hR : IsChannel R) (hrec : idTensorMap R (marginalAC ρ) = ρ) :
    fixedMarginalMaxInfo ρ ≤ 2 * Real.logb 2 (Fintype.card C : ℝ) := by
  classical
  let S : Set ℝ := { t : ℝ | ∃ Y : Matrix (C × D) (C × D) ℂ, Y.PosSemidef ∧
    ρ ≤ partialTraceRight ρ ⊗ₖ Y ∧ t = (Y.trace).re }
  have hmem : ((Fintype.card C : ℝ) ^ 2) ∈ S := by
    refine ⟨(Fintype.card C : ℝ) • R 1,
      (hR.map_posSemidef PosSemidef.one).smul (by positivity), ?_, by
        rw [← Complex.coe_smul, trace_smul, hR.tp, trace_one, smul_eq_mul]
        norm_cast; ring⟩
    have hdom : marginalAC ρ ≤ (Fintype.card C : ℝ) • (partialTraceRight ρ ⊗ₖ 1) := by
      rw [show partialTraceRight ρ = partialTraceRight (marginalAC ρ) by
        ext a a'; simp [partialTraceRight_apply, marginalAC, Fintype.sum_prod_type]]
      exact posSemidef_le_card_smul_partialTraceRight_kronecker_one
        ((hρ.submatrix (Equiv.prodAssoc A C D)).partialTraceRight)
    have h := (idTensorMapLM_isChannel (δ := A) hR).map_posSemidef (Matrix.le_iff.mp hdom)
    rw [Matrix.le_iff]; rwa [map_sub, LinearMap.map_smul_of_tower, idTensorMapLM_apply,
      idTensorMapLM_apply, hrec, idTensorMap_kronecker, ← Complex.coe_smul, ← kronecker_smul,
      Complex.coe_smul] at h
  have hlb : ∀ t ∈ S, (1 : ℝ) ≤ t := fun t ⟨Y, _, hle, ht⟩ => by
    have hnn := (Complex.nonneg_iff.mp (Matrix.le_iff.mp hle).trace_nonneg).1
    rw [trace_sub, Complex.sub_re, hρtr, Complex.one_re, trace_kronecker, trace_partialTraceRight,
      hρtr, one_mul] at hnn; linarith
  calc fixedMarginalMaxInfo ρ ≤ Real.logb 2 ((Fintype.card C : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith [le_csInf ⟨_, hmem⟩ hlb])
          (csInf_le ⟨1, hlb⟩ hmem)
    _ = 2 * Real.logb 2 (Fintype.card C : ℝ) := by rw [Real.logb_pow]; norm_num

/-! ### Commuting-projector Petz-type recovery channel -/

/-- Lift an operator on `A × C` to `A × (C × D)` by tensoring with `1_D` on the right. -/
def liftAC {A C D : Type*} [DecidableEq D] (E : Matrix (A × C) (A × C) ℂ) :
    Matrix (A × (C × D)) (A × (C × D)) ℂ :=
  (E ⊗ₖ (1 : Matrix D D ℂ)).submatrix
    (Equiv.prodAssoc A C D).symm (Equiv.prodAssoc A C D).symm

/-- Lift an operator on `C × D` to `A × (C × D)` by tensoring with `1_A` on the left. -/
def liftCD {A C D : Type*} [DecidableEq A] (F : Matrix (C × D) (C × D) ℂ) :
    Matrix (A × (C × D)) (A × (C × D)) ℂ := (1 : Matrix A A ℂ) ⊗ₖ F

/-- Support-completed Petz recovery channel for `F ≥ 0` on `C × D` and state `σ₀`:
`R(X) = √F [(R^{-1/2} X R^{-1/2}) ⊗ 1_D] √F + Tr((1 - Π_R) X) σ₀` (`R = Tr_D F` may be
singular). Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 15–19. -/
def projectorPetzRecovery {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (F : Matrix (C × D) (C × D) ℂ) (hF : F.PosSemidef) (σ₀ : Matrix (C × D) (C × D) ℂ) :
    Matrix C C ℂ →ₗ[ℂ] Matrix (C × D) (C × D) ℂ :=
  supportCompletion (partialTraceRightPetzMap F hF)
    (PosSemidef.partialTraceRight hF).isHermitian.supportProj σ₀

/-- Explicit formula when `F` is an orthogonal projector:
`R(X) = F [(R^{-1/2} X R^{-1/2}) ⊗ 1_D] F + Tr((1 - Π_R) X) σ₀`. -/
theorem projectorPetzRecovery_apply_of_idem {C D : Type*} [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] {F : Matrix (C × D) (C × D) ℂ} (hF : F.PosSemidef)
    (hFi : F * F = F) (σ₀ : Matrix (C × D) (C × D) ℂ) (X : Matrix C C ℂ) :
    projectorPetzRecovery F hF σ₀ X =
      F * (((PosSemidef.partialTraceRight hF).supportInvSqrt * X *
        (PosSemidef.partialTraceRight hF).supportInvSqrt) ⊗ₖ (1 : Matrix D D ℂ)) * F +
        ((1 - (PosSemidef.partialTraceRight hF).isHermitian.supportProj) * X).trace • σ₀ := by
  rw [projectorPetzRecovery, supportCompletion_apply, partialTraceRightPetzMap_apply,
    supportComplementMap_apply, show hF.isHermitian.cfc Real.sqrt = F by
      rw [← hF.isHermitian.cfc_eq, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt F hF.nonneg]
      exact (CFC.sqrt_eq_iff F F hF.nonneg hF.nonneg).mpr hFi, leftKroneckerEmbed_apply]
  congr 2; have hR := PosSemidef.partialTraceRight hF
  rw [hR.isHermitian.one_sub_supportProj_isHermitian.eq, trace_mul_cycle,
    hR.isHermitian.one_sub_supportProj_idem]

/-- `projectorPetzRecovery` is CPTP for any density matrix `σ₀` (including singular `Tr_D F`). -/
theorem projectorPetzRecovery_isChannel {C D : Type*} [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] (F : Matrix (C × D) (C × D) ℂ) (hF : F.PosSemidef)
    {σ₀ : Matrix (C × D) (C × D) ℂ} (hσ₀ : σ₀.PosSemidef)
    (hσ₀tr : σ₀.trace = 1) : IsChannel (projectorPetzRecovery F hF σ₀) :=
  supportCompletion_isChannel _ _ σ₀ (partialTraceRightPetzMap_isCPMap F hF)
    (PosSemidef.partialTraceRight hF).isHermitian.supportProj_isHermitian
    (PosSemidef.partialTraceRight hF).isHermitian.supportProj_idem
    (partialTraceRightPetzMap_trace F hF) hσ₀ hσ₀tr

/-- Exact recovery of a commuting-projector product `P = (E ⊗ 1_D)(1_A ⊗ F)` from `P_{AC}`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 15–19. -/
theorem idTensorMap_projectorPetzRecovery_marginalAC
    {A C D : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] {E : Matrix (A × C) (A × C) ℂ} {F : Matrix (C × D) (C × D) ℂ}
    (hF : F.PosSemidef) (hFi : F * F = F)
    (hcomm : liftAC (D := D) E * liftCD (A := A) F = liftCD (A := A) F * liftAC (D := D) E)
    (σ₀ : Matrix (C × D) (C × D) ℂ) :
    let P := liftAC (D := D) E * liftCD (A := A) F
    idTensorMap (projectorPetzRecovery F hF σ₀) (marginalAC P) = P := by
  intro P; set R := partialTraceRight F; have hR := PosSemidef.partialTraceRight hF
  have hmarg : marginalAC P = E * ((1 : Matrix A A ℂ) ⊗ₖ R) ∧
      marginalAC (liftCD (A := A) F * liftAC (D := D) E) = ((1 : Matrix A A ℂ) ⊗ₖ R) * E :=
    ⟨by ext ⟨a, c⟩ ⟨a', c'⟩; rw [show marginalAC P (a, c) (a', c') =
          ∑ d, ∑ y, E (a, c) (a', y) * F (y, d) (c', d) by
            simp [P, marginalAC, liftAC, liftCD, partialTraceRight_apply, Matrix.mul_apply,
              Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, -Finset.univ_eq_empty],
        show (E * ((1 : Matrix A A ℂ) ⊗ₖ R)) (a, c) (a', c') =
          ∑ y, ∑ d, E (a, c) (a', y) * F (y, d) (c', d) by
            simp [R, partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
              kroneckerMap_apply, Matrix.one_apply, -Finset.univ_eq_empty,
              Finset.mul_sum]]; exact Finset.sum_comm,
     by ext ⟨a, c⟩ ⟨a', c'⟩; rw [show marginalAC (liftCD (A := A) F * liftAC (D := D) E)
          (a, c) (a', c') = ∑ d, ∑ y, F (c, d) (y, d) * E (a, y) (a', c') by
            simp [marginalAC, liftAC, liftCD, partialTraceRight_apply, Matrix.mul_apply,
              Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, -Finset.univ_eq_empty],
        show (((1 : Matrix A A ℂ) ⊗ₖ R) * E) (a, c) (a', c') =
          ∑ y, ∑ d, F (c, d) (y, d) * E (a, y) (a', c') by
            simp [R, partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
              kroneckerMap_apply, Matrix.one_apply, -Finset.univ_eq_empty,
              Finset.sum_mul]]; exact Finset.sum_comm⟩
  have hcommI : E * ((1 : Matrix A A ℂ) ⊗ₖ hR.supportInvSqrt) =
      ((1 : Matrix A A ℂ) ⊗ₖ hR.supportInvSqrt) * E := by
    have h1 := ConditionalMovement.QuantumSSA.cfc_intertwine
      ((PosSemidef.one (n := A)).kronecker hR).isHermitian
      ((PosSemidef.one (n := A)).kronecker hR).isHermitian E
      (by rw [← hmarg.1, ← hmarg.2]; exact congrArg marginalAC hcomm.symm)
      (fun x : ℝ ↦ if x ≠ 0 then (Real.sqrt x)⁻¹ else 0)
    rw [cfc_one_kronecker hR.isHermitian, hR.isHermitian.cfc_eq] at h1; exact h1.symm
  have hmid : idTensorMap (projectorPetzRecovery F hF σ₀) (marginalAC P) =
      liftCD (A := A) F * liftAC (D := D) E * liftCD (A := A) F := by
    ext ⟨a₁, c₁, d₁⟩ ⟨a₂, c₂, d₂⟩
    have hblk : ∀ M : Matrix C C ℂ,
        bipartiteBlock (E * ((1 : Matrix A A ℂ) ⊗ₖ M)) a₁ a₂ =
          bipartiteBlock E a₁ a₂ * M ∧
        bipartiteBlock (((1 : Matrix A A ℂ) ⊗ₖ M) * E) a₁ a₂ =
          M * bipartiteBlock E a₁ a₂ :=
      fun M => by constructor <;> (ext x y; simp [bipartiteBlock_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, -Finset.univ_eq_empty])
    have hblkI : hR.supportInvSqrt * bipartiteBlock E a₁ a₂ =
        bipartiteBlock E a₁ a₂ * hR.supportInvSqrt := by
      have h := congrArg (fun M => bipartiteBlock M a₁ a₂) hcommI
      rw [(hblk _).1, (hblk _).2] at h; exact h.symm
    rw [hmarg.1, idTensorMap_apply, projectorPetzRecovery_apply_of_idem hF hFi, (hblk R).1,
      show ((1 - hR.isHermitian.supportProj) * (bipartiteBlock E a₁ a₂ * R)).trace = 0 by
        rw [trace_mul_comm, Matrix.mul_assoc, show R * (1 - hR.isHermitian.supportProj) = 0 by
          simpa [hR.isHermitian.eq, hR.isHermitian.one_sub_supportProj_isHermitian.eq] using
            congrArg conjTranspose hR.isHermitian.one_sub_supportProj_mul_self,
          Matrix.mul_zero, trace_zero], zero_smul, add_zero, ← Matrix.mul_assoc hR.supportInvSqrt,
      hblkI, Matrix.mul_assoc (bipartiteBlock E a₁ a₂),
      Matrix.mul_assoc (bipartiteBlock E a₁ a₂),
      show hR.supportInvSqrt * R * hR.supportInvSqrt = hR.isHermitian.supportProj from
        hR.supportInvSqrt_mul_self_mul_supportInvSqrt,
      show (bipartiteBlock E a₁ a₂ * hR.isHermitian.supportProj) ⊗ₖ (1 : Matrix D D ℂ) =
          (bipartiteBlock E a₁ a₂ ⊗ₖ 1) * (hR.isHermitian.supportProj ⊗ₖ 1) by
        rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc F,
      Matrix.mul_assoc (bipartiteBlock E a₁ a₂ ⊗ₖ 1),
      show (hR.isHermitian.supportProj ⊗ₖ (1 : Matrix D D ℂ)) * F = F by
        simpa [leftKroneckerEmbed_apply] using hF.leftKroneckerEmbed_supportProj_mul_self,
      ← Matrix.mul_assoc F]
    simp [liftAC, liftCD, bipartiteBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, -Finset.univ_eq_empty]
  rw [hmid, ← hcomm, Matrix.mul_assoc, show liftCD (A := A) F * liftCD (A := A) F = liftCD F by
    simp only [liftCD, ← mul_kronecker_mul, Matrix.one_mul, hFi]]

/-- **Commuting-projector `I_max` area law**: for nonzero `P = (E ⊗ 1_D)(1_A ⊗ F)` with
commuting projectors `E, F`, `ρ = P / Tr P` satisfies `I_max(A : C D)_ρ ≤ 2 log₂ d_C`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 15–19. -/
theorem commutingProjector_fixedMarginalMaxInfo_le
    {A C D : Type*} [Fintype A] [DecidableEq A] [Fintype C] [Fintype D] [DecidableEq D]
    {E : Matrix (A × C) (A × C) ℂ} {F : Matrix (C × D) (C × D) ℂ}
    (hEh : E.IsHermitian) (hEi : E * E = E) (hFh : F.IsHermitian) (hFi : F * F = F)
    (hcomm : liftAC (D := D) E * liftCD (A := A) F = liftCD (A := A) F * liftAC (D := D) E)
    (hPne : liftAC (D := D) E * liftCD (A := A) F ≠ 0) :
    let P := liftAC (D := D) E * liftCD (A := A) F
    fixedMarginalMaxInfo (P.trace⁻¹ • P) ≤ 2 * Real.logb 2 (Fintype.card C : ℝ) := by
  classical
  intro P; have hF := isOrthogonalProjection_posSemidef ⟨hFh, hFi⟩
  have hPpos : P.PosSemidef :=
    (((isOrthogonalProjection_posSemidef ⟨hEh, hEi⟩).kronecker PosSemidef.one).submatrix
      (Equiv.prodAssoc A C D).symm).mul_of_commute (PosSemidef.one.kronecker hF) hcomm
  have hne : Nonempty (A × (C × D)) :=
    not_isEmpty_iff.mp fun _ => hPne (by ext i j; exact (IsEmpty.false i).elim)
  have : Nonempty C := ⟨hne.some.2.1⟩; have : Nonempty (C × D) := ⟨hne.some.2⟩
  let σ₀ : Matrix (C × D) (C × D) ℂ := (Fintype.card (C × D) : ℝ)⁻¹ • 1
  exact fixedMarginalMaxInfo_le_two_mul_logb_of_recovery
    (by rw [hPpos.isHermitian.trace_eq_ofReal_re, ← Complex.ofReal_inv, Complex.coe_smul]
        exact hPpos.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp hPpos.trace_nonneg).1))
    (by rw [trace_smul, smul_eq_mul,
          inv_mul_cancel₀ fun htr => hPne (hPpos.trace_eq_zero_iff.mp htr)])
    (projectorPetzRecovery_isChannel F hF (σ₀ := σ₀) (PosSemidef.one.smul (by positivity))
      (by rw [show σ₀ = (((Fintype.card (C × D) : ℝ)⁻¹ : ℝ) : ℂ) • 1 from
            (Complex.coe_smul _ _).symm, trace_smul, trace_one, smul_eq_mul]
          push_cast; exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)))
    (by rw [show marginalAC (P.trace⁻¹ • P) = P.trace⁻¹ • marginalAC P by
          ext ⟨a, c⟩ ⟨a', c'⟩; simp [marginalAC, partialTraceRight_apply, Finset.mul_sum],
        ← idTensorMapLM_apply, map_smul, idTensorMapLM_apply,
        idTensorMap_projectorPetzRecovery_marginalAC hF hFi hcomm σ₀])

/-! ### Exact open-box AKLT transfer channel, cap compression, and boundary density -/

/-- Normalized Cartesian AKLT tensor `A_i = σ_i / √3` (`i ∈ {0, 1, 2}`).
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 27. -/
def akltCartesianNormalized : MPSTensor 3 2 :=
  fun i => ((1 / Real.sqrt 3 : ℝ) : ℂ) • akltCartesian i

private lemma akltCartesianNormalized_conjTranspose (i : Fin 3) :
    (akltCartesianNormalized i)ᴴ = akltCartesianNormalized i := by
  ext a b; simp only [akltCartesianNormalized, akltCartesian, SpinCover.pauli, conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num

/-- Exact open AKLT transfer channel `E(X) = ½ Tr(X) I - (1/3)(X - ½ Tr(X) I)`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 27. -/
theorem akltCartesianNormalized_transferMap_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Kraus.mapLM akltCartesianNormalized X =
      (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        (1 / 3 : ℂ) • (X - (1 / 2 : ℂ) • (X.trace • 1)) := by
  ext a b; simp only [Kraus.transferMap_apply, Fin.sum_univ_three,
    akltCartesianNormalized_conjTranspose]
  fin_cases a <;> fin_cases b <;>
    simp only [akltCartesianNormalized, akltCartesian, SpinCover.pauli, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.trace, diag_apply,
      Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, ite_true, ite_false, Complex.ofReal_div, Complex.ofReal_one] <;>
    ring_nf <;> simp [Complex.I_sq, inv_pow, Complex.ofReal_sqrt_sq 3 (by norm_num)] <;> ring

/-- Exact `N`-fold iterate `E^N(X) = ½ Tr(X) I + (-1/3)^N (X - ½ Tr(X) I)`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 27. -/
theorem akltCartesianNormalized_transferMap_pow (N : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (Kraus.mapLM akltCartesianNormalized ^ N) X =
      (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        ((-1 / 3 : ℂ) ^ N) • (X - (1 / 2 : ℂ) • (X.trace • 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, akltCartesianNormalized_transferMap_eq,
      show ((1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((-1 / 3 : ℂ) ^ n) • (X - (1 / 2 : ℂ) • (X.trace • 1))).trace = X.trace by
        simp [trace_add, trace_sub, trace_smul, trace_one]; ring]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      pow_succ]; ring

/-- One-site left-edge isometry `W r = (A_i r)_i` from `Fin 2` to `Fin 3 × Fin 2`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 29. -/
def akltCapEdgeIsometry : Matrix (Fin 3 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p b => akltCartesianNormalized p.1 p.2 b

/-- Pre-contraction edge vector `X = (M A_i)_i` for a `2 × 2` cap-virtual matrix `M`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 31. -/
def akltCapPreVector (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p b => (M * akltCartesianNormalized p.1) p.2 b

/-- **Cap compression quadratic-form identity**:
`‖(I - W W†) X‖_F² = (8/9) ‖M - ½ Tr(M) I‖_F²`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 31–35. -/
theorem akltCap_compression_quadratic_form (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖toEuclid ((1 - akltCapEdgeIsometry * akltCapEdgeIsometryᴴ) * akltCapPreVector M)‖ ^ 2 =
      (8 / 9 : ℝ) * ‖toEuclid
        (M - ((1 / 2 : ℂ) * M.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ))‖ ^ 2 := by
  set W := akltCapEdgeIsometry; set X := akltCapPreVector M
  let E := Kraus.mapLM akltCartesianNormalized
  have hWX : ∀ N, Wᴴ * akltCapPreVector N = E N := fun N => by
    ext a b; simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, W, E,
      akltCapEdgeIsometry, akltCapPreVector, of_apply, Kraus.transferMap_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← conjTranspose_apply, akltCartesianNormalized_conjTranspose]
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hE1 : E 1 = 1 := by
    rw [show E 1 = _ from akltCartesianNormalized_transferMap_eq 1,
      show (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 by simp [Matrix.trace]]; simp
  have hW : Wᴴ * W = 1 := by
    simpa [show akltCapPreVector 1 = W by ext ⟨i, a⟩ b; simp [W, akltCapPreVector,
      akltCapEdgeIsometry], hE1] using hWX 1
  have hXX : (Xᴴ * X).trace = (Mᴴ * M).trace := by
    rw [show (Xᴴ * X).trace = ∑ i, ((M * akltCartesianNormalized i)ᴴ *
          (M * akltCartesianNormalized i)).trace by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          conjTranspose_apply, X, akltCapPreVector, of_apply]; exact Finset.sum_comm,
      ← Matrix.mul_one (Mᴴ * M), ← hE1, Kraus.transferMap_apply, Matrix.mul_sum, trace_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc Mᴴ M, Matrix.mul_one]
  rw [normSq_toEuclid, conjTranspose_mul, show (1 - W * Wᴴ)ᴴ = 1 - W * Wᴴ by
      simp [conjTranspose_sub], Matrix.mul_assoc, ← Matrix.mul_assoc (1 - W * Wᴴ),
    show (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, sub_self, sub_zero],
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, hXX,
    show (Xᴴ * (W * Wᴴ * X)).trace = ((E M)ᴴ * E M).trace by
      rw [← hWX M, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, X],
    show (Mᴴ * M).trace - ((E M)ᴴ * E M).trace = ((8 / 9 : ℝ) : ℂ) *
        ((M - ((1 / 2 : ℂ) * M.trace) • 1)ᴴ * (M - ((1 / 2 : ℂ) * M.trace) • 1)).trace by
      simp only [E, akltCartesianNormalized_transferMap_eq, Matrix.trace, diag_apply,
        Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        conjTranspose_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, ite_true,
        ite_false, smul_eq_mul, star_sub, star_add, star_mul', star_div₀, star_one, star_zero,
        star_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
    normSq_toEuclid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def finSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
  ⟨fun f => (f 0, fun j => f j.succ), fun p => Fin.cons p.1 p.2,
    fun f => by ext k; exact Fin.cases rfl (fun _ => rfl) k, fun p => by ext <;> simp⟩

private lemma akltWordSum_eq_transferMap_pow (N : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ σ : Fin N → Fin 3, Kraus.evalWord akltCartesianNormalized (List.ofFn σ) * X *
        (Kraus.evalWord akltCartesianNormalized (List.ofFn σ))ᴴ =
      (Kraus.mapLM akltCartesianNormalized ^ N) X := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih, Kraus.transferMap_apply,
      Fintype.sum_equiv (finSuccEquiv (Fin 3) n) _ (fun p => Kraus.evalWord akltCartesianNormalized
        (List.ofFn (Fin.cons p.1 p.2)) * X *
        (Kraus.evalWord akltCartesianNormalized (List.ofFn (Fin.cons p.1 p.2)))ᴴ)
        (fun σ => by simp [finSuccEquiv]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Kraus.evalWord_cons, conjTranspose_mul,
      Matrix.mul_assoc]; rw [← Finset.mul_sum]; simp_rw [← Matrix.mul_assoc]
    rw [← Finset.sum_mul]; simp only [Matrix.mul_assoc]

/-- Reduced state on `A × D` of a tripartite pure vector `ψ` on `A × (C × D)`. -/
def pureMarginalAD {A C D : Type*} [Fintype C] (ψ : A × (C × D) → ℂ) :
    Matrix (A × D) (A × D) ℂ :=
  partialTraceRight (vecMulVec (fun p : (A × D) × C => ψ (p.1.1, p.2, p.1.2))
    (star fun p : (A × D) × C => ψ (p.1.1, p.2, p.1.2)))

/-- Normalized capped open AKLT row state on `Fin 2 × (Fin N → Fin 3) × Fin 2`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 47. -/
def akltCappedRowState (N : ℕ) : Fin 2 × ((Fin N → Fin 3) × Fin 2) → ℂ :=
  fun ⟨a, σ, b⟩ =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * Kraus.evalWord akltCartesianNormalized (List.ofFn σ) a b

/-- Rank-1 maximally entangled Bell projector `|Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
def akltBellProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (1 / 2 : ℂ) else 0

private def akltBellProjInt : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

private lemma akltBellProj_eq_complexOfInt :
    akltBellProj = (1 / 2 : ℂ) • complexOfInt akltBellProjInt := by
  ext p q
  simp only [akltBellProj, akltBellProjInt, of_apply, Matrix.smul_apply, complexOfInt_apply,
    smul_eq_mul]
  split_ifs <;> simp

private lemma akltBellProj_props :
    akltBellProj.IsHermitian ∧ akltBellProj * akltBellProj = akltBellProj := by
  rw [akltBellProj_eq_complexOfInt]
  constructor
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_complexOfInt,
      show akltBellProjIntᵀ = akltBellProjInt by decide +kernel]
    norm_num
  · rw [Matrix.smul_mul, Matrix.mul_smul, ← complexOfInt_mul,
      show akltBellProjInt * akltBellProjInt = akltBellProjInt + akltBellProjInt by decide +kernel,
      complexOfInt_add, ← two_smul ℂ, smul_smul, smul_smul]
    norm_num

private lemma partialTrace_smul_akltBellProj_add (x y : ℂ) :
    partialTraceRight (x • akltBellProj + y • (1 - akltBellProj)) =
        ((x + 3 * y) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      partialTraceLeft (x • akltBellProj + y • (1 - akltBellProj)) =
        ((x + 3 * y) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> (
    ext a b
    simp only [partialTraceRight_apply, partialTraceLeft_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, akltBellProj, of_apply, Prod.mk.injEq,
      smul_eq_mul]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, and_true, and_false, zero_ne_one, one_ne_zero,
        ↓reduceIte] <;> ring)

/-- Reduced boundary cap density matrix `ρ_{AD}^{(N)} = Tr_C |ψ_N⟩⟨ψ_N|` on `Fin 2 × Fin 2`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 47. -/
def akltCapDensity (N : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureMarginalAD (akltCappedRowState N)

private lemma inv_sqrt_two_mul_star :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num)]; norm_num

/-- **Exact Bell-basis decomposition**: with `t = (-1/3)^N`,
`ρ_{AD}^{(N)} = ((1 + 3t)/4) |Φ⁺⟩⟨Φ⁺| + ((1 - t)/4) (I - |Φ⁺⟩⟨Φ⁺|)`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 47. -/
theorem akltCapDensity_eq_bell_decomp (N : ℕ) : let t : ℝ := (-1 / 3 : ℝ) ^ N
    akltCapDensity N =
      (((1 + 3 * t) / 4 : ℝ) : ℂ) • akltBellProj +
        (((1 - t) / 4 : ℝ) : ℂ) • (1 - akltBellProj) := by
  intro t; ext ⟨a, b⟩ ⟨a', b'⟩
  have hent : akltCapDensity N (a, b) (a', b') = (1 / 2 : ℂ) *
      ((Kraus.mapLM akltCartesianNormalized ^ N) (Matrix.single b b' (1 : ℂ))) a a' := by
    rw [← akltWordSum_eq_transferMap_pow]
    simp only [akltCapDensity, pureMarginalAD, partialTraceRight_apply, vecMulVec_apply,
      akltCappedRowState, Pi.star_apply, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show (Kraus.evalWord akltCartesianNormalized (List.ofFn σ) * Matrix.single b b' (1 : ℂ) *
        (Kraus.evalWord akltCartesianNormalized (List.ofFn σ))ᴴ) a a' =
        Kraus.evalWord akltCartesianNormalized (List.ofFn σ) a b *
          star (Kraus.evalWord akltCartesianNormalized (List.ofFn σ) a' b') by
      simp only [Matrix.mul_apply, single_apply, conjTranspose_apply, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> norm_num, star_mul', ← inv_sqrt_two_mul_star]; ring
  rw [hent, akltCartesianNormalized_transferMap_pow,
    show (Matrix.single b b' (1 : ℂ)).trace = if b = b' then (1 : ℂ) else 0 by
      simp only [Matrix.trace, diag_apply, single_apply, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> norm_num, show ((-1 / 3 : ℂ) ^ N) = (t : ℂ) by simp [t]]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, akltBellProj,
    of_apply, single_apply, Prod.mk.injEq, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat,
    eq_comm (a := b) (b := a), eq_comm (a := b') (b := a')]
  by_cases hP : a = b ∧ a' = b' <;> simp only [hP, and_self, ↓reduceIte] <;>
    by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp only [ha, hb, and_self, and_true, and_false, ↓reduceIte] <;> ring

/-- The Bell basis of two spins one half without normalization, with integer entries. -/
def akltBellMatInt : Matrix (Fin 2 × Fin 2) (Fin 4) ℤ :=
  Matrix.of fun (p : Fin 2 × Fin 2) (k : Fin 4) => match p, k with
    | (0, 0), 0 => 1 | (1, 1), 0 => 1 | (0, 0), 1 => 1 | (1, 1), 1 => -1
    | (0, 1), 2 => 1 | (1, 0), 2 => 1 | (0, 1), 3 => 1 | (1, 0), 3 => -1 | _, _ => 0

/-- The Bell basis of two spins one half without normalization. -/
def akltBellMat : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := complexOfInt akltBellMatInt

/-- Bell-basis unitary `U_Bell` diagonalizing `ρ_{AD}^{(N)}`. -/
def akltBellUnitary : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • akltBellMat

/-- **Exact boundary cap density spectrum**: `U_Bell` is unitary and diagonalizes `ρ_{AD}^{(N)}`
with eigenvalues `((1 + 3t)/4, (1 - t)/4, (1 - t)/4, (1 - t)/4)` for `t = (-1/3)^N`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 47. -/
theorem akltCapDensity_bell_spectrum (N : ℕ) : let t : ℝ := (-1 / 3 : ℝ) ^ N
    akltBellUnitaryᴴ * akltBellUnitary = 1 ∧
    akltBellUnitaryᴴ * akltCapDensity N * akltBellUnitary = Matrix.diagonal fun k : Fin 4 =>
      if k = 0 then (((1 + 3 * t) / 4 : ℝ) : ℂ) else (((1 - t) / 4 : ℝ) : ℂ) := by
  intro t; let U := akltBellUnitary; let B := akltBellMat
  have hBB : Bᴴ * B = (2 : ℂ) • 1 := by
    rw [show B = complexOfInt akltBellMatInt from rfl, conjTranspose_complexOfInt,
      ← complexOfInt_mul, show akltBellMatIntᵀ * akltBellMatInt = 1 + 1 by decide +kernel,
      complexOfInt_add, complexOfInt_one, two_smul]
  have hBPB : Bᴴ * akltBellProj * B =
      Matrix.diagonal fun k : Fin 4 => if k = 0 then (2 : ℂ) else 0 := by
    rw [show B = complexOfInt akltBellMatInt from rfl, conjTranspose_complexOfInt,
      akltBellProj_eq_complexOfInt, Matrix.mul_smul, Matrix.smul_mul, ← complexOfInt_mul,
      ← complexOfInt_mul, show akltBellMatIntᵀ * akltBellProjInt * akltBellMatInt =
        Matrix.diagonal fun k : Fin 4 => if k = 0 then 4 else 0 by decide +kernel]
    ext i j
    simp only [Matrix.smul_apply, complexOfInt_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hU : Uᴴ * U = 1 := by
    simp only [U, B, akltBellUnitary, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hBB]; rw [← mul_assoc, inv_sqrt_two_mul_star]; norm_num
  refine ⟨hU, ?_⟩
  rw [akltCapDensity_eq_bell_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hU,
    show Uᴴ * akltBellProj * U = (1 / 2 : ℂ) • (Bᴴ * akltBellProj * B) by
      simp only [U, B, akltBellUnitary, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, inv_sqrt_two_mul_star], hBPB]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
    Matrix.one_apply, smul_eq_mul, t]
  by_cases hij : i = j
  · by_cases hj : j = 0 <;> simp [hij, hj]
  · simp [hij]

/-- Both boundary spins of the capped open AKLT row have maximally mixed marginals `I₂ / 2`. -/
theorem akltCapDensity_marginals (N : ℕ) :
    partialTraceRight (akltCapDensity N) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    partialTraceLeft (akltCapDensity N) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [akltCapDensity_eq_bell_decomp]
  have h (t : ℝ) : ((((1 + 3 * t) / 4 : ℝ) : ℂ) + 3 * (((1 - t) / 4 : ℝ) : ℂ)) / 2 = 1 / 2 := by
    push_cast; ring
  exact ⟨by rw [(partialTrace_smul_akltBellProj_add _ _).1, h],
    by rw [(partialTrace_smul_akltBellProj_add _ _).2, h]⟩

private lemma abs_neg_third_pow_le {N k : ℕ} (h : k ≤ N) :
    |(-1 / 3 : ℝ) ^ N| ≤ (1 / 3 : ℝ) ^ k := by
  rw [abs_pow, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-! ### Optimal recovery fidelity and `b`-row collar-width lower bound -/

/-- Single-row optimal squared fidelity
`g_N = ((√(1 + 3t) + 3√(1 - t)) / 4)²` (`t = (-1/3)^N`).
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 51. -/
def akltOptimalSquaredFidelity (N : ℕ) : ℝ :=
  ((Real.sqrt (1 + 3 * (-1 / 3 : ℝ) ^ N) + 3 * Real.sqrt (1 - (-1 / 3 : ℝ) ^ N)) / 4) ^ 2

/-- The `b`-row parallel capped open AKLT pure state. -/
def akltParallelRowsState (b N : ℕ) :
    (Fin b → Fin 2) × ((Fin b → (Fin N → Fin 3)) × (Fin b → Fin 2)) → ℂ :=
  fun ⟨a, c, d⟩ => ∏ r : Fin b, akltCappedRowState N (a r, c r, d r)

private def akltCapSqrt (N : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Real.sqrt ((1 + 3 * (-1 / 3 : ℝ) ^ N) / 4) : ℂ) • akltBellProj +
    (Real.sqrt ((1 - (-1 / 3 : ℝ) ^ N) / 4) : ℂ) • (1 - akltBellProj)

private def akltParallelCapSqrt (b N : ℕ) :
    Matrix ((Fin b → Fin 2) × (Fin b → Fin 2)) ((Fin b → Fin 2) × (Fin b → Fin 2)) ℂ :=
  Matrix.of fun p q => ∏ r : Fin b, akltCapSqrt N (p.1 r, p.2 r) (q.1 r, q.2 r)

private lemma trace_vecMulVec_self_star {α : Type*} [Fintype α] (u : α → ℂ) :
    (vecMulVec u (star u)).trace = star u ⬝ᵥ u := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma piProd_sum_diag {b : ℕ} {c : ℂ} (f : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hf : ∀ x y, ∑ z : Fin 2, f x y z = if x = y then c else 0) (a a' : Fin b → Fin 2) :
    (∑ d : Fin b → Fin 2, ∏ r : Fin b, f (a r) (a' r) (d r)) =
      (c ^ b • (1 : Matrix (Fin b → Fin 2) (Fin b → Fin 2) ℂ)) a a' := by
  rw [← Fintype.prod_sum fun r z => f (a r) (a' r) z]; simp_rw [hf]; by_cases h : a = a'
  · subst h; simp
  · simp only [Matrix.smul_apply, Matrix.one_apply, h, ite_false, smul_zero]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma akltCapSqrt_props (N : ℕ) :
    (akltCapSqrt N).PosSemidef ∧ akltCapSqrt N * akltCapSqrt N = akltCapDensity N ∧
    partialTraceLeft (akltCapSqrt N) =
      (Real.sqrt (akltOptimalSquaredFidelity N) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h12 : 0 ≤ (1 + 3 * (-1 / 3 : ℝ) ^ N) / 4 ∧ 0 ≤ (1 - (-1 / 3 : ℝ) ^ N) / 4 := by
    rcases N with _ | n
    · norm_num
    · have ht : |(-1 / 3 : ℝ) ^ (n + 1)| ≤ 1 / 3 :=
        (abs_neg_third_pow_le (by omega : 1 ≤ n + 1)).trans_eq (by norm_num)
      exact ⟨by linarith [neg_le_of_abs_le ht], by linarith [le_of_abs_le ht]⟩
  have hP1i : (1 - akltBellProj) * (1 - akltBellProj) = 1 - akltBellProj := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      akltBellProj_props.2, sub_self, sub_zero]
  refine ⟨by simpa only [akltCapSqrt, Complex.coe_smul] using
      ((isOrthogonalProjection_posSemidef akltBellProj_props).smul
        (Real.sqrt_nonneg _)).add ((isOrthogonalProjection_posSemidef
          ⟨isHermitian_one.sub akltBellProj_props.1, hP1i⟩).smul (Real.sqrt_nonneg _)),
    by simp only [akltCapSqrt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
         akltBellProj_props.2, hP1i, show akltBellProj * (1 - akltBellProj) = 0 by
           rw [Matrix.mul_sub, Matrix.mul_one, akltBellProj_props.2, sub_self],
         show (1 - akltBellProj) * akltBellProj = 0 by
           rw [Matrix.sub_mul, Matrix.one_mul, akltBellProj_props.2, sub_self],
         smul_zero, add_zero, zero_add, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt h12.1,
         Real.mul_self_sqrt h12.2, akltCapDensity_eq_bell_decomp], ?_⟩
  rw [akltCapSqrt, (partialTrace_smul_akltBellProj_add _ _).2, akltOptimalSquaredFidelity,
    Real.sqrt_sq (by positivity), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  congr 1; push_cast; ring

private lemma akltParallelRows_data (b N : ℕ) :
    partialTraceRight (vecMulVec (akltParallelRowsState b N) (star (akltParallelRowsState b N))) =
      ((2 : ℝ) ^ b)⁻¹ • (1 : Matrix (Fin b → Fin 2) (Fin b → Fin 2) ℂ) ∧
    (akltParallelCapSqrt b N).PosSemidef ∧
    akltParallelCapSqrt b N * akltParallelCapSqrt b N =
      pureMarginalAD (akltParallelRowsState b N) ∧
    partialTraceLeft (akltParallelCapSqrt b N) =
      (Real.sqrt (akltOptimalSquaredFidelity N) ^ b : ℝ) •
        (1 : Matrix (Fin b → Fin 2) (Fin b → Fin 2) ℂ) ∧
    (akltParallelCapSqrt b N).trace =
      (((2 : ℝ) ^ b * Real.sqrt (akltOptimalSquaredFidelity N) ^ b : ℝ) : ℂ) := by
  let e : (Fin b → Fin 2) × (Fin b → Fin 2) ≃ (Fin b → Fin 2 × Fin 2) :=
    ⟨fun p r => (p.1 r, p.2 r), fun f => (fun r => (f r).1, fun r => (f r).2),
      fun _ => rfl, fun _ => rfl⟩
  let P : ∀ k, Matrix (Fin k → Fin 2 × Fin 2) (Fin k → Fin 2 × Fin 2) ℂ :=
    fun k => Matrix.of fun f g => ∏ r : Fin k, akltCapSqrt N (f r) (g r)
  have hmargAD : ∀ p q, pureMarginalAD (akltParallelRowsState b N) p q =
      ∏ r : Fin b, akltCapDensity N (p.1 r, p.2 r) (q.1 r, q.2 r) := by
    rintro ⟨a, d⟩ ⟨a', d'⟩
    simp only [pureMarginalAD, partialTraceRight_apply, vecMulVec_apply, akltParallelRowsState,
      Pi.star_apply, akltCapDensity, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun r σ => akltCappedRowState N (a r, σ, d r) *
      (starRingEnd ℂ) (akltCappedRowState N (a' r, σ, d' r))).symm
  have hPpos : ∀ k, (P k).PosSemidef := fun k => by
    induction k with
    | zero => exact (show P 0 = 1 by ext f g; simp [P, Matrix.one_apply, Subsingleton.elim f g]) ▸
        PosSemidef.one
    | succ m ih => exact (show P (m + 1) = (akltCapSqrt N ⊗ₖ P m).submatrix (finSuccEquiv _ m)
        (finSuccEquiv _ m) by ext f g; simp [P, finSuccEquiv, Fin.prod_univ_succ]) ▸
        ((akltCapSqrt_props N).1.kronecker ih).submatrix (finSuccEquiv _ m)
  have hS_trL : partialTraceLeft (akltParallelCapSqrt b N) =
      (Real.sqrt (akltOptimalSquaredFidelity N) ^ b : ℝ) • 1 := by
    rw [← Complex.coe_smul]; ext d d'; rw [partialTraceLeft_apply]
    have h1 : ∀ x y, ∑ a : Fin 2, akltCapSqrt N (a, x) (a, y) =
        if x = y then (Real.sqrt (akltOptimalSquaredFidelity N) : ℂ) else 0 := fun x y => by
      simpa [partialTraceLeft_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M x y) (akltCapSqrt_props N).2.2
    simpa [akltParallelCapSqrt] using piProd_sum_diag _ h1 d d'
  refine ⟨?_, (hPpos b).submatrix e, ?_, hS_trL, by
    rw [← trace_partialTraceLeft, hS_trL, ← Complex.coe_smul, trace_smul, trace_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]; push_cast; ring⟩
  · rw [show partialTraceRight (vecMulVec (akltParallelRowsState b N)
        (star (akltParallelRowsState b N))) =
        partialTraceRight (pureMarginalAD (akltParallelRowsState b N)) by
      ext x y; simp only [partialTraceRight_apply, pureMarginalAD, vecMulVec_apply, Pi.star_apply,
        Fintype.sum_prod_type]; exact Finset.sum_comm, ← Complex.coe_smul]
    ext a a'; rw [partialTraceRight_apply]; simp_rw [hmargAD]
    simpa [inv_pow] using piProd_sum_diag (c := (1 / 2 : ℂ))
      (fun x y d => akltCapDensity N (x, d) (y, d)) (fun x y => by
        simpa [partialTraceRight_apply, Matrix.one_apply] using congrArg
          (fun M : Matrix (Fin 2) (Fin 2) ℂ => M x y) (akltCapDensity_marginals N).1) a a'
  · change (P b).submatrix e e * (P b).submatrix e e = pureMarginalAD (akltParallelRowsState b N)
    rw [submatrix_mul_equiv (P b) (P b) e e e]; ext p q; rw [hmargAD]
    simp only [submatrix_apply, Matrix.mul_apply, P, of_apply, e, Equiv.coe_fn_mk]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun r x =>
      akltCapSqrt N (p.1 r, p.2 r) x * akltCapSqrt N x (q.1 r, q.2 r)]
    exact Finset.prod_congr rfl fun r _ => congrArg
      (fun M : Matrix _ _ ℂ => M (p.1 r, p.2 r) (q.1 r, q.2 r)) (akltCapSqrt_props N).2.1

/-- **Exact `b`-row cap fidelity attainment**:
`F(ρ_{AD}^{⊗ b}, ρ_A ⊗ (I/2)^{⊗ b})² = g_N^b`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 49–54. -/
theorem akltParallelRows_cap_rootFidelity_sq_eq (b N : ℕ) :
    let ρA := partialTraceRight (vecMulVec (akltParallelRowsState b N)
      (star (akltParallelRowsState b N)))
    rootFidelity (pureMarginalAD (akltParallelRowsState b N))
      (ρA ⊗ₖ (((2 : ℝ) ^ b)⁻¹ •
        (1 : Matrix (Fin b → Fin 2) (Fin b → Fin 2) ℂ))) ^ 2 =
      akltOptimalSquaredFidelity N ^ b := by
  intro ρA; obtain ⟨hmargA, hSpos, hSS, -, hS_tr⟩ := akltParallelRows_data b N
  let A := Fin b → Fin 2; let c : ℝ := ((2 : ℝ) ^ b)⁻¹
  let σ₀ : Matrix A A ℂ := c • 1; set S := akltParallelCapSqrt b N
  set g := akltOptimalSquaredFidelity N; set ρ₁ := pureMarginalAD (akltParallelRowsState b N)
  let e := Fintype.equivFin (A × A)
  have hρ₁ : ρ₁.PosSemidef := (show Sᴴ * S = ρ₁ by rw [hSpos.isHermitian.eq, hSS]) ▸
    posSemidef_conjTranspose_mul_self S
  have hσ₀ : σ₀.PosSemidef := PosSemidef.one.smul (by positivity)
  have hM : (reindex e e (c • S)).PosSemidef := (hSpos.smul (by positivity)).submatrix e.symm
  have hAbsM : (CFC.abs (reindex e e (c • S))).trace.re = (reindex e e (c • S)).trace.re := by
    rw [CFC.abs_of_nonneg (reindex e e (c • S)) hM.nonneg]
  have hTrM : traceNorm (reindex e e (c • S)) = (reindex e e (c • S)).trace.re := by
    rw [traceNorm_eq_re_trace_abs, hAbsM]
  rw [show ρA = σ₀ from hmargA, rootFidelity,
    (CFC.sqrt_eq_iff ρ₁ S hρ₁.nonneg hSpos.nonneg).mpr hSS,
    (CFC.sqrt_eq_iff (σ₀ ⊗ₖ σ₀) (c • 1) (hσ₀.kronecker hσ₀).nonneg
      (PosSemidef.one.smul (by positivity)).nonneg).mpr (by
        simp [σ₀, c, ← Complex.coe_smul, smul_kronecker, kronecker_smul, smul_smul]),
    Matrix.mul_smul, Matrix.mul_one]
  change (traceNorm (reindex e e (c • S))) ^ 2 = _
  rw [hTrM, trace_reindex, ← Complex.coe_smul, trace_smul, hS_tr,
    smul_eq_mul, show (c : ℂ) * (((2 : ℝ) ^ b * Real.sqrt g ^ b : ℝ) : ℂ) =
      ((Real.sqrt g ^ b : ℝ) : ℂ) by
      simp only [c]; push_cast; field_simp [show (2 : ℂ) ^ b ≠ 0 by positivity],
    Complex.ofReal_re, ← pow_mul, mul_comm b 2, pow_mul,
    Real.sq_sqrt (show 0 ≤ g from sq_nonneg _)]

private lemma rootFidelity_pure_left_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    rootFidelity (vecMulVec ψ (star ψ)) σ ^ 2 ≤ (star ψ ⬝ᵥ (σ *ᵥ ψ)).re := by
  let v : Matrix n Unit ℂ := Matrix.of fun i _ => ψ i
  have hP : vecMulVec ψ (star ψ) = v * vᴴ := by ext i j; simp [v, Matrix.mul_apply, vecMulVec_apply]
  have hv1 : vᴴ * v = 1 := by ext _ _; simpa [v, Matrix.mul_apply, dotProduct] using hψ
  have hP_pos := posSemidef_vecMulVec_self_star ψ
  obtain ⟨U, hU, hUtr⟩ :=
    exists_mem_unitaryGroup_trace_eq_rootFidelity (vecMulVec ψ (star ψ)) σ
  set S := CFC.sqrt σ; have hSh : Sᴴ = S := conjTranspose_cfc_sqrt σ
  have htr : ((Uᴴ * v)ᴴ * (S * v)).trace =
      (rootFidelity (vecMulVec ψ (star ψ)) σ : ℂ) := by
    rw [← hUtr, (CFC.sqrt_eq_iff _ (v * vᴴ) hP_pos.nonneg (hP ▸ hP_pos).nonneg).mpr
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv1, Matrix.one_mul, ← hP])]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hSh]
    rw [trace_mul_comm (vᴴ * U) (S * v)]; simp only [Matrix.mul_assoc]
  have hcs := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (toEuclid (Uᴴ * v)) (toEuclid (S * v))) 2
  rwa [inner_toEuclid, htr, Complex.norm_of_nonneg (rootFidelity_nonneg _ _), mul_pow,
    normSq_toEuclid, normSq_toEuclid, show (Uᴴ * v)ᴴ * (Uᴴ * v) = 1 by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
        ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, Matrix.one_mul, hv1],
    show (1 : Matrix Unit Unit ℂ).trace.re = 1 by simp [Matrix.trace], one_mul,
    show ((S * v)ᴴ * (S * v)).trace = star ψ ⬝ᵥ (σ *ᵥ ψ) by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hSh,
        CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
      simp [Matrix.trace, Matrix.mul_apply, v, dotProduct, mulVec]] at hcs

/-- **Exact `b`-row recovery upper bound against arbitrary joint CPTP channels**: for every
`b, N : ℕ` and every joint CPTP channel `R`, the squared recovery fidelity is at most `g_N^b`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 49–54. -/
theorem akltParallelRows_recovery_sq_fidelity_le (b N : ℕ)
    (R : Matrix (Fin b → Fin N → Fin 3) (Fin b → Fin N → Fin 3) ℂ →ₗ[ℂ]
      Matrix ((Fin b → Fin N → Fin 3) × (Fin b → Fin 2))
        ((Fin b → Fin N → Fin 3) × (Fin b → Fin 2)) ℂ) (hR : IsChannel R) :
    rootFidelity (vecMulVec (akltParallelRowsState b N) (star (akltParallelRowsState b N)))
      (idTensorMap R (marginalAC (vecMulVec (akltParallelRowsState b N)
        (star (akltParallelRowsState b N))))) ^ 2 ≤ akltOptimalSquaredFidelity N ^ b := by
  obtain ⟨r, K, hKform, hKres⟩ := hR.exists_kraus_normalized
  obtain ⟨hmargA, hSpos, hSS, hS_trL, hS_tr⟩ := akltParallelRows_data b N
  let A := Fin b → Fin 2; let C := Fin b → Fin N → Fin 3; let D := Fin b → Fin 2
  set ψ := akltParallelRowsState b N; set S := akltParallelCapSqrt b N
  set g := akltOptimalSquaredFidelity N; let ρ := vecMulVec ψ (star ψ)
  let Ψ : Matrix (A × D) C ℂ := Matrix.of fun ⟨a, d'⟩ c => ψ (a, c, d')
  let V : Matrix (Fin r × (C × D)) C ℂ := Matrix.of fun ⟨e, p⟩ c => K e p c
  let X : Matrix (A × D) (Fin r × (C × D)) ℂ := Ψ * Vᵀ
  let M : Matrix (A × (C × D)) (Fin r × D) ℂ :=
    Matrix.of fun ⟨a, p⟩ ⟨e, d'⟩ => X (a, d') (e, p)
  let w : Fin r × D → ℂ := Mᴴ *ᵥ ψ; set t : ℝ := (star w ⬝ᵥ w).re
  have hmat : idTensorMap R (marginalAC ρ) = M * Mᴴ := by
    ext ⟨a₁, p₁⟩ ⟨a₂, p₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [idTensorMap_apply, hKform, Matrix.sum_apply, Matrix.mul_apply, bipartiteBlock_apply,
      marginalAC, partialTraceRight_apply, submatrix_apply, Equiv.prodAssoc_apply, ρ,
      vecMulVec_apply, conjTranspose_apply, M, X, Ψ, V, transpose_apply, of_apply, Pi.star_apply,
      star_sum, star_mul']
    refine Finset.sum_congr rfl fun e _ => ?_; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hstarw : star ψ ᵥ* M = star w := by
    ext ed; simp only [w, vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have ht_nn : 0 ≤ t := (Complex.nonneg_iff.mp
    (trace_vecMulVec_self_star w ▸ (posSemidef_vecMulVec_self_star w).trace_nonneg)).1
  have hw_real : star w ⬝ᵥ w = (t : ℂ) := by
    rw [← trace_vecMulVec_self_star,
      (posSemidef_vecMulVec_self_star w).isHermitian.trace_eq_ofReal_re, trace_vecMulVec_self_star]
  let σD : Matrix D D ℂ := partialTraceLeft (vecMulVec (star w) w)
  let Y : Matrix (A × D) (Fin r × (C × D)) ℂ :=
    Matrix.of fun ⟨a, d'⟩ ⟨e, p⟩ => ψ (a, p) * star (w (e, d'))
  have hX : X * Xᴴ = pureMarginalAD ψ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
      show Vᵀ * (Vᵀ)ᴴ = 1 by
        ext c₀ c₁; rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simpa [V, conjTranspose_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply,
          mul_comm, eq_comm] using congrArg (fun N : Matrix C C ℂ => N c₁ c₀) hKres, Matrix.one_mul]
    ext ⟨a, d'⟩ ⟨a', d''⟩
    simp [Ψ, pureMarginalAD, partialTraceRight_apply, vecMulVec_apply, Matrix.mul_apply,
      conjTranspose_apply]; rfl
  have hY : Y * Yᴴ = (((2 : ℝ) ^ b)⁻¹ • (1 : Matrix A A ℂ)) ⊗ₖ σD := by
    rw [← hmargA]; ext ⟨a, d'⟩ ⟨a', d''⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [conjTranspose_apply, Y, of_apply, kroneckerMap_apply, partialTraceRight_apply,
      partialTraceLeft_apply, vecMulVec_apply, σD, Pi.star_apply, star_mul', star_star]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let Q := hSpos.isHermitian.cfc Real.sqrt; let R' := hSpos.supportInvSqrt
  have hQh : Qᴴ = Q := hSpos.cfc_sqrt_isHermitian.eq
  have hPX : hSpos.supportProj * X = X := by
    have hv : toEuclid ((1 - hSpos.supportProj) * X) = 0 :=
      norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
        rw [normSq_toEuclid, trace_mul_comm, conjTranspose_mul,
          show (1 - hSpos.supportProj)ᴴ = 1 - hSpos.supportProj from
            hSpos.isHermitian.one_sub_supportProj_isHermitian.eq,
          Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ, hX, ← hSS,
          ← Matrix.mul_assoc _ (S * S), ← Matrix.mul_assoc _ S,
          show (1 - hSpos.supportProj) * S = 0 from
            hSpos.isHermitian.one_sub_supportProj_mul_self,
          Matrix.zero_mul, Matrix.zero_mul, trace_zero, Complex.zero_re]
    exact (sub_eq_zero.mp (by simpa [Matrix.sub_mul] using (show (1 - hSpos.supportProj) * X = 0 by
      ext i j; exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) hv))).symm
  have hov : (Yᴴ * X).trace = (t : ℂ) := by
    let σ : (Fin r × (C × D)) × (A × D) ≃ (Fin r × D) × (A × (C × D)) :=
      ⟨fun ⟨⟨e, p⟩, ⟨a, d'⟩⟩ => ⟨⟨e, d'⟩, ⟨a, p⟩⟩,
        fun ⟨⟨e, d'⟩, ⟨a, p⟩⟩ => ⟨⟨e, p⟩, ⟨a, d'⟩⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← hw_real, show (Yᴴ * X).trace = ∑ q : (Fin r × (C × D)) × (A × D),
        Yᴴ q.1 q.2 * X q.2 q.1 by rw [Fintype.sum_prod_type]; simp [Matrix.trace, Matrix.mul_apply],
      Fintype.sum_equiv σ _ (fun q => w q.1 * (star (ψ q.2) * M q.2 q.1))
        (fun ⟨⟨e, p⟩, ⟨a, d'⟩⟩ => by simp [σ, Y, M]; ring), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]; refine Finset.sum_congr rfl fun ed _ => ?_
    rw [show ∑ x, star (ψ x) * M x ed = (star ψ ᵥ* M) ed from rfl, hstarw, Pi.star_apply,
      mul_comm]
  have hcs := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (toEuclid (Q * Y)) (toEuclid (R' * X))) 2
  rw [inner_toEuclid, show (Q * Y)ᴴ * (R' * X) = Yᴴ * X by
      rw [conjTranspose_mul, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc Q R',
        hSpos.cfc_sqrt_mul_supportInvSqrt, hPX],
    hov, Complex.norm_of_nonneg ht_nn, mul_pow, normSq_toEuclid, normSq_toEuclid,
    show ((Q * Y)ᴴ * (Q * Y)).trace =
        ((((2 : ℝ) ^ b)⁻¹ * (Real.sqrt g ^ b * t) : ℝ) : ℂ) by
      rw [trace_mul_comm, conjTranspose_mul, hQh, Matrix.mul_assoc Q Y, ← Matrix.mul_assoc Y Yᴴ,
        hY, trace_mul_comm Q, Matrix.mul_assoc _ Q Q, hSpos.cfc_sqrt_mul_self, ← Complex.coe_smul,
        smul_kronecker, Matrix.smul_mul, trace_smul, smul_eq_mul, ← rightKroneckerEmbed_apply,
        trace_rightKroneckerEmbed_mul, hS_trL, ← Complex.coe_smul, Matrix.mul_smul,
        Matrix.mul_one, trace_smul, show σD.trace = (t : ℂ) by
          rw [trace_partialTraceLeft, Matrix.trace]; exact hw_real, smul_eq_mul]; push_cast; ring,
    show ((R' * X)ᴴ * (R' * X)).trace = S.trace by
      rw [trace_mul_comm, conjTranspose_mul, hSpos.supportInvSqrt_isHermitian.eq,
        Matrix.mul_assoc R' X, ← Matrix.mul_assoc X Xᴴ, hX, ← hSS, trace_mul_comm R',
        Matrix.mul_assoc (S * S) R' R', trace_mul_comm (S * S), ← Matrix.mul_assoc (R' * R') S S,
        hSpos.supportInvSqrt_sq_mul_self, hSpos.isHermitian.supportProj_mul_self],
    hS_tr, Complex.ofReal_re, Complex.ofReal_re,
    show ((2 : ℝ) ^ b)⁻¹ * (Real.sqrt g ^ b * t) * ((2 : ℝ) ^ b * Real.sqrt g ^ b) =
        g ^ b * t by
      field_simp [show (2 : ℝ) ^ b ≠ 0 by positivity]
      rw [← pow_mul, mul_comm b 2, pow_mul, Real.sq_sqrt (show 0 ≤ g from sq_nonneg _)]; ring]
    at hcs
  rw [hmat]; refine (rootFidelity_pure_left_sq_le (by
      rw [← trace_vecMulVec_self_star, ← trace_partialTraceRight, hmargA, ← Complex.coe_smul,
        trace_smul, trace_one, smul_eq_mul]; simp)
    (by simpa using posSemidef_conjTranspose_mul_self Mᴴ)).trans ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, hstarw]; change t ≤ _
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · rw [← ht0]; exact pow_nonneg (sq_nonneg _) b
  · nlinarith

/-- Rationalized defect `1 - g_N = (3/2) 9^{-N} / ((1 + t) + √((1 + 3t)(1 - t)))` and
bound `g_N ≤ 1 - (27/40) 9^{-N}` (`N ≥ 1`).
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, lines 51–52. -/
theorem akltOptimalSquaredFidelity_defect_bounds {N : ℕ} (hN : 1 ≤ N) :
    let t : ℝ := (-1 / 3 : ℝ) ^ N
    1 - akltOptimalSquaredFidelity N =
      (3 / 2 : ℝ) * (9 : ℝ)⁻¹ ^ N / ((1 + t) + Real.sqrt ((1 + 3 * t) * (1 - t))) ∧
    akltOptimalSquaredFidelity N ≤ 1 - (27 / 40 : ℝ) * (9 : ℝ)⁻¹ ^ N := by
  intro t; have ht_abs : |t| ≤ 1 / 3 := (abs_neg_third_pow_le hN).trans_eq (by norm_num)
  have h1 : 0 ≤ 1 + 3 * t := by linarith [neg_le_of_abs_le ht_abs]
  have h2 : 0 ≤ 1 - t := by linarith [le_of_abs_le ht_abs]
  have hden : 0 < (1 + t) + Real.sqrt ((1 + 3 * t) * (1 - t)) := by
    linarith [neg_le_of_abs_le ht_abs, Real.sqrt_nonneg ((1 + 3 * t) * (1 - t))]
  have heq : 1 - akltOptimalSquaredFidelity N =
      (3 / 2 : ℝ) * (9 : ℝ)⁻¹ ^ N / ((1 + t) + Real.sqrt ((1 + 3 * t) * (1 - t))) := by
    rw [show akltOptimalSquaredFidelity N =
          (5 - 3 * t + 3 * Real.sqrt ((1 + 3 * t) * (1 - t))) / 8 by
        change ((Real.sqrt (1 + 3 * t) + 3 * Real.sqrt (1 - t)) / 4) ^ 2 = _
        rw [Real.sqrt_mul h1]
        linear_combination (1 / 16 : ℝ) * Real.sq_sqrt h1 + (9 / 16 : ℝ) * Real.sq_sqrt h2,
      ← show t ^ 2 = (9 : ℝ)⁻¹ ^ N by
        rw [show t ^ 2 = ((-1 / 3 : ℝ) ^ 2) ^ N by rw [← pow_mul, mul_comm, pow_mul]]; norm_num,
      eq_div_iff hden.ne']
    linear_combination (-3 / 8 : ℝ) * Real.sq_sqrt (mul_nonneg h1 h2)
  refine ⟨heq, ?_⟩
  have ht_le : t ≤ 1 / 9 := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · norm_num [t]
    · exact le_of_abs_le ((abs_neg_third_pow_le hN2).trans_eq (by norm_num))
  have hsq : Real.sqrt ((1 + 3 * t) * (1 - t)) ≤ 1 + t := by
    rw [Real.sqrt_le_left (by linarith [neg_le_of_abs_le ht_abs])]; linarith only [sq_nonneg t]
  have hdef : (27 / 40 : ℝ) * (9 : ℝ)⁻¹ ^ N ≤ 1 - akltOptimalSquaredFidelity N := by
    rw [heq, le_div_iff₀ hden]
    have h := mul_le_mul_of_nonneg_left (show (1 + t) + Real.sqrt ((1 + 3 * t) * (1 - t)) ≤ 20 / 9
      by linarith only [hsq, ht_le]) (show (0 : ℝ) ≤ (9 : ℝ)⁻¹ ^ N by positivity)
    linarith only [h]
  linarith

/-- **`b`-row collar-width lower bound**: achieving purified recovery error `≤ ε < 1` on
`b ≥ 1` parallel capped open AKLT chains of bulk width `N ≥ 1` requires `N = Ω(log_9 b)`.
Source: `docs/formalization/degenerate-ground-projector-recovery.md`, line 56. -/
theorem akltParallelRows_collar_width_lower_bound
    {b N : ℕ} (hb : 1 ≤ b) (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (R : Matrix (Fin b → Fin N → Fin 3) (Fin b → Fin N → Fin 3) ℂ →ₗ[ℂ]
      Matrix ((Fin b → Fin N → Fin 3) × (Fin b → Fin 2))
        ((Fin b → Fin N → Fin 3) × (Fin b → Fin 2)) ℂ) (hR : IsChannel R)
    (herr : Real.sqrt (1 - rootFidelity (vecMulVec (akltParallelRowsState b N)
      (star (akltParallelRowsState b N)))
      (idTensorMap R (marginalAC (vecMulVec (akltParallelRowsState b N)
        (star (akltParallelRowsState b N))))) ^ 2) ≤ ε) :
    Real.logb 9 (b : ℝ) -
      Real.logb 9 ((40 / 27 : ℝ) * Real.log (1 / (1 - ε ^ 2))) ≤ (N : ℝ) := by
  let c : ℝ := (27 / 40 : ℝ) * (9 : ℝ)⁻¹ ^ N; let L := Real.log (1 / (1 - ε ^ 2))
  have h1mε : 0 < 1 - ε ^ 2 := by nlinarith
  have hL : 0 < L := Real.log_pos ((one_lt_div h1mε).mpr (by nlinarith))
  have hlog : (b : ℝ) * c ≤ L := by
    have hpow : 1 - ε ^ 2 ≤ Real.exp (-((b : ℝ) * c)) := calc
      1 - ε ^ 2 ≤ akltOptimalSquaredFidelity N ^ b := by
        linarith [akltParallelRows_recovery_sq_fidelity_le b N R hR, (Real.sqrt_le_iff.mp herr).2]
      _ ≤ Real.exp (-c) ^ b := pow_le_pow_left₀ (sq_nonneg _)
        ((akltOptimalSquaredFidelity_defect_bounds hN).2.trans
          (by simpa [c, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-c))) b
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
    have h1 := Real.log_le_log h1mε hpow; rw [Real.log_exp] at h1
    rw [show L = -Real.log (1 - ε ^ 2) by simp [L, one_div, Real.log_inv]]; linarith
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ N := by positivity
  have h9N : (b : ℝ) / ((40 / 27 : ℝ) * L) ≤ (9 : ℝ) ^ N := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hlog h9pos.le
    rw [show (b : ℝ) * c * (9 : ℝ) ^ N = (27 / 40 : ℝ) * (b : ℝ) by
      simp only [c, inv_pow]; field_simp [h9pos.ne']] at hmul; linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlogb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 9)
    (div_pos hb_pos (by positivity : 0 < (40 / 27 : ℝ) * L)) h9N
  rwa [Real.logb_div hb_pos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlogb

end MPSTensor
end
