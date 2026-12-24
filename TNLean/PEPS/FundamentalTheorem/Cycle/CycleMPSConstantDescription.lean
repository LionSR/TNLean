/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Cycle.CycleShiftBondUniformity
public import TNLean.PEPS.Injectivity.Region.CycleMPSChainArc
import TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC
import TNLean.PEPS.FundamentalTheorem.Cycle.CycleMPSFundamentalTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import TNLean.PEPS.FundamentalTheorem.Cycle.VaryingChainOverlapGauge
import TNLean.PEPS.FundamentalTheorem.ConnectedGraph.InjectiveFundamentalTheorem

/-!
# Translation-invariant description of an injective closed MPS chain

This file delivers the at-least-three-site form of the
Applications-section corollary of arXiv:1804.04964
(`Papers/1804.04964/paper_normal.tex`, the corollary at line 1804, proof lines
1807--1890).  For a cycle-graph tensor with one virtual dimension per bond,
cyclic-shift invariance first makes all bond dimensions equal.  The dependent
spaces `Fin (D_e)` are then reindexed to one common `Fin D`, producing the
uniform closed chain to which the already proved `L_i,R_i` telescoping and seam
closure apply.  The result is a single repeated injective tensor `B` of the
same bond dimension
(`exists_constant_injectiveMPS_of_cyclicShiftInvariantState_per_bond`).

The argument follows the source.  Comparing the chain with its cyclic shift
through the injective MPS Fundamental Theorem
(`fundamentalTheorem_injectiveMPSChain_cyclicShift`) supplies one invertible
gauge `Z_v` per bond with `A_{v+1}^i = Z_v A_v^i Z_{v+1}⁻¹`.  Telescoping the
gauges into the running products `P_m = Z_{m-1} ⋯ Z_0` expresses every local
tensor through the first one, `A_m^i = P_m (A_0^i Z_0) P_{m+1}⁻¹`, so the closed
trace collapses to `tr(B^{σ_0} ⋯ B^{σ_{n-1}} P_n⁻¹)` with the tentative repeated
tensor `B = A_0 Z_0`.  Reading the gauge relation across the seam (`A_{n+1} ≡
A_0`) shows the loop product `P_n` commutes with the full matrix algebra spanned
by `B`, hence is a scalar `λ ≠ 0`.  An `n`-th root `c^n = λ⁻¹`, available because
`ℂ` is algebraically closed, absorbs the residual scalar into the repeated
tensor `B' = c · B`, which is still injective and generates the same closed
state.

**Local fix (cyclic seam scalar):** At source line 1876, the paper sets the
closing products `R_{n+1}` and `L_{n+1}` equal to the identity.  The
closed-chain argument only forces the closing loop product to be a nonzero
scalar.  The proof below absorbs an inverse `n`-th root of that scalar into
the repeated tensor.  This correction is documented in
`docs/paper-gaps/peps_normal_ft_section3_route.tex`.

**Scope restriction (at least three sites):** The final theorem below assumes
`3 ≤ n`, which the source corollary at line 1804 does not state.  (Nonzero
virtual spaces are the source convention carried by `Tensor.IsInjective`, not a
restriction.)  However, the source section explicitly
works with at least three sites at line 145, and the corollary's proof invokes
the corresponding Fundamental Theorem at lines 688--725.  Thus `3 ≤ n` records
the intended source context rather than a missing short-chain extension.  The
literal two-site statement is false for nondegenerate rectangular bond data,
so omission of this qualifier from the printed corollary is a source-scope
defect, recorded in `docs/paper-gaps/peps_normal_ft_section3_route.tex`.

The uniform-chain theorem
`exists_constant_injectiveMPS_of_cyclicShiftInvariantState` remains the
source's telescoping calculation.  The graph-to-chain bridge below only makes
the source's implicit identification of the now-equal virtual spaces explicit;
it does not introduce a second varying-bond chain model.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled
  pair states generating the same state*, arXiv:1804.04964, Applications
  section, the corollary at line 1804, proof lines 1807--1890 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped Matrix
open scoped Fin.NatCast

namespace TNLean
namespace PEPS

open MPSChainTensor

/-! ### Reindexing equal cycle bonds to one matrix chain -/

/-- Reindex a cycle-graph tensor whose bond dimensions are all equal to `D`
as a site-dependent chain of `D × D` matrices.  The row index is read from
the bond entering the site and the column index from the bond leaving it.

This is the explicit dependent-index identification used after the
equal-bond-dimension step in arXiv:1804.04964, Applications section, proof
lines 1843--1890 of `Papers/1804.04964/paper_normal.tex`. -/
noncomputable def Tensor.reindexMPSChain
    {n d D : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Tensor (SimpleGraph.cycleGraph n) d)
    (hDim : (fun _ : Edge (SimpleGraph.cycleGraph n) => D) = A.bondDim) :
    MPSChainTensor (Fin d) (Fin D) n :=
  let A' := reindexTensor A hDim
  fun v i a b =>
    A'.component v ((cycleIncidentPairEquiv (D := D) hn v).symm (a, b)) i

/-- Reindexing all cycle bonds to one common `Fin D` preserves every
closed-chain coefficient.

Source: arXiv:1804.04964, Applications section, lines 1843--1889 of
`Papers/1804.04964/paper_normal.tex`, where the equal virtual spaces are read
as square matrices before the `L_i,R_i` telescoping. -/
theorem Tensor.stateCoeff_reindexMPSChain
    {n d D : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Tensor (SimpleGraph.cycleGraph n) d)
    (hDim : (fun _ : Edge (SimpleGraph.cycleGraph n) => D) = A.bondDim)
    (sigma : Fin n → Fin d) :
    stateCoeff A sigma = MPSChainTensor.coeff (A.reindexMPSChain hn hDim) sigma := by
  rw [← stateCoeff_reindexTensor A hDim sigma,
    MPSChainTensor.coeff_eq_sum_cyclic]
  unfold stateCoeff
  refine (Fintype.sum_equiv
    (Equiv.arrowCongr (cycleEdgeEquiv hn).symm (Equiv.refl (Fin D)))
    (fun eta : VirtualConfig (reindexTensor A hDim) =>
      ∏ v : Fin n, (reindexTensor A hDim).component v (fun ie => eta ie.val) (sigma v))
    (fun g : Fin n → Fin D =>
      ∏ v : Fin n, (A.reindexMPSChain hn hDim) v (sigma v) (g (v - 1)) (g v))
    (fun eta => Finset.prod_congr rfl fun v _ => by
      have hedge (w : Fin n) :
          ((Equiv.arrowCongr (cycleEdgeEquiv hn).symm (Equiv.refl (Fin D))) eta) w =
            eta (cycleSuccEdge hn w) := rfl
      rw [hedge (v - 1), hedge v]
      change (reindexTensor A hDim).component v (fun ie => eta ie.val) (sigma v) =
        (reindexTensor A hDim).component v
          ((cycleIncidentPairEquiv (D := D) hn v).symm
            (eta (cycleSuccEdge hn (v - 1)), eta (cycleSuccEdge hn v))) (sigma v)
      congr 1
      exact ((cycleIncidentPairEquiv (D := D) hn v).symm_apply_apply
        (fun ie => eta ie.val)).symm)).trans
    (Fintype.sum_equiv
      (Equiv.arrowCongr (Equiv.subRight (1 : Fin n)).symm (Equiv.refl (Fin D)))
      (fun g : Fin n → Fin D =>
        ∏ v : Fin n, (A.reindexMPSChain hn hDim) v (sigma v) (g (v - 1)) (g v))
      (fun g : Fin n → Fin D =>
        ∏ v : Fin n, (A.reindexMPSChain hn hDim) v (sigma v) (g v) (g (v + 1)))
      (fun g => Finset.prod_congr rfl fun v _ => by
        simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
          Function.comp_apply, Equiv.subRight_apply, id_eq]
        rw [add_sub_cancel_right]))

/-- Reindexing all cycle bonds to one common `Fin D` carries vertex
injectivity to sitewise matrix injectivity.

Source: arXiv:1804.04964, Applications section, lines 1843--1890 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem Tensor.isInjective_reindexMPSChain
    {n d D : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Tensor (SimpleGraph.cycleGraph n) d)
    (hDim : (fun _ : Edge (SimpleGraph.cycleGraph n) => D) = A.bondDim)
    (hA : IsVertexInjective A) :
    MPSChainTensor.IsInjective (A.reindexMPSChain hn hDim) := by
  let A' := reindexTensor A hDim
  have hA' : IsVertexInjective A' := isVertexInjective_reindexTensor A hDim hA
  intro v
  let q := cycleIncidentPairEquiv (D := D) hn v
  let f : Fin D × Fin D → Fin d → ℂ :=
    A'.component v ∘ q.symm
  have hLI : LinearIndependent ℂ f := (hA' v).comp q.symm q.symm.injective
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] ((Fin D × Fin D) → ℂ) :=
    (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm
  have hcomp :
      (⇑(e : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ((Fin D × Fin D) → ℂ))) ∘
        (A.reindexMPSChain hn hDim v) = flip f := by
    funext i p
    rfl
  rw [Kraus.IsInjective, ← Submodule.map_eq_top_iff (e := e),
    Submodule.map_span, ← Set.range_comp, hcomp]
  exact span_flip_eq_top_iff_linearIndependent.mpr hLI

/-- The common-bond reindexing preserves cyclic-shift invariance of the
closed-chain state.

Source: arXiv:1804.04964, Applications section, lines 1807--1890 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem Tensor.isCyclicShiftInvariantState_reindexMPSChain
    {n d D : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Tensor (SimpleGraph.cycleGraph n) d)
    (hDim : (fun _ : Edge (SimpleGraph.cycleGraph n) => D) = A.bondDim)
    (hTI : IsCycleShiftInvariantState A hn) :
    MPSChainTensor.IsCyclicShiftInvariantState (A.reindexMPSChain hn hDim) := by
  intro sigma
  rw [MPSChainTensor.coeff_cyclicShift,
    ← A.stateCoeff_reindexMPSChain hn hDim sigma,
    ← A.stateCoeff_reindexMPSChain hn hDim (fun v => sigma ((finRotate n).symm v))]
  have h := hTI sigma
  rw [Tensor.cycleShift, stateCoeff_transport] at h
  have hrotate (v : Fin n) :
      (cycleRotate hn).symm v = (finRotate n).symm v := rfl
  simpa only [hrotate] using h

/-- **Fundamental Theorem for injective closed MPS chains** (arXiv:1804.04964,
Theorem `thm:inj_MPS`, lines 688--725), in the uniform physical- and
bond-dimension setting.

Two site-dependent injective MPS chains on `n ≥ 3` sites which generate the
same closed-chain state are cyclically gauge equivalent. This is the `L = 1`
specialization of `TNLean.PEPS.fundamentalTheorem_normalMPSChain_of_overlap`. -/
theorem fundamentalTheorem_injectiveMPSChain_of_sameState {n d D : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hD : 0 < D) (A B : MPSChainTensor (Fin d) (Fin D) n) (hA : IsInjective A)
    (hB : IsInjective B) (hAB : MPSChainTensor.SameState A B) : MPSChainTensor.GaugeEquiv A B :=
  fundamentalTheorem_normalMPSChain_of_overlap (hL := Nat.zero_lt_one)
    (hn := by simpa using hn) hD A B
    (isWindowInjective_one_of_isInjective hA)
    (isWindowInjective_one_of_isInjective hB) hAB

/-- **Uniqueness of the injective closed-chain gauge**, the uniqueness clause
of arXiv:1804.04964, Theorem `thm:inj_MPS`, line 724.

If two cyclic gauge families relate the same injective chain `A` to `B`, then
they differ by one nonzero scalar, independent of the bond. -/
theorem fundamentalTheorem_injectiveMPSChain_gauge_unique {n d D : ℕ} [NeZero n]
    (hD : 0 < D) (A B : MPSChainTensor (Fin d) (Fin D) n) (hA : IsInjective A)
    (Z Z' : Fin n → GL (Fin D) ℂ)
    (hZ : ∀ (k : Fin n) (i : Fin d),
      B k i = (Z k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z (cyclicSucc k))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (hZ' : ∀ (k : Fin n) (i : Fin d),
      B k i = (Z' k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z' (cyclicSucc k))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    ∃ c : ℂˣ, ∀ k : Fin n, (Z' k : Matrix (Fin D) (Fin D) ℂ) =
      (c : ℂ) • (Z k : Matrix (Fin D) (Fin D) ℂ) :=
  fundamentalTheorem_normalMPSChain_gauge_unique Nat.zero_lt_one hD A B
    (isWindowInjective_one_of_isInjective hA) Z Z' hZ hZ'

/-- **Cyclic-shift self-comparison for an injective closed MPS chain**
(arXiv:1804.04964, Applications section, lines 1807--1824).

If an injective site-dependent closed-chain MPS generates a state invariant
under the cyclic shift of the local tensors, then the injective MPS
Fundamental Theorem applied to the chain and its shifted copy supplies one
invertible gauge per bond comparing the two families. -/
theorem fundamentalTheorem_injectiveMPSChain_cyclicShift {n d D : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hD : 0 < D) (A : MPSChainTensor (Fin d) (Fin D) n) (hA : IsInjective A)
    (hTI : IsCyclicShiftInvariantState A) : MPSChainTensor.GaugeEquiv A (cyclicShift A) :=
  fundamentalTheorem_injectiveMPSChain_of_sameState hn hD A (cyclicShift A) hA
    (IsInjective.cyclicShift hA) hTI

/-- The running product `Z_{m-1} ⋯ Z_0` of the first `m` cyclic-shift gauges.
This is the uniform-bond-dimension form of the products denoted `L_i`, `R_i` in
arXiv:1804.04964, eq:translation A_i (line 1844). -/
def gaugePartial {n D : ℕ} [NeZero n] (Z : Fin n → GL (Fin D) ℂ) : ℕ → GL (Fin D) ℂ
  | 0 => 1
  | m + 1 => Z (m : Fin n) * gaugePartial Z m

section Telescoping

variable {n d D : ℕ} [NeZero n] {A : MPSChainTensor (Fin d) (Fin D) n} {Z : Fin n → GL (Fin D) ℂ}

/-- **Every tensor through the first one** (arXiv:1804.04964, Applications section, lines
1828--1862). If the gauges `Z_k` take a closed chain to its cyclic shift, then
`A_m^i = P_m (A_0^i Z_0) P_{m+1}⁻¹` for every `m`, where `P_m` is the running product of the gauges
and the site `m` is read around the chain. -/
theorem eq_gaugePartial_conj
    (hZ : ∀ (k : Fin n) (i : Fin d), cyclicShift A k i =
      (Z k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z (cyclicSucc k))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (m : ℕ) (i : Fin d) :
    A (m : Fin n) i = (gaugePartial Z m).val * (A 0 i * (Z 0).val) *
      (gaugePartial Z (m + 1))⁻¹.val := by
  induction m with
  | zero => simp [gaugePartial, Matrix.mul_assoc]
  | succ m ih =>
      have h := hZ (m : Fin n) i
      rw [cyclicShift, cyclicSucc_eq_add_one, ← Nat.cast_succ, ih] at h
      rw [h]
      simp [gaugePartial, Matrix.mul_assoc]

/-- The running products of the cyclic-shift gauges survive only at the two ends of an arc
(arXiv:1804.04964, Applications section, lines 1863--1889). -/
theorem arcEval_eq_gaugePartial_conj
    (hZ : ∀ (k : Fin n) (i : Fin d), cyclicShift A k i =
      (Z k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z (cyclicSucc k))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (w : List (Fin d)) (s : ℕ) :
    arcEval A s w = (gaugePartial Z s).val *
      Kraus.evalWord (fun i => A 0 i * (Z 0).val) w * (gaugePartial Z (s + w.length))⁻¹.val := by
  induction w generalizing s with
  | nil => simp
  | cons i w ih =>
      rw [arcEval_cons, Kraus.evalWord_cons, ih (s + 1), eq_gaugePartial_conj hZ s i,
        List.length_cons, show s + (w.length + 1) = s + 1 + w.length by omega]
      simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

end Telescoping

/-- **Translation-invariant description of an injective closed MPS chain**
(arXiv:1804.04964, Applications section, the corollary at line 1804, proof lines
1807--1890), in the uniform physical- and bond-dimension setting.

An injective site-dependent closed chain on `n ≥ 3` sites whose closed-chain
state is invariant under the cyclic shift `A_v ↦ A_{v+1}` has a
translation-invariant description: there is one repeated injective tensor `B` of
the same bond dimension `D` whose constant chain generates the same closed
state.

The cyclic-shift comparison
(`fundamentalTheorem_injectiveMPSChain_cyclicShift`) supplies the per-bond
gauges; telescoping them into the running products `gaugePartial` expresses
every tensor through the first; the seam relation `A_{n+1} ≡ A_0` pins the loop
product to a scalar; and an `n`-th root absorbs that scalar into the repeated
tensor. -/
theorem exists_constant_injectiveMPS_of_cyclicShiftInvariantState
    {n d D : ℕ} [NeZero n] (hn : 3 ≤ n) (hD : 0 < D)
    (A : MPSChainTensor (Fin d) (Fin D) n)
    (hA : IsInjective A) (hTI : IsCyclicShiftInvariantState A) :
    ∃ B : MPSTensor d D, Kraus.IsInjective B ∧
      MPSChainTensor.SameState A (fun _ : Fin n => B) := by
  obtain ⟨Z, hZ⟩ := fundamentalTheorem_injectiveMPSChain_cyclicShift hn hD A hA hTI
  set B : MPSTensor d D := fun i => A 0 i * (Z 0).val with hB
  set P : GL (Fin D) ℂ := gaugePartial Z n with hP
  -- The repeated tensor spans the full matrix algebra.
  have hBinj : Kraus.IsInjective B := by
    refine eq_top_iff.2 fun M _ => ?_
    have hmem : ∀ N ∈ Submodule.span ℂ (Set.range (A 0)),
        N * (Z 0).val ∈ Submodule.span ℂ (Set.range B) := fun N hN => by
      induction hN using Submodule.span_induction with
      | mem N hN => obtain ⟨i, rfl⟩ := hN; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add N N' _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
      | smul c N _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c h
    simpa [Matrix.mul_assoc] using hmem (M * (Z 0)⁻¹.val) ((hA 0).span_eq_top ▸ Submodule.mem_top)
  -- Read across the seam, the first tensor shows that the loop product commutes with `B`.
  have hcomm : ∀ i, P.val * B i = B i * P.val := fun i => by
    have h := eq_gaugePartial_conj hZ n i
    rw [Fin.natCast_self, gaugePartial, Fin.natCast_self] at h
    have h' := congrArg (fun M => M * (Z 0).val * P.val) h
    simpa [Matrix.mul_assoc, ← hP, hB] using h'.symm
  obtain ⟨lam, hlam, -⟩ :=
    VaryingChainTensor.exists_scalar_of_span_intertwine hD hD hBinj.span_eq_top hcomm
  have hinv : lam • P⁻¹.val = 1 := by
    have h := P.mul_inv
    rwa [hlam, Matrix.smul_mul, Matrix.one_mul] at h
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    exact zero_ne_one ((zero_smul ℂ _).symm.trans hinv)
  -- Absorb the residual scalar into the repeated tensor via an `n`-th root.
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) lam⁻¹ (NeZero.pos n)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hlam0 (by rw [← hc, zero_pow (NeZero.ne n)])
  refine ⟨fun i => c • B i, hBinj.smul hc0, fun σ => ?_⟩
  have hPinv : P⁻¹.val = lam⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [← hinv, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
  rw [coeff_eq_trace_arcEval, coeff_eq_trace_arcEval, arcEval_const, Kraus.evalWord_smul,
    arcEval_eq_gaugePartial_conj hZ, List.length_ofFn, Nat.zero_add, ← hP, hPinv, hc]
  simp [gaugePartial, hB]

/-- **At-least-three-site translation-invariant description of
an injective closed MPS chain with one dimension per bond**
(arXiv:1804.04964, Applications section, corollary line 1804 and proof lines
1807--1890).

Let `A` be a site-dependent injective MPS on the cycle graph
(`Tensor.IsInjective`, so every virtual bond space is nonzero), and suppose that
its closed-chain state is invariant under the cyclic shift `Aᵥ ↦ Aᵥ₊₁`.  Then
all bond dimensions equal one positive integer `D`, and the state is generated
by one repeated injective `D × D` matrix tensor `B`.

The first step is `bondDim_eq_of_isCycleShiftInvariantState`, corresponding to
source lines 1807--1842.  The tensor is then explicitly reindexed to the
uniform chain `Tensor.reindexMPSChain`.  The existing uniform theorem above
supplies the source's `L_i,R_i` telescoping, seam closure, and repeated tensor
from lines 1843--1889.  The `3 ≤ n` hypothesis is the scope restriction
documented in
`docs/paper-gaps/peps_normal_ft_section3_route.tex`. -/
theorem exists_constant_injectiveMPS_of_cyclicShiftInvariantState_per_bond
    {n d : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Tensor (SimpleGraph.cycleGraph n) d)
    (hA : A.IsInjective) (hTI : IsCycleShiftInvariantState A hn) :
    ∃ D : ℕ, 0 < D ∧ (∀ e, A.bondDim e = D) ∧
      ∃ B : MPSTensor d D, Kraus.IsInjective B ∧
        ∀ sigma : Fin n → Fin d, stateCoeff A sigma = MPTensor.mpv B sigma := by
  let e₀ := cycleSuccEdge hn (0 : Fin n)
  let D := A.bondDim e₀
  have hD : 0 < D := hA.bondDim_pos e₀
  have hDim : ∀ e : Edge (SimpleGraph.cycleGraph n), A.bondDim e = D := fun e =>
    bondDim_eq_of_isCycleShiftInvariantState hn A hA hTI e e₀
  have hDim' : (fun _ : Edge (SimpleGraph.cycleGraph n) => D) = A.bondDim := by
    funext e
    exact (hDim e).symm
  let C := A.reindexMPSChain hn hDim'
  have hCInjective : MPSChainTensor.IsInjective C :=
    A.isInjective_reindexMPSChain hn hDim' hA.isVertexInjective
  have hCShift : MPSChainTensor.IsCyclicShiftInvariantState C :=
    A.isCyclicShiftInvariantState_reindexMPSChain hn hDim' hTI
  obtain ⟨B, hBInjective, hBC⟩ :=
    exists_constant_injectiveMPS_of_cyclicShiftInvariantState hn hD C hCInjective hCShift
  refine ⟨D, hD, hDim, B, hBInjective, ?_⟩
  intro sigma
  calc
    stateCoeff A sigma = MPSChainTensor.coeff C sigma :=
      A.stateCoeff_reindexMPSChain hn hDim' sigma
    _ = MPSChainTensor.coeff (fun _ : Fin n => B) sigma := hBC sigma
    _ = MPTensor.mpv B sigma := by
      rw [MPSChainTensor.coeff_eq_trace_arcEval, MPSChainTensor.arcEval_const,
        MPTensor.mpv_eq, MPTensor.coeff_eq]

end PEPS
end TNLean
