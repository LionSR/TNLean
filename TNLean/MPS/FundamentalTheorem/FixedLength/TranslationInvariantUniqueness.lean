/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.IrreducibleAction
public import TNLean.MPS.CanonicalForm.TranslationInvariant
import QICLean.Kraus.Blocking
import TNLean.MPS.FundamentalTheorem.FixedLength.FixedLengthIntertwiner
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Tensor.Words.ScaledNormality
import QICLean.Kraus.Transfer

/-!
# Uniqueness of the translation-invariant canonical form at a fixed ring length

This file formalizes the corrected form of the uniqueness theorem for the
translation-invariant canonical form of Pérez-García, Verstraete, Wolf, and
Cirac (PGVWC07, arXiv:quant-ph/0608197, Theorem 7, MPSarchive.tex lines
1002-1015), starting from the fixed-length intertwiner of the module on the
fixed-length intertwiner and carrying out the unitarity argument of the
printed proof (lines 1097-1108).

## The printed theorem and its correction

The printed theorem takes a translation-invariant canonical \(D\)-MPS
\(\lvert\psi\rangle=\sum\operatorname{tr}(B_{i_1}\cdots B_{i_N})\lvert i_1\cdots i_N\rangle\)
on a ring of \(N\) sites such that condition C1 holds at some length \(L_0\),
the open-boundary canonical representation of \(\lvert\psi\rangle\) is unique,
and \(N>2L_0+D^4\). For any further translation-invariant canonical \(D\)-MPS
representation \(C\) of the same state it claims a unitary \(U\) with
\(B_i=UC_iU^\dagger\) for every \(i\).

The exact conjugacy claim is false on a finite ring: multiplying every matrix
\(C_i\) by a nontrivial \(N\)th root of unity preserves the represented
length-\(N\) state, while unitary conjugation acts trivially already for
\(d=D=1\). The counterexample and the corrected conclusion are recorded in
the paper-gap notes docs/paper-gaps/pgvwc07_quadratic_reconstruction_phase.tex
and docs/paper-gaps/pgvwc07_ti_uniqueness_scope.tex. The corrected conclusion
provides a unitary \(U\) and a scalar \(\xi\) with \(\lvert\xi\rvert=1\),
\(\xi^N=1\), and \(B_i=\xi UC_iU^\dagger\) for every \(i\).

## The proof route

The module on the fixed-length intertwiner supplies, from condition C1 and
the equality of the two length-\(N\) states, a nonzero matrix \(R\) and a
scalar \(x\neq0\) with \(RC_i=x^{-1}B_iR\) (lines 1063-1095). Condition C1
makes \(R\) invertible (lines 1105-1108) and the transfer map of \(B\)
irreducible, so the unitary-gauge theorem for unital irreducible tensors
gives the unitary \(U\) and
\(\lvert x\rvert=1\); the printed proof derives these from the dual fixed
point \(\Lambda\) and the single-block property (lines 1097-1108).

Both representations are taken in the block form of Theorem 4 (lines
742-763), packaged in the module on the PGVWC07 canonical form. Condition C1
leaves \(B\) with one block, the first assertion of the proposition on
condition C1 (lines 911-919), and the invertible intertwiner transports
block injectivity to \(C\), which therefore has one block as well; the
printed proof treats only this single-block case, since it uses
\(\sum_iC_iC_i^\dagger=1\) at line 1104.

## Main declarations

* MPSTensor.isUnit_of_intertwines_of_isNBlkInjective,
  MPSTensor.exists_unitaryConj_of_intertwines_of_isNBlkInjective - the
  invertibility of the intertwiner, the unitary gauge, and the unit phase.
* MPSTensor.pgvwc07_uniqueness_of_unital,
  MPSTensor.pgvwc07_uniqueness_of_weighted - the corrected theorem for two
  single blocks, with unit weights and with the block weights of Theorem 4.
* MPSTensor.pgvwc07_uniqueness_of_canonical_form - the corrected uniqueness
  theorem for two canonical representations in the block form of Theorem 4,
  with the unitary \(U\) and the \(N\)th-root phase \(\xi\).
* MPSTensor.pgvwc07_uniqueness_of_canonical_form_rephased - exact unitary
  conjugacy after the explicit rephasing \(\widehat C_i:=\xi C_i\), which
  represents the same length-\(N\) state.
* MPSTensor.pgvwc07_uniqueness_of_canonical_form_unitGaugePhaseEquiv - the
  same conclusion as a unit-modulus gauge-phase equivalence.
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker BigOperators ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-! ## Invertibility of the intertwiner -/

/-- A nonzero matrix `R` with `R C_i = x⁻¹ B_i R` for a block-injective family
`B` is invertible: its range is invariant under every `B_i`, hence under every
word of `B`, and block injectivity leaves no nontrivial invariant subspace.
This is the use of the single-block property of `B` in the proof of Theorem 7
of PGVWC07 (arXiv:quant-ph/0608197, MPSarchive.tex lines 1105-1108), which the
source attributes to the proposition on condition C1. -/
theorem isUnit_of_intertwines_of_isNBlkInjective {α : Type*} [Finite α]
    {B C : MPTensor α (Fin D)}
    {L : ℕ} (hB : Kraus.IsNBlkInjective B L) {R : Matrix (Fin D) (Fin D) ℂ} {x : ℂ}
    (hR : R ≠ 0) (hx : x ≠ 0) (hrel : ∀ i, R * C i = x⁻¹ • (B i * R)) :
    IsUnit R := by
  classical
  have := Fintype.ofFinite α
  have hAct : Matrix.IsIrreducibleAction (Kraus.block B L) :=
    Kraus.isIrreducibleAction_of_isIrreducibleFamily _
      (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _
        (Kraus.injective_implies_irreducibleCP _
          ((Kraus.isNBlkInjective_iff_isInjective_block B L).mp hB)))
  let Wr : Submodule ℂ (Fin D → ℂ) := LinearMap.range (Matrix.toLin' R)
  have hBR : ∀ i, B i * R = x • (R * C i) := by
    intro i
    rw [hrel i, smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hword : ∀ w : List α, ∀ v ∈ Wr, (Kraus.evalWord B w).mulVec v ∈ Wr := by
    intro w
    induction w with
    | nil => intro v hv; simpa using hv
    | cons i w ih =>
      intro v hv
      rw [Kraus.evalWord_cons, ← Matrix.mulVec_mulVec]
      obtain ⟨u, hu⟩ := ih v hv
      rw [← hu]
      refine ⟨x • (C i).mulVec u, ?_⟩
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hBR i,
        Matrix.smul_mulVec]
  have hinv : Matrix.IsInvariantSubmodule (Kraus.block B L) Wr :=
    fun I v hv => hword (List.ofFn I) v hv
  rcases hAct Wr hinv with hbot | htop
  · exfalso
    apply hR
    have : Matrix.toLin' R = 0 := LinearMap.range_eq_bot.mp hbot
    exact Matrix.toLin'.injective (by simpa using this)
  · rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    obtain ⟨u, hu⟩ := (LinearMap.range_eq_top.mp htop) v
    exact ⟨u, by simpa using hu⟩

/-! ## The unitary gauge and the unit phase -/

/-- The relation `X C_i = x⁻¹ B_i X` with `X` invertible, solved for `B_i`. -/
private theorem eq_smul_conj_of_intertwines {α : Type*} {B C : MPTensor α (Fin D)}
    (X : GL (Fin D) ℂ) {x : ℂ} (hx : x ≠ 0)
    (hrel : ∀ i, (X : Matrix (Fin D) (Fin D) ℂ) * C i = x⁻¹ • (B i * X)) (i : α) :
    B i = x • ((X : Matrix (Fin D) (Fin D) ℂ) * C i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  rw [hrel, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hx, one_smul, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

/-- Condition C1 at a length `L`, which may be zero, leaves no proper invariant subspace. -/
theorem isIrreducibleAction_of_isNBlkInjective {α : Type*} [Finite α]
    {B : MPTensor α (Fin D)} {L : ℕ} (hB : Kraus.IsNBlkInjective B L) :
    Matrix.IsIrreducibleAction B := by
  have := Fintype.ofFinite α
  have hAct : Matrix.IsIrreducibleAction (Kraus.block B L) :=
    Kraus.isIrreducibleAction_of_isIrreducibleFamily _
      (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _
        (Kraus.injective_implies_irreducibleCP _
          ((Kraus.isNBlkInjective_iff_isInjective_block B L).mp hB)))
  intro Wr hinv
  refine hAct Wr fun I v hv => ?_
  change (Kraus.evalWord B (List.ofFn I)).mulVec v ∈ Wr
  generalize List.ofFn I = w
  induction w with
  | nil => simpa using hv
  | cons i w ih =>
    rw [Kraus.evalWord_cons, ← Matrix.mulVec_mulVec]
    exact hinv i _ ih

/-- **The unitary gauge and the modulus of the phase**, PGVWC07
(arXiv:quant-ph/0608197, Theorem 7, MPSarchive.tex lines 1097-1108). Let
`∑ B_i B_i† = b 1` and `∑ C_i C_i† = c 1` with `b, c > 0`, let `B` satisfy
condition C1 at length `L₀`, and let `R ≠ 0` and `x ≠ 0` satisfy
`R C_i = x⁻¹ B_i R` for every `i`. Then `|x|² c = b` and there is a unitary `U`
with `B_i = x U C_i U†` for every `i`. For unital `B` and `C`, as in the source,
`|x| = 1`.

Condition C1 makes `R` invertible and the transfer map of `B` irreducible; the
fixed-point argument of lines 1097-1108 is then the unitary-gauge theorem
`exists_unitaryConj_of_gaugePhase_data_of_irreducible`. The
printed proof uses the dual fixed point `Λ` of `B` for `|x| = 1` and the
single-block property of `B` for `R R† = 1`; here both are consequences of
condition C1 through the Perron--Frobenius theory of irreducible maps. -/
theorem exists_unitaryConj_of_intertwines_of_isNBlkInjective {α : Type*} [Fintype α]
    {B C : MPTensor α (Fin D)} {L₀ : ℕ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB_sum : ∑ i, B i * (B i)ᴴ = (b : ℂ) • 1)
    (hC_sum : ∑ i, C i * (C i)ᴴ = (c : ℂ) • 1)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    {R : Matrix (Fin D) (Fin D) ℂ} {x : ℂ}
    (hR : R ≠ 0) (hx : x ≠ 0) (hrel : ∀ i, R * C i = x⁻¹ • (B i * R)) :
    ∃ U : Matrix.unitaryGroup (Fin D) ℂ, ‖x‖ ^ 2 * c = b ∧
      ∀ i, B i = x • ((U : Matrix (Fin D) (Fin D) ℂ) * C i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  have : NeZero D := ⟨fun hD => hR (by subst hD; exact Subsingleton.elim R 0)⟩
  let X : GL (Fin D) ℂ := (isUnit_of_intertwines_of_isNBlkInjective hC1 hR hx hrel).unit
  obtain ⟨U, -, -, -, hx1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_irreducible
    (A := C) (B := B) X x hx (eq_smul_conj_of_intertwines X hx hrel) hc hb
    (by simpa [Kraus.transferMap_apply] using hC_sum)
    (by simpa [Kraus.transferMap_apply] using hB_sum)
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B
      (Kraus.isIrreducibleFamily_of_isIrreducibleAction B
        (isIrreducibleAction_of_isNBlkInjective hC1)))
  exact ⟨U, hx1, hU⟩

/-- The length-`N` coefficients of two tensors related by a unitary gauge and a
scalar `x` differ by the factor `x^N`: `B_i = x U C_i U†` gives
`⟨σ|ψ_B⟩ = x^N ⟨σ|ψ_C⟩`. This is the homogeneity used for the root-of-unity
correction in docs/paper-gaps/pgvwc07_quadratic_reconstruction_phase.tex. -/
theorem mpv_eq_pow_mul_mpv_of_unitaryConj {B C : MPSTensor d D} {x : ℂ} (hx : x ≠ 0)
    (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hconj : ∀ i, B i = x • ((U : Matrix (Fin D) (Fin D) ℂ) * C i *
      (U : Matrix (Fin D) (Fin D) ℂ)ᴴ))
    {N : ℕ} (σ : Fin N → Fin d) :
    mpv B σ = x ^ N * mpv C σ := by
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ) * star (U : Matrix (Fin D) (Fin D) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hUunit : IsUnit (U : Matrix (Fin D) (Fin D) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUU)
  have hgauge : GaugeEquiv C (fun i => x⁻¹ • B i) := by
    refine ⟨hUunit.unit, fun i => ?_⟩
    change x⁻¹ • B i = _
    rw [hconj i, smul_smul, inv_mul_cancel₀ hx, one_smul, Matrix.coe_units_inv,
      IsUnit.unit_spec, Matrix.inv_eq_right_inv hUU, Matrix.star_eq_conjTranspose]
  have := hgauge.sameMPV N σ
  rw [mpv_smul] at this
  rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul]

/-! ## Scalar rescalings -/

/-- Scaling a family by a scalar `c` scales the sum `∑_i A_i A_i†` by `conj c * c`. -/
theorem sum_smul_mul_conjTranspose_smul (A : MPSTensor d D) (c : ℂ) :
    ∑ i, (c • A i) * (c • A i)ᴴ = (star c * c) • ∑ i, A i * (A i)ᴴ := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Finset.smul_sum]

/-! ## The corrected uniqueness theorem for a single block -/

/-- **Uniqueness for weighted single blocks.** PGVWC07 (arXiv:quant-ph/0608197,
Theorem 7, MPSarchive.tex lines 1002-1015) for two single-block canonical
representations `λ_B B¹` and `λ_C C¹` of Theorem 4 (lines 742-763), written
through the identities `∑_i B_i B_i† = λ_B² 1` and `∑_i C_i C_i† = λ_C² 1`
with `0 < λ_B, λ_C`: for two such representations of the same nonzero
length-`N` state, with condition C1 for `B` at length `L₀` and
`N > 2 L₀ + D⁴`, the weights agree and there are a unitary `U` and a scalar
`ξ` with `|ξ| = 1`, `ξ^N = 1`, and `B_i = ξ U C_i U†` for every `i`.

The printed proof takes both weights equal to one. The intertwiner of
lines 1063-1095 needs no normalization, and the fixed-point argument of lines
1097-1108 gives `B_i = x U C_i U†` with `|x|² λ_C² = λ_B²`. The two states are
equal and nonzero, so `x^N = 1`, and the weights agree. -/
theorem pgvwc07_uniqueness_of_weighted {B C : MPSTensor d D} {L₀ N : ℕ} {lamB lamC : ℝ}
    (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (hB_sum : ∑ i, B i * (B i)ᴴ = ((lamB : ℂ) ^ 2) • 1)
    (hC_sum : ∑ i, C i * (C i)ᴴ = ((lamC : ℂ) ^ 2) • 1)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    (hN : 2 * L₀ + D ^ 4 < N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv B σ ≠ 0) :
    lamB = lamC ∧ ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (ξ : ℂ), ‖ξ‖ = 1 ∧ ξ ^ N = 1 ∧
      ∀ i, B i = ξ • ((U : Matrix (Fin D) (Fin D) ℂ) * C i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  have hletter := exists_apply_ne_zero_of_mpv_ne_zero B (by omega) hnonzero
  obtain ⟨σ₀, hσ₀⟩ := hnonzero
  have : NeZero D := ⟨fun hD => hσ₀ (by subst hD; simp [mpv, coeff, Matrix.trace])⟩
  -- The intertwiner (lines 1063-1095) and its unitary form (lines 1097-1108).
  obtain ⟨R, x, hR, hx, hrel⟩ :=
    exists_intertwiner_of_fixedLength_mpv_eq hletter hC1 hN.le hstate
  obtain ⟨U, hxsq, hconj⟩ := exists_unitaryConj_of_intertwines_of_isNBlkInjective
    (pow_pos hlamB 2) (pow_pos hlamC 2) (by simpa using hB_sum) (by simpa using hC_sum)
    hC1 hR hx hrel
  -- The root-of-unity property and the equality of the weights.
  have hxN : x ^ N = 1 := by
    have h := mpv_eq_pow_mul_mpv_of_unitaryConj hx U hconj σ₀
    rw [hstate σ₀] at h hσ₀
    exact (mul_eq_right₀ hσ₀).mp h.symm
  have hx_norm : ‖x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hxN (by omega)
  rw [hx_norm, one_pow, one_mul] at hxsq
  exact ⟨((pow_left_inj₀ hlamC.le hlamB.le two_ne_zero).mp hxsq).symm, U, x, hx_norm, hxN,
    hconj⟩

/-- **Uniqueness for unital single blocks.** PGVWC07 (arXiv:quant-ph/0608197,
Theorem 7, MPSarchive.tex lines 1002-1015) in the case treated by its printed
proof, which uses `∑_i C_i C_i† = 1` at line 1104: two unital families
`∑_i B_i B_i† = 1` and `∑_i C_i C_i† = 1`, condition C1 for `B` at length `L₀`
(lines 907-908), the size condition `N > 2 L₀ + D⁴` (hypothesis (iii)), and
equality of the two nonzero length-`N` states. The conclusion is corrected as
recorded in docs/paper-gaps/pgvwc07_ti_uniqueness_scope.tex: there are a
unitary `U` and a scalar `ξ` with `|ξ| = 1`, `ξ^N = 1`, and `B_i = ξ U C_i U†`
for every `i`.

The printed hypothesis (ii), uniqueness of the open-boundary canonical
representation, is not consumed: the intertwiner chain of lines 1080-1086 is
obtained from the cut vectors and condition C1 alone
(`exists_intertwiner_of_fixedLength_mpv_eq`), which is the square case of the
freedom theorem invoked there. Condition C1 also supplies the invertibility of
`R` (lines 1105-1108) and, through irreducibility of the transfer maps, the
fixed-point argument of lines 1097-1108 in the form of
`exists_unitaryConj_of_intertwines_of_isNBlkInjective`. The root-of-unity
property `ξ^N = 1` follows from the equality of the two nonzero length-`N`
states.

This is `pgvwc07_uniqueness_of_weighted` with both weights equal to one. -/
theorem pgvwc07_uniqueness_of_unital {B C : MPSTensor d D} {L₀ N : ℕ}
    (hB_unital : ∑ i, B i * (B i)ᴴ = 1)
    (hC_unital : ∑ i, C i * (C i)ᴴ = 1)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    (hN : 2 * L₀ + D ^ 4 < N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv B σ ≠ 0) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (ξ : ℂ), ‖ξ‖ = 1 ∧ ξ ^ N = 1 ∧
      ∀ i, B i = ξ • ((U : Matrix (Fin D) (Fin D) ℂ) * C i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) :=
  (pgvwc07_uniqueness_of_weighted one_pos one_pos (by simpa using hB_unital)
    (by simpa using hC_unital) hC1 hN hstate hnonzero).2

/-! ## The corrected uniqueness theorem -/

/-- Condition C1 passes from `B` to every tensor `C` with the same nonzero state on
`N ≥ 2 L₀ + D⁴` sites: the intertwiner of lines 1063-1095 is invertible by condition C1
(lines 1105-1108), so `C` is conjugate to a nonzero multiple of `B`.
Source: PGVWC07 (arXiv:quant-ph/0608197, MPSarchive.tex lines 1063-1108). -/
theorem isNBlkInjective_of_fixedLength_mpv_eq [NeZero D] {B C : MPSTensor d D} {L₀ N : ℕ}
    (hB : ∃ i, B i ≠ 0) (hC1 : Kraus.IsNBlkInjective B L₀) (hN : 2 * L₀ + D ^ 4 ≤ N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ) : Kraus.IsNBlkInjective C L₀ := by
  obtain ⟨R, x, hR, hx, hrel⟩ := exists_intertwiner_of_fixedLength_mpv_eq hB hC1 hN hstate
  let X : GL (Fin D) ℂ := (isUnit_of_intertwines_of_isNBlkInjective hC1 hR hx hrel).unit
  refine (isNBlkInjective_smul_iff hx C L₀).1 (isNBlkInjective_of_gaugeEquiv hC1
    (GaugeEquiv.symm ⟨X, fun i => ?_⟩))
  rw [eq_smul_conj_of_intertwines X hx hrel i]
  simp

/-- **Uniqueness of the translation-invariant canonical form, corrected
form.** PGVWC07 (arXiv:quant-ph/0608197, Theorem 7, MPSarchive.tex lines
1002-1015), with the conclusion corrected as recorded in
docs/paper-gaps/pgvwc07_ti_uniqueness_scope.tex.

Let `B` and `C` be translation-invariant canonical `D`-MPS representations in
the sense of Theorem 4 (lines 742-763), each a weighted direct sum of blocks
satisfying the three canonical conditions. Assume condition C1 for `B` at
length `L₀` (lines 907-908), the size condition `N > 2 L₀ + D⁴` (hypothesis
(iii)), and that `B` and `C` represent the same nonzero length-`N` state. Then
there are a unitary `U` and a scalar `ξ` with `|ξ| = 1`, `ξ^N = 1`, and
`B_i = ξ U C_i U†` for every `i`.

Condition C1 leaves `B` with a single block, the first assertion of the
proposition on condition C1 (lines 911-919). The intertwiner of lines
1063-1095 is invertible by condition C1 (lines 1105-1108), so `C` is conjugate
to a scalar multiple of `B` and satisfies condition C1 as well; hence `C` has
a single block too, and the weighted single-block theorem applies. The printed hypothesis (ii),
uniqueness of the open-boundary canonical representation, is not consumed,
as explained at `pgvwc07_uniqueness_of_unital`. -/
theorem pgvwc07_uniqueness_of_canonical_form {B C : MPSTensor d D} {L₀ N : ℕ}
    (hB : IsPGVWC07CanonicalForm B) (hC : IsPGVWC07CanonicalForm C)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    (hN : 2 * L₀ + D ^ 4 < N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv B σ ≠ 0) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (ξ : ℂ), ‖ξ‖ = 1 ∧ ξ ^ N = 1 ∧
      ∀ i, B i = ξ • ((U : Matrix (Fin D) (Fin D) ℂ) * C i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hnonzero
  have : NeZero D := ⟨fun hD => hσ₀ (by subst hD; simp [mpv, coeff, Matrix.trace])⟩
  obtain ⟨hB⟩ := hB
  obtain ⟨hC⟩ := hC
  -- `B` and `C` have a single block (lines 911-919), so the weighted theorem applies.
  have hC1_C := isNBlkInjective_of_fixedLength_mpv_eq
    (exists_apply_ne_zero_of_mpv_ne_zero B (by omega) ⟨σ₀, hσ₀⟩) hC1 hN.le hstate
  obtain ⟨lamB, hlamB, -, hB_sum⟩ :=
    hB.exists_weight_sum_mul_conjTranspose_eq_of_isNBlkInjective hC1
  obtain ⟨lamC, hlamC, -, hC_sum⟩ :=
    hC.exists_weight_sum_mul_conjTranspose_eq_of_isNBlkInjective hC1_C
  exact (pgvwc07_uniqueness_of_weighted hlamB hlamC hB_sum hC_sum hC1 hN hstate ⟨σ₀, hσ₀⟩).2

/-- **Exact unitary conjugacy after rephasing.** With the data of
`pgvwc07_uniqueness_of_canonical_form`, the rephased representation
`ξ C_i` is exactly unitarily conjugate to `B` and represents the same
length-`N` state, because `ξ^N = 1`. This is the corrected form of the
conclusion `B_i = U C_i U†` printed in PGVWC07 (arXiv:quant-ph/0608197,
Theorem 7, MPSarchive.tex lines 1011-1013), as recorded in
docs/paper-gaps/pgvwc07_ti_uniqueness_scope.tex. -/
theorem pgvwc07_uniqueness_of_canonical_form_rephased {B C : MPSTensor d D} {L₀ N : ℕ}
    (hB : IsPGVWC07CanonicalForm B) (hC : IsPGVWC07CanonicalForm C)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    (hN : 2 * L₀ + D ^ 4 < N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv B σ ≠ 0) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ξ ^ N = 1 ∧
      (∀ σ : Fin N → Fin d, mpv (fun i => ξ • C i) σ = mpv C σ) ∧
      ∃ U : Matrix.unitaryGroup (Fin D) ℂ,
        ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * (ξ • C i) *
          (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  obtain ⟨U, ξ, hξ, hξN, hconj⟩ :=
    pgvwc07_uniqueness_of_canonical_form hB hC hC1 hN hstate hnonzero
  refine ⟨ξ, hξ, hξN, fun σ => ?_, U, fun i => ?_⟩
  · rw [mpv_smul, hξN, one_mul]
  · rw [hconj i]
    simp

/-- The corrected uniqueness theorem as a unit-modulus gauge-phase
equivalence: the unitary `U` is the gauge and the `N`th root of unity `ξ` is
the phase. -/
theorem pgvwc07_uniqueness_of_canonical_form_unitGaugePhaseEquiv {B C : MPSTensor d D}
    {L₀ N : ℕ}
    (hB : IsPGVWC07CanonicalForm B) (hC : IsPGVWC07CanonicalForm C)
    (hC1 : Kraus.IsNBlkInjective B L₀)
    (hN : 2 * L₀ + D ^ 4 < N)
    (hstate : ∀ σ : Fin N → Fin d, mpv B σ = mpv C σ)
    (hnonzero : ∃ σ : Fin N → Fin d, mpv B σ ≠ 0) :
    UnitGaugePhaseEquiv C B := by
  obtain ⟨U, ξ, hξ, -, hconj⟩ :=
    pgvwc07_uniqueness_of_canonical_form hB hC hC1 hN hstate hnonzero
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ) * star (U : Matrix (Fin D) (Fin D) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hUunit : IsUnit (U : Matrix (Fin D) (Fin D) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hUU)
  refine ⟨hUunit.unit, ξ, ?_, fun i => ?_⟩
  · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]
    norm_num
  · rw [hconj i, Matrix.coe_units_inv, IsUnit.unit_spec, Matrix.inv_eq_right_inv hUU,
      Matrix.star_eq_conjTranspose]

end MPSTensor
