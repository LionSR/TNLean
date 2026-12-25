/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.Irreducible.InvariantProjection
public import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Algebra.Unitary.MatrixGramUnitary
public import QICLean.Channel.Basic
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Kraus.Transfer
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap

/-!
# Unitary gauges for left-canonical irreducible tensors

Gauge-phase equivalences between left-canonical irreducible tensors can be
upgraded from general invertible gauges to unitary gauges.

The paper builds \(U_v\) via the single-block canonical form (the Fundamental
Theorem rigidity, cited as Theorem 2.10 of Cirac--Pérez-García).  In the
canonical-form orientation, two left-canonical tensors that are gauge-phase
equivalent are related by a *unitary* gauge: the modulus of the scalar is one and
the invertible intertwiner can be normalized to a unitary.

More precisely, let \(A=(A^i)_i\) and \(B=(B^i)_i\) be left-canonical
irreducible tensors of the same bond dimension.  If they are related by a gauge
and a nonzero scalar, then there are a unitary matrix \(U\) and a scalar
\(\zeta\), with \(|\zeta|=1\), such that
\[
    B^i=\zeta U A^i U^\dagger
\]
for every physical index \(i\).

## Mathematical content

Write
\[
    B^i=\zeta X A^i X^{-1}
\]
with \(X\) invertible, and suppose first that both tensors are unital,
\(\sum_iA^iA^{i\dagger}=\sum_iB^iB^{i\dagger}=I\).  Then \(XX^\dagger\) is a
positive eigenvector of the transfer map of \(B\) with eigenvalue \(|\zeta|^2\),
and \(I\) is a positive fixed point.  Irreducibility gives \(|\zeta|=1\) and
\(XX^\dagger=cI\) for some real \(c>0\), so \(U=c^{-1/2}X\) is unitary and
\[
    X A^i X^{-1}=U A^i U^\dagger.
\]
The left-canonical case is the unital case for the conjugate transposes.

This is the unitary-gauge input used both in the Fundamental Theorem refinement
of arXiv:1606.00608, Corollary A.6, and in the periodic corner-unitary argument
of arXiv:1708.00029, Appendix A, lines 1110--1117.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- If \(B^iS=\zeta SA^i\) for every \(i\) and \(\tau\) is an eigenvector of the transfer map of
\(A\) with eigenvalue \(a\), then \(S\tau S^\dagger\) is an eigenvector of the transfer map of
\(B\) with eigenvalue \(|\zeta|^2a\). -/
theorem mapLM_mul_mul_conjTranspose_eq_smul {A B : MPTensor α (Fin D)}
    {S τ : Matrix (Fin D) (Fin D) ℂ} {ζ : ℂ} {a : ℝ} (hBS : ∀ i, B i * S = ζ • (S * A i))
    (hτ : Kraus.mapLM A τ = (a : ℂ) • τ) :
    Kraus.mapLM B (S * τ * Sᴴ) = ((Complex.normSq ζ * a : ℝ) : ℂ) • (S * τ * Sᴴ) := by
  have h i : B i * (S * τ * Sᴴ) * (B i)ᴴ =
      ((Complex.normSq ζ : ℝ) : ℂ) • (S * (A i * τ * (A i)ᴴ) * Sᴴ) := by
    rw [show B i * (S * τ * Sᴴ) * (B i)ᴴ = B i * S * τ * (B i * S)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hBS]
    simp [Matrix.mul_assoc, smul_smul, Complex.normSq_eq_conj_mul_self]
  rw [Kraus.transferMap_apply]
  simp only [h, ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Kraus.transferMap_apply, hτ, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Complex.ofReal_mul]

/-- Two positive definite eigenvectors of an irreducible positive map have the same eigenvalue and
are positive multiples of each other. -/
theorem eq_and_exists_pos_smul_of_posDef_eigenvectors [NeZero D]
    {T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ} (hT : IsPositiveMap T)
    (hIrr : IsIrreducibleMap T) {X Y : Matrix (Fin D) (Fin D) ℂ} {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hX : X.PosDef) (hY : Y.PosDef) (hTX : T X = (r : ℂ) • X)
    (hTY : T Y = (s : ℂ) • Y) : s = r ∧ ∃ q : ℝ, 0 < q ∧ Y = (q : ℂ) • X := by
  obtain rfl := positive_eigenvalue_eq_perron_of_irreducible_positive T hT hIrr hr hX hTX hs
    hY.posSemidef hY.isUnit.ne_zero hTY
  obtain ⟨q, rfl⟩ := eigenvector_eq_smul_of_irreducible_positive T hT hIrr hr.le hX hTX hTY
  have hq := hY.trace_pos
  rw [Matrix.trace_smul, smul_eq_mul] at hq
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp ((pos_iff_pos_of_mul_pos hq).mpr hX.trace_pos)
  exact ⟨rfl, q.re, hre, by rw [show ((q.re : ℝ) : ℂ) = q from Complex.ext rfl him]⟩

/-- An invertible matrix \(X\) with \(XX^\dagger=q\Id\), \(q>0\), is a nonzero multiple of a
unitary matrix \(U\), and \(X^{-1}\) is the inverse multiple of \(U^\dagger\). -/
theorem exists_eq_smul_unitary_of_mul_conjTranspose_eq_smul_one (X : GL (Fin D) ℂ) {q : ℝ}
    (hq : 0 < q) (hX : (X : Matrix (Fin D) (Fin D) ℂ) * (X : Matrix (Fin D) (Fin D) ℂ)ᴴ =
      (q : ℂ) • 1) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (c : ℂ), c ≠ 0 ∧
      (X : Matrix (Fin D) (Fin D) ℂ) = c • (U : Matrix (Fin D) (Fin D) ℂ) ∧
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
        c⁻¹ • (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  have hc : ((√q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have hU := Matrix.smul_mem_unitaryGroup_of_conjTranspose_mul_self_eq_smul_one
    (X := (X : Matrix (Fin D) (Fin D) ℂ)ᴴ) hq (by simpa using hX)
  let U : Matrix.unitaryGroup (Fin D) ℂ := star ⟨_, hU⟩
  have hXU : (X : Matrix (Fin D) (Fin D) ℂ) = ((√q : ℝ) : ℂ) • (U : Matrix (Fin D) (Fin D) ℂ) := by
    simp [U, Matrix.star_eq_conjTranspose, smul_smul, hc]
  refine ⟨U, _, hc, hXU, ?_⟩
  have h1 : (X : Matrix (Fin D) (Fin D) ℂ) *
      (((√q : ℝ) : ℂ)⁻¹ • (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) = 1 := by
    rw [hXU, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul]
    exact Matrix.mem_unitaryGroup_iff.1 U.property
  simpa using (Units.inv_mul_eq_iff_eq_mul X).2 h1.symm

/-- **Gauges between irreducible tensors with scalar row sums are unitary up to scale.**

Let \(\sum_iA^iA^{i\dagger}=aI\) and \(\sum_iB^iB^{i\dagger}=bI\) with \(a,b>0\), let
\(B^i=\zeta XA^iX^{-1}\) with \(\zeta\ne0\), and let the transfer map of \(B\) be irreducible.
Then \(|\zeta|^2a=b\) and \(X\) is a nonzero multiple of a unitary matrix \(U\), so that
\(B^i=\zeta UA^iU^\dagger\).

The matrix \(XX^\dagger\) is a positive eigenvector of the transfer map of \(B\) with eigenvalue
\(|\zeta|^2a\), and \(I\) is one with eigenvalue \(b\); irreducibility gives
\(|\zeta|^2a=b\) and \(XX^\dagger\propto I\).
Source: arXiv:1606.00608, Corollary A.6, lines 1197--1199. -/
theorem exists_unitaryConj_of_gaugePhase_data_of_irreducible
    [NeZero D] {A B : MPTensor α (Fin D)} (X : GL (Fin D) ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hB : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA1 : Kraus.mapLM A 1 = (a : ℂ) • 1) (hB1 : Kraus.mapLM B 1 = (b : ℂ) • 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM B)) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (c : ℂ), c ≠ 0 ∧
      (X : Matrix (Fin D) (Fin D) ℂ) = c • (U : Matrix (Fin D) (Fin D) ℂ) ∧
      ‖ζ‖ ^ 2 * a = b ∧
      ∀ i, B i = ζ • ((U : Matrix (Fin D) (Fin D) ℂ) * A i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  have hQ := mapLM_mul_mul_conjTranspose_eq_smul (S := (X : Matrix (Fin D) (Fin D) ℂ))
    (fun i ↦ show B i * X = ζ • (X * A i) by simp [hB, Matrix.mul_assoc]) hA1
  rw [Matrix.mul_one] at hQ
  obtain ⟨h, q, hq, hXX⟩ := eq_and_exists_pos_smul_of_posDef_eigenvectors
    (Kraus.isPositiveMap_mapLM B) hIrr hb (mul_pos (Complex.normSq_pos.2 hζ) ha)
    Matrix.PosDef.one (Matrix.PosDef.mul_conjTranspose_self _
      (Matrix.vecMul_injective_of_isUnit X.isUnit)) hB1 hQ
  obtain ⟨U, c, hc, hXU, hXU'⟩ := exists_eq_smul_unitary_of_mul_conjTranspose_eq_smul_one X hq hXX
  refine ⟨U, c, hc, hXU, by rwa [← Complex.normSq_eq_norm_sq], fun i ↦ ?_⟩
  rw [hB, hXU, hXU']
  simp [smul_smul, hc]

/-- **Gauges between unital irreducible tensors are unitary up to scale.** This is
`exists_unitaryConj_of_gaugePhase_data_of_irreducible` for
\(\sum_iA^iA^{i\dagger}=\sum_iB^iB^{i\dagger}=I\), where it gives \(|\zeta|=1\).
Source: arXiv:1606.00608, Corollary A.6, lines 1197--1199. -/
theorem exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible
    [NeZero D] {A B : MPTensor α (Fin D)} (X : GL (Fin D) ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hB : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hA1 : Kraus.mapLM A 1 = 1) (hB1 : Kraus.mapLM B 1 = 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM B)) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (c : ℂ), c ≠ 0 ∧
      (X : Matrix (Fin D) (Fin D) ℂ) = c • (U : Matrix (Fin D) (Fin D) ℂ) ∧ ‖ζ‖ = 1 ∧
      ∀ i, B i = ζ • ((U : Matrix (Fin D) (Fin D) ℂ) * A i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  obtain ⟨U, c, hc, hX, hζ1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_irreducible X ζ hζ hB
    one_pos one_pos (by simpa using hA1) (by simpa using hB1) hIrr
  exact ⟨U, c, hc, hX, by
    rwa [mul_one, pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero] at hζ1, hU⟩

/-- **Unitarity of a specified canonical-form gauge and phase.**

Let \(A=(A^i)_i\) and \(B=(B^i)_i\) be left-canonical MPS tensors, with \(B\)
irreducible, related by
\[
    B^i=\zeta X A^iX^{-1},
\]
where \(X\) is invertible and \(\zeta\ne0\). Then \(|\zeta|=1\) and
\(X=cU\) with \(c\ne0\) and \(U\) unitary, so that
\[
    B^i=\zeta U A^iU^\dagger.
\]

Retaining the phase is needed in the equal-MPV case because the same phase
occurs in the matched copy-weight identity. The proof applies
`exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible` to the conjugate
transposes. Source: arXiv:1606.00608,
Corollary A.6, lines 1197--1199. -/
theorem exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
    [NeZero D] {A B : MPTensor α (Fin D)} (X : GL (Fin D) ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hB : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hA_left : IsLeftCanonical A) (hB_left : IsLeftCanonical B)
    (hB_irr : Kraus.IsIrreducibleFamily B) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (c : ℂ), c ≠ 0 ∧
      (X : Matrix (Fin D) (Fin D) ℂ) = c • (U : Matrix (Fin D) (Fin D) ℂ) ∧ ‖ζ‖ = 1 ∧
      ∀ i, B i = ζ • ((U : Matrix (Fin D) (Fin D) ℂ) * A i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  have h1 {C : MPTensor α (Fin D)} (hC : IsLeftCanonical C) :
      Kraus.mapLM (fun i ↦ (C i)ᴴ) 1 = 1 := by
    simpa [Kraus.transferMap_apply] using show ∑ i, (C i)ᴴ * C i = 1 from hC
  obtain ⟨U, c, hc, hX, hζ1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible
    (A := fun i ↦ (A i)ᴴ) (B := fun i ↦ (B i)ᴴ) (star X⁻¹) (star ζ) (star_ne_zero.mpr hζ)
    (fun i ↦ by simp [hB, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]) (h1 hA_left) (h1 hB_left)
    (Kraus.isIrreducibleMap_mapLM_conjTranspose B
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB_irr))
  have hXinv : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      star c • (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
    simpa [Matrix.star_eq_conjTranspose] using congrArg Matrix.conjTranspose hX
  refine ⟨U, (star c)⁻¹, inv_ne_zero (star_ne_zero.mpr hc), ?_, by simpa using hζ1, fun i ↦ ?_⟩
  · have h : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        ((star c)⁻¹ • (U : Matrix (Fin D) (Fin D) ℂ)) = 1 := by
      rw [hXinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (star_ne_zero.mpr hc), one_smul]
      exact Matrix.mem_unitaryGroup_iff'.1 U.property
    simpa using ((Units.inv_mul_eq_iff_eq_mul X).1 h).symm
  simpa [Matrix.mul_assoc] using congrArg Matrix.conjTranspose (hU i)

/-- In a gauge-phase equivalence between normalized irreducible tensor blocks,
the scalar has modulus one.

Applying the gauge relation to a positive fixed point of the first transfer map
gives a positive eigenvector of the second transfer map with eigenvalue
$\zeta\overline\zeta$. Irreducibility and trace preservation force this
eigenvalue to be one. -/
theorem gaugePhase_scalar_norm_eq_one_of_leftCanonical_irreducible
    [NeZero D] {A B : MPTensor α (Fin D)}
    (hA_left : IsLeftCanonical A) (hB_left : IsLeftCanonical B)
    (hB_irr : Kraus.IsIrreducibleFamily B)
    {X : GL (Fin D) ℂ} {ζ : ℂ} (hζ_ne : ζ ≠ 0)
    (hB :
      ∀ i : α,
        B i =
          ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
            ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :
    ‖ζ‖ = 1 :=
  (exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
    X ζ hζ_ne hB hA_left hB_left hB_irr).choose_spec.choose_spec.2.2.1

/-- **Per-sector unitarity of the canonical-form gauge.**

Source: arXiv:1606.00608, Corollary A.6; arXiv:1708.00029, Appendix A.

If \(A=(A^i)_i\) and \(B=(B^i)_i\) are left-canonical MPS tensors, with \(B\)
irreducible, related by a gauge-phase equivalence, then the gauge can be taken unitary: there
exist a unitary matrix \(U\) and a scalar \(\zeta\), with \(|\zeta|=1\), such
that
\[
    B^i=\zeta U A^i U^\dagger
\]
for every physical index \(i\).

This is the common per-sector input for the Canonical Form II unitary
refinement and the periodic corner unitaries \(U_v\). -/
theorem exists_unitaryConj_gaugePhase_of_leftCanonical_irreducible
    [NeZero D] {A B : MPTensor α (Fin D)}
    (h : GaugePhaseEquiv A B)
    (hA_left : IsLeftCanonical A) (hB_left : IsLeftCanonical B)
    (hB_irr : Kraus.IsIrreducibleFamily B) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧
      ∀ i, B i = ζ • ((U : Matrix (Fin D) (Fin D) ℂ) * A i *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
  obtain ⟨X, ζ, hζ_ne, hB⟩ := h
  obtain ⟨U, -, -, -, hζ, hConj⟩ :=
    exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
      X ζ hζ_ne hB hA_left hB_left hB_irr
  exact ⟨U, ζ, hζ, hConj⟩

end MPSTensor
