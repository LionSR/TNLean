/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Cluster.ClusterReview
public import QICLean.Algebra.SpinCover.Basic
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Kraus.Transfer
import TNLean.Algebra.QubitBasics
import QICLean.Entropy.Relative.PauliDissipation

/-!
# Physical string order in the cluster state

For the tensor printed in Pérez-García, Wolf, Sanz, Verstraete, and Cirac,
arXiv:0802.0447, Example 2, the twist is `u = -σx` and its virtual eigenmatrix
is `V = σy`. Every one-site endpoint correlator vanishes once the middle string
has length at least two. Two-site endpoints `x = σz ⊗ σy` and `y = σy ⊗ σz`
instead give the value one for every middle length, including odd lengths.

The tensor is the existing `clusterTensorRMP`, with stationary density matrix
`Λ = (1/2) • 1`. The correlators are the stationary infinite-chain transfer
expressions of display `SOPMP`, rather than finite periodic expectations.
The blocked physical alphabet is little-endian: `i = s₀ + 2s₁` represents
`Aˢ⁰ Aˢ¹`.

**Scope restriction (specified twist):** The one-site absence result fixes
`u = -σx`; it does not exclude string order for arbitrary other physical twists.
This restriction is recorded in
`docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

noncomputable section

namespace MPSTensor

private lemma clusterTensorRMP_zero_smul :
    clusterTensorRMP 0 = Complex.invSqrtTwo • !![1, 1; 0, 0] := by
  simp [clusterTensorRMP, Complex.invSqrtTwo, Complex.invSqrt, one_div]

private lemma clusterTensorRMP_one_smul :
    clusterTensorRMP 1 = Complex.invSqrtTwo • !![0, 0; 1, -1] := by
  simp [clusterTensorRMP, Complex.invSqrtTwo, Complex.invSqrt, one_div]

private lemma clusterLetterZero_conjTranspose :
    (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1, 0; 1, 0] := by
  rw [Matrix.eta_fin_two (_ᴴ)]
  simp

private lemma clusterLetterOne_conjTranspose :
    (!![0, 0; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 0, -1] := by
  rw [Matrix.eta_fin_two (_ᴴ)]
  simp

private lemma mul_invSqrtTwo_mul_invSqrtTwo (c : ℂ) :
    c * Complex.invSqrtTwo * Complex.invSqrtTwo = c / 2 := by
  rw [mul_assoc, Complex.invSqrtTwo_mul_self, div_eq_mul_inv]

/-- The physical transfer map for the printed cluster tensor, in coordinates.
Source: arXiv:0802.0447, Example 2 and display `EU`. -/
lemma clusterTensorRMP_twistedTransferMap (p X : Matrix (Fin 2) (Fin 2) ℂ) :
    twistedTransferMap clusterTensorRMP p X =
      !![p 0 0 * (X 0 0 + X 0 1 + X 1 0 + X 1 1) / 2,
          p 1 0 * (X 0 0 - X 0 1 + X 1 0 - X 1 1) / 2;
        p 0 1 * (X 0 0 + X 0 1 - X 1 0 - X 1 1) / 2,
          p 1 1 * (X 0 0 - X 0 1 - X 1 0 + X 1 1) / 2] := by
  simp only [twistedTransferMap_apply, Fin.sum_univ_two,
    clusterTensorRMP_zero_smul, clusterTensorRMP_one_smul,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_invSqrt, clusterLetterZero_conjTranspose, clusterLetterOne_conjTranspose,
    mul_invSqrtTwo_mul_invSqrtTwo]
  rw [Matrix.eta_fin_two X]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The printed cluster tensor is unital.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
theorem clusterTensorRMP_transferMap_one : Kraus.mapLM clusterTensorRMP 1 = 1 := by
  rw [← twistedTransferMap_one, clusterTensorRMP_twistedTransferMap]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The maximally mixed density matrix is stationary for the printed cluster tensor.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
theorem clusterTensorRMP_adjoint_fixes_maximallyMixed :
    Kraus.mapLM (fun i => (clusterTensorRMP i)ᴴ) ((1 / 2 : ℂ) • 1) =
      (1 / 2 : ℂ) • 1 := by
  simp only [Kraus.transferMap_apply, Fin.sum_univ_two,
    clusterTensorRMP_zero_smul, clusterTensorRMP_one_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_invSqrt, Matrix.mul_one,
    clusterLetterZero_conjTranspose, clusterLetterOne_conjTranspose]
  rw [Complex.invSqrtTwo_mul_self, Matrix.one_fin_two]
  norm_num

/-- The stationary matrix `Λ = I/2` is strictly positive and has trace one,
as required in arXiv:0802.0447, display `fixed` and the following paragraph. -/
theorem clusterTensorRMP_maximallyMixed_posDef_trace :
    Matrix.PosDef ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Matrix.trace ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  constructor
  · exact Matrix.posDef_half_one_fin_two
  · norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The virtual matrix `σy` is fixed by the physical twist `-σx`.
Source: arXiv:0802.0447, Example 2. -/
theorem clusterTensorRMP_twistedTransferMap_pauliY :
    twistedTransferMap clusterTensorRMP (-(SpinCover.pauli 0)) (SpinCover.pauli 1) =
        SpinCover.pauli 1 := by
  rw [clusterTensorRMP_twistedTransferMap, SpinCover.pauli_zero, SpinCover.pauli_one]
  norm_num

/-- The physical twist `-σx` is implemented on the printed cluster tensor
by the virtual Pauli matrix `σy`. Source: arXiv:0802.0447, Example 2. -/
theorem clusterTensorRMP_pauliY_intertwine (i : Fin 2) :
    (∑ j : Fin 2, (-(SpinCover.pauli 0)) i j • clusterTensorRMP j) * SpinCover.pauli 1 =
      SpinCover.pauli 1 * clusterTensorRMP i := by
  rw [SpinCover.pauli_zero, SpinCover.pauli_one, Fin.sum_univ_two, clusterTensorRMP_zero_smul,
    clusterTensorRMP_one_smul]
  fin_cases i <;>
    simp [clusterTensorRMP_zero_smul, clusterTensorRMP_one_smul, funext_iff, mul_comm]

/-- The one-site endpoint trace in Example 2 of arXiv:0802.0447 vanishes
for every pair of physical indices, with normalized `Λ = 1/2`. -/
theorem clusterTensorRMP_trace_pauliY_mul_letter_mul_conjTranspose (n j : Fin 2) :
    Matrix.trace (SpinCover.pauli 1 * ((1 / 2 : ℂ) • 1) *
      clusterTensorRMP n * (clusterTensorRMP j)ᴴ) = 0 := by
  rw [SpinCover.pauli_one, Matrix.mul_smul, Matrix.mul_one]
  revert n j
  simp only [Fin.forall_fin_two, clusterTensorRMP_zero_smul, clusterTensorRMP_one_smul,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    clusterLetterZero_conjTranspose, clusterLetterOne_conjTranspose]
  simp [Matrix.trace_fin_two]

/-- Every one-site physical endpoint is killed by two applications of the twist.
Source: arXiv:0802.0447, Example 2. -/
lemma clusterTensorRMP_twist_twice_endpoint (y : Matrix (Fin 2) (Fin 2) ℂ) :
    twistedTransferMap clusterTensorRMP (-(SpinCover.pauli 0))
      (twistedTransferMap clusterTensorRMP (-(SpinCover.pauli 0))
        (twistedTransferMap clusterTensorRMP y 1)) = 0 := by
  simp only [clusterTensorRMP_twistedTransferMap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli_zero]

/-- With the fixed twist `u = -σx`, arbitrary one-site physical endpoints have
zero string correlator for every middle length `N ≥ 2`.
Source: arXiv:0802.0447, Example 2 and display `SOPMP`. -/
theorem clusterTensorRMP_physicalStringOrderParam_eq_zero
    (x y : Matrix (Fin 2) (Fin 2) ℂ) {N : ℕ} (hN : 2 ≤ N) :
    physicalStringOrderParam clusterTensorRMP ((1 / 2 : ℂ) • 1)
      x y (-(SpinCover.pauli 0)) N = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [physicalStringOrderParam, twistedTransferIter, pow_add]
  simp only [mul_apply_eq_comp, pow_two, clusterTensorRMP_twist_twice_endpoint,
    map_zero, Matrix.mul_zero, Matrix.trace_zero]

/-- The printed twist cannot give physical string order with one-site endpoints.
This fixes the twist; it does not quantify over other possible twists.
Source: arXiv:0802.0447, Example 2. -/
theorem clusterTensorRMP_not_hasPhysicalStringOrderWith
    (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ HasPhysicalStringOrderWith clusterTensorRMP ((1 / 2 : ℂ) • 1) x y (-(SpinCover.pauli 0)) := by
  rintro ⟨s, hs, hlim⟩
  have hzero : Filter.Tendsto
      (fun N => ‖physicalStringOrderParam clusterTensorRMP ((1 / 2 : ℂ) • 1)
        x y (-(SpinCover.pauli 0)) N‖) Filter.atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    rw [clusterTensorRMP_physicalStringOrderParam_eq_zero x y hN, norm_zero]
  exact (ne_of_gt hs) (tendsto_nhds_unique hlim hzero)

private lemma clusterString_finFunctionFinEquiv_symm (i : Fin 4) :
    (finFunctionFinEquiv (m := 2) (n := 2)).symm i =
      ![Fin.modNat (m := 2) (n := 2) i, Fin.divNat (m := 2) (n := 2) i] := by
  funext j
  apply Fin.ext
  simp only [finFunctionFinEquiv_symm_apply_val]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.divNat, Fin.modNat]

/-- The blocked index `i` represents the ordered two-site word
`(i mod 2, i / 2)`.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
lemma clusterBlockedRMP_eq_mul (i : Fin 4) :
    clusterBlockedRMP i = clusterTensorRMP (Fin.modNat (m := 2) (n := 2) i) *
      clusterTensorRMP (Fin.divNat (m := 2) (n := 2) i) := by
  simp only [clusterBlockedRMP, Kraus.block_apply, clusterString_finFunctionFinEquiv_symm]
  simp [List.ofFn_succ, Kraus.evalWord]

/-- The two-site physical endpoint `σz ⊗ σy`, with the first site in the
least-significant blocked index, as for `clusterBlockedRMP`.
Source: arXiv:0802.0447, Example 2. -/
def clusterStringLeft : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    (SpinCover.pauli 2) (Fin.modNat (m := 2) (n := 2) i) (Fin.modNat (m := 2) (n := 2) j) *
      SpinCover.pauli 1 (Fin.divNat (m := 2) (n := 2) i) (Fin.divNat (m := 2) (n := 2) j)

/-- The two-site physical endpoint `σy ⊗ σz`, in the same blocked basis.
Source: arXiv:0802.0447, Example 2. -/
def clusterStringRight : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    SpinCover.pauli 1 (Fin.modNat (m := 2) (n := 2) i) (Fin.modNat (m := 2) (n := 2) j) *
      (SpinCover.pauli 2) (Fin.divNat (m := 2) (n := 2) i) (Fin.divNat (m := 2) (n := 2) j)

/-- The two-site physical twist `(-σx) ⊗ (-σx)`, in the same blocked basis.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
def clusterStringTwist : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    (-(SpinCover.pauli 0)) (Fin.modNat (m := 2) (n := 2) i) (Fin.modNat (m := 2) (n := 2) j) *
      (-(SpinCover.pauli 0)) (Fin.divNat (m := 2) (n := 2) i) (Fin.divNat (m := 2) (n := 2) j)

/-- The left endpoint acts on the decoded sites by `σz ⊗ σy`.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
lemma clusterStringLeft_apply_decode (i j : Fin 4) :
    clusterStringLeft i j =
      (SpinCover.pauli 2) ((finFunctionFinEquiv (m := 2) (n := 2)).symm i 0)
          ((finFunctionFinEquiv (m := 2) (n := 2)).symm j 0) *
        SpinCover.pauli 1 ((finFunctionFinEquiv (m := 2) (n := 2)).symm i 1)
          ((finFunctionFinEquiv (m := 2) (n := 2)).symm j 1) := by
  simp [clusterString_finFunctionFinEquiv_symm i, clusterString_finFunctionFinEquiv_symm j,
    clusterStringLeft]

/-- The right endpoint acts on the decoded sites by `σy ⊗ σz`.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
lemma clusterStringRight_apply_decode (i j : Fin 4) :
    clusterStringRight i j =
      SpinCover.pauli 1 ((finFunctionFinEquiv (m := 2) (n := 2)).symm i 0)
          ((finFunctionFinEquiv (m := 2) (n := 2)).symm j 0) *
        (SpinCover.pauli 2) ((finFunctionFinEquiv (m := 2) (n := 2)).symm i 1)
          ((finFunctionFinEquiv (m := 2) (n := 2)).symm j 1) := by
  simp [clusterString_finFunctionFinEquiv_symm i, clusterString_finFunctionFinEquiv_symm j,
    clusterStringRight]

/-- The blocked physical twist is the tensor square of `-σx`.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
lemma clusterStringTwist_eq_blockKron :
    clusterStringTwist = (Matrix.piKronecker fun _ : Fin 2 ↦ -(SpinCover.pauli 0)).submatrix
      (finFunctionFinEquiv (m := 2) (n := 2)).symm
      (finFunctionFinEquiv (m := 2) (n := 2)).symm := by
  ext i j
  simp [Matrix.submatrix_apply, Fin.prod_univ_two,
    clusterString_finFunctionFinEquiv_symm i, clusterString_finFunctionFinEquiv_symm j,
    clusterStringTwist, -SpinCover.pauli_zero]

/-- On the blocked tensor, a product operator acts one site after the other. -/
private lemma clusterBlockedRMP_twistedTransferMap_product (u v X : Matrix (Fin 2) (Fin 2) ℂ) :
    twistedTransferMap clusterBlockedRMP (fun i j =>
        u (Fin.modNat (m := 2) (n := 2) i) (Fin.modNat (m := 2) (n := 2) j) *
          v (Fin.divNat (m := 2) (n := 2) i) (Fin.divNat (m := 2) (n := 2) j)) X =
      twistedTransferMap clusterTensorRMP u (twistedTransferMap clusterTensorRMP v X) := by
  have hm : (Fin.modNat (m := 2) (n := 2) 0 = 0 ∧ Fin.modNat (m := 2) (n := 2) 1 = 1) ∧
      Fin.modNat (m := 2) (n := 2) 2 = 0 ∧ Fin.modNat (m := 2) (n := 2) 3 = 1 := by decide
  have hd : (Fin.divNat (m := 2) (n := 2) 0 = 0 ∧ Fin.divNat (m := 2) (n := 2) 1 = 0) ∧
      Fin.divNat (m := 2) (n := 2) 2 = 1 ∧ Fin.divNat (m := 2) (n := 2) 3 = 1 := by decide
  refine (twistedTransferMap_apply clusterBlockedRMP _ X).trans ?_
  change (∑ i : Fin 4, ∑ j : Fin 4, (_ : Matrix (Fin 2) (Fin 2) ℂ)) = _
  simp only [twistedTransferMap_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    clusterBlockedRMP_eq_mul, hm, hd, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  module

/-- The right two-site physical endpoint produces `-σy` on the bond space.
Source: arXiv:0802.0447, Example 2. -/
lemma clusterBlockedRMP_twistedTransferMap_right :
    twistedTransferMap clusterBlockedRMP clusterStringRight 1 = -(SpinCover.pauli 1) := by
  refine (clusterBlockedRMP_twistedTransferMap_product _ _ _).trans ?_
  rw [clusterTensorRMP_twistedTransferMap, clusterTensorRMP_twistedTransferMap,
    SpinCover.pauli_one, SpinCover.pauli_two, Matrix.one_fin_two]
  norm_num
  ring

/-- The left two-site physical endpoint sends `σy` to `-1`.
Source: arXiv:0802.0447, Example 2. -/
lemma clusterBlockedRMP_twistedTransferMap_left :
    twistedTransferMap clusterBlockedRMP clusterStringLeft (SpinCover.pauli 1) = -1 := by
  refine (clusterBlockedRMP_twistedTransferMap_product _ _ _).trans ?_
  rw [clusterTensorRMP_twistedTransferMap, clusterTensorRMP_twistedTransferMap,
    SpinCover.pauli_one, SpinCover.pauli_two, Matrix.one_fin_two]
  norm_num
  constructor <;> linear_combination Complex.I_mul_I

/-- The printed two-site endpoints give string correlator one for every middle
length `N`. The endpoints each cover two sites, while `N` counts individual
sites carrying `-σx`; in particular, odd middle lengths are included.
Source: arXiv:0802.0447, Example 2 and display `SOPMP`. -/
theorem clusterTensorRMP_twoSite_physicalStringOrderParam (N : ℕ) :
    Matrix.trace (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      twistedTransferMap clusterBlockedRMP clusterStringLeft
        (twistedTransferIter clusterTensorRMP (-(SpinCover.pauli 0)) N
          (twistedTransferMap clusterBlockedRMP clusterStringRight 1))) = 1 := by
  have hN : twistedTransferIter clusterTensorRMP (-(SpinCover.pauli 0)) N (SpinCover.pauli 1) =
      SpinCover.pauli 1 := by
    simpa only [twistedTransferIter, pow_apply_eq_iterate] using
      Function.iterate_fixed clusterTensorRMP_twistedTransferMap_pauliY N
  rw [clusterBlockedRMP_twistedTransferMap_right, map_neg, hN, map_neg,
    clusterBlockedRMP_twistedTransferMap_left, neg_neg, Matrix.mul_one,
    Matrix.trace_smul]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The blocked twist fixes the same virtual eigenmatrix `σy`.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
lemma clusterBlockedRMP_twistedTransferMap_pauliY :
    twistedTransferMap clusterBlockedRMP clusterStringTwist (SpinCover.pauli 1) =
      SpinCover.pauli 1 := by
  refine (clusterBlockedRMP_twistedTransferMap_product _ _ _).trans ?_
  rw [clusterTensorRMP_twistedTransferMap_pauliY, clusterTensorRMP_twistedTransferMap_pauliY]

/-- On the two-site blocked chain, the physical string correlator is one.
The middle length here counts two-site blocks.
Supporting calculation for arXiv:0802.0447, Example 2, lines 401–411. -/
theorem clusterBlockedRMP_physicalStringOrderParam (N : ℕ) :
    physicalStringOrderParam clusterBlockedRMP ((1 / 2 : ℂ) • 1)
      clusterStringLeft clusterStringRight clusterStringTwist N = 1 := by
  have hN : twistedTransferIter clusterBlockedRMP clusterStringTwist N (SpinCover.pauli 1) =
      SpinCover.pauli 1 := by
    simpa only [twistedTransferIter, pow_apply_eq_iterate] using
      Function.iterate_fixed clusterBlockedRMP_twistedTransferMap_pauliY N
  rw [physicalStringOrderParam, clusterBlockedRMP_twistedTransferMap_right,
    map_neg, hN, map_neg, clusterBlockedRMP_twistedTransferMap_left, neg_neg,
    Matrix.mul_one, Matrix.trace_smul]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The printed two-site endpoints satisfy the physical string-order condition
with limiting absolute value one. Source: arXiv:0802.0447, Example 2. -/
theorem clusterBlockedRMP_hasPhysicalStringOrderWith :
    HasPhysicalStringOrderWith clusterBlockedRMP ((1 / 2 : ℂ) • 1)
      clusterStringLeft clusterStringRight clusterStringTwist := by
  refine ⟨1, zero_lt_one, ?_⟩
  simpa only [clusterBlockedRMP_physicalStringOrderParam, norm_one] using
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1))

/-- The two-site blocked cluster state has physical string order under the
nonscalar unitary `(-σx) ⊗ (-σx)`.
Source: arXiv:0802.0447, Example 2. -/
theorem clusterBlockedRMP_hasPhysicalStringOrder :
    HasPhysicalStringOrder clusterBlockedRMP ((1 / 2 : ℂ) • 1) := by
  refine ⟨clusterStringTwist, clusterStringLeft, clusterStringRight, ?_, ?_,
    clusterBlockedRMP_hasPhysicalStringOrderWith⟩
  · have hX : -(SpinCover.pauli 0) * (-(SpinCover.pauli 0))ᴴ = 1 := by
      have h : (SpinCover.pauli 0)ᴴ = (SpinCover.pauli 0) := by
        rw [Matrix.eta_fin_two (_ᴴ), SpinCover.pauli_zero]
        simp
      rw [Matrix.conjTranspose_neg, h, neg_mul_neg, (PauliDissipation.pauli_sq 0)]
    rw [clusterStringTwist_eq_blockKron, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_piKronecker, Matrix.submatrix_mul_equiv, Matrix.piKronecker_mul, hX,
      Matrix.piKronecker_one, Matrix.submatrix_one_equiv]
  · intro c h
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3) h
    norm_num [clusterStringTwist, SpinCover.pauli_zero, Fin.divNat, Fin.modNat] at h03

end MPSTensor

end
