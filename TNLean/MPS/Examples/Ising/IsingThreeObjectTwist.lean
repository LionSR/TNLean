/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Ising.IsingSectorAction
public import TNLean.MPS.Operator.Product.DirectSum
public import TNLean.MPS.Examples.Ising.IsingFusionAlgebra
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
import TNLean.MPS.Examples.Ising.IsingFusionRules

/-!
# The full three-object Ising bond object

The project construction recorded in
`Notes/OpenProblemsTN/checks/asym_ising_action_data.md`, §1.4, inserts
`Θ₃ = 5 A₁ ⊕ 3 Aψ ⊕ 2 Aσ` before the strand `√2 Aσ`. Its fusion has four
weighted normal blocks, not three: `5 (√2 Aσ)`, `3 (√2 Aσ)`, `2 (√2 A₁)`,
and `2 (√2 Aψ)`. The last two blocks come from `σ × σ = 1 + ψ`, the Ising
fusion rule of arXiv:1511.08090, Appendix D.2, lines 1305–1323 in the local
source. This is a project-derived application of those tensors; the weighted
bond object is not a theorem of that paper.

The periodic operator identity follows from the three existing fusion rules.
Every nonempty pair-alphabet word is a pair of physical configurations, so
that identity gives the word-trace identity. The fusion tensors of the three
rules give the four-block compression explicitly, with zero remainder and
`40 = 4 + 4 + 3 + 3 + 26`.

These results concern the local product `Θ₃ ⋆ (√2 Aσ)` of bond dimension forty.
The full boundary tensors, of bond dimensions forty-eight and sixty-four, are
the subject of `TNLean/MPS/Examples/Ising/IsingBoundaryTensor.lean`; the
distinction is explained in
`docs/paper-gaps/tnlean_ising_three_object_twist_scope.tex`.

## References

* Bultinck, Mariën, Williamson, Sahinoglu, Haegeman and Verstraete,
  *Anyons and matrix product operator algebras*, arXiv:1511.08090,
  Appendix D.2 (the Ising fusion data).
* Cirac, Pérez-García, Schuch and Verstraete,
  *Matrix product density operators: Renormalization fixed points and boundary theories*,
  arXiv:1606.00608, Theorem 4.14 and the question following it, lines 995–1010
  (the motivation for the project construction).
* Project construction record: `Notes/OpenProblemsTN/checks/asym_ising_action_data.md`, §1.4.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace IsingTwist

open MPSTensor Zsqrtd

/-- The three weighted summands in the bond ordering of data file §1.4. -/
theorem thetaThree_eq_directSum : thetaThree = MPOTensor.directSum ((5 : ℂ) • isingOne)
    (MPOTensor.directSum ((3 : ℂ) • isingPsi) ((Real.sqrt 2 : ℂ) • isingSigma)) := by
  ext ⟨h, h'⟩ i j
  simp only [thetaThree, thetaThreeZ, Matrix.complexOfRing_apply, MPOTensor.directSum,
    Matrix.submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
    Pi.smul_apply]
  rcases (finSumFinEquiv (m := 3) (n := 7)).symm i with a | a <;>
    rcases (finSumFinEquiv (m := 3) (n := 7)).symm j with b | b
  · simp [isingOne, map_ofNat]
  · simp
  · simp
  · simp only [Matrix.fromBlocks_apply₂₂]
    rcases ha : (finSumFinEquiv (m := 3) (n := 4)).symm a with a | a <;>
      rcases hb : (finSumFinEquiv (m := 3) (n := 4)).symm b with b | b <;>
      simp [ha, hb, isingPsi, isingSigma, map_ofNat]

/-- The full three-object operator fusion (data file §1.4): the hidden `σ` object
feeds the `1` and `ψ` channels, while the other two objects both feed `σ`. -/
theorem thetaThree_mpo_mul_isingSigma {L : ℕ} (hL : 0 < L) :
    MPOTensor.mpo thetaThree L * MPOTensor.mpo isingSigma L =
      ((5 : ℂ) ^ L + 3 ^ L) • MPOTensor.mpo isingSigma L +
        (2 * (Real.sqrt 2 : ℂ)) ^ L •
          (MPOTensor.mpo isingOne L + MPOTensor.mpo isingPsi L) := by
  rw [thetaThree_eq_directSum, MPOTensor.mpo_directSum, MPOTensor.mpo_directSum,
    MPOTensor.mpo_smul, MPOTensor.mpo_smul, MPOTensor.mpo_smul,
    add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    isingOne_mul_isingSigma hL, isingPsi_mul_isingSigma hL, isingSigma_mul_isingSigma hL]
  rw [← add_assoc, ← add_smul, smul_smul, ← mul_pow, mul_comm (Real.sqrt 2 : ℂ) 2]

/-- The stacked tensor of `Θ₃ ⋆ (√2 Aσ)` on the pair alphabet (data file §1.4). -/
noncomputable def isingBondObjectThree : MPOTensor 10 40 :=
  MPOTensor.mulTensor thetaThree isingSigma

/-- The four-channel word-trace identity of data file §1.4, at every positive length. -/
theorem isingBondObjectThree_trace_evalWord (w : List (Fin 10 × Fin 10)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord isingBondObjectThree w) =
      ((5 : ℂ) ^ w.length + 3 ^ w.length) *
          Matrix.trace (Kraus.evalWord isingSigma w) +
        (2 * (Real.sqrt 2 : ℂ)) ^ w.length *
          (Matrix.trace (Kraus.evalWord isingOne w) +
            Matrix.trace (Kraus.evalWord isingPsi w)) := by
  let p : Fin w.length → Fin 10 × Fin 10 := w.get
  have hp : (List.ofFn fun i => ((p i).1, (p i).2)) = w := by
    simpa only [p, Prod.mk.eta] using List.ofFn_get w
  have h := thetaThree_mpo_mul_isingSigma (List.length_pos_of_ne_nil hw)
  rw [← MPOTensor.mpo_mulTensor] at h
  have he := congrFun (congrFun h (fun i => (p i).1)) (fun i => (p i).2)
  simpa only [isingBondObjectThree, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    MPOTensor.mpo_apply_eq_trace_kraus_evalWord, hp] using he

/-- Dimensions of the two `σ` slots and the `1, ψ` slots (data file §1.4). -/
def isingThreeBlockDim : Fin 4 → ℕ := ![4, 4, 3, 3]

/-- The four weighted targets of the three-object fusion (data file §1.4). -/
noncomputable def isingThreeTargets : (s : Fin 4) → MPOTensor 10 (isingThreeBlockDim s)
  | 0 => (5 : ℂ) • isingSigma
  | 1 => (3 : ℂ) • isingSigma
  | 2 => (2 * (Real.sqrt 2 : ℂ)) • isingOne
  | 3 => (2 * (Real.sqrt 2 : ℂ)) • isingPsi

/-- The letters of the four targets as lists of scaled matrix units over `ℤ[√2]`. -/
def isingThreeTargetUnits : (s : Fin 4) → Fin 10 × Fin 10 →
    List (ℤ√2 × Fin (isingThreeBlockDim s) × Fin (isingThreeBlockDim s))
  | 0, a => Matrix.smulUnits 5 (isingSigmaUnits a)
  | 1, a => Matrix.smulUnits 3 (isingSigmaUnits a)
  | 2, a => Matrix.smulUnits (2 * sqrtd) (isingOneUnits a)
  | 3, a => Matrix.smulUnits (2 * sqrtd) (isingPsiUnits a)

theorem isingThreeTargets_eq_ofUnits (s : Fin 4) (a : Fin 10 × Fin 10) :
    isingThreeTargets s a = complexOfZsqrt2 (Matrix.ofUnits (isingThreeTargetUnits s a)) := by
  have h : ∀ {D : ℕ} (c : ℤ√2) {c' : ℂ} (A : MPOTensor 10 D) (Au : List (ℤ√2 × Fin D × Fin D)),
      zsqrt2ToComplex c = c' → A a = complexOfZsqrt2 (Matrix.ofUnits Au) →
        (c' • A) a = complexOfZsqrt2 (Matrix.ofUnits (Matrix.smulUnits c Au)) :=
    fun c _ A Au hc hA => by
      rw [← Matrix.smul_ofUnits]
      refine .trans ?_ (Matrix.complexOfRing_smul _ _ _).symm
      rw [show Matrix.complexOfRing _ _ = A a from hA.symm, hc]
      rfl
  have h2 : zsqrt2ToComplex (2 * sqrtd) = 2 * (Real.sqrt 2 : ℂ) := by
    rw [map_mul, zsqrt2ToComplex_sqrtd, map_ofNat]
  match s with
  | 0 => exact h 5 _ _ (map_ofNat _ 5) (isingSigma_eq_ofUnits a)
  | 1 => exact h 3 _ _ (map_ofNat _ 3) (isingSigma_eq_ofUnits a)
  | 2 => exact h _ _ _ h2 (isingOne_eq_ofUnits a)
  | 3 => exact h _ _ _ h2 (isingPsi_eq_ofUnits a)

/-- The letters of `Θ₃` as lists of scaled matrix units. -/
def thetaThreeUnits (a : Fin 10 × Fin 10) : List (ℤ√2 × Fin 10 × Fin 10) :=
  ((isingOneUnits a).map fun p => (5 * p.1, Fin.castAdd 7 p.2.1, Fin.castAdd 7 p.2.2)) ++
    ((isingPsiUnits a).map fun p =>
      (3 * p.1, Fin.natAdd 3 (Fin.castAdd 4 p.2.1), Fin.natAdd 3 (Fin.castAdd 4 p.2.2))) ++
    (isingSigmaUnits a).map fun p =>
      (sqrtd * p.1, Fin.natAdd 3 (Fin.natAdd 3 p.2.1), Fin.natAdd 3 (Fin.natAdd 3 p.2.2))

theorem thetaThree_eq_ofUnits (a : Fin 10 × Fin 10) :
    thetaThree a = complexOfZsqrt2 (Matrix.ofUnits (thetaThreeUnits a)) :=
  congrArg complexOfZsqrt2 (by revert a; decide +kernel)

/-- The fusion tensors `V_s` into the four channels, in the bond order
`4 (Θ₃ index) + (P_σ index)`:
those of `1 ⊗ σ = σ` and `ψ ⊗ σ = σ`, and `√2` times those of `σ ⊗ σ = 1 ⊕ ψ` on the last sixteen
coordinates (data file §1.4). -/
def isingThreeFusionUnits : (s : Fin 4) → List (ℤ√2 × Fin 40 × Fin (isingThreeBlockDim s))
  | 0 => [(1, 8, (0 : Fin 4)), (1, 9, (1 : Fin 4)), (1, 2, (2 : Fin 4)), (1, 7, (3 : Fin 4))]
  | 1 => [(1, 20, (0 : Fin 4)), (-1, 21, (1 : Fin 4)), (1, 19, (2 : Fin 4)), (1, 14, (3 : Fin 4))]
  | 2 => [(sqrtd, 32, (0 : Fin 3)), (sqrtd, 37, (1 : Fin 3)), (1, 26, (2 : Fin 3)),
      (1, 31, (2 : Fin 3))]
  | 3 => [(sqrtd, 36, (0 : Fin 3)), (sqrtd, 33, (1 : Fin 3)), (1, 26, (2 : Fin 3)),
      (-1, 31, (2 : Fin 3))]

/-- The explicit four-channel compression of data file §1.4, from the fusion tensors of the three
fusion rules (arXiv:1511.08090, Appendix D.2): `2 B^a = ∑_s V_s C_s^a W_s` with
`W_s V_t = 2 δ_{st}`, where `W_s = 2 V_sᵀ` on the two `σ` channels and `W_s = V_sᵀ` on the channels
`1` and `ψ`. -/
noncomputable def isingThreeSplitCompression :
    MultiBlockCompression isingBondObjectThree Finset.univ isingThreeTargets :=
  .ofUnits zsqrt2ToComplex 26 (by decide) (mulTensorUnits thetaThreeUnits isingSigmaUnits)
    (mulTensor_eq_ofUnits _ thetaThree_eq_ofUnits isingSigma_eq_ofUnits)
    isingThreeTargetUnits isingThreeTargets_eq_ofUnits isingThreeFusionUnits
    (fun s =>
      Matrix.smulUnits (![2, 2, 1, 1] s) (Matrix.transposeUnits (isingThreeFusionUnits s)))
    2 (by simp [map_ofNat]) (by decide +kernel) (by decide +kernel)

/-- The explicit four-channel compression has zero remainder (data file §1.4;
arXiv:1511.08090, Appendix D.2). -/
theorem isingBondObjectThree_split_remainder : isingThreeSplitCompression.remainder = 0 :=
  funext fun i => MultiBlockCompression.remainder_ofFusionTensors i

/-- The compression has twenty-six one-dimensional zero diagonal slots. -/
theorem isingBondObjectThree_z_eq : isingThreeSplitCompression.z = 26 := rfl

/-- The active targets occupy fourteen of the forty auxiliary dimensions. -/
theorem isingBondObjectThree_dim_eq : (40 : ℕ) = 14 + isingThreeSplitCompression.z := rfl

/-- The right inclusion intertwines every letter with its weighted target
(data file §1.4; arXiv:1511.08090, Appendix D.2). -/
theorem isingBondObjectThree_mul_right_eq_right_mul (a : Fin 10 × Fin 10)
    (s : {s : Fin 4 // s ∈ (Finset.univ : Finset (Fin 4))}) :
    isingBondObjectThree a * isingThreeSplitCompression.right s =
      isingThreeSplitCompression.right s * isingThreeTargets s.val a :=
  isingThreeSplitCompression.mul_right_eq_right_mul isingBondObjectThree_split_remainder a s

/-- The left projection intertwines every letter with its weighted target
(data file §1.4; arXiv:1511.08090, Appendix D.2). -/
theorem isingBondObjectThree_left_mul_eq_mul_left (a : Fin 10 × Fin 10)
    (s : {s : Fin 4 // s ∈ (Finset.univ : Finset (Fin 4))}) :
    isingThreeSplitCompression.left s * isingBondObjectThree a =
      isingThreeTargets s.val a * isingThreeSplitCompression.left s :=
  isingThreeSplitCompression.left_mul_eq_mul_left isingBondObjectThree_split_remainder a s

end IsingTwist
