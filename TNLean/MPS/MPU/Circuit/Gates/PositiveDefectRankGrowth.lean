/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.SpinCover.Basic
public import QICLean.Circuit.Model.Unitary
public import QICLean.Circuit.ProductFormula
public import QICLean.Algebra.OperatorSchmidt.Basic
public import TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC
import QICLean.Circuit.Core.Qudit
import QICLean.ManyBody.Sites.Product.ProductVector
import TNLean.MPS.MPU.Circuit.Gates.SineDistanceMatrix
import TNLean.MPS.Tensor.VaryingBond.MinimalPhysicalCuts
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Controlled rotations and positive-defect rank growth

Two binary control registers act by rotations of the final qubit. The
rotations add their angles, and the two target eigenvectors give a sum of
only two product operators. For the cosine of the difference of the two
register labels, taking the positive square root of the defect yields the
full-rank sine matrix. Keeping the signed sine instead gives a unitary
completion with the original bond bound.

Source: "Positive defects and signed completions" in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit
open ManyBody (cutMatrix cutRank RegionConfig ComplConfig)
open scoped Kronecker

namespace MPUCircuit

private theorem cutRank_sum_productVector_le {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {X : V → Type*} [∀ v, Finite (X v)] (D : Finset V)
    (φ : ι → (v : V) → X v → ℂ) :
    cutRank D (∑ i, productVector (φ i)) ≤ Fintype.card ι := by
  let (v : V) : Fintype (X v) := Fintype.ofFinite (X v)
  let L : Matrix (RegionConfig X D) ι ℂ :=
    Matrix.of fun a i ↦ productVector (fun v : {v // v ∈ D} ↦ φ i v) a
  let R : Matrix ι (ComplConfig X D) ℂ :=
    Matrix.of fun i b ↦ productVector (fun v : {v // v ∉ D} ↦ φ i v) b
  have h : cutMatrix D (∑ i, productVector (φ i)) = L * R := by
    ext a b
    simp only [ManyBody.cutMatrix_apply, Finset.sum_apply, productVector_cutEquiv_symm,
      Matrix.mul_apply, L, R, Matrix.of_apply]
  change (cutMatrix D _).rank ≤ _
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

/-- A unitary which is a sum of `r` product operators has an open-boundary
representation of bond dimension at most `r`. -/
theorem exists_obcChainTensor_of_sum_piKronecker {d N r : ℕ}
    (hd : 0 < d) (hN : 0 < N) (M : Fin r → Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hU : (∑ i, Matrix.piKronecker (M i)) ∈ unitaryGroup (Fin N → Fin d) ℂ) :
    ∃ A : OBCChainTensor (d * d) r N, ∀ x y : Fin N → Fin d,
      A.coeff (fun s ↦ finProdFinEquiv (x s, y s)) = (∑ i, Matrix.piKronecker (M i)) x y := by
  let φ (i : Fin r) (s : Fin N) (p : Fin (d * d)) :=
    M i s (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hcoeff : operatorCoefficientTensor (∑ i, Matrix.piKronecker (M i)) =
      ∑ i, productVector (φ i) := by
    funext σ
    simp only [operatorCoefficientTensor, Matrix.sum_apply, Matrix.piKronecker_apply,
      Finset.sum_apply, productVector, φ]
  obtain ⟨A, -, hA⟩ := exists_minimal_obcChainTensor_of_unitary hd hN _ hU (D := r)
    (fun k ↦ hcoeff ▸ by simpa only [Fintype.card_fin] using
      cutRank_sum_productVector_le (ManyBody.interval N 0 k.val) φ)
  exact ⟨A, hA⟩

private noncomputable def rotationPhase (θ : ℝ) (b : Fin 2) : ℂ :=
  Complex.exp ((if b = 0 then (θ : ℂ) else -(θ : ℂ)) * Complex.I)

private theorem rotationPhase_add (a b : ℝ) (i : Fin 2) :
    rotationPhase (a + b) i = rotationPhase a i * rotationPhase b i := by
  by_cases h : i = 0 <;> simp only [rotationPhase, h, ite_true, ite_false, ← Complex.exp_add,
    Complex.ofReal_add] <;> congr 1 <;> ring

private theorem rotationPhase_zero (i : Fin 2) : rotationPhase 0 i = 1 := by
  by_cases h : i = 0 <;> simp [rotationPhase, h]

private theorem rotationPhase_star (θ : ℝ) (i : Fin 2) :
    star (rotationPhase θ i) = rotationPhase (-θ) i := by
  by_cases h : i = 0 <;> simp [rotationPhase, h, ← Complex.exp_conj]

private noncomputable def targetRotation (V : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  V * Matrix.diagonal (rotationPhase θ) * Vᴴ

private theorem targetRotation_mul {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (a b : ℝ) :
    targetRotation V a * targetRotation V b = targetRotation V (a + b) := by
  have h : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  calc
    _ = V * (diagonal (rotationPhase a) * (Vᴴ * V) * diagonal (rotationPhase b)) * Vᴴ :=
      by simp only [targetRotation, Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.mul_one, diagonal_mul_diagonal]
      rw [targetRotation, show rotationPhase (a + b) = _ from funext (rotationPhase_add a b)]

private theorem targetRotation_zero {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) : targetRotation V 0 = 1 := by
  simpa only [targetRotation, show rotationPhase 0 = (fun _ ↦ 1) from
    funext rotationPhase_zero, Matrix.diagonal_one, Matrix.mul_one, star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp hV

private theorem targetRotation_conjTranspose (V : Matrix (Fin 2) (Fin 2) ℂ) (a : ℝ) :
    (targetRotation V a)ᴴ = targetRotation V (-a) := by
  simp [targetRotation, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc, show star (rotationPhase a) = rotationPhase (-a) from
      funext (rotationPhase_star a)]

/-- A configuration of `n + 1` two-level sites as its last label and the remaining ones. -/
def targetSplit (n : ℕ) : (Fin (n + 1) → Fin 2) ≃ Fin 2 × (Fin n → Fin 2) :=
  (Fin.snocEquiv (fun _ ↦ Fin 2)).symm

private noncomputable def controlledRotation {n : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ)
    (θ : (Fin n → Fin 2) → ℝ) : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ :=
  (Matrix.blockDiagonal fun x ↦ targetRotation V (θ x)).submatrix (targetSplit n) (targetSplit n)

private theorem controlledRotation_apply {n : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ)
    (θ : (Fin n → Fin 2) → ℝ) (x y : Fin (n + 1) → Fin 2) :
    controlledRotation V θ x y =
      if Fin.init x = Fin.init y then targetRotation V (θ (Fin.init x))
        (x (Fin.last n)) (y (Fin.last n)) else 0 := by
  simp [controlledRotation, targetSplit, Matrix.blockDiagonal_apply, Fin.snocEquiv]

private theorem controlledRotation_mul {n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (θ φ : (Fin n → Fin 2) → ℝ) :
    controlledRotation V θ * controlledRotation V φ = controlledRotation V (θ + φ) := by
  simp only [controlledRotation, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul,
    targetRotation_mul hV, Pi.add_apply]

private theorem controlledRotation_zero {n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) : controlledRotation (n := n) V 0 = 1 := by
  simp [controlledRotation, targetRotation_zero hV, ← Pi.one_def, Matrix.submatrix_one_equiv]

private theorem controlledRotation_conjTranspose {n : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ)
    (θ : (Fin n → Fin 2) → ℝ) :
    (controlledRotation V θ)ᴴ = controlledRotation V (-θ) := by
  simp only [controlledRotation, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose,
    targetRotation_conjTranspose, Pi.neg_apply]

private theorem controlledRotation_mem_unitary {n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (θ : (Fin n → Fin 2) → ℝ) :
    controlledRotation V θ ∈ unitaryGroup (Fin (n + 1) → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, controlledRotation_conjTranspose,
    controlledRotation_mul hV, add_neg_cancel, controlledRotation_zero hV]

/-- The pair of the control wire `k` and the last wire, the target. -/
def controlTargetPair {n : ℕ} (k : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun := ![k.castSucc, Fin.last n]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (Fin.castSucc_ne_last k h)
    · exact False.elim (Fin.castSucc_ne_last k h.symm)
    · rfl

@[simp] theorem controlTargetPair_zero {n : ℕ} (k : Fin n) :
    controlTargetPair k 0 = k.castSucc := rfl

@[simp] theorem controlTargetPair_one {n : ℕ} (k : Fin n) :
    controlTargetPair k 1 = Fin.last n := rfl

/-- The two-qubit gates between each control and the last site, each of cost one. -/
abbrev controlledTargetGeometry (n : ℕ) : Geometry (Fin (n + 1)) :=
  Geometry.ofSupports fun k : Fin n ↦ Finset.univ.map (controlTargetPair k)

private theorem init_eq_iff_control_eq_and_outside {n : ℕ} (k : Fin n)
    (x y : Fin (n + 1) → Fin 2) :
    Fin.init x = Fin.init y ↔ x k.castSucc = y k.castSucc ∧
      ∀ v, (∀ a, controlTargetPair k a ≠ v) → x v = y v := by
  constructor
  · intro h
    refine ⟨congrFun h k, fun v hv ↦ ?_⟩
    induction v using Fin.lastCases with
    | last => exact False.elim (hv 1 (controlTargetPair_one k))
    | cast j => exact congrFun h j
  · rintro ⟨hk, h⟩
    funext j
    by_cases hj : j = k
    · subst j
      exact hk
    · apply h j.castSucc
      intro a
      fin_cases a
      · change k.castSucc ≠ j.castSucc
        exact fun hkj ↦ hj (Fin.castSucc_injective _ hkj).symm
      · change Fin.last n ≠ j.castSucc
        exact (Fin.castSucc_ne_last j).symm

private theorem controlledRotation_one_control_eq_placeAlong {n : ℕ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ unitaryGroup (Fin 2) ℂ) (k : Fin n) (a : ℝ) :
    controlledRotation V (fun x ↦ a * (x k).val) =
      ManyBody.placeAlong (X := fun _ ↦ Fin 2) (controlTargetPair k)
        ((Qubit.controlled (targetRotation V a)).submatrix
          (finTwoArrowEquiv _) (finTwoArrowEquiv _)) := by
  ext x y
  rw [controlledRotation_apply, ManyBody.placeAlong_apply]
  have hpair (z : Fin (n + 1) → Fin 2) :
      finTwoArrowEquiv (Fin 2) (fun u ↦ z (controlTargetPair k u)) =
        (z k.castSucc, z (Fin.last n)) := rfl
  simp only [Matrix.submatrix_apply, Qubit.controlled_apply, hpair]
  by_cases h : Fin.init x = Fin.init y
  · have ⟨hk, hout⟩ := (init_eq_iff_control_eq_and_outside k x y).mp h
    rw [ite_eq_left h]
    rw [ite_eq_left hout, ite_eq_left hk]
    change targetRotation V (a * (x k.castSucc).val) _ _ = _
    generalize hb : x k.castSucc = b
    fin_cases b <;> simp [targetRotation_zero hV]
  · rw [ite_eq_right h]
    by_cases hOut : ∀ v, (∀ u : Fin 2, controlTargetPair k u ≠ v) → x v = y v
    · have hctrl : x k.castSucc ≠ y k.castSucc := fun hk ↦
        h ((init_eq_iff_control_eq_and_outside k x y).mpr ⟨hk, hOut⟩)
      rw [ite_eq_left hOut, ite_eq_right hctrl]
    · rw [ite_eq_right hOut]

private theorem controlledRotation_one_control_isGateProduct {n : ℕ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ unitaryGroup (Fin 2) ℂ) (k : Fin n) (a : ℝ) :
    IsGateProduct (controlledTargetGeometry n) (X := fun _ ↦ Fin 2) 1
      (controlledRotation V (fun x ↦ a * (x k).val)) := by
  apply IsGateProduct.of_mem_supportedOperators (b := k) (controlledRotation_mem_unitary hV _)
  rw [controlledRotation_one_control_eq_placeAlong hV k a]
  exact ManyBody.placeAlong_mem_supportedOperators _ _

private theorem controlledRotation_list_prod {n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (θs : List ((Fin n → Fin 2) → ℝ)) :
    (θs.map (controlledRotation V)).prod = controlledRotation V θs.sum := by
  induction θs with
  | nil => simp [controlledRotation_zero hV]
  | cons θ θs ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      controlledRotation_mul hV]

private theorem controlledRotation_isGateProduct {n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (a : Fin n → ℝ) :
    IsGateProduct (controlledTargetGeometry n) (X := fun _ ↦ Fin 2) n
      (controlledRotation V (fun x ↦ ∑ k, a k * (x k).val)) := by
  let angles (k : Fin n) (x : Fin n → Fin 2) := a k * (x k).val
  let θs := List.ofFn angles
  have hsum : θs.sum = fun x ↦ ∑ k, a k * (x k).val := by
    rw [show θs = List.ofFn angles from rfl, List.sum_ofFn]
    funext x
    simp only [Finset.sum_apply, angles]
  have hProd := IsGateProduct.list_prod (Γ := controlledTargetGeometry n) (K := 1)
    (θs.map (controlledRotation V)) (fun U hU ↦ by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hU
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hφ
      exact controlledRotation_one_control_isGateProduct hV k (a k))
  simpa only [controlledRotation_list_prod hV θs, hsum, List.length_map, θs, List.length_ofFn,
    mul_one] using hProd

private theorem rotationPhase_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : Fin 2) :
    rotationPhase (∑ k ∈ s, a k) b = ∏ k ∈ s, rotationPhase (a k) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rotationPhase_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, rotationPhase_add, ih]

private noncomputable def rotationProductFactors {n : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin n → ℝ) (b : Fin 2) (s : Fin (n + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.lastCases (Matrix.vecMulVec (fun i ↦ V i b) (fun j ↦ star (V j b)))
    (fun k ↦ Matrix.diagonal fun z : Fin 2 ↦ rotationPhase (a k * z.val) b) s

private theorem targetRotation_apply_sum (V : Matrix (Fin 2) (Fin 2) ℂ)
    (θ : ℝ) (i j : Fin 2) : targetRotation V θ i j =
      ∑ b, rotationPhase θ b * (V i b * star (V j b)) := by
  rw [targetRotation, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ring

private theorem controlledRotation_eq_sum_piKronecker {n : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin n → ℝ) :
    controlledRotation V (fun x ↦ ∑ k, a k * (x k).val) =
      ∑ b, Matrix.piKronecker (rotationProductFactors V a b) := by
  ext x y
  simp only [controlledRotation_apply, Matrix.sum_apply, Matrix.piKronecker_apply,
    Fin.prod_univ_castSucc, rotationProductFactors, Fin.lastCases_castSucc, Fin.lastCases_last,
    Matrix.vecMulVec_apply]
  by_cases h : Fin.init x = Fin.init y
  · rw [ite_eq_left h, targetRotation_apply_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [rotationPhase_sum]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [Matrix.diagonal_apply, ite_eq_left (show x k.castSucc = y k.castSucc from congrFun h k)]
      rfl
  · rw [ite_eq_right h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro b _
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hzero : (∏ j, Matrix.diagonal (fun z : Fin 2 ↦ rotationPhase (a j * z.val) b)
        (x j.castSucc) (y j.castSucc)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k)
        (Matrix.diagonal_apply_ne _ (show x k.castSucc ≠ y k.castSucc from hk))
    rw [hzero, zero_mul]

/-- A configuration of `2m` two-level sites as two binary numbers of `m` digits. -/
def controlLabels (m : ℕ) : (Fin (m + m) → Fin 2) ≃ Fin (2 ^ m) × Fin (2 ^ m) :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin 2))).trans
      (finFunctionFinEquiv.prodCongr finFunctionFinEquiv)

private def controlAngles (m : ℕ) (h : ℝ) : Fin (m + m) → ℝ :=
  Fin.addCases (fun k : Fin m ↦ h * 2 ^ k.val) (fun k : Fin m ↦ -(h * 2 ^ k.val))

private theorem controlAngles_sum (m : ℕ) (h : ℝ) (x : Fin (m + m) → Fin 2) :
    ∑ k, controlAngles m h k * (x k).val =
      h * (((controlLabels m x).1.val : ℝ) - (controlLabels m x).2.val) := by
  have hleft : ((controlLabels m x).1 : ℕ) =
      ∑ k : Fin m, (x (k.castAdd m)).val * 2 ^ k.val :=
    finFunctionFinEquiv_apply _
  have hright : ((controlLabels m x).2 : ℕ) =
      ∑ k : Fin m, (x (k.natAdd m)).val * 2 ^ k.val :=
    finFunctionFinEquiv_apply _
  rw [hleft, hright, Fin.sum_univ_add, mul_sub]
  push_cast
  have hsum (u : Fin m → Fin 2) :
      (∑ k, h * 2 ^ k.val * (u k).val) = h * ∑ k, ((u k).val : ℝ) * 2 ^ k.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [controlAngles, Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg, hsum]

private theorem targetRotation_hadamard (θ : ℝ) :
    targetRotation Qubit.hadamard θ = (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin θ : ℂ)) • SpinCover.pauli 0 := by
  ext i j
  rw [targetRotation_apply_sum, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [Qubit.hadamard_apply, rotationPhase, Complex.exp_mul_I, SpinCover.pauli,
      Matrix.one_apply, Matrix.smul_apply, Complex.invSqrtTwo_mul_self, Complex.star_def]
  all_goals rw [show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  all_goals ring

private def signedAxis : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -Complex.I]

private theorem signedAxis_mem_unitary : signedAxis ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, signedAxis, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem targetRotation_signed (θ : ℝ) :
    targetRotation (signedAxis * Qubit.hadamard) θ =
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)] := by
  have hrotate : targetRotation (signedAxis * Qubit.hadamard) θ =
      signedAxis * targetRotation Qubit.hadamard θ * signedAxisᴴ := by
    simp only [targetRotation, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hrotate, targetRotation_hadamard]
  ext i j
  simp only [signedAxis, Matrix.diagonal_mul, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli] <;> ring_nf <;> simp

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The angle of the grid point with coordinates `p`: the step `h` times their difference. -/
def gridAngle {q : ℕ} (h : ℝ) (p : Fin q × Fin q) : ℝ :=
  h * ((p.1.val : ℝ) - p.2.val)

/-- The diagonal cosine of the difference of the two register labels. -/
noncomputable def diagonalCosineDifference (q : ℕ) (h : ℝ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  diagonal (fun p ↦ (Real.cos (gridAngle h p) : ℂ))

/-- The diagonal signed sine of the difference of the two register labels. -/
noncomputable def diagonalSineDifference (q : ℕ) (h : ℝ) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  diagonal (fun p ↦ (Real.sin (gridAngle h p) : ℂ))

/-- Read two consecutive control registers in little-endian binary order,
and keep the last qubit as the target. -/
def twoControlRegisterEquiv (m : ℕ) :
    (Fin (m + m + 1) → Fin 2) ≃ (Fin (2 ^ m) × Fin (2 ^ m)) × Fin 2 :=
  (targetSplit (m + m)).trans ((Equiv.prodComm _ _).trans
    ((controlLabels m).prodCongr (Equiv.refl (Fin 2))))

private theorem controlledRotation_eq_kronecker {m : ℕ} (h : ℝ)
    (V K : Matrix (Fin 2) (Fin 2) ℂ)
    (hRotation : ∀ θ : ℝ,
      targetRotation V θ = (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • K) :
    controlledRotation V (fun x ↦ ∑ k, controlAngles m h k * (x k).val) =
      ((diagonalCosineDifference (2 ^ m) h ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (diagonalSineDifference (2 ^ m) h ⊗ₖ K)).submatrix
          (twoControlRegisterEquiv m) (twoControlRegisterEquiv m) := by
  ext x y
  have hcoord (z : Fin (m + m + 1) → Fin 2) : twoControlRegisterEquiv m z =
      (controlLabels m (Fin.init z), z (Fin.last (m + m))) := rfl
  simp only [controlledRotation_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, diagonalCosineDifference, diagonalSineDifference,
    Matrix.diagonal_apply, hcoord]
  by_cases hx : Fin.init x = Fin.init y
  · have hlabel := congrArg (controlLabels m) hx
    rw [ite_eq_left hx, ite_eq_left hlabel, ite_eq_left hlabel, controlAngles_sum, ← gridAngle,
      hRotation, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    rfl
  · simp [hx]

private theorem diagonalCosineDifference_norm_le_one (q : ℕ) (h : ℝ) :
    ‖diagonalCosineDifference q h‖ ≤ 1 := by
  rw [diagonalCosineDifference, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro p
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (gridAngle h p)

private theorem diagonalCosineDifference_trace_mul_diagonalSineDifference (q : ℕ) (h : ℝ) :
    Matrix.trace ((diagonalCosineDifference q h)ᴴ * diagonalSineDifference q h) = 0 := by
  rw [diagonalCosineDifference, diagonalSineDifference, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  suffices hh : (∑ p : Fin q × Fin q, Real.cos (gridAngle h p) * Real.sin (gridAngle h p)) =
      -(∑ p : Fin q × Fin q, Real.cos (gridAngle h p) * Real.sin (gridAngle h p)) by
    have hz : (∑ p : Fin q × Fin q, Real.cos (gridAngle h p) * Real.sin (gridAngle h p)) = 0 :=
      by linarith
    simp [hz]
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.prodComm (Fin q) (Fin q))
  intro p
  change Real.cos (gridAngle h p) * Real.sin (gridAngle h p) =
    -(Real.cos (gridAngle h p.swap) * Real.sin (gridAngle h p.swap))
  rw [show gridAngle h p.swap = - gridAngle h p by unfold gridAngle; simp; ring,
    Real.cos_neg, Real.sin_neg, mul_neg, neg_neg]

private theorem diagonalCosineDifference_ne_zero {q : ℕ} (hq : 0 < q) (h : ℝ) :
    diagonalCosineDifference q h ≠ 0 := by
  intro hzero
  let p : Fin q × Fin q := (⟨0, hq⟩, ⟨0, hq⟩)
  have he := congrFun (congrFun hzero p) p
  simp [diagonalCosineDifference, p, gridAngle] at he

private theorem diagonalSineDifference_ne_zero {q : ℕ} (hq : 1 < q) {h : ℝ}
    (hh : Real.sin h ≠ 0) :
    diagonalSineDifference q h ≠ 0 := by
  intro hzero
  let p : Fin q × Fin q := (⟨1, hq⟩, ⟨0, by omega⟩)
  apply hh
  apply Complex.ofReal_injective
  have he := congrFun (congrFun hzero p) p
  simpa [diagonalSineDifference, p, gridAngle] using he

private theorem diagonalCosineDifference_defect_sqrt (q : ℕ) (h : ℝ) :
    CFC.sqrt (1 - (diagonalCosineDifference q h)ᴴ * diagonalCosineDifference q h) =
      diagonal (fun p ↦ (Real.sqrt (1 - Real.cos (gridAngle h p) ^ 2) : ℂ)) := by
  let f (p : Fin q × Fin q) := 1 - Real.cos (gridAngle h p) ^ 2
  have hf (p) : 0 ≤ f p := by
    change 0 ≤ 1 - Real.cos (gridAngle h p) ^ 2
    rw [← Real.sin_sq]
    positivity
  have hE : (diagonalCosineDifference q h)ᴴ = diagonalCosineDifference q h := by
    rw [diagonalCosineDifference, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    exact Complex.conj_ofReal _
  have hbase : 1 - (diagonalCosineDifference q h)ᴴ * diagonalCosineDifference q h =
      Matrix.diagonal (fun p ↦ (f p : ℂ)) := by
    rw [hE, diagonalCosineDifference, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext p
    simp [f, pow_two]
  rw [hbase]
  change CFC.sqrt (Matrix.diagonal (fun p ↦ (f p : ℂ))) =
      Matrix.diagonal (fun p ↦ (Real.sqrt (f p) : ℂ))
  refine (CFC.sqrt_eq_iff _ _ ?_ ?_).mpr ?_
  · exact (Matrix.posSemidef_diagonal_iff.mpr fun p ↦
      (RCLike.ofReal_nonneg (K := ℂ)).mpr (hf p)).nonneg
  · exact (Matrix.posSemidef_diagonal_iff.mpr fun p ↦
      (RCLike.ofReal_nonneg (K := ℂ)).mpr (Real.sqrt_nonneg (f p))).nonneg
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hf p)]

private theorem diagonalCosineDifference_defect_rank_succ (n : ℕ) :
    let h : ℝ := Real.pi / (2 * ((n + 2 : ℕ) : ℝ))
    Matrix.operatorSchmidtRank (CFC.sqrt (1 - (diagonalCosineDifference (n + 2) h)ᴴ *
      diagonalCosineDifference (n + 2) h)) = n + 2 := by
  intro h
  rw [diagonalCosineDifference_defect_sqrt]
  simpa only [gridAngle, h, Nat.cast_add, Nat.cast_ofNat] using
    operatorSchmidtRank_diagonal_cosineDefect n

private theorem diagonalCosineDifference_defect_rank {q : ℕ} (hq : 2 ≤ q) :
    let h : ℝ := Real.pi / (2 * (q : ℝ))
    Matrix.operatorSchmidtRank (CFC.sqrt
      (1 - (diagonalCosineDifference q h)ᴴ * diagonalCosineDifference q h)) = q := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hq
  have he : q = n + 2 := by omega
  clear hn
  subst q
  exact diagonalCosineDifference_defect_rank_succ n

private theorem targetRotation_signed_add (θ : ℝ) :
    targetRotation (signedAxis * Qubit.hadamard) θ =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin θ : ℂ) • !![0, -1; 1, 0] := by
  rw [targetRotation_signed]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem controlledRotation_has_obc {n : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (a : Fin n → ℝ) :
    ∃ B : OBCChainTensor 4 2 (n + 1), ∀ x y : Fin (n + 1) → Fin 2,
      B.coeff (fun k ↦ finProdFinEquiv (x k, y k)) =
        controlledRotation V (fun x ↦ ∑ k, a k * (x k).val) x y := by
  have hu := controlledRotation_mem_unitary hV (fun x ↦ ∑ k, a k * (x k).val)
  rw [controlledRotation_eq_sum_piKronecker] at hu ⊢
  exact exists_obcChainTensor_of_sum_piKronecker (by decide : 0 < 2) (Nat.succ_pos n)
    (rotationProductFactors V a) hu

private theorem exists_gateCount_eq {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (b : Γ.Cell) (hb : Γ.cost b = 1) {K : ℕ}
    {U : Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ}
    (hU : IsGateProduct Γ K U) :
    ∃ c : UnitaryCircuit Γ X, c.gateCount = K ∧ c.op = U := by
  obtain ⟨c, hc, hU⟩ := hU
  let I : UnitaryCircuit Γ X := UnitaryCircuit.gate b 1 (one_mem _)
  have hI : I.gateCount = 1 := (UnitaryCircuit.gateCount_gate _ _ _).trans hb
  have hIop : I.op = 1 := by
    dsimp only [I]
    rw [UnitaryCircuit.op_gate, ManyBody.place_one]
  have hpad (n : ℕ) : ∃ p : UnitaryCircuit Γ X, p.gateCount = n ∧ p.op = 1 := by
    induction n with
    | zero => exact ⟨UnitaryCircuit.id Γ X, UnitaryCircuit.gateCount_id, UnitaryCircuit.op_id⟩
    | succ n ih =>
      obtain ⟨p, hp, hop⟩ := ih
      exact ⟨p.comp I, by rw [UnitaryCircuit.gateCount_comp, hp, hI],
        by rw [UnitaryCircuit.op_comp, hop, hIop, Matrix.one_mul]⟩
  obtain ⟨p, hp, hop⟩ := hpad (K - c.gateCount)
  exact ⟨c.comp p, by rw [UnitaryCircuit.gateCount_comp, hp]; omega,
    by rw [UnitaryCircuit.op_comp, hop, Matrix.one_mul, hU]⟩

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder in
/-- The cosine of a binary weighted difference is a contraction and an
orthogonal Schmidt factor of a bond-two unitary. Its positive defect has
operator Schmidt rank `2 ^ m` across the two control registers. Both the
original unitary and the signed completion are products of `2 * m` two-qubit
gates on the control-target pairs and have open-boundary bond dimension at most two.
The angle and construction are those of "Positive defects and signed
completions" in `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem exists_positive_defect_rank_growth (m : ℕ) (hm : 0 < m) :
    let q : ℕ := 2 ^ m
    let h : ℝ := Real.pi / (2 * q)
    let E := diagonalCosineDifference q h
    let F := diagonalSineDifference q h
    let e := twoControlRegisterEquiv m
    ‖E‖ ≤ 1 ∧ E ≠ 0 ∧ F ≠ 0 ∧ Matrix.trace (Eᴴ * F) = 0 ∧
      Matrix.operatorSchmidtRank (CFC.sqrt (1 - Eᴴ * E)) = q ∧
      Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Complex.I • SpinCover.pauli 0)) = 0 ∧
      ∃ U H : Matrix (Fin (m + m + 1) → Fin 2) (Fin (m + m + 1) → Fin 2) ℂ,
        U = (E ⊗ₖ 1 + F ⊗ₖ (Complex.I • SpinCover.pauli 0)).submatrix e e ∧
        H = (E ⊗ₖ 1 + F ⊗ₖ !![0, -1; 1, 0]).submatrix e e ∧
        (∃ c : UnitaryCircuit (controlledTargetGeometry (m + m)) (fun _ ↦ Fin 2),
          c.gateCount = 2 * m ∧ c.op = U) ∧
        (∃ c : UnitaryCircuit (controlledTargetGeometry (m + m)) (fun _ ↦ Fin 2),
          c.gateCount = 2 * m ∧ c.op = H) ∧
        ∃ A B : OBCChainTensor 4 2 (m + m + 1), ∀ x y : Fin (m + m + 1) → Fin 2,
          A.coeff (fun k ↦ finProdFinEquiv (x k, y k)) = U x y ∧
          B.coeff (fun k ↦ finProdFinEquiv (x k, y k)) = H x y := by
  intro q h E F e
  have hq : 2 ≤ q := Nat.one_lt_pow hm.ne' (by decide : 1 < 2)
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hhpos : 0 < h := by dsimp [h]; positivity
  have hhp : h < Real.pi := by
    dsimp [h]
    exact div_lt_self Real.pi_pos (by linarith)
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hhpos hhp).ne'
  refine ⟨diagonalCosineDifference_norm_le_one q h, diagonalCosineDifference_ne_zero (by omega) h,
    diagonalSineDifference_ne_zero hq hsin,
    diagonalCosineDifference_trace_mul_diagonalSineDifference q h,
    diagonalCosineDifference_defect_rank hq, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_two]
  · let a := controlAngles m h
    let θ (x : Fin (m + m) → Fin 2) := ∑ k, a k * (x k).val
    let V := signedAxis * Qubit.hadamard
    have hHad := Qubit.hadamard_mem_unitaryGroup
    have hV : V ∈ unitaryGroup (Fin 2) ℂ := mul_mem signedAxis_mem_unitary hHad
    refine ⟨controlledRotation Qubit.hadamard θ, controlledRotation V θ, ?_, ?_, ?_, ?_, ?_⟩
    · apply controlledRotation_eq_kronecker
      intro t
      rw [targetRotation_hadamard, smul_smul, mul_comm (Real.sin t : ℂ)]
    · exact controlledRotation_eq_kronecker h V _ targetRotation_signed_add
    · exact exists_gateCount_eq (⟨0, by omega⟩ : Fin (m + m)) rfl
        (by simpa only [two_mul] using controlledRotation_isGateProduct hHad a)
    · exact exists_gateCount_eq (⟨0, by omega⟩ : Fin (m + m)) rfl
        (by simpa only [two_mul] using controlledRotation_isGateProduct hV a)
    · obtain ⟨A, hA⟩ := controlledRotation_has_obc hHad a
      obtain ⟨B, hB⟩ := controlledRotation_has_obc hV a
      exact ⟨A, B, fun x y ↦ ⟨hA x y, hB x y⟩⟩

end MPUCircuit
