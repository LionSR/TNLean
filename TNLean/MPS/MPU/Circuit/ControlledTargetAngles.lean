/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetGivens
public import TNLean.MPS.MPU.Circuit.ControlledTargetSingleBit

/-!
# Synthesis with binary angles

For a fixed control word, the ordered product of individually selected
target gates acts by the corresponding product on the target space.
An additive family of rotations or phases therefore uses one selected
operation per signed angle bit. The two-level Euler product and the
final phase on one basis state are the operations in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit

namespace MPUCircuit

variable {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C]

/-- The operator acting on each control word by its prescribed target matrix. -/
noncomputable def targetByControlWord (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    Matrix (T ⊕ C → Bool) (T ⊕ C → Bool) ℂ :=
  reindex (Equiv.sumArrowEquivProdArrow T C Bool).symm
    (Equiv.sumArrowEquivProdArrow T C Bool).symm (blockDiagonal V)

/-- Products of controlled target operators multiply separately in each
control sector. -/
theorem targetByControlWord_mul (V W : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    targetByControlWord V * targetByControlWord W = targetByControlWord (fun c ↦ V c * W c) := by
  let e := (Equiv.sumArrowEquivProdArrow T C Bool).symm
  change reindex e e (blockDiagonal V) * reindex e e (blockDiagonal W) =
    reindex e e (blockDiagonal (fun c ↦ V c * W c))
  rw [blockDiagonal_mul]
  exact ((reindexRingEquiv ℂ e).map_mul _ _).symm

omit [DecidableEq T] [DecidableEq C] in
/-- Applying the identity in every control sector gives the identity. -/
theorem targetByControlWord_one :
    targetByControlWord (fun _ : C → Bool ↦ (1 : Matrix (T → Bool) (T → Bool) ℂ)) = 1 := by
  let e := (Equiv.sumArrowEquivProdArrow T C Bool).symm
  change reindex e e (blockDiagonal (1 : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ)) = 1
  rw [blockDiagonal_one]
  exact submatrix_one_equiv e.symm

omit [Fintype T] [DecidableEq T] [DecidableEq C] in
/-- In the physical site coordinates, controlled operations preserve the
control word and use the selected matrix on the target word. -/
theorem targetByControlWord_apply (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ)
    (x y : T ⊕ C → Bool) :
    targetByControlWord V x y =
      if (fun j ↦ x (.inr j)) = (fun j ↦ y (.inr j)) then
        V (fun j ↦ x (.inr j)) (fun j ↦ x (.inl j)) (fun j ↦ y (.inl j))
      else 0 := rfl

private theorem targetByControlWord_bit (b : C) (U : Matrix (T → Bool) (T → Bool) ℂ) :
    targetByControlWord (fun c : C → Bool ↦ if c b then U else 1) = targetControlledByBit b U := by
  ext x y
  rw [targetControlledByBit_apply]
  rfl

private theorem targetByControlWord_list (l : List (C × Matrix (T → Bool) (T → Bool) ℂ)) :
    targetByControlWord (fun c ↦ (l.map fun (b, U) ↦ if c b then U else 1).prod) =
      (l.map fun (b, U) ↦ targetControlledByBit b U).prod := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil] using targetByControlWord_one
  | cons p l ih =>
    rcases p with ⟨b, U⟩
    simp only [List.map_cons, List.prod_cons]
    rw [← targetByControlWord_bit, ← ih, targetByControlWord_mul]

/-- A list of target gates, each selected by a single bit, implements the
ordered product specified by each control word. The count is independent
of the number of possible control words. -/
theorem isGateProduct_targetByControlWord_list
    (l : List (C × Matrix (T → Bool) (T → Bool) ℂ))
    (hl : ∀ p ∈ l, p.2 ∈ unitaryGroup _ ℂ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ (l.map fun (b, U) ↦ if c b then U else 1).prod)) := by
  rw [targetByControlWord_list]
  have h := IsGateProduct.list_prod (X := fun _ : T ⊕ C ↦ Bool)
    (Γ := Geometry.sitesAndPairs (T ⊕ C) 1 1)
    (l.map fun p ↦ targetControlledByBit p.1 p.2)
    (fun V hV ↦ by
      obtain ⟨⟨b, U⟩, hp, rfl⟩ := List.mem_map.mp hV
      exact isGateProduct_targetControlledByBit b (hl (b, U) hp))
  simpa only [List.length_map] using h

/-- The angle encoded by a list of bit positions and signed real weights. -/
def selectedAngle (l : List (C × ℝ)) (c : C → Bool) : ℝ :=
  (l.map fun (b, θ) ↦ if c b then θ else 0).sum

omit [Fintype C] [DecidableEq C] in
private theorem targetByControlWord_angles (l : List (C × ℝ))
    (R : ℝ → Matrix (T → Bool) (T → Bool) ℂ) (hzero : R 0 = 1)
    (hadd : ∀ u v, R (u + v) = R u * R v) (c : C → Bool) :
    (l.map fun (b, θ) ↦ if c b then R θ else 1).prod = R (selectedAngle l c) := by
  induction l with
  | nil => simp [selectedAngle, hzero]
  | cons p l ih =>
    rcases p with ⟨b, θ⟩
    simp only [selectedAngle, List.map_cons, List.prod_cons, List.sum_cons, hadd]
    rw [ih]
    cases c b <;> simp [hzero, selectedAngle]

/-- An additive family of target unitaries can use a binary angle
with signed weights, at the cost of one fixed controlled target gate
per angle bit. -/
theorem isGateProduct_targetByControlWord_angles (l : List (C × ℝ))
    (R : ℝ → Matrix (T → Bool) (T → Bool) ℂ) (hzero : R 0 = 1)
    (hadd : ∀ u v, R (u + v) = R u * R v)
    (hR : ∀ θ, R θ ∈ unitaryGroup _ ℂ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ R (selectedAngle l c))) := by
  have h := isGateProduct_targetByControlWord_list
    (l.map fun (b, θ) ↦ (b, R θ)) (fun p hp ↦ by
      obtain ⟨⟨b, θ⟩, _, rfl⟩ := List.mem_map.mp hp
      exact hR _)
  simpa only [List.length_map, List.map_map, Function.comp_def, targetByControlWord_angles l R
    hzero hadd] using h

/-- Rotation through `θ` in the plane of two target basis vectors. -/
noncomputable def targetRealRotation (a b : T → Bool) (θ : ℝ) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  twoLevel a b (rotTwo (phaseOfAngle θ))

/-- The opposite phases of angle `θ` on two target basis vectors. -/
noncomputable def targetPairPhase (a b : T → Bool) (θ : ℝ) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  twoLevel a b (diagTwo (phaseOfAngle θ))

/-- A phase of angle `θ` on one target basis vector. -/
noncomputable def targetBasisPhase (a : T → Bool) (θ : ℝ) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  diagonal fun i ↦ if i = a then phaseOfAngle θ else 1

private theorem diagTwo_mul_phase (z w : ℂ) :
    diagTwo (z * w) = diagTwo z * diagTwo w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem diagTwo_one_phase : diagTwo 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwo]

omit [DecidableEq T] in
/-- The zero rotation on the target is the identity. -/
@[simp] theorem targetRealRotation_zero (a b : T → Bool) : targetRealRotation a b 0 = 1 := by
  simp [targetRealRotation, rotTwo_one]

/-- Rotations on the same pair add their angles. -/
theorem targetRealRotation_add (a b : T → Bool) (hab : a ≠ b) (u v : ℝ) :
    targetRealRotation a b (u + v) = targetRealRotation a b u * targetRealRotation a b v := by
  rw [targetRealRotation, targetRealRotation, targetRealRotation, twoLevel_mul hab,
    phaseOfAngle_add, rotTwo_mul]

/-- Every real rotation on a distinct pair is unitary. -/
theorem targetRealRotation_mem_unitary (a b : T → Bool) (hab : a ≠ b) (θ : ℝ) :
    targetRealRotation a b θ ∈ unitaryGroup _ ℂ :=
  twoLevel_mem_unitary hab (rotTwo_mem_unitary (norm_phaseOfAngle θ))

omit [DecidableEq T] in
/-- Opposite phases of zero angle act as the identity. -/
@[simp] theorem targetPairPhase_zero (a b : T → Bool) : targetPairPhase a b 0 = 1 := by
  simp [targetPairPhase, diagTwo_one_phase]

/-- Opposite phases on the same pair add their angles. -/
theorem targetPairPhase_add (a b : T → Bool) (hab : a ≠ b) (u v : ℝ) :
    targetPairPhase a b (u + v) = targetPairPhase a b u * targetPairPhase a b v := by
  rw [targetPairPhase, targetPairPhase, targetPairPhase, twoLevel_mul hab,
    phaseOfAngle_add, diagTwo_mul_phase]

/-- Opposite phases on a distinct pair give a unitary. -/
theorem targetPairPhase_mem_unitary (a b : T → Bool) (hab : a ≠ b) (θ : ℝ) :
    targetPairPhase a b θ ∈ unitaryGroup _ ℂ :=
  twoLevel_mem_unitary hab (diagTwo_mem_unitary (norm_phaseOfAngle θ))

/-- Binary-angle rotations in a fixed target plane compile with one selected
operation per angle bit. -/
theorem isGateProduct_targetRealRotation (a b : T → Bool) (hab : a ≠ b) (l : List (C × ℝ)) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ targetRealRotation a b (selectedAngle l c))) := by
  exact isGateProduct_targetByControlWord_angles l (targetRealRotation a b)
    (targetRealRotation_zero a b) (targetRealRotation_add a b hab)
    (targetRealRotation_mem_unitary a b hab)

/-- Opposite phases on two basis vectors compile with one selected
operation per angle bit. -/
theorem isGateProduct_targetPairPhase (a b : T → Bool) (hab : a ≠ b) (l : List (C × ℝ)) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ targetPairPhase a b (selectedAngle l c))) := by
  exact isGateProduct_targetByControlWord_angles l (targetPairPhase a b)
    (targetPairPhase_zero a b) (targetPairPhase_add a b hab) (targetPairPhase_mem_unitary a b hab)

omit [DecidableEq T] in
/-- A zero angle leaves the selected basis vector unchanged. -/
@[simp] theorem targetBasisPhase_zero (a : T → Bool) : targetBasisPhase a 0 = 1 := by
  simp [targetBasisPhase]

/-- Phases on the same basis vector add their angles. -/
theorem targetBasisPhase_add (a : T → Bool) (u v : ℝ) :
    targetBasisPhase a (u + v) = targetBasisPhase a u * targetBasisPhase a v := by
  unfold targetBasisPhase
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = a <;> simp [h, phaseOfAngle_add]

/-- A phase on one basis vector is a unitary on the entire target. -/
theorem targetBasisPhase_mem_unitary (a : T → Bool) (θ : ℝ) :
    targetBasisPhase a θ ∈ unitaryGroup _ ℂ := by
  rw [targetBasisPhase, mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases h : i = a
  · simp [h, Complex.mul_conj', norm_phaseOfAngle]
  · simp [h]

/-- The final one-basis-state phase compiles with one selected operation per
angle bit, including any contribution to an overall phase. -/
theorem isGateProduct_targetBasisPhase (a : T → Bool) (l : List (C × ℝ)) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (l.length * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦ targetBasisPhase a (selectedAngle l c))) :=
  isGateProduct_targetByControlWord_angles l (targetBasisPhase a)
    (targetBasisPhase_zero a) (targetBasisPhase_add a) (targetBasisPhase_mem_unitary a)

/-- The diagonal, real, diagonal decomposition of a two-level operation
uses the sum of the three angle lengths in its gate bound. The order of
the three factors is preserved for every control word. -/
theorem isGateProduct_targetEuler (a b : T → Bool) (hab : a ≠ b)
    (u v w : List (C × ℝ)) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      ((u.length + v.length + w.length) * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4))
      (targetByControlWord (fun c ↦
        targetPairPhase a b (selectedAngle u c) *
        targetRealRotation a b (selectedAngle v c) *
        targetPairPhase a b (selectedAngle w c))) := by
  have hu := isGateProduct_targetPairPhase a b hab u
  have hv := isGateProduct_targetRealRotation a b hab v
  have hw := isGateProduct_targetPairPhase a b hab w
  simpa only [targetByControlWord_mul, Nat.add_mul] using (hu.mul hv).mul hw

end MPUCircuit
