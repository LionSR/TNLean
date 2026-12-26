/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.ProductFormula
public import TNLean.MPS.MPU.Circuit.Gates.PauliControlObstruction
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Model.Unitary
import QICLean.Analysis.Real.EulerAngles
import QICLean.Circuit.Core.Qudit
import QICLean.Circuit.Model.UnitaryPlacement
import TNLean.MPS.Tensor.VaryingBond.IsometricChain
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Controlled Pauli circuits for orthogonal walks

A binary-controlled orthogonal walk acts on the three real Pauli coefficients.
This gives an open-boundary matrix product representation of bond dimension
three. Writing each orthogonal transformation as its determinant sign times
a rotation gives a circuit: the signs are one-site diagonal gates and the
spin lifts of the rotations give controlled unitary conjugations. Adjacent
swaps move the target along a line and return it to its original site.

Source: Proposition `prop:orthogonal-walk` in
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit

namespace MPUPauliControl

private theorem pauliCombination_smul (t : ℝ) (v : Fin 3 → ℝ) :
    pauliCombination (t • v) = (t : ℂ) • pauliCombination v := by
  simp only [pauliCombination, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_smul]

private theorem pauliCombination_conj_of_spin_lift {R : Matrix (Fin 3) (Fin 3) ℝ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hR : SpinCover.pauliConjAd (SpinCover.su2ToGL U hU) = R.map Complex.ofReal)
    (v : Fin 3 → ℝ) :
    U * pauliCombination v * Uᴴ = pauliCombination (R *ᵥ v) := by
  let g := SpinCover.su2ToGL U hU
  have hinv : ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Uᴴ := by
    have hu := (mem_specialUnitaryGroup_iff.mp hU).1
    rw [Matrix.GeneralLinearGroup.coe_inv, show (g : Matrix (Fin 2) (Fin 2) ℂ) = U from
      SpinCover.su2ToGL_coe U hU, ← Matrix.star_eq_conjTranspose]
    exact Matrix.inv_eq_left_inv (mem_unitaryGroup_iff'.mp hu)
  have hpauli (j : Fin 3) :
      U * SpinCover.pauli j * Uᴴ = ∑ i, (R i j : ℂ) • SpinCover.pauli i := by
    simpa only [g, SpinCover.su2ToGL_coe, hinv, hR, Matrix.map_apply] using
      SpinCover.pauli_conj_eq g j
  simp only [pauliCombination, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    hpauli, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
    smul_smul, mul_comm]

private theorem det_sq_eq_one_of_mem_orthogonalGroup {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : O ∈ orthogonalGroup (Fin 3) ℝ) : O.det ^ 2 = 1 := by
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hO)
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two] using h

/-- An orthogonal action on the Pauli vector lifts to a special unitary
conjugation multiplied by the determinant sign. -/
theorem exists_pauliCombination_spin_lift {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : O ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ v : Fin 3 → ℝ, pauliCombination (O *ᵥ v) =
        (O.det : ℂ) • (U * pauliCombination v * Uᴴ) := by
  have hs := det_sq_eq_one_of_mem_orthogonalGroup hO
  let R := O.det • O
  have hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · rw [mem_orthogonalGroup_iff]
      simp only [R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hO, ← pow_two, hs, one_smul]
    · rw [show R = O.det • O from rfl, Matrix.det_smul, Fintype.card_fin, ← pow_succ]
      rw [← show 2 * 2 = 3 + 1 by decide, pow_mul, hs, one_pow]
  obtain ⟨U, hU, hUR⟩ := SpinCover.spinHalfCover_surjective_onto_SO3 R hR
  refine ⟨U, hU, fun v ↦ ?_⟩
  rw [pauliCombination_conj_of_spin_lift hU hUR, show R = O.det • O from rfl,
    Matrix.smul_mulVec, pauliCombination_smul, smul_smul, ← pow_two, ← Complex.ofReal_pow,
    hs, Complex.ofReal_one, one_smul]

private theorem pauliCombination_pow_spin_lift {O : Matrix (Fin 3) (Fin 3) ℝ}
    {U : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ v, pauliCombination (O *ᵥ v) = (O.det : ℂ) • (U * pauliCombination v * Uᴴ))
    (b : Fin 2) (v : Fin 3 → ℝ) :
    pauliCombination (O ^ b.val *ᵥ v) =
      (O.det : ℂ) ^ b.val • (U ^ b.val * pauliCombination v * (U ^ b.val)ᴴ) := by
  fin_cases b
  · simp
  · simpa only [id_eq, pow_one] using h v

private theorem pauliCombination_list_spin_lift {ι : Type*}
    (O : ι → Matrix (Fin 3) (Fin 3) ℝ) (U : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i v, pauliCombination (O i *ᵥ v) =
      ((O i).det : ℂ) • (U i * pauliCombination v * (U i)ᴴ))
    (x : ι → Fin 2) (l : List ι) (v : Fin 3 → ℝ) :
    let W := (l.map (fun i ↦ U i ^ (x i).val)).prod
    pauliCombination ((l.map (fun i ↦ O i ^ (x i).val)).prod *ᵥ v) =
      (l.map (fun i ↦ ((O i).det : ℂ) ^ (x i).val)).prod •
        (W * pauliCombination v * Wᴴ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      pauliCombination_pow_spin_lift (h i) (x i), ih, Matrix.conjTranspose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- The Pauli operator after a binary-controlled orthogonal walk is a unitary
conjugation of the initial Pauli operator times a product of on-site signs.
The order of the spin factors is the order of the orthogonal factors. -/
theorem exists_pauliCombination_orthogonal_walk_factorization {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (hO : ∀ i, O i ∈ orthogonalGroup (Fin 3) ℝ) :
    ∃ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, U i ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ (x : Fin n → Fin 2) (v : Fin 3 → ℝ),
        let W := (List.ofFn fun i ↦ U i ^ (x i).val).prod
        pauliCombination ((List.ofFn fun i ↦ O i ^ (x i).val).prod *ᵥ v) =
          (∏ i, ((O i).det : ℂ) ^ (x i).val) • (W * pauliCombination v * Wᴴ) := by
  choose U hU h using fun i ↦ exists_pauliCombination_spin_lift (hO i)
  refine ⟨U, hU, fun x v ↦ ?_⟩
  simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_id] using
    pauliCombination_list_spin_lift O U h x (List.ofFn id) v

/-- A controlled operator with the first site as target and all remaining
sites as binary controls. -/
noncomputable def targetBlock {n : ℕ} (T : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ :=
  let e := (Fin.consEquiv fun _ ↦ Fin 2).symm
  (Matrix.blockDiagonal T).submatrix e e

@[simp] theorem targetBlock_apply {n : ℕ}
    (T : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin (n + 1) → Fin 2) :
    targetBlock T x y = if Fin.tail x = Fin.tail y then T (Fin.tail x) (x 0) (y 0) else 0 := by
  simp [targetBlock, Matrix.blockDiagonal_apply]

private theorem targetBlock_mul {n : ℕ}
    (T S : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    targetBlock T * targetBlock S = targetBlock (T * S) := by
  simp only [targetBlock, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul, Pi.mul_def]

private theorem targetBlock_one (n : ℕ) :
    targetBlock (n := n) 1 = 1 := by
  simp only [targetBlock, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

private theorem targetBlock_conjTranspose {n : ℕ}
    (T : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    (targetBlock T)ᴴ = targetBlock (fun x ↦ (T x)ᴴ) := by
  simp only [targetBlock, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

private theorem targetBlock_mem_unitaryGroup {n : ℕ}
    {T : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ x, T x ∈ unitaryGroup (Fin 2) ℂ) :
    targetBlock T ∈ unitaryGroup (Fin (n + 1) → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, targetBlock_conjTranspose, targetBlock_mul]
  convert targetBlock_one n using 2
  exact funext fun x ↦ mem_unitaryGroup_iff.mp (hT x)

/-- The pair of the target wire `k + 1` and the control wire `0`. -/
def targetControlPair {n : ℕ} (k : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun := ![k.succ, 0]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (Fin.succ_ne_zero k h)
    · exact False.elim (Fin.succ_ne_zero k h.symm)
    · rfl

@[simp] theorem targetControlPair_zero {n : ℕ} (k : Fin n) :
    targetControlPair k 0 = k.succ := rfl

@[simp] theorem targetControlPair_one {n : ℕ} (k : Fin n) :
    targetControlPair k 1 = 0 := rfl

/-- The two-qubit cells joining each control to the first-site target. -/
abbrev targetControlGeometry (n : ℕ) : Geometry (Fin (n + 1)) :=
  Geometry.ofSupports fun k : Fin n ↦ Finset.univ.map (targetControlPair k)

private theorem tail_eq_iff_control_eq_and_outside {n : ℕ} (k : Fin n)
    (x y : Fin (n + 1) → Fin 2) :
    Fin.tail x = Fin.tail y ↔ x k.succ = y k.succ ∧
      ∀ v, (∀ a, targetControlPair k a ≠ v) → x v = y v := by
  constructor
  · intro h
    refine ⟨congrFun h k, fun v hv ↦ ?_⟩
    induction v using Fin.cases with
    | zero => exact False.elim (hv 1 (targetControlPair_one k))
    | succ j => exact congrFun h j
  · rintro ⟨hk, h⟩
    funext j
    by_cases hj : j = k
    · subst j
      exact hk
    · apply h j.succ
      intro a
      fin_cases a
      · change k.succ ≠ j.succ
        exact fun hkj ↦ hj (Fin.succ_injective _ hkj).symm
      · change (0 : Fin (n + 1)) ≠ j.succ
        exact (Fin.succ_ne_zero j).symm

private theorem targetBlock_one_control_eq_placeAlong {n : ℕ}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) :
    targetBlock (fun x ↦ U ^ (x k).val) =
      placeAlong (X := fun _ ↦ Fin 2) (targetControlPair k)
        ((Qubit.controlled U).submatrix (finTwoArrowEquiv _) (finTwoArrowEquiv _)) := by
  ext x y
  rw [targetBlock_apply, ManyBody.placeAlong_apply]
  have hpair (z : Fin (n + 1) → Fin 2) :
      finTwoArrowEquiv (Fin 2) (fun u ↦ z (targetControlPair k u)) =
        (z k.succ, z 0) := rfl
  simp only [Matrix.submatrix_apply, Qubit.controlled_apply, hpair]
  by_cases h : Fin.tail x = Fin.tail y
  · obtain ⟨hk, hout⟩ := (tail_eq_iff_control_eq_and_outside k x y).mp h
    rw [ite_eq_left h, ite_eq_left hout, ite_eq_left hk]
    change (U ^ (x k.succ).val) _ _ = _
    generalize hb : x k.succ = b
    fin_cases b <;> simp
  · rw [ite_eq_right h]
    by_cases hout : ∀ v, (∀ a : Fin 2, targetControlPair k a ≠ v) → x v = y v
    · have hctrl : x k.succ ≠ y k.succ := fun hk ↦
        h ((tail_eq_iff_control_eq_and_outside k x y).mpr ⟨hk, hout⟩)
      rw [ite_eq_left hout, ite_eq_right hctrl]
    · rw [ite_eq_right hout]

/-- A circuit whose layers each contain one two-qubit gate and act by the
identity on the other sites. -/
def HasSinglePairLayers {n : ℕ}
    (c : UnitaryCircuit (targetControlGeometry n) (fun _ ↦ Fin 2)) : Prop :=
  ∀ L ∈ c.layers, ∃ k, ∃ V : Matrix
    (RegionConfig (fun _ ↦ Fin 2) ((targetControlGeometry n).cell k))
    (RegionConfig (fun _ ↦ Fin 2) ((targetControlGeometry n).cell k)) ℂ,
    L = Layer.single k (KrausFamily.single V)

private theorem exists_targetBlock_one_control_circuit {n : ℕ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (k : Fin n) :
    ∃ c : UnitaryCircuit (targetControlGeometry n) (fun _ ↦ Fin 2),
      c.gateCount = 1 ∧ c.op = targetBlock (fun x ↦ U ^ (x k).val) ∧ HasSinglePairLayers c := by
  have hs : targetBlock (fun x ↦ U ^ (x k).val) ∈
      supportedOperators (fun _ ↦ Fin 2) ((targetControlGeometry n).cell k) := by
    rw [targetBlock_one_control_eq_placeAlong]
    exact placeAlong_mem_supportedOperators _ _
  obtain ⟨V, hV⟩ := exists_eq_place_of_mem_supportedOperators hs
  have hu := targetBlock_mem_unitaryGroup (fun x ↦ pow_mem hU (x k).val)
  rw [hV] at hu
  let c := UnitaryCircuit.gate (Γ := targetControlGeometry n) k V
    (place_mem_unitaryGroup_iff.mp hu)
  refine ⟨c, UnitaryCircuit.gateCount_gate _ _ _, (UnitaryCircuit.op_gate _ _ _).trans hV.symm, ?_⟩
  intro L hL
  have he : L = Layer.single k (KrausFamily.single V) := List.mem_singleton.mp hL
  exact ⟨k, V, he⟩

private theorem exists_targetBlock_product_circuit {n : ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ i, U i ∈ unitaryGroup (Fin 2) ℂ)
    (l : List (Fin n)) :
    ∃ c : UnitaryCircuit (targetControlGeometry n) (fun _ ↦ Fin 2), c.gateCount = l.length ∧
      c.op = targetBlock (fun x ↦ (l.map (fun i ↦ U i ^ (x i).val)).prod) ∧
      HasSinglePairLayers c := by
  induction l with
  | nil => exact ⟨UnitaryCircuit.id _ _, UnitaryCircuit.gateCount_id,
      by simpa only [List.map_nil, List.prod_nil, ← Pi.one_def, targetBlock_one]
        using (UnitaryCircuit.op_id (Γ := targetControlGeometry n) (X := fun _ ↦ Fin 2)),
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons k l ih =>
    obtain ⟨c, hc, hcop, hcl⟩ := ih
    obtain ⟨d, hd, hdop, hdl⟩ := exists_targetBlock_one_control_circuit (hU k) k
    refine ⟨c.comp d, ?_, ?_, ?_⟩
    · rw [UnitaryCircuit.gateCount_comp, hc, hd, List.length_cons]
    · rw [UnitaryCircuit.op_comp, hdop, hcop, targetBlock_mul]
      rfl
    · intro L hL
      exact (List.mem_append.mp hL).elim (hcl L) (hdl L)

/-- The Pauli unitary associated with a binary-controlled orthogonal walk,
with the target on the first site. -/
noncomputable def orthogonalWalk {n : ℕ} (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ :=
  targetBlock fun x ↦ pauliCombination ((List.ofFn fun i ↦ O i ^ (x i).val).prod *ᵥ v)

private theorem pauliCombination_mem_unitaryGroup {v : Fin 3 → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    pauliCombination v ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliCombination_conjTranspose,
    pauliCombination_mul_self, hv, Complex.ofReal_one, one_smul]

private noncomputable def signedOnsite {n : ℕ} (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.cons T fun k ↦ diagonal fun b : Fin 2 ↦ ((O k).det : ℂ) ^ b.val

private theorem signedOnsite_mem_unitaryGroup {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (hO : ∀ i, O i ∈ orthogonalGroup (Fin 3) ℝ)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T ∈ unitaryGroup (Fin 2) ℂ) (k : Fin (n + 1)) :
    signedOnsite O T k ∈ unitaryGroup (Fin 2) ℂ := by
  induction k using Fin.cases with
  | zero => exact hT
  | succ k =>
    rw [signedOnsite, Fin.cons_succ, mem_unitaryGroup_iff, star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext b
    change ((O k).det : ℂ) ^ b.val * star (((O k).det : ℂ) ^ b.val) = 1
    rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow, ← pow_two,
      ← Complex.ofReal_pow, det_sq_eq_one_of_mem_orthogonalGroup (hO k),
      Complex.ofReal_one, one_pow]

private theorem piKronecker_signedOnsite {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker (signedOnsite O T) =
      targetBlock fun x ↦ (∏ i, ((O i).det : ℂ) ^ (x i).val) • T := by
  classical
  ext x y
  rw [Matrix.piKronecker_apply, Fin.prod_univ_succ, targetBlock_apply]
  simp only [signedOnsite, Fin.cons_zero, Fin.cons_succ, Matrix.smul_apply, smul_eq_mul]
  by_cases h : Fin.tail x = Fin.tail y
  · rw [ite_eq_left h, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hi : x i.succ = y i.succ := congrFun h i
    rw [hi, Matrix.diagonal_apply_eq, ← hi]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    have hz : diagonal (fun b : Fin 2 ↦ ((O i).det : ℂ) ^ b.val) (x i.succ) (y i.succ) = 0 :=
      Matrix.diagonal_apply_ne _ hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

/-- The controlled Pauli walk on (n+1) qubits is exactly implemented by
(2n) two-qubit gates and one layer of product one-qubit gates. The one-qubit
layer acts at most once on each of the (n+1) sites. -/
theorem exists_orthogonalWalk_targetControlCircuit {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (hO : ∀ i, O i ∈ orthogonalGroup (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∃ w : UnitaryCircuit (targetControlGeometry n) (fun _ ↦ Fin 2),
      ∃ V : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ,
        ∃ hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ,
          let c := (w.adjoint.comp (UnitaryCircuit.onsite V hV)).comp w
          HasSinglePairLayers w ∧ c.gateCount = 2 * n ∧ c.op = orthogonalWalk O v := by
  obtain ⟨U, hU, hfactor⟩ := exists_pauliCombination_orthogonal_walk_factorization O hO
  obtain ⟨w, hw, hwop, hlayers⟩ := exists_targetBlock_product_circuit U
    (fun i ↦ specialUnitaryGroup_le_unitaryGroup (hU i)) (List.ofFn id)
  let V := signedOnsite O (pauliCombination v)
  have hV := signedOnsite_mem_unitaryGroup O hO (pauliCombination_mem_unitaryGroup hv)
  refine ⟨w, V, hV, hlayers, ?_, ?_⟩
  · simp only [UnitaryCircuit.gateCount_comp, UnitaryCircuit.gateCount_adjoint, hw,
      List.length_ofFn, UnitaryCircuit.gateCount_onsite]
    omega
  · simp only [UnitaryCircuit.op_comp, UnitaryCircuit.op_adjoint, hwop, V,
      UnitaryCircuit.op_onsite, piKronecker_signedOnsite, targetBlock_conjTranspose,
      targetBlock_mul, orthogonalWalk, List.map_ofFn, Function.comp_id]
    congr 1
    funext x
    simp only [Pi.mul_apply, Matrix.smul_mul, Matrix.mul_smul, hfactor x v, Matrix.mul_assoc]

private def tailEmbedding (n : ℕ) : Fin (n + 1) ↪ Fin (n + 2) :=
  ⟨Fin.succ, Fin.succ_injective _⟩

private def headSwap (n : ℕ) : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.succ 0)

private theorem targetBlock_tail_eq_swap {n : ℕ}
    (T : (Fin n → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    targetBlock (fun x ↦ T (Fin.tail x)) =
      sitePermOp (headSwap n) *
        placeAlong (X := fun _ ↦ Fin 2) (tailEmbedding n) (targetBlock T) *
        (sitePermOp (α := Fin 2) (headSwap n))ᴴ := by
  ext x y
  have hinv (z : Fin (n + 2) → Fin 2) :
      (siteConfigurationEquiv (X := fun _ ↦ Fin 2) (X' := fun _ ↦ Fin 2) (headSwap n)
        (fun _ ↦ Equiv.refl (Fin 2))).symm z = z ∘ headSwap n := by
    rw [Equiv.symm_apply_eq, siteConfigurationEquiv_refl_apply]
    funext j
    simp
  rw [sitePermOp_mul_mul_conjTranspose, Matrix.reindex_apply, Matrix.submatrix_apply,
    hinv, hinv, targetBlock_apply, placeAlong_apply]
  have hswap0 (z : Fin (n + 2) → Fin 2) :
      (z ∘ headSwap n) 0 = z ((0 : Fin (n + 1)).succ) := by
    simp [headSwap]
  have hswap1 (z : Fin (n + 2) → Fin 2) :
      (z ∘ headSwap n) ((0 : Fin (n + 1)).succ) = z 0 := by
    simp [headSwap]
  have hswapTail (z : Fin (n + 2) → Fin 2) :
      Fin.tail (fun i ↦ (z ∘ headSwap n) (tailEmbedding n i)) = Fin.tail (Fin.tail z) := by
    funext j
    change z (Equiv.swap 0 (Fin.succ 0) j.succ.succ) = z j.succ.succ
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))]
  have hoff :
      (∀ v, (∀ i, tailEmbedding n i ≠ v) → (x ∘ headSwap n) v = (y ∘ headSwap n) v) ↔
        x ((0 : Fin (n + 1)).succ) = y ((0 : Fin (n + 1)).succ) := by
    constructor
    · intro h
      simpa only [hswap0] using h 0 (fun i ↦ Fin.succ_ne_zero i)
    · intro h v hv
      induction v using Fin.cases with
      | zero => simpa only [hswap0] using h
      | succ i => exact False.elim (hv i rfl)
  simp only [targetBlock_apply, hswapTail, hoff]
  change _ = if x ((0 : Fin (n + 1)).succ) = y ((0 : Fin (n + 1)).succ) then
    (if Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) then
      T (Fin.tail (Fin.tail x)) ((x ∘ headSwap n) ((0 : Fin (n + 1)).succ))
        ((y ∘ headSwap n) ((0 : Fin (n + 1)).succ)) else 0) else 0
  rw [hswap1, hswap1, ← ite_and]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨congrFun h 0, congrArg Fin.tail h⟩
  · rintro ⟨h0, ht⟩
    funext j
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun ht i

private theorem exists_path_gate {n : ℕ} (b : (Geometry.graph (SimpleGraph.pathGraph n)).Cell)
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : U ∈ unitaryGroup _ ℂ)
    (hs : U ∈ supportedOperators (fun _ ↦ Fin 2)
      ((Geometry.graph (SimpleGraph.pathGraph n)).cell b)) :
    ∃ c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph n)) (fun _ ↦ Fin 2),
      c.op = U ∧ c.gateCount = 1 ∧ c.layers.length = 1 := by
  obtain ⟨V, hV⟩ := exists_eq_place_of_mem_supportedOperators hs
  rw [hV] at hU
  let c := UnitaryCircuit.gate b V (place_mem_unitaryGroup_iff.mp hU)
  exact ⟨c, (UnitaryCircuit.op_gate _ _ _).trans hV.symm, UnitaryCircuit.gateCount_gate _ _ _, rfl⟩

private theorem exists_path_head_control {n : ℕ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 2))) (fun _ ↦ Fin 2),
      c.op = targetBlock (fun x : Fin (n + 1) → Fin 2 ↦ U ^ (x 0).val) ∧
        c.gateCount = 1 ∧ c.layers.length = 1 := by
  let p : Fin (n + 2) := 0
  let q : Fin (n + 2) := Fin.succ 0
  have hpq : q.val = p.val + 1 := rfl
  refine exists_path_gate (Geometry.pathCell hpq)
    (targetBlock_mem_unitaryGroup fun x ↦ pow_mem hU (x 0).val) ?_
  rw [Geometry.pathCell_cell, targetBlock_one_control_eq_placeAlong]
  have he : ({p, q} : Finset (Fin (n + 2))) =
      Finset.univ.map (targetControlPair (0 : Fin (n + 1))) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr rfl
      · exact Or.inl rfl
  rw [he]
  exact placeAlong_mem_supportedOperators _ _

private theorem exists_path_head_swap (n : ℕ) :
    ∃ c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 2))) (fun _ ↦ Fin 2),
      c.op = sitePermOp (headSwap n) ∧ c.gateCount = 1 ∧ c.layers.length = 1 := by
  let p : Fin (n + 2) := 0
  let q : Fin (n + 2) := Fin.succ 0
  refine exists_path_gate (Geometry.pathCell (show q.val = p.val + 1 from rfl))
    (sitePermOp_mem_unitary _) ?_
  rw [Geometry.pathCell_cell]
  apply sitePermOp_mem_supportedOperators
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2

private theorem exists_path_place_tail {n : ℕ}
    (c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 1))) (fun _ ↦ Fin 2)) :
    ∃ d : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 2))) (fun _ ↦ Fin 2),
      d.op = placeAlong (X := fun _ ↦ Fin 2) (tailEmbedding n) c.op ∧
        d.gateCount = c.gateCount ∧ d.layers.length = c.layers.length := by
  let w := tailEmbedding n
  let D := Finset.univ.map w
  let e : Fin (n + 1) ≃ {s // s ∈ D} := windowEquiv w
  obtain ⟨h, hc⟩ := Geometry.exists_hom_graph (Γ := Geometry.graph (SimpleGraph.pathGraph (n + 2)))
    (G := SimpleGraph.pathGraph (n + 1)) (e.toEmbedding.trans (Function.Embedding.subtype _)) (by
      intro p q hpq
      rcases SimpleGraph.pathGraph_adj.mp hpq with h | h
      · exact ⟨Geometry.pathCell (congrArg Nat.succ h.symm), Geometry.pathCell_cell _, rfl⟩
      · exact ⟨Geometry.pathCell (congrArg Nat.succ h.symm), (Geometry.pathCell_cell _).trans
          (Finset.pair_comm _ _), rfl⟩)
  let c' := c.relabel (Y := fun _ : {s // s ∈ D} ↦ Fin 2) h.toRestrict
  let d := UnitaryCircuit.place (Γ := Geometry.graph (SimpleGraph.pathGraph (n + 2)))
    (X := fun _ ↦ Fin 2) D c'
  refine ⟨d, ?_, ?_, by simp [d, c', UnitaryCircuit.place, UnitaryCircuit.relabel]⟩
  · rw [UnitaryCircuit.op_place, UnitaryCircuit.op_relabel]
    rfl
  · rw [UnitaryCircuit.gateCount_place, UnitaryCircuit.gateCount_relabel _ _ hc]

private theorem targetBlock_const_eq_piKronecker {n : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ) :
    targetBlock (fun _ : Fin n → Fin 2 ↦ T) = Matrix.piKronecker (Fin.cons T fun _ ↦ 1) := by
  classical
  ext x y
  rw [targetBlock_apply, Matrix.piKronecker_apply, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : Fin.tail x = Fin.tail y
  · rw [ite_eq_left h]
    have hprod : ∏ i : Fin n, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i.succ) (y i.succ) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      rw [show x i.succ = y i.succ from congrFun h i, Matrix.one_apply_eq]
    rw [hprod, mul_one]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    have hz : (1 : Matrix (Fin 2) (Fin 2) ℂ) (x i.succ) (y i.succ) = 0 := Matrix.one_apply_ne hi
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]

private theorem exists_path_targetBlock_conjugate {n : ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ i, U i ∈ unitaryGroup (Fin 2) ℂ)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 1))) (fun _ ↦ Fin 2),
      c.op = targetBlock (fun x ↦
        let W := (List.ofFn fun i ↦ U i ^ (x i).val).prod
        W * T * Wᴴ) ∧ c.gateCount ≤ 4 * n ∧ c.layers.length ≤ 4 * n + 1 := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, targetBlock_const_eq_piKronecker]
    let V : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := Fin.cons T fun _ ↦ 1
    have hV (k : Fin 1) : V k ∈ unitaryGroup (Fin 2) ℂ := by
      induction k using Fin.cases with
      | zero => exact hT
      | succ i => exact one_mem _
    let c := UnitaryCircuit.onsite (Γ := Geometry.graph (SimpleGraph.pathGraph 1)) V hV
    exact ⟨c, UnitaryCircuit.op_onsite V hV, (UnitaryCircuit.gateCount_onsite V hV).le, le_rfl⟩
  | succ n ih =>
    let S (x : Fin n → Fin 2) :=
      let W := (List.ofFn fun i ↦ U i.succ ^ (x i).val).prod
      W * T * Wᴴ
    obtain ⟨c, hcop, hc, hcl⟩ := ih (fun i ↦ U i.succ) (fun i ↦ hU i.succ)
    obtain ⟨d, hdop, hd, hdl⟩ := exists_path_place_tail c
    obtain ⟨s, hsop, hs, hsl⟩ := exists_path_head_swap n
    obtain ⟨g, hgop, hg, hgl⟩ := exists_path_head_control (n := n) (hU 0)
    let e := (((g.adjoint.comp s.adjoint).comp d).comp s).comp g
    refine ⟨e, ?_, ?_, ?_⟩
    · have htail : s.op * d.op * s.opᴴ = targetBlock (fun x ↦ S (Fin.tail x)) := by
        rw [hsop, hdop, hcop, targetBlock_tail_eq_swap]
      have hmiddle : ((s.adjoint.comp d).comp s).op = targetBlock (fun x ↦ S (Fin.tail x)) := by
        simpa only [UnitaryCircuit.op_comp, UnitaryCircuit.op_adjoint, Matrix.mul_assoc] using htail
      have he : e.op = g.op * (((s.adjoint.comp d).comp s).op * g.opᴴ) := by
        simp only [e, UnitaryCircuit.op_comp, UnitaryCircuit.op_adjoint, Matrix.mul_assoc]
      rw [he, hmiddle, hgop, targetBlock_conjTranspose, targetBlock_mul, targetBlock_mul]
      congr 1
      funext x
      simp only [Pi.mul_apply, S, List.ofFn_succ, List.prod_cons, Fin.tail,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · simp only [e, UnitaryCircuit.gateCount_comp, UnitaryCircuit.gateCount_adjoint, hd, hs, hg]
      omega
    · simp only [e, UnitaryCircuit.comp, UnitaryCircuit.adjoint, List.length_append,
        List.length_map, List.length_reverse, hdl, hsl, hgl]
      omega

/-- On an open chain with the target at an endpoint, the orthogonal walk has
an implementation with at most `4 * n` adjacent two-qubit gates and at most
`4 * n + 2` layers, including the layers of one-qubit gates. -/
theorem exists_orthogonalWalk_pathCircuit {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (hO : ∀ i, O i ∈ orthogonalGroup (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∃ c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 1))) (fun _ ↦ Fin 2),
      c.op = orthogonalWalk O v ∧ c.gateCount ≤ 4 * n ∧ c.layers.length ≤ 4 * n + 2 := by
  obtain ⟨U, hU, hfactor⟩ := exists_pauliCombination_orthogonal_walk_factorization O hO
  let Z := signedOnsite O 1
  have hZ := signedOnsite_mem_unitaryGroup O hO (T := 1) (one_mem _)
  let d := UnitaryCircuit.onsite (Γ := Geometry.graph (SimpleGraph.pathGraph (n + 1))) Z hZ
  obtain ⟨c, hop, hc, hcl⟩ := exists_path_targetBlock_conjugate U
    (fun i ↦ specialUnitaryGroup_le_unitaryGroup (hU i)) (pauliCombination_mem_unitaryGroup hv)
  refine ⟨c.comp d, ?_, ?_, ?_⟩
  · rw [UnitaryCircuit.op_comp, hop, UnitaryCircuit.op_onsite, piKronecker_signedOnsite,
      targetBlock_mul]
    unfold orthogonalWalk
    congr 1
    funext x
    simp only [Pi.mul_apply, hfactor x v, Matrix.smul_mul, Matrix.one_mul]
  · simpa only [UnitaryCircuit.gateCount_comp, d, UnitaryCircuit.gateCount_onsite, add_zero]
      using hc
  · change (c.layers ++ d.layers).length ≤ _
    rw [List.length_append]
    change c.layers.length + 1 ≤ _
    omega

private def physicalBits : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

private def walkTargetLetter (s : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then SpinCover.pauli j (physicalBits s).1 (physicalBits s).2 else 0

private def walkControlLetter (O : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  if (physicalBits s).1 = (physicalBits s).2 then
    (O ^ (physicalBits s).1.val).map Complex.ofReal else 0

private def walkBoundaryColumn (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then (v i : ℂ) else 0

private def walkSiteMatrices {n : ℕ} (O : Fin (n + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) : MPSChainTensor (Fin 4) (Fin 3) (n + 2) :=
  Fin.cons walkTargetLetter
    (Fin.snoc (fun k : Fin n ↦ walkControlLetter (O k.castSucc))
      (fun s ↦ walkControlLetter (O (Fin.last n)) s * walkBoundaryColumn v))

private def walkBondDim (n : ℕ) (k : Fin (n + 3)) : ℕ :=
  if k.val = 0 ∨ k.val = n + 2 then 1 else 3

private theorem walkSiteMatrices_row {n : ℕ} (O : Fin (n + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (k : Fin (n + 2)) (s : Fin 4) :
    MPSPreparation.IsRowSupportedBelow (walkBondDim n k.castSucc) (walkSiteMatrices O v k s) := by
  intro i j hi
  induction k using Fin.cases with
  | zero =>
    have h : i ≠ 0 := by
      intro he
      simp [he, walkBondDim] at hi
    simp [walkSiteMatrices, walkTargetLetter, h]
  | succ k =>
    have hd : walkBondDim n k.succ.castSucc = 3 := by
      simp only [walkBondDim, Fin.val_castSucc, Fin.val_succ]
      rw [ite_eq_right (by have := k.isLt; omega)]
    rw [hd] at hi
    exact (Nat.not_le_of_lt i.isLt hi).elim

private theorem walkSiteMatrices_col {n : ℕ} (O : Fin (n + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (k : Fin (n + 2)) (s : Fin 4) (i j : Fin 3)
    (hj : walkBondDim n k.succ ≤ j.val) :
    walkSiteMatrices O v k s i j = 0 := by
  induction k using Fin.cases with
  | zero =>
    have hd : walkBondDim n (0 : Fin (n + 2)).succ = 3 := by simp [walkBondDim]
    rw [hd] at hj
    exact (Nat.not_le_of_lt j.isLt hj).elim
  | succ k =>
    induction k using Fin.lastCases with
    | last =>
      have h : j ≠ 0 := by
        intro he
        simp [he, walkBondDim] at hj
      simp [walkSiteMatrices, walkBoundaryColumn, Matrix.mul_apply, h]
    | cast k =>
      have hd : walkBondDim n k.castSucc.succ.succ = 3 := by
        simp only [walkBondDim, Fin.val_castSucc, Fin.val_succ]
        rw [ite_eq_right (by have := k.isLt; omega)]
      rw [hd] at hj
      exact (Nat.not_le_of_lt j.isLt hj).elim

private theorem walkSiteMatrices_eval {n : ℕ} (O : Fin (n + 1) → Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (s : Fin (n + 2) → Fin 4) :
    (walkSiteMatrices O v).eval s = walkTargetLetter (s 0) *
      (List.ofFn fun i : Fin (n + 1) ↦ walkControlLetter (O i) (s i.succ)).prod *
      walkBoundaryColumn v := by
  rw [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_succ, List.prod_cons]
  simp only [walkSiteMatrices, Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [Matrix.mul_assoc]

private theorem walkTarget_mul_boundaryColumn (P : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (a b : Fin 2) :
    (walkTargetLetter (finProdFinEquiv (a, b)) * P.map Complex.ofReal *
      walkBoundaryColumn v) 0 0 = pauliCombination (P *ᵥ v) a b := by
  rw [Matrix.mul_assoc]
  simp only [walkTargetLetter, physicalBits, Equiv.symm_apply_apply, walkBoundaryColumn,
    Matrix.mul_apply, Matrix.of_apply, ite_true, pauliCombination, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

private theorem walkSiteMatrices_eval_entry {n : ℕ}
    (O : Fin (n + 1) → Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)
    (x y : Fin (n + 2) → Fin 2) :
    ((walkSiteMatrices O v).eval (fun k ↦ finProdFinEquiv (x k, y k))) 0 0 =
      orthogonalWalk O v x y := by
  rw [walkSiteMatrices_eval, orthogonalWalk, targetBlock_apply]
  by_cases h : Fin.tail x = Fin.tail y
  · rw [ite_eq_left h]
    have hL : (List.ofFn fun i : Fin (n + 1) ↦
        walkControlLetter (O i) (finProdFinEquiv (x i.succ, y i.succ))).prod =
        ((List.ofFn fun i ↦ O i ^ (Fin.tail x i).val).prod).map Complex.ofReal := by
      rw [show (((List.ofFn fun i ↦ O i ^ (Fin.tail x i).val).prod).map Complex.ofReal) =
          Complex.ofRealHom.mapMatrix ((List.ofFn fun i ↦ O i ^ (Fin.tail x i).val).prod) from rfl,
        map_list_prod, List.map_ofFn]
      congr 2
      funext i
      have hi : x i.succ = y i.succ := congrFun h i
      simp only [walkControlLetter, physicalBits, Equiv.symm_apply_apply, Function.comp_apply,
        ite_eq_left hi]
      rfl
    rw [hL, walkTarget_mul_boundaryColumn]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    change x i.succ ≠ y i.succ at hi
    have hz : walkControlLetter (O i) (finProdFinEquiv (x i.succ, y i.succ)) = 0 := by
      simp [walkControlLetter, physicalBits, hi]
    have hzero : (List.ofFn fun i : Fin (n + 1) ↦
        walkControlLetter (O i) (finProdFinEquiv (x i.succ, y i.succ))).prod = 0 := by
      exact List.prod_eq_zero (hz ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [ite_eq_right h, hzero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

/-- Every controlled Pauli walk admits a bond-three open-boundary matrix
product representation. The Pauli row is the first site, the controls act
on the three Pauli coefficients, and the final control absorbs the initial
vector. -/
theorem exists_orthogonalWalk_openBoundary {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ∃ A : OBCChainTensor 4 3 (n + 1), ∀ x y : Fin (n + 1) → Fin 2,
      A.coeff (fun k ↦ finProdFinEquiv (x k, y k)) = orthogonalWalk O v x y := by
  cases n with
  | zero =>
    let A : OBCChainTensor 4 3 1 :=
      ⟨fun _ ↦ 1, fun _ ↦ by decide, rfl, rfl,
        fun _ s _ _ ↦ pauliCombination v (physicalBits s).1 (physicalBits s).2⟩
    refine ⟨A, fun x y ↦ ?_⟩
    have h : Fin.tail x = Fin.tail y := Subsingleton.elim _ _
    rw [OBCChainTensor.coeff_eq_sum_path]
    change (∑ _ : Fin 2 → Fin 1, ∏ k : Fin 1,
      pauliCombination v (physicalBits (finProdFinEquiv (x k, y k))).1
        (physicalBits (finProdFinEquiv (x k, y k))).2) = _
    simp [physicalBits, orthogonalWalk, h]
  | succ n =>
    have hb (k : Fin (n + 3)) : walkBondDim n k ≤ 3 := by
      unfold walkBondDim
      split_ifs <;> decide
    have h0 : walkBondDim n 0 = 1 := by simp [walkBondDim]
    have hN : walkBondDim n (Fin.last (n + 2)) = 1 := by simp [walkBondDim]
    let A := OBCChainTensor.ofSupported (walkBondDim n) hb h0 hN (walkSiteMatrices O v)
    refine ⟨A, fun x y ↦ ?_⟩
    rw [OBCChainTensor.coeff_eq_eval_zeroPad, OBCChainTensor.zeroPad_ofSupported _ _ _ _ _
      (walkSiteMatrices_row O v) (walkSiteMatrices_col O v)]
    exact walkSiteMatrices_eval_entry O v x y

/-- The binary-controlled orthogonal walk of Proposition `prop:orthogonal-walk`
in `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. The bond bound
is three. Its forward circuit consists of two-qubit layers, and a single
one-qubit layer between that circuit and its adjoint gives the claimed exact
count of two-qubit gates. On a line the target is site zero and an adjacent
implementation uses at most `4 * n` two-qubit gates in at most `4 * n + 2`
layers including one-qubit layers. All circuits act on the original
`n + 1` qubits. -/
theorem orthogonalWalk_circuits {n : ℕ}
    (O : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (hO : ∀ i, O i ∈ orthogonalGroup (Fin 3) ℝ)
    (v : Fin 3 → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    let U := orthogonalWalk O v
    (∃ A : OBCChainTensor 4 3 (n + 1), ∀ x y : Fin (n + 1) → Fin 2,
      A.coeff (fun k ↦ finProdFinEquiv (x k, y k)) = U x y) ∧
    (∃ w : UnitaryCircuit (targetControlGeometry n) (fun _ ↦ Fin 2),
      ∃ V : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ,
        ∃ hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ,
          let c := (w.adjoint.comp (UnitaryCircuit.onsite V hV)).comp w
          HasSinglePairLayers w ∧ c.gateCount = 2 * n ∧ c.op = U) ∧
    (∃ c : UnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (n + 1))) (fun _ ↦ Fin 2),
      c.op = U ∧ c.gateCount ≤ 4 * n ∧ c.layers.length ≤ 4 * n + 2) :=
  ⟨exists_orthogonalWalk_openBoundary O v, exists_orthogonalWalk_targetControlCircuit O hO v hv,
    exists_orthogonalWalk_pathCircuit O hO v hv⟩

end MPUPauliControl
