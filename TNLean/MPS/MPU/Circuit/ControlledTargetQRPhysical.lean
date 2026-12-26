/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetAIGSelection
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRAngles

/-!
# Physical rotations and phases from QR arithmetic

Each operation reads the signs and angle words in the evaluated Boolean
graph. The local gate counts can be added before evaluating and erasing
that graph. The error estimates compare the selected physical operations
with the exact rotations and final phase.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]

/-- Read the computed rotation as an unguarded two-level operation on
the target while the Boolean graph is stored in the scratch bits. -/
noncomputable def targetQRGivensFromAIG (aig : AIG α) (a b : T → Bool) {p : ℕ}
    (r : ArctanCircuit.QRGivensAngleRefs aig p) :=
  targetGivensFromAIGWords aig a b [] r.phaseA r.phaseB r.mixing r.negA r.negB (1 / 2 ^ (p + 6))

omit [Fintype α] [DecidableEq T] in
/-- The selected two-level step after evaluating the Boolean graph is
the rotation decoded from its three angle words. -/
theorem targetQRGivensFromAIG_eval (aig : AIG α) (a b : T → Bool) {p : ℕ}
    (r : ArctanCircuit.QRGivensAngleRefs aig p) (x : α → Bool) :
    targetQRGivensFromAIG aig a b r (evaluatedAIGControl aig x) = twoLevel a b (r.eval x) := by
  have ht (s : Bool) : (s == true) = s := by cases s <;> rfl
  have hsign (s : Bool) (z : ℝ) :
      (if s then -(1 / 2 ^ (p + 6)) else 1 / 2 ^ (p + 6)) * z =
      (if s then -(z / 2 ^ (p + 6)) else z / 2 ^ (p + 6)) := by
    cases s <;> simp [div_eq_mul_inv, mul_comm]
  simp only [targetQRGivensFromAIG, targetGivensFromAIGWords, guardValue, List.map_nil,
    List.all_nil, ite_true, signedLiteralAngle, literalValue_aigLiteral,
    literalWord_aigLiterals_eval, ht, ArctanCircuit.QRGivensAngleRefs.eval,
    hsign, one_div_mul_eq_div]

/-- The rotation reads only the sign and magnitude literals of its
angle words, so its physical gate bound is independent of the graph
size. The graph can thus be shared with other target steps. -/
theorem isGateProduct_targetQRGivensFromAIG [Nonempty T]
    (aig : AIG α) (a b : T → Bool) (hab : a ≠ b) {p : ℕ}
    (r : ArctanCircuit.QRGivensAngleRefs aig p) :
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      ((9 * (2 * p + 15)) * (6 * (2 ^ (Fintype.card T + 2) : ℕ) ^ 4))
      (targetByControlWord (targetQRGivensFromAIG aig a b r)) := by
  have h := isGateProduct_targetGivensWords a b hab []
    (aigLiterals aig r.phaseA) (aigLiterals aig r.phaseB) (aigLiterals aig r.mixing)
    (aigLiteral aig r.negA true) (aigLiteral aig r.negB true) (1 / 2 ^ (p + 6))
  have hcount : 4 * (2 * p + 15) + 4 * (2 * p + 15) + (2 * p + 15) = 9 * (2 * p + 15) := by omega
  change IsGateProduct _ _ (targetByControlWord (fun c ↦ targetQRGivensFromAIG aig a b r c))
  simpa only [targetQRGivensFromAIG, targetGivensFromAIGWords, List.map_nil, List.length_nil,
    zero_add, aigLiterals, List.length_ofFn, hcount] using h

/-- The final one-basis-state elimination phase, as read from the
scratch words of the Boolean graph. -/
noncomputable def targetQRPhaseFromAIG (aig : AIG α) (a : T → Bool) {p : ℕ}
    (r : ArctanCircuit.QRPhaseAngleRefs aig p) (c : α ⊕ Fin aig.decls.size → Bool) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  targetBasisPhase a
    (signedLiteralAngle (-(1 / 2 ^ (p + 6))) (aigLiteral aig r.negative true)
      (aigLiterals aig r.magnitude) c)

omit [Fintype α] [DecidableEq T] in
/-- The computed phase on a basis state is the diagonal operation at
the decoded elimination angle. -/
theorem targetQRPhaseFromAIG_eval (aig : AIG α) (a : T → Bool) {p : ℕ}
    (r : ArctanCircuit.QRPhaseAngleRefs aig p) (x : α → Bool) :
    targetQRPhaseFromAIG aig a r (evaluatedAIGControl aig x) = targetBasisPhase a (r.eval x) := by
  have ht (s : Bool) : (s == true) = s := by cases s <;> rfl
  simp only [targetQRPhaseFromAIG, signedLiteralAngle, literalValue_aigLiteral, ht,
    literalWord_aigLiterals_eval, ArctanCircuit.QRPhaseAngleRefs.eval, neg_neg]
  congr 1
  cases ⟦aig, r.negative, x⟧ <;> simp [div_eq_mul_inv, mul_comm]

/-- A signed phase word selects a sequence of one-basis-state phases,
each reading a sign bit and one magnitude bit. -/
theorem isGateProduct_targetQRPhaseFromAIG [Nonempty T] (aig : AIG α) (a : T → Bool) {p : ℕ}
    (r : ArctanCircuit.QRPhaseAngleRefs aig p) :
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      ((2 * (2 * p + 15)) * (6 * (2 ^ (Fintype.card T + 2) : ℕ) ^ 4))
      (targetByControlWord (targetQRPhaseFromAIG aig a r)) := by
  change IsGateProduct _ _ (targetByControlWord (fun c ↦ targetQRPhaseFromAIG aig a r c))
  simpa only [targetQRPhaseFromAIG, aigLiterals, List.length_ofFn] using
    isGateProduct_targetBasisPhaseWord a (-(1 / 2 ^ (p + 6)))
      (aigLiteral aig r.negative true) (aigLiterals aig r.magnitude)

/-- For a phase acting on one basis state, chord distance controls
operator-norm distance on the whole target. -/
theorem norm_targetBasisPhase_sub_le (a : T → Bool) (θ φ : ℝ) :
    ‖targetBasisPhase a θ - targetBasisPhase a φ‖ ≤ ‖phaseOfAngle θ - phaseOfAngle φ‖ := by
  rw [targetBasisPhase, targetBasisPhase, Matrix.diagonal_sub, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  by_cases h : i = a <;> simp [h]

omit [Fintype α] in
/-- The error certificate of a rotation read from the shared graph
bounds its physical error relative to the exact Givens factor. -/
theorem norm_targetQRGivensFromAIG_sub_le_of_sound {w p : ℕ} (aig : AIG α)
    (a b : T → Bool) (hab : a ≠ b)
    {u v : (α → Bool) → ComplexWord w} (refs : ArctanCircuit.QRGivensAngleRefs aig p)
    (hSound : refs.Sound u v) (x : α → Bool)
    (A B : ℂ) {s e : ℝ} (hs : 0 < s) (hA : s ≤ ‖A‖)
    (hu : s / 2 ≤ ‖(u x).decode (p + 6)‖) (hu' : ‖(u x).decode (p + 6)‖ ≤ 2)
    (hv' : ‖(v x).decode (p + 6)‖ ≤ 2) (he₁ : ‖(u x).decode (p + 6) - A‖ ≤ e)
    (he₂ : ‖(v x).decode (p + 6) - B‖ ≤ e) (hf : (2 ^ (p + 6) : ℝ)⁻¹ ≤ (s / 2) / 2) :
    ‖targetQRGivensFromAIG aig a b refs (evaluatedAIGControl aig x) -
      twoLevel a b (givensPair A B)‖ ≤
        4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / (s / 2) + 4 / (s / 2) ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹) +
          4 * e / s := by
  let X := (u x).decode (p + 6)
  let Y := (v x).decode (p + 6)
  have he : 0 ≤ e := (norm_nonneg _).trans he₁
  have hX : 0 < ‖X‖ := (half_pos hs).trans_le hu
  have hA₀ : 0 < ‖A‖ := hs.trans_le hA
  have hden : s ≤ Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := hA.trans
    ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _)))
  have hnum : Real.sqrt (‖A - X‖ ^ 2 + ‖B - Y‖ ^ 2) ≤ 2 * e := by
    rw [norm_sub_rev A X, norm_sub_rev B Y]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) he₁ 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) he₂ 2
    linarith [sq_nonneg e]
  have hpair : ‖givensPair X Y - givensPair A B‖ ≤ 4 * e / s := by
    rw [norm_sub_rev]
    refine (norm_givensPair_sub_le A B X Y (by positivity) (by positivity)).trans ?_
    calc
      _ ≤ 2 * (2 * e) / s := by gcongr
      _ = _ := by ring
  have hangle := hSound x (half_pos hs) hu hu' hv' hf
  rw [targetQRGivensFromAIG_eval]
  refine (norm_twoLevel_sub_le hab _ _).trans ?_
  calc
    ‖refs.eval x - givensPair A B‖ =
        ‖(refs.eval x - givensPair X Y) + (givensPair X Y - givensPair A B)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hangle hpair)

omit [Fintype α] in
/-- The selected physical rotation stays close to the exact Givens
factor when the recorded pair approximates the corresponding exact pair. -/
theorem norm_targetQRGivensFromAIG_sub_le {w p : ℕ} (aig : AIG α) (a b : T → Bool) (hab : a ≠ b)
    {u v : (α → Bool) → ComplexWord w} (r : ArctanCircuit.ComplexWordRef aig u)
    (t : ArctanCircuit.ComplexWordRef aig v) (hw : 2 * p + 15 ≤ w) (x : α → Bool)
    (A B : ℂ) {s e : ℝ} (hs : 0 < s) (hA : s ≤ ‖A‖)
    (hu : s / 2 ≤ ‖(u x).decode (p + 6)‖) (hu' : ‖(u x).decode (p + 6)‖ ≤ 2)
    (hv' : ‖(v x).decode (p + 6)‖ ≤ 2) (he₁ : ‖(u x).decode (p + 6) - A‖ ≤ e)
    (he₂ : ‖(v x).decode (p + 6) - B‖ ≤ e) (hf : (2 ^ (p + 6) : ℝ)⁻¹ ≤ (s / 2) / 2) :
    let out := ArctanCircuit.qrGivensAngles p r t hw
    ‖targetQRGivensFromAIG out.graph a b out.output.val (evaluatedAIGControl out.graph x) -
      twoLevel a b (givensPair A B)‖ ≤
        4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / (s / 2) + 4 / (s / 2) ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹) +
          4 * e / s := by
  intro out
  exact norm_targetQRGivensFromAIG_sub_le_of_sound out.graph a b hab out.output.val
    out.output.property x A B hs hA hu hu' hv' he₁ he₂ hf

omit [Fintype α] in
/-- The phase error certificate in a shared graph bounds the
operator-norm error of the final phase on the target. -/
theorem norm_targetQRPhaseFromAIG_sub_le_of_sound {w p : ℕ} (aig : AIG α) (a : T → Bool)
    {v : (α → Bool) → ComplexWord w} (refs : ArctanCircuit.QRPhaseAngleRefs aig p)
    (hSound : refs.Sound v) (x : α → Bool) (A : ℂ) (hA : 0 < ‖A‖)
    (hv : (v x).decode (p + 6) ≠ 0) (hv' : ‖(v x).decode (p + 6)‖ ≤ 2) :
    ‖targetQRPhaseFromAIG aig a refs (evaluatedAIGControl aig x) -
      targetBasisPhase a (-A.arg)‖ ≤
        (1 / 2 : ℝ) ^ p + 2 * ‖A - (v x).decode (p + 6)‖ / ‖A‖ := by
  let X := (v x).decode (p + 6)
  have hphase := hSound x hv hv'
  have hpert := ArctanCircuit.norm_qrPivotPhase_sub_le A X hA (norm_pos_iff.mpr hv)
  rw [targetQRPhaseFromAIG_eval]
  refine (norm_targetBasisPhase_sub_le _ _ _).trans ?_
  calc
    _ = ‖(phaseOfAngle (refs.eval x) - phaseOfAngle (-X.arg)) +
        (phaseOfAngle (-X.arg) - phaseOfAngle (-A.arg))‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hphase (by rwa [norm_sub_rev]))

omit [Fintype α] in
/-- The selected physical phase approximates the exact last-row phase,
with error from arithmetic and from the final matrix entry. -/
theorem norm_targetQRPhaseFromAIG_sub_le {w p : ℕ} (aig : AIG α) (a : T → Bool)
    {v : (α → Bool) → ComplexWord w} (r : ArctanCircuit.ComplexWordRef aig v)
    (hw : 2 * p + 15 ≤ w) (x : α → Bool) (A : ℂ) (hA : 0 < ‖A‖)
    (hv : (v x).decode (p + 6) ≠ 0) (hv' : ‖(v x).decode (p + 6)‖ ≤ 2) :
    let out := ArctanCircuit.qrPhaseAngle p r hw
    ‖targetQRPhaseFromAIG out.graph a out.output.val (evaluatedAIGControl out.graph x) -
      targetBasisPhase a (-A.arg)‖ ≤
        (1 / 2 : ℝ) ^ p + 2 * ‖A - (v x).decode (p + 6)‖ / ‖A‖ := by
  intro out
  exact norm_targetQRPhaseFromAIG_sub_le_of_sound out.graph a out.output.val
    out.output.property x A hA hv hv'

end MPUCircuit
