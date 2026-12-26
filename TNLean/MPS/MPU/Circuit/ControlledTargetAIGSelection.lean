/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetGuardedAngles
public import TNLean.MPS.MPU.Circuit.ControlledTargetArctanCircuit
public import TNLean.MPS.MPU.Circuit.ControlledTargetBooleanEvaluation
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# Physical target gates from computed angle words

A reversible evaluation of an and-inverter graph places each node value
in a scratch site. A list of target stages can read these sites without
changing them, so the stages share one evaluation and one erasure. For
a Givens step, the selected unitary reads the phase, mixing and guard
references with their inversion flags. Its physical target block retains
the operator-norm bound for the computed angles.

This realizes individual selected rotations in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]

/-- The basis embedding that initializes every Boolean scratch site
at zero, leaving the target and input words arbitrary. -/
def zeroAIGScratchEmbedding (aig : AIG α) : (T ⊕ α → Bool) ↪ (AIGSites T aig → Bool) :=
  ((Equiv.sumArrowEquivProdArrow T α Bool).toEmbedding.trans
    (controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false))).trans
      (aigRegisterEquiv (β := T) aig).symm.toEmbedding

/-- The content of the control and scratch registers after evaluating
the Boolean graph on the input word. -/
def evaluatedAIGControl (aig : AIG α) (input : α → Bool) : α ⊕ Fin aig.decls.size → Bool :=
  Sum.elim input (fun i ↦ ⟦aig, ⟨i.val, false, i.isLt⟩, input⟧)

omit [DecidableEq T] in
private theorem liftAIGPerm_permMatrix_reindex (aig : AIG α)
    (p : (α → Bool) → Equiv.Perm (AIGScratch aig)) :
    (liftAIGPerm (β := T) aig p).permMatrix ℂ =
      reindex (aigRegisterEquiv (β := T) aig).symm (aigRegisterEquiv (β := T) aig).symm
        ((controlledScratchPerm p).permMatrix ℂ) := by
  let e := aigRegisterEquiv (β := T) aig
  ext i j
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
  change (if e.symm (controlledScratchPerm p (e i)) = j then (1 : ℂ) else 0) =
    if controlledScratchPerm p (e i) = e j then 1 else 0
  exact if_congr e.symm_apply_eq rfl rfl

/-- Computing the Boolean values on the physical site configuration,
applying a control-dependent target operator, and reversing the
computation realizes the evaluated target blocks and erases scratch. -/
theorem isCleanImplementation_evaluatedAIG_sites (aig : AIG α)
    (V : (α ⊕ Fin aig.decls.size → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    let P := (liftAIGPerm (β := T) aig
      (fun x ↦ evaluateAIGPrefix aig x aig.decls.size (Nat.le_refl _))).permMatrix ℂ
    IsCleanImplementation
      (basisInclusion (zeroAIGScratchEmbedding (T := T) aig))
      (P * targetByControlWord V * Pᴴ)
      (targetByControlWord (fun x ↦ V (evaluatedAIGControl aig x))) := by
  classical
  intro P
  let ep := aigRegisterEquiv (β := T) aig
  let el := Equiv.sumArrowEquivProdArrow T α Bool
  let ec := Equiv.sumArrowEquivProdArrow α (Fin aig.decls.size) Bool
  let p (x : α → Bool) := evaluateAIGPrefix aig x aig.decls.size (Nat.le_refl _)
  let Pg := (controlledScratchPerm (T := T → Bool) p).permMatrix ℂ
  let V' (z : (α → Bool) × AIGScratch aig) := V (ec.symm z)
  have hc := isCleanImplementation_evaluatedAIG (T := T → Bool) aig id V'
  change (Pg * blockDiagonal V' * Pgᴴ) *
      basisInclusion (controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false)) =
    basisInclusion (controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false)) *
      blockDiagonal (fun x ↦ V (evaluatedAIGControl aig x)) at hc
  have hP : P = reindex ep.symm ep.symm Pg := liftAIGPerm_permMatrix_reindex aig p
  have hV : targetByControlWord V = reindex ep.symm ep.symm (blockDiagonal V') := by
    ext x y
    rw [targetByControlWord_apply]
    change _ = blockDiagonal V' (ep x) (ep y)
    rw [blockDiagonal_apply]
    change _ = if ec (fun i ↦ x (.inr i)) = ec (fun i ↦ y (.inr i)) then
      V (ec.symm (ec (fun i ↦ x (.inr i)))) (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) else 0
    simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
  have hJ : basisInclusion (zeroAIGScratchEmbedding (T := T) aig) =
      reindex ep.symm el.symm
        (basisInclusion (controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false))) := by
    ext x y
    change (if x = ep.symm (controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false)
      (el y)) then (1 : ℂ) else 0) =
      if ep x = controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false) (el y)
      then 1 else 0
    exact if_congr ep.eq_symm_apply rfl rfl
  rw [IsCleanImplementation, hP, hV, conjTranspose_reindex, hJ]
  simp only [targetByControlWord, reindex_apply, Equiv.symm_symm, submatrix_mul_equiv]
  let J := basisInclusion (controlledWorkspaceEmbedding (T := T → Bool) (C := α → Bool)
    (fun _ : Fin aig.decls.size ↦ false))
  change _ = J.submatrix ep el *
    (blockDiagonal (fun x ↦ V (evaluatedAIGControl aig x))).submatrix el el
  rw [submatrix_mul_equiv]
  exact congrArg (fun M ↦ M.submatrix ep el) hc

/-- A list of controlled target stages can share one reversible evaluation
and one erasure of the Boolean graph. The selected logical target blocks
are multiplied in the prescribed order, and the per-stage costs add. -/
theorem isCleanImplementation_evaluatedAIG_sequence {ι : Type*} (aig : AIG α)
    (l : List ι) (V : ι → (α ⊕ Fin aig.decls.size → Bool) → Matrix (T → Bool) (T → Bool) ℂ)
    (cost : ι → ℕ)
    (hcost : ∀ i ∈ l, IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      (cost i) (targetByControlWord (V i))) :
    let P := (liftAIGPerm (β := T) aig
      (fun x ↦ evaluateAIGPrefix aig x aig.decls.size (Nat.le_refl _))).permMatrix ℂ
    let W := (l.map fun i ↦ targetByControlWord (V i)).prod
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      ((l.map cost).sum + 49152 * aig.decls.size) (P * W * Pᴴ) ∧
    IsCleanImplementation
      (basisInclusion (zeroAIGScratchEmbedding (T := T) aig))
      (P * W * Pᴴ)
      (targetByControlWord (fun x ↦ (l.map fun i ↦ V i (evaluatedAIGControl aig x)).prod)) := by
  intro P W
  have hw : targetByControlWord (fun c ↦ (l.map fun i ↦ V i c).prod) = W := by
    change _ = (l.map fun i ↦ targetByControlWord (V i)).prod
    clear hcost W
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil] using targetByControlWord_one
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih, targetByControlWord_mul]
  have hgate := IsGateProduct.list_prod_map
    (X := fun _ : AIGSites T aig ↦ Bool)
    (Γ := Geometry.sitesAndPairs (AIGSites T aig) 1 1)
    l (fun i ↦ targetByControlWord (V i)) cost hcost
  refine ⟨isGateProduct_liftAIG_compute_uncompute aig hgate, ?_⟩
  have hc := isCleanImplementation_evaluatedAIG_sites aig
    (fun c ↦ (l.map fun i ↦ V i c).prod)
  change IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := T) aig))
    (P * targetByControlWord (fun c ↦ (l.map fun i ↦ V i c).prod) * Pᴴ) _ at hc
  rw [hw] at hc
  exact hc

/-- To test an AIG reference for a given value, test its scratch
bit with the polarity corrected by the reference's inversion flag. -/
def aigLiteral (aig : AIG α) (r : AIG.Ref aig) (b : Bool) :
    (α ⊕ Fin aig.decls.size) × Bool :=
  (.inr ⟨r.gate, r.hgate⟩, b ^^ r.invert)

/-- Each bit of an AIG word is read by one literal, in little-endian order. -/
def aigLiterals (aig : AIG α) {w : ℕ} (word : AIG.RefVec aig w) :
    List ((α ⊕ Fin aig.decls.size) × Bool) :=
  List.ofFn fun i : Fin w ↦ aigLiteral aig (word.get i.val i.isLt) true

omit [Fintype α] in
/-- After evaluation, a circuit literal tests the value of its AIG
reference, including when that reference is inverted. -/
theorem literalValue_aigLiteral (aig : AIG α) (r : AIG.Ref aig) (b : Bool)
    (input : α → Bool) :
    literalValue (evaluatedAIGControl aig input) (aigLiteral aig r b) =
      (⟦aig, r, input⟧ == b) := by
  let c := ⟦aig, ⟨r.gate, false, r.hgate⟩, input⟧
  have hr : ⟦aig, r, input⟧ = (c ^^ r.invert) := by simp only [c, AIG.denote, Bool.xor_false]
  change (c == (b ^^ r.invert)) = _
  rw [hr]
  cases c <;> cases b <;> cases r.invert <;> rfl

omit [Fintype α] in
/-- Reading computed reference literals recovers the actual output
word of the Boolean graph. -/
theorem literalWord_aigLiterals_eval (aig : AIG α) {w : ℕ}
    (refs : AIG.RefVec aig w) (input : α → Bool) :
    (literalWord (aigLiterals aig refs) (evaluatedAIGControl aig input)).toNat =
      (ArctanCircuit.evalRefs refs input).toNat := by
  unfold literalWord ArctanCircuit.evalRefs
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  rw [aigLiterals, List.map_ofFn]
  have h (x : Bool) : (x == true) = x := by cases x <;> rfl
  have hmap :
      ((literalValue (evaluatedAIGControl aig input)) ∘
        (fun i : Fin w ↦ aigLiteral aig (refs.get i.val i.isLt) true)) =
      (fun i : Fin w ↦ ⟦aig, refs.get i.val i.isLt, input⟧) := by
    funext i
    exact (literalValue_aigLiteral aig (refs.get i.val i.isLt) true input).trans (h _)
  rw [hmap]

/-- The selected target step, read in site coordinates from the
scratch words of a Boolean graph. -/
noncomputable def targetGivensFromAIGWords (aig : AIG α) (p q : T → Bool)
    (g : List (AIG.Ref aig × Bool)) {w : ℕ} (u v t : AIG.RefVec aig w)
    (su sv : AIG.Ref aig) (d : ℝ) (c : α ⊕ Fin aig.decls.size → Bool) :
    Matrix (T → Bool) (T → Bool) ℂ :=
  if guardValue c (g.map fun (r, b) ↦ aigLiteral aig r b) then
    twoLevel p q (givensEuler
      (signedLiteralAngle d (aigLiteral aig su true) (aigLiterals aig u) c)
      (signedLiteralAngle d (aigLiteral aig sv true) (aigLiterals aig v) c)
      (d * ((literalWord (aigLiterals aig t) c).toNat : ℝ))) else 1

/-- The block of a Givens step read from the actual evaluated outputs,
with each literal interpreted in the Boolean graph. -/
noncomputable def evaluatedGivensBlock (aig : AIG α) (p q : T → Bool)
    (g : List (AIG.Ref aig × Bool)) {w : ℕ} (u v t : AIG.RefVec aig w)
    (su sv : AIG.Ref aig) (d : ℝ) (input : α → Bool) : Matrix (T → Bool) (T → Bool) ℂ :=
  if g.all (fun (r, b) ↦ ⟦aig, r, input⟧ == b) then
    twoLevel p q (givensEuler
      ((if ⟦aig, su, input⟧ then -d else d) * ((ArctanCircuit.evalRefs u input).toNat : ℝ))
      ((if ⟦aig, sv, input⟧ then -d else d) * ((ArctanCircuit.evalRefs v input).toNat : ℝ))
      (d * ((ArctanCircuit.evalRefs t input).toNat : ℝ))) else 1

omit [DecidableEq T] [Fintype α] in
private theorem targetGivensFromAIGWords_eval (aig : AIG α) (p q : T → Bool)
    (g : List (AIG.Ref aig × Bool)) {w : ℕ} (u v t : AIG.RefVec aig w)
    (su sv : AIG.Ref aig) (d : ℝ) (input : α → Bool) :
    targetGivensFromAIGWords aig p q g u v t su sv d (evaluatedAIGControl aig input) =
      evaluatedGivensBlock aig p q g u v t su sv d input := by
  have hg : guardValue (evaluatedAIGControl aig input) (g.map fun (r, b) ↦ aigLiteral aig r b) =
      g.all (fun (r, b) ↦ ⟦aig, r, input⟧ == b) := by
    rw [guardValue, List.all_map]
    apply List.all_congr rfl
    rintro ⟨r, b⟩
    exact literalValue_aigLiteral aig r b input
  have h (x : Bool) : (x == true) = x := by cases x <;> rfl
  simp only [targetGivensFromAIGWords, evaluatedGivensBlock, hg, signedLiteralAngle,
    literalValue_aigLiteral, literalWord_aigLiterals_eval, h]

/-- Use the sign and magnitude references of any Boolean graph to
select one Givens step, with an optional pivot guard. The original
input is preserved and all scratch qubits return to zero. -/
theorem isCleanImplementation_evaluatedGivens [Nonempty T]
    (aig : AIG α) (p q : T → Bool) (hpq : p ≠ q)
    (g : List (AIG.Ref aig × Bool)) {w : ℕ} (u v t : AIG.RefVec aig w)
    (su sv : AIG.Ref aig) (d : ℝ) :
    let V := targetGivensFromAIGWords aig p q g u v t su sv d
    let P := (liftAIGPerm (β := T) aig
      (fun x ↦ evaluateAIGPrefix aig x aig.decls.size (Nat.le_refl _))).permMatrix ℂ
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      ((9 * w) * (6 * (2 ^ (Fintype.card T + (g.length + 2)) : ℕ) ^ 4) + 49152 * aig.decls.size)
      (P * targetByControlWord V * Pᴴ) ∧
    IsCleanImplementation
      (basisInclusion (zeroAIGScratchEmbedding (T := T) aig))
      (P * targetByControlWord V * Pᴴ)
      (targetByControlWord (evaluatedGivensBlock aig p q g u v t su sv d)) := by
  intro V P
  have h := isGateProduct_targetGivensWords p q hpq
    (g.map fun (r, b) ↦ aigLiteral aig r b) (aigLiterals aig u)
    (aigLiterals aig v) (aigLiterals aig t) (aigLiteral aig su true) (aigLiteral aig sv true) d
  have hlen : 4 * w + 4 * w + w = 9 * w := by omega
  have hgate : IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      ((9 * w) * (6 * (2 ^ (Fintype.card T + (g.length + 2)) : ℕ) ^ 4))
      (targetByControlWord V) := by
    change IsGateProduct _ _
      (targetByControlWord (fun c ↦ targetGivensFromAIGWords aig p q g u v t su sv d c))
    simpa only [targetGivensFromAIGWords, List.length_map, aigLiterals, List.length_ofFn, hlen]
      using h
  refine ⟨isGateProduct_liftAIG_compute_uncompute aig hgate, ?_⟩
  have hclean := isCleanImplementation_evaluatedAIG_sites aig V
  change IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := T) aig))
    (P * targetByControlWord V * Pᴴ)
      (targetByControlWord (fun x ↦ V (evaluatedAIGControl aig x))) at hclean
  rw [show (fun x ↦ V (evaluatedAIGControl aig x)) =
    evaluatedGivensBlock aig p q g u v t su sv d from funext
      (targetGivensFromAIGWords_eval aig p q g u v t su sv d)] at hclean
  exact hclean

omit [Fintype α] in
/-- At the angle references produced by the Givens arithmetic circuit,
the selected physical target block has the same operator-norm error
bound as the decoded two-by-two rotation. -/
theorem norm_evaluatedGivensBlock_of_givensAngles_sub_le
    (aig : AIG α) (p q : T → Bool) (hpq : p ≠ q) (k : ℕ)
    (ar ai br bi : AIG.RefVec aig (2 * k + 15)) (nar nai nbr nbi : AIG.Ref aig)
    (s : ℝ) (hs : 0 < s) (x : α → Bool) :
    let scale : ℕ := 2 ^ (k + 6)
    let halfPi := BitVec.ofNat (2 * k + 15) (arctanHalfPiNat scale)
    let aSign : ArctanCircuit.Bit aig (fun a ↦ ⟦aig, nar, a⟧) := ⟨nar, fun _ ↦ rfl⟩
    let bSign : ArctanCircuit.Bit aig (fun a ↦ ⟦aig, nbr, a⟧) := ⟨nbr, fun _ ↦ rfl⟩
    let out := ArctanCircuit.givensAngles (ArctanCircuit.Word.ofRefs ar)
      (ArctanCircuit.Word.ofRefs ai) (ArctanCircuit.Word.ofRefs br) (ArctanCircuit.Word.ofRefs bi)
      aSign bSign (k + 6) (k + 1) halfPi
    let u := signedComponents (((ArctanCircuit.evalRefs ar x).toNat : ℝ) / scale)
      (((ArctanCircuit.evalRefs ai x).toNat : ℝ) / scale) ⟦aig, nar, x⟧ ⟦aig, nai, x⟧
    let v := signedComponents (((ArctanCircuit.evalRefs br x).toNat : ℝ) / scale)
      (((ArctanCircuit.evalRefs bi x).toNat : ℝ) / scale) ⟦aig, nbr, x⟧ ⟦aig, nbi, x⟧
    s ≤ ‖u‖ → ‖u‖ ≤ 2 → ‖v‖ ≤ 2 → (scale : ℝ)⁻¹ ≤ s / 2 →
    ‖evaluatedGivensBlock out.graph p q [] out.output.1.refs out.output.2.1.refs out.output.2.2.refs
        (nai.cast out.preserves.size_le) (nbi.cast out.preserves.size_le) (1 / (scale : ℝ)) x -
      twoLevel p q (givensPair u v)‖ ≤
      4 * (1 / 2 : ℝ) ^ k + 2 * ((1 / s + 4 / s ^ 2) * (scale : ℝ)⁻¹) := by
  intro scale halfPi aSign bSign out u v hu hu₂ hv₂ he
  have ha := AIG.denote.eq_of_isPrefix (assign := x) ⟨aig, nai⟩ out.graph out.preserves
  have hb := AIG.denote.eq_of_isPrefix (assign := x) ⟨aig, nbi⟩ out.graph out.preserves
  have ha' : ⟦out.graph, nai.cast out.preserves.size_le, x⟧ = ⟦aig, nai, x⟧ := ha
  have hb' : ⟦out.graph, nbi.cast out.preserves.size_le, x⟧ = ⟦aig, nbi, x⟧ := hb
  simp only [evaluatedGivensBlock, List.all_nil, ite_true, ha', hb',
    out.output.1.evalRefs_eq, out.output.2.1.evalRefs_eq, out.output.2.2.evalRefs_eq]
  refine (norm_twoLevel_sub_le hpq _ _).trans ?_
  have h := norm_givensEuler_of_words_sub_le k (ArctanCircuit.evalRefs ar x)
    (ArctanCircuit.evalRefs ai x) (ArctanCircuit.evalRefs br x) (ArctanCircuit.evalRefs bi x)
    ⟦aig, nar, x⟧ ⟦aig, nai, x⟧ ⟦aig, nbr, x⟧ ⟦aig, nbi, x⟧ s hs hu hu₂ hv₂ he
  have hsigned (b : Bool) (z : ℝ) :
      (if b then -(1 / (scale : ℝ)) else 1 / (scale : ℝ)) * z =
        (if b then -(z / (scale : ℝ)) else z / (scale : ℝ)) := by
    cases b <;> simp [div_eq_mul_inv, mul_comm]
  rw [hsigned, hsigned, one_div_mul_eq_div]
  exact h

end MPUCircuit
