/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRChoosePrecision
public import TNLean.MPS.MPU.Circuit.ControlledTargetChoiWordCircuit
import TNLean.MPS.MPU.Circuit.ControlledTargetContraction
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Approximation of controlled matrix product unitaries

Normalize the Choi tensor, evaluate the selected target block, and
synthesize it with the shared QR circuit. Explicit polynomials bound
the number of gates and scratch sites in terms of the chain length,
bond bound, target dimension, and requested precision.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit


section QRFromWords

open scoped Matrix.Norms.L2Operator

open ArctanCircuit

private theorem targetByControlWord_conjTranspose {T C : Type} [Fintype C]
    (V : (C → Bool) → Matrix (T → Bool) (T → Bool) ℂ) :
    (targetByControlWord V)ᴴ = targetByControlWord (fun x ↦ (V x)ᴴ) := by
  classical
  ext i j
  rw [conjTranspose_apply, targetByControlWord_apply, targetByControlWord_apply]
  by_cases h : (fun k : C ↦ i (.inr k)) = fun k : C ↦ j (.inr k)
  · rw [ite_eq_left h, ite_eq_left h.symm, conjTranspose_apply, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private theorem half_mul_norm_le_toEuclideanLin_of_near_unitary {q : ℕ}
    (A V : Matrix (Fin q) (Fin q) ℂ) (hV : V ∈ unitaryGroup (Fin q) ℂ)
    (hAV : ‖A - V‖ ≤ 1 / 2) (y : EuclideanSpace ℂ (Fin q)) :
    (1 / 2 : ℝ) * ‖y‖ ≤ ‖toEuclideanLin A y‖ := by
  have hGram : Vᴴ * V = (1 : Matrix (Fin q) (Fin q) ℂ)ᴴ * 1 := by
    rw [conjTranspose_one, one_mul]
    exact mem_unitaryGroup_iff'.mp hV
  have hy : ‖toEuclideanLin V y‖ = ‖y‖ := by
    rw [norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq hGram, toEuclideanLin_one_apply]
  have hsum : toEuclideanLin V y = toEuclideanLin (V - A) y + toEuclideanLin A y := by
    rw [map_sub, LinearMap.sub_apply, sub_add_cancel]
  have hnorm : ‖V - A‖ ≤ 1 / 2 := by rwa [norm_sub_rev]
  have hdiff := (norm_toEuclideanLin_apply_le (V - A) y).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg y))
  have h := norm_add_le (toEuclideanLin (V - A) y) (toEuclideanLin A y)
  rw [← hsum, hy] at h
  linarith

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]
variable {q w : ℕ} {aig : AIG α}

/-- From one graph computing approximate target matrices, compile a
single circuit with exactly erased scratch. The error combines the
distance of the exact QR unitary from the desired unitary and the
summed errors of the computed elimination stages. -/
theorem qrSynthesis_from_words [Nonempty T] (e : Fin q ≃ (T → Bool)) (a : Fin q)
    (ha : a.val + 1 = q) (p : ℕ) {v : Fin q → Fin q → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (v i j))
    (V : (α → Bool) → Matrix (Fin q) (Fin q) ℂ) (hV : ∀ x, V x ∈ unitaryGroup (Fin q) ℂ)
    {δ u : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hu : 0 ≤ u)
    (hAV : ∀ x, ‖(Matrix.of fun i j ↦ (v i j x).decode (p + 6)) - V x‖ ≤ δ)
    (hw : 2 * (p + 6) + 5 < w) (hidx : q ≤ 2 ^ w) :
    let s : ℝ := (1 / 2) / (2 * Real.sqrt (q : ℝ))
    let E : ℝ := (2 + 6 / s) ^ (q * q) * u
    (2 ^ (p + 6) : ℝ)⁻¹ ≤ s / 4 →
    (q : ℝ) * ((2 + 16 / s) * (2 ^ (p + 6) : ℝ)⁻¹) ≤ u →
    E ≤ min (s / 4) (1 / 2) →
    let out := qrSweepAngleCircuit p (by omega : 2 * p + 15 ≤ w) r a
    ∃ (U : Matrix (AIGSites T out.graph → Bool) (AIGSites T out.graph → Bool) ℂ)
      (Z : (α → Bool) → Matrix (T → Bool) (T → Bool) ℂ),
      IsGateProduct (Geometry.sitesAndPairs (AIGSites T out.graph) 1 1)
        ((2 * q * q + 1) * qrStageGateBound (Fintype.card T) p +
          49152 * (aig.decls.size + qrSweepAngleNodeBound q p w)) U ∧
      IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := T) out.graph))
        U (targetByControlWord Z) ∧
      ‖targetByControlWord Z - targetByControlWord (fun x ↦ reindex e e (V x))‖ ≤
        δ + (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) +
        ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s (1 / 2) E := by
  intro s E hprec hround hsmall out
  have hq : 0 < q := a.pos
  let : NeZero q := ⟨hq.ne'⟩
  let l := (qrTargetStages q).reverse
  let S := qrTargetStage e out.output
  let P := (liftAIGPerm (β := T) out.graph
      (fun x ↦ evaluateAIGPrefix out.graph x out.graph.decls.size le_rfl)).permMatrix ℂ
  let W := (l.map fun i ↦ targetByControlWord (S i)).prod
  let U := (P * W * Pᴴ)ᴴ
  let F (x : α → Bool) := (l.map fun i ↦ S i (evaluatedAIGControl out.graph x)).prod
  have hclean := isCleanImplementation_qrTargetStages e out.output
  refine ⟨U, (fun x ↦ (F x)ᴴ), hclean.1.mono ?_, ?_, ?_⟩
  · gcongr
    exact out.size_le
  · rw [← targetByControlWord_conjTranspose]
    exact hclean.2
  · rw [norm_targetByControlWord_sub]
    have hs : 0 < s := by dsimp [s]; positivity
    have hE : 0 ≤ E := by dsimp [E, s]; positivity
    have hErr : 0 ≤ qrStageErrorBound p s (1 / 2) E := by unfold qrStageErrorBound; positivity
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    let B : Matrix (Fin q) (Fin q) (ComplexWord w) := Matrix.of fun i j ↦ v i j x
    let A : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ (B i j).decode (p + 6)
    have hAδ : ‖A - V x‖ ≤ δ := hAV x
    have hA : ‖A‖ ≤ 3 / 2 := by
      calc
        ‖A‖ = ‖(A - V x) + V x‖ := by rw [sub_add_cancel]
        _ ≤ ‖A - V x‖ + ‖V x‖ := norm_add_le _ _
        _ ≤ 3 / 2 := by linarith [CStarRing.norm_of_mem_unitary (hV x)]
    have hgain := half_mul_norm_le_toEuclideanLin_of_near_unitary A (V x) (hV x) (hAδ.trans hδ')
    have hstart : ‖(Matrix.of fun i j ↦ (B i j).decode (p + 6)) - A‖ ≤ u := by
      change ‖A - A‖ ≤ u
      simpa only [sub_self, norm_zero] using hu
    have hp := norm_qrTargetStages_sub_exact_le e out.output x hq A hA
      (by norm_num : (0 : ℝ) < 1 / 2) hu hgain hw hidx hstart hprec hround hsmall
    let X := exactQRPrefix (p + 6) A B q
    let L := qrPivotPhase a (X a a) * (exactQRFactors (p + 6) A B q).reverse.prod
    let R := qrPivotPhase a (X a a) * X
    obtain ⟨_, htri, hdiag, hpos, hpivots, _⟩ := exact_roundedQRPrefix_correct hq A B hA
      (by norm_num : (0 : ℝ) < 1 / 2) hu hgain hw hidx hstart hprec hround hsmall q le_rfl
    obtain ⟨hL, hRL, hRtri, hd⟩ := exactQR_positive_factorization a ha A B
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hgain
      (fun i j ↦ htri i j j.isLt) (fun j ↦ hdiag j j.isLt) (fun j ↦ hpos j j.isLt)
      (fun j ↦ hs.trans_le (hpivots j j.isLt))
    choose d hd₀ hd using hd
    have hqr := norm_qrUnitary_sub_le (hV x) hL hRL hRtri d hd hd₀ hAδ hδ'
    have h₁ : ‖(F x)ᴴ - (reindex e e L)ᴴ‖ ≤
        ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s (1 / 2) E := by
      rw [← conjTranspose_sub, l2_opNorm_conjTranspose]
      exact hp
    have h₂ : ‖(reindex e e L)ᴴ - reindex e e (V x)‖ ≤
        δ + (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) := by
      rw [conjTranspose_reindex]
      let re := Matrix.reindexAddEquiv ℂ e e
      change ‖re Lᴴ - re (V x)‖ ≤ _
      rw [← map_sub]
      change ‖reindex e e (Lᴴ - V x)‖ ≤ _
      rw [l2_opNorm_reindex_equiv]
      exact hqr
    change ‖(F x)ᴴ - reindex e e (V x)‖ ≤ _
    calc
      _ = ‖((F x)ᴴ - (reindex e e L)ᴴ) + ((reindex e e L)ᴴ - reindex e e (V x))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith

end QRFromWords

open ArctanCircuit

/-- Add one atom for each input bit, retaining its interpretation in the
original control word. Repeated atoms can reuse existing references. -/
def qrInputControls {α : Type} [Hashable α] [DecidableEq α] :
    {g : AIG α} → {n : ℕ} → (vars : Fin n → α) →
      Built g n (fun h ↦ ∀ i, Bit h (fun x ↦ x (vars i)))
  | g, 0, _ => ⟨g, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, fun i ↦ i.elim0⟩
  | g, n + 1, vars => by
    let a := g.mkAtomCached (vars 0)
    have hprefix : AIG.IsPrefix g.decls a.aig.decls :=
      AIG.LawfulOperator.isPrefix_aig (f := AIG.mkAtomCached) g (vars 0)
    have hsize : a.aig.decls.size ≤ g.decls.size + 1 := by
      dsimp only [a, AIG.mkAtomCached]
      split <;> simp
    let first : Built g 1 (fun h ↦ Bit h (fun x ↦ x (vars 0))) :=
      ⟨a.aig, hprefix, hsize, ⟨a.ref, fun _ ↦ AIG.denote_mkAtomCached⟩⟩
    exact (first.bind fun {h} _ b ↦
      (qrInputControls (g := h) (fun i : Fin n ↦ vars i.succ)).map fun hp tail ↦
        (Fin.cases (b.cast hp) tail : ∀ i, Bit _ (fun x ↦ x (vars i)))) |>.enlarge (by omega)

/-- The target-first site coordinates and the control-first chain
coordinates describe the same basis of the controlled operator. -/
def controlTargetBasisEquiv (n t : ℕ) : (Fin t ⊕ Fin n → Bool) ≃ (Fin (n + t) → Fin 2) where
  toFun x := controlTargetConfiguration (fun i ↦ x (.inr i)) (fun j ↦ x (.inl j))
  invFun x := Sum.elim (fun j ↦ finTwoEquiv (x (Fin.natAdd n j)))
    (fun i ↦ finTwoEquiv (x (Fin.castAdd t i)))
  left_inv x := by
    funext j
    rcases j with i | i
    · simp [controlTargetConfiguration]
    · simp [controlTargetConfiguration]
  right_inv x := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [controlTargetConfiguration]
    · simp [controlTargetConfiguration]

/-- The submatrix at fixed control bits is the indicated target block. -/
theorem submatrix_controlTargetBasisEquiv {n t : ℕ}
    (V : (Fin n → Bool) → Matrix (Fin t → Bool) (Fin t → Bool) ℂ) (x : Fin n → Bool) :
    let e := controlTargetBasisEquiv n t
    (reindex e e (targetByControlWord V)).submatrix
      (controlTargetConfiguration (t := t) x) (controlTargetConfiguration (t := t) x) = V x := by
  intro e
  have he (y : Fin t → Bool) : e.symm (controlTargetConfiguration x y) = Sum.elim y x := by
    change e.symm (e (Sum.elim y x)) = Sum.elim y x
    exact e.symm_apply_apply _
  ext i j
  simp only [submatrix_apply, reindex_apply, he, targetByControlWord_apply,
    Sum.elim_inr, Sum.elim_inl, ite_true]

/-- Normalize the Choi coefficient tensor in the control-first chain
coordinates, retaining the bond bound and contraction property. -/
private theorem exists_controlled_contractive_coeff {N D : ℕ} (hN : 0 < N)
    (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (hU : U ∈ unitaryGroup (Fin N → Fin 2) ℂ)
    (A : OBCChainTensor 4 D N) (hA : A.coeff = operatorCoefficientTensor U) :
    ∃ B : OBCChainTensor 4 D N,
      B.coeff = (choiScale N)⁻¹ • operatorCoefficientTensor U ∧ ∀ i j, ‖B.tensor i j‖ ≤ 1 := by
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨B, hB, _, hBi⟩ := exists_contractive_normalized_operator_coeff
      (by decide : 0 < 2) U hU A hA
    exact ⟨B, hB, hBi⟩

/-- The arithmetic workspace bound at the chosen dyadic accuracy. -/
def controlledTargetAuxBound (n t D k : ℕ) : ℕ :=
  let q := 2 ^ t
  let P := qrChoiPrecision q k
  let w := choiWordWidth (n + t) D q P
  let p := choiFractionBits (n + t) D q P - 6
  n + 1 + q ^ 2 * ((n + t) * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)) +
    qrSweepAngleNodeBound q p w

/-- Gate bound including the common evaluation and its reversal. -/
def controlledTargetGateBound (n t D k : ℕ) : ℕ :=
  let q := 2 ^ t
  let p := choiFractionBits (n + t) D q (qrChoiPrecision q k) - 6
  (2 * q * q + 1) * qrStageGateBound t p + 49152 * controlledTargetAuxBound n t D k

/-- An open-boundary matrix product representation of a controlled
unitary yields a circuit at every dyadic accuracy. The approximation
retains the unchanged control register, and the complete arithmetic
workspace is restored to zero. -/
theorem controlledTarget_approximation_dyadic {n t D : ℕ} (ht : 0 < t)
    (V : (Fin n → Bool) → Matrix (Fin t → Bool) (Fin t → Bool) ℂ)
    (hV : ∀ x, V x ∈ unitaryGroup (Fin t → Bool) ℂ)
    (A : OBCChainTensor 4 D (n + t))
    (hA : A.coeff = operatorCoefficientTensor
      (reindex (controlTargetBasisEquiv n t) (controlTargetBasisEquiv n t) (targetByControlWord V)))
    (k : ℕ) :
    ∃ (g : AIG (Fin n)) (U : Matrix (AIGSites (Fin t) g → Bool) (AIGSites (Fin t) g → Bool) ℂ)
      (Z : (Fin n → Bool) → Matrix (Fin t → Bool) (Fin t → Bool) ℂ),
      g.decls.size ≤ controlledTargetAuxBound n t D k ∧
      IsGateProduct (Geometry.sitesAndPairs (AIGSites (Fin t) g) 1 1)
        (controlledTargetGateBound n t D k) U ∧
      IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := Fin t) g))
        U (targetByControlWord Z) ∧
      ‖targetByControlWord Z - targetByControlWord V‖ ≤ (2 ^ k : ℝ)⁻¹ := by
  let q := Fintype.card (Fin t → Bool)
  have hqeq : q = 2 ^ t := by simp [q]
  have hq : 0 < q := Fintype.card_pos
  let e : Fin q ≃ (Fin t → Bool) := (Fintype.equivFin (Fin t → Bool)).symm
  let N := n + t
  let Q := qrChoiPrecision q k
  let R := qrStagePrecision q k
  let f := choiFractionBits N D q Q
  let w := choiWordWidth N D q Q
  let p := f - 6
  let δ : ℝ := (2 ^ Q : ℝ)⁻¹
  let u : ℝ := (2 ^ qrInputBits q R : ℝ)⁻¹
  let a : Fin q := ⟨q - 1, by omega⟩
  have ha : a.val + 1 = q := by dsimp [a]; omega
  let b := controlTargetBasisEquiv n t
  let U₀ := reindex b b (targetByControlWord V)
  have hU₀ : U₀ ∈ unitaryGroup _ ℂ :=
    reindex_mem_unitaryGroup b _ (targetByControlWord_mem_unitaryGroup V hV)
  obtain ⟨B, hB, hletter⟩ := exists_controlled_contractive_coeff (by omega : 0 < n + t) U₀ hU₀ A hA
  let input := qrInputControls (g := AIG.empty) (id : Fin n → Fin n)
  let control (i : Fin n) := (input.output i).ref
  let row (x : Fin n → Bool) (i : Fin q) := controlTargetConfiguration x (e i)
  let lo (i j : Fin q) := controlTargetPairLetter (n := n) false (e i) (e j)
  let hi (i j : Fin q) := controlTargetPairLetter (n := n) true (e i) (e j)
  let words := selectedChoiBlock (w := w) B f (controlTargetSignal control) lo hi
  let v (i j : Fin q) (x : Fin n → Bool) := ComplexWord.rescaleChoi f N
    (B.roundedCoefficient (selectedChoiWord (controlTargetSignal control) (lo i j) (hi i j) x) w f)
  have hrow (x : Fin n → Bool) : Function.Injective (row x) :=
    (controlTargetConfiguration_injective x).comp e.injective
  have hcontrol (x : Fin n → Bool) (i : Fin n) : ⟦input.graph, control i, x⟧ = x i :=
    (input.output i).correct x
  have hselect (x : Fin n → Bool) (i j : Fin q) (k : Fin N) :
      selectedChoiWord (controlTargetSignal control) (lo i j) (hi i j) x k.val =
        finProdFinEquiv (row x i k, row x j k) := by
    simpa only [lo, hi, row, hcontrol] using selectedChoiWord_controlTarget control (e i) (e j) x k
  let V' (x : Fin n → Bool) := reindex e.symm e.symm (V x)
  have hV' (x) : V' x ∈ unitaryGroup (Fin q) ℂ := reindex_mem_unitaryGroup e.symm _ (hV x)
  have hrowV (x) : U₀.submatrix (row x) (row x) = V' x := by
    have hx := congrArg (reindex e.symm e.symm) (submatrix_controlTargetBasisEquiv V x)
    exact hx
  obtain ⟨hp, hw, hidx, hδ, hδ', hu, hprec, hround, hE, htotal⟩ :=
    qrSynthesis_precision N D q k hq
  have hwordError (x : Fin n → Bool) :
      ‖(Matrix.of fun i j ↦ (v i j x).decode (p + 6)) - V' x‖ ≤ δ := by
    rw [show p + 6 = f from hp, ← hrowV]
    have he : (Matrix.of fun i j ↦ (v i j x).decode f) =
        Matrix.of (fun i j ↦ (roundedOperatorBlock B (row x) (row x) w f i j).decode f) := by
      ext i j
      simp only [Matrix.of_apply]
      have hword := B.roundedCoefficient_congr
        (selectedChoiWord (controlTargetSignal control) (lo i j) (hi i j) x)
        (pairedQubitWord (row x i) (row x j))
        (fun k ↦ by simpa only [pairedQubitWord, dite_eq_left k.isLt] using hselect x i j k) w f
      unfold v roundedOperatorBlock
      rw [hword]
      rfl
    rw [he]
    have hD : 1 ≤ D := B.left_dim ▸ B.bondDim_le 0
    obtain ⟨hf, hletterRange, hwidth, hscale, hδN, hsmall, hfinal⟩ :=
      choiPrecision_correct N D q Q hD hq
    refine (norm_decode_roundedOperatorBlock_sub_le U₀ (CStarRing.norm_of_mem_unitary hU₀).le
      B hletter hB (row x) (row x) (hrow x) (hrow x) w f hf hletterRange
      hwidth hscale hδN hsmall).trans ?_
    rw [Fintype.card_fin]
    exact hfinal
  have hwidth : 2 * (p + 6) + 5 < w := by rwa [show p + 6 = f from hp]
  let calibrated := qrSweepAngleCircuit p (by omega : 2 * p + 15 ≤ w) words.output a
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hp' : p + 6 = f := hp
  obtain ⟨U, Z, hgate, hclean, herr⟩ :=
    qrSynthesis_from_words e a ha p words.output V' hV' hδ hδ' hu hwordError hwidth hidx
      (by rw [hp']; exact hprec) (by rw [hp']; exact hround) hE
  have hinput : input.graph.decls.size ≤ n + 1 :=
    input.size_le.trans_eq (by simp [AIG.empty, Nat.add_comm])
  have hwordsSize : words.graph.decls.size ≤ input.graph.decls.size + q ^ 2 *
      (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)) := by
    simpa only [Fintype.card_fin] using words.size_le
  have hsum : words.graph.decls.size + qrSweepAngleNodeBound q p w ≤
      controlledTargetAuxBound n t D k := by
    unfold controlledTargetAuxBound
    rw [← hqeq]
    exact Nat.add_le_add_right (hwordsSize.trans (Nat.add_le_add_right hinput _)) _
  refine ⟨calibrated.graph, U, Z, calibrated.size_le.trans hsum, hgate.mono ?_, hclean, ?_⟩
  · unfold controlledTargetGateBound
    rw [← hqeq]
    simp only [Fintype.card_fin]
    gcongr
  · have hreindex (x : Fin n → Bool) : reindex e e (V' x) = V x := by simp [V']
    simpa only [hreindex] using herr.trans htotal

/-- A polynomial upper bound for the fractional precision, using
`log₂ m ≤ m` to remove the logarithms from the counting expressions. -/
def controlledTargetFractionPolynomial (N D q k : ℕ) : ℕ :=
  (N + 1) + (q * q * (2 + 24 * q + 1) + (16 * q + 1) + qrStagePrecision q k +
    (q * (2 + 64 * q) + 1) + 6 + (k + 3 + (4 * q + 2) * (q + 1))) +
    16 * (N + 1) * (D + 1) * (q + 1) + 1

private theorem qrColumnNodeBound_mono {q q' f f' w w' : ℕ} (hq : q ≤ q') (hf : f ≤ f')
    (hw : w ≤ w') : qrColumnNodeBound q f w ≤ qrColumnNodeBound q' f' w' := by
  unfold qrColumnNodeBound
  gcongr

private theorem qrSweepAngleNodeBound_mono {q q' f f' w w' : ℕ} (hq : q ≤ q') (hf : f ≤ f')
    (hw : w ≤ w') : qrSweepAngleNodeBound q f w ≤ qrSweepAngleNodeBound q' f' w' := by
  have hc := qrColumnNodeBound_mono hq (Nat.add_le_add_right hf 6) hw
  have hg : qrGivensAngleNodeBound f ≤ qrGivensAngleNodeBound f' := by
    simp only [qrGivensAngleNodeBound]
    gcongr
  have hp : qrPhaseNodeBound f w ≤ qrPhaseNodeBound f' w' := by
    simp only [qrPhaseNodeBound]
    gcongr
  unfold qrSweepAngleNodeBound
  gcongr

private theorem controlledTargetFractionPolynomial_mono (N D k : ℕ) {q q' : ℕ} (hq : q ≤ q') :
    controlledTargetFractionPolynomial N D q k ≤ controlledTargetFractionPolynomial N D q' k := by
  have hs : qrStagePrecision q k ≤ qrStagePrecision q' k := by
    unfold qrStagePrecision
    gcongr
  unfold controlledTargetFractionPolynomial
  gcongr

/-- A polynomial bound for all scratch sites. -/
def controlledTargetAuxPolynomial (N D q k : ℕ) : ℕ :=
  let f := controlledTargetFractionPolynomial N D q k
  let w := 2 * f + (N + 1) + D + 7
  N + 1 + q ^ 2 * (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)) +
    qrSweepAngleNodeBound q f w

/-- A polynomial gate bound in the length, bond bound, target dimension,
and number of requested bits of accuracy. -/
def controlledTargetGatePolynomial (N D q k : ℕ) : ℕ :=
  let f := controlledTargetFractionPolynomial N D q k
  (2 * q * q + 1) * ((9 * (2 * f + 15)) * (6 * (4 * q) ^ 4)) +
    49152 * controlledTargetAuxPolynomial N D q k

private theorem controlledTargetAuxPolynomial_mono (N D k : ℕ) {q q' : ℕ} (hq : q ≤ q') :
    controlledTargetAuxPolynomial N D q k ≤ controlledTargetAuxPolynomial N D q' k := by
  have hf := controlledTargetFractionPolynomial_mono N D k hq
  have hw := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 hf) (N + 1)) D) 7
  have hs := qrSweepAngleNodeBound_mono hq hf hw
  simp only [controlledTargetAuxPolynomial]
  gcongr

private theorem controlledTargetGatePolynomial_mono (N D k : ℕ) {q q' : ℕ} (hq : q ≤ q') :
    controlledTargetGatePolynomial N D q k ≤ controlledTargetGatePolynomial N D q' k := by
  have hf := controlledTargetFractionPolynomial_mono N D k hq
  have ha := controlledTargetAuxPolynomial_mono N D k hq
  simp only [controlledTargetGatePolynomial]
  gcongr

/-- The arithmetic and target gate counts are bounded by polynomials
in the parameters of the controlled approximation proposition. -/
theorem controlledTarget_resourceBounds (n t D k : ℕ) :
    controlledTargetAuxBound n t D k ≤ controlledTargetAuxPolynomial (n + t) D (2 ^ t) k ∧
      controlledTargetGateBound n t D k ≤ controlledTargetGatePolynomial (n + t) D (2 ^ t) k := by
  let q := 2 ^ t
  let N := n + t
  let f := choiFractionBits N D q (qrChoiPrecision q k)
  let w := choiWordWidth N D q (qrChoiPrecision q k)
  let p := f - 6
  let F := controlledTargetFractionPolynomial N D q k
  let W := 2 * F + (N + 1) + D + 7
  have hQ : qrChoiPrecision q k ≤
      q * q * (2 + 24 * q + 1) + (16 * q + 1) + qrStagePrecision q k +
        (q * (2 + 64 * q) + 1) + 6 + (k + 3 + (4 * q + 2) * (q + 1)) := by
    unfold qrChoiPrecision
    apply max_le
    · unfold qrFractionBits qrInputBits
      refine (Nat.le_add_right _ _).trans' ?_
      gcongr <;> apply Nat.log2_le_self
    · exact Nat.le_add_left _ _
  have hn : (N + 1) / 2 ≤ N + 1 := Nat.div_le_self _ _
  have hf : f ≤ F := by
    unfold f F choiFractionBits controlledTargetFractionPolynomial
    gcongr
    exact Nat.log2_le_self _
  have hw : w ≤ W := by
    unfold w W choiWordWidth
    gcongr
    exact Nat.log2_le_self _
  have hp : p ≤ F := (Nat.sub_le f 6).trans hf
  have hnN : n ≤ N := Nat.le_add_right n t
  have haux : controlledTargetAuxBound n t D k ≤ controlledTargetAuxPolynomial N D q k := by
    change n + 1 + q ^ 2 * (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)) +
      qrSweepAngleNodeBound q p w ≤ N + 1 +
      q ^ 2 * (N * D ^ 2 * (60 * W ^ 2 + 78 * W) + (30 * W ^ 2 + 6 * W)) +
      qrSweepAngleNodeBound q F W
    have hs : qrSweepAngleNodeBound q p w ≤ qrSweepAngleNodeBound q F W :=
      qrSweepAngleNodeBound_mono le_rfl hp hw
    gcongr
  refine ⟨haux, ?_⟩
  change (2 * q * q + 1) * qrStageGateBound t p + 49152 * controlledTargetAuxBound n t D k ≤
    controlledTargetGatePolynomial N D q k
  unfold controlledTargetGatePolynomial qrStageGateBound
  rw [pow_add (2 : ℕ) t 2, show (2 : ℕ) ^ 2 = 4 by decide,
    ← show q = 2 ^ t by rfl, Nat.mul_comm q 4]
  dsimp only
  gcongr

/-- A logarithmic target size can be absorbed into the polynomial
dependence on the total length, for any fixed natural exponent. -/
theorem controlledTarget_logarithmic_resources (N D t m k : ℕ) (hN : 0 < N)
    (ht : (t : ℝ) ≤ (m : ℝ) * (Real.log N / Real.log 2)) :
    controlledTargetAuxPolynomial N D (2 ^ t) k ≤ controlledTargetAuxPolynomial N D (N ^ m) k ∧
      controlledTargetGatePolynomial N D (2 ^ t) k ≤
        controlledTargetGatePolynomial N D (N ^ m) k := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (2 : ℝ) ^ t ≤ (N : ℝ) ^ m := by
    apply (Real.log_le_log_iff (by positivity) (pow_pos hc _)).mp
    rw [Real.log_pow, Real.log_pow]
    exact (le_div_iff₀ hlog).mp (by simpa only [mul_div_assoc] using ht)
  have hq : 2 ^ t ≤ N ^ m := by exact_mod_cast hpow
  exact ⟨controlledTargetAuxPolynomial_mono N D k hq, controlledTargetGatePolynomial_mono N D k hq⟩

/-- An accuracy exponent obtained by rounding up the logarithm in base two. -/
noncomputable def controlledTargetAccuracy (ε : ℝ) : ℕ :=
  ⌈Real.log ε⁻¹ / Real.log 2⌉₊

/-- The dyadic tolerance at the rounded exponent fits the requested error. -/
theorem controlledTargetAccuracy_correct {ε : ℝ} (hε : 0 < ε) :
    (2 ^ controlledTargetAccuracy ε : ℝ)⁻¹ ≤ ε := by
  let k := controlledTargetAccuracy ε
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : Real.log ε⁻¹ ≤ (k : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  rw [← Real.log_pow] at hk
  have hκ : ε⁻¹ ≤ (2 ^ k : ℝ) :=
    (Real.log_le_log_iff (inv_pos.mpr hε) (by positivity)).mp hk
  simpa only [inv_inv, k] using inv_anti₀ (inv_pos.mpr hε) hκ

/-- A controlled unitary with an open-boundary matrix product
representation has polynomial-size approximating circuits on the
target, control and scratch sites. The scratch sites start and end
at zero, and the approximation holds in operator norm for arbitrary
input superpositions.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem controlledTarget_approximation {n t D : ℕ} (ht : 0 < t)
    (V : (Fin n → Bool) → Matrix (Fin t → Bool) (Fin t → Bool) ℂ)
    (hV : ∀ x, V x ∈ unitaryGroup (Fin t → Bool) ℂ)
    (A : OBCChainTensor 4 D (n + t))
    (hA : A.coeff = operatorCoefficientTensor
      (reindex (controlTargetBasisEquiv n t) (controlTargetBasisEquiv n t) (targetByControlWord V)))
    {ε : ℝ} (hε : 0 < ε) :
    let k := controlledTargetAccuracy ε
    ∃ (g : AIG (Fin n)) (U : Matrix (AIGSites (Fin t) g → Bool) (AIGSites (Fin t) g → Bool) ℂ)
      (Z : (Fin n → Bool) → Matrix (Fin t → Bool) (Fin t → Bool) ℂ),
      g.decls.size ≤ controlledTargetAuxPolynomial (n + t) D (2 ^ t) k ∧
      IsGateProduct (Geometry.sitesAndPairs (AIGSites (Fin t) g) 1 1)
        (controlledTargetGatePolynomial (n + t) D (2 ^ t) k) U ∧
      IsCleanImplementation (basisInclusion (zeroAIGScratchEmbedding (T := Fin t) g))
        U (targetByControlWord Z) ∧
      ‖targetByControlWord Z - targetByControlWord V‖ ≤ ε := by
  intro k
  obtain ⟨g, U, Z, haux, hgate, hclean, herr⟩ :=
    controlledTarget_approximation_dyadic ht V hV A hA k
  obtain ⟨haux', hgate'⟩ := controlledTarget_resourceBounds n t D k
  exact ⟨g, U, Z, haux.trans haux', hgate.mono hgate', hclean,
    herr.trans (controlledTargetAccuracy_correct hε)⟩

end MPUCircuit
