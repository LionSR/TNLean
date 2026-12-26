/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetChoiPrecision

/-!
# Boolean evaluation of Choi coefficients and target blocks

Each physical letter is selected between two fixed values by an input
reference. The rounded entries of the selected matrices are read into
one graph, and the same graph performs the contraction and rescaling.
Repeating this construction for the entries of a target block gives a
uniform operator-norm approximation and an explicit node bound.

This realizes the Boolean evaluation of the Choi coefficients in
Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix Std.Internal.Sat
open scoped Std.Internal.Sat.AIG Matrix.Norms.L2Operator

namespace MPUCircuit.ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α] {aig : AIG α} {w : ℕ}

/-- A word of paired physical letters is selected sitewise by Boolean
references. Taking the two choices equal fixes the letter at a target site. -/
def selectedChoiWord (signal : ℕ → AIG.Ref aig) (lo hi : ℕ → Fin 4) (a : α → Bool) (k : ℕ) :
    Fin 4 := if ⟦aig, signal k, a⟧ then hi k else lo k

/-- Choose all rounded letter coefficients in one graph. At most `N * D²`
entries are read and each costs at most `6 * w` conjunction nodes. -/
noncomputable def selectedChoiLetters {D N : ℕ} (B : OBCChainTensor 4 D N) (f : ℕ)
    (signal : ℕ → AIG.Ref aig) (lo hi : ℕ → Fin 4) :
    Built aig (N * D ^ 2 * (6 * w)) (fun g ↦ ∀ k i j, ComplexWordRef g
      (fun a ↦ ComplexWord.quantize w f
        (B.forwardLetter k (selectedChoiWord signal lo hi a k) i j))) := by
  let ι := Σ k : Fin N, Fin (B.bondDimNat (k.val + 1)) × Fin (B.bondDimNat k.val)
  let e := Fintype.equivFin ι
  let z (x : ι) (s : Fin 4) : ComplexWord w :=
    ComplexWord.quantize w f (B.forwardLetter x.1.val s x.2.1 x.2.2)
  let v (i : Fin (Fintype.card ι)) (a : α → Bool) :=
    let x := e.symm i
    z x (selectedChoiWord signal lo hi a x.1.val)
  let out : Built aig (Fintype.card ι * (6 * w)) (fun g ↦ ∀ i, ComplexWordRef g (v i)) :=
    makeComplexWordFamily fun i g h ↦ by
      let x := e.symm i
      let l := z x (lo x.1.val)
      let r := z x (hi x.1.val)
      let flag : Bit aig (fun a ↦ ⟦aig, signal x.1.val, a⟧) := ⟨signal x.1.val, fun _ ↦ rfl⟩
      have next := complexSelect (flag.cast h)
        ⟨constant g r.1, constant g r.2⟩ ⟨constant g l.1, constant g l.2⟩
      change Built g (6 * w) (fun g' ↦ ComplexWordRef g' (fun a ↦
        z x (if ⟦aig, signal x.1.val, a⟧ then hi x.1.val else lo x.1.val)))
      simpa only [apply_ite] using next
  have hcard : Fintype.card ι ≤ N * D ^ 2 := by
    simp only [ι, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ ∑ _ : Fin N, D ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        exact (Nat.mul_le_mul (B.bondDimNat_le k.isLt) (B.bondDimNat_le k.isLt.le)).trans_eq
          (pow_two D).symm
      _ = _ := by simp
  refine (out.map fun _ r k i j ↦ ?_).enlarge (Nat.mul_le_mul_right _ hcard)
  by_cases hk : k < N
  · let x : ι := ⟨⟨k, hk⟩, i, j⟩
    have hv : v (e x) = (fun a ↦
        ComplexWord.quantize w f (B.forwardLetter k (selectedChoiWord signal lo hi a k) i j)) := by
      funext a
      unfold v
      rw [e.symm_apply_apply]
    exact hv ▸ r (e x)
  · let c := ComplexWord.quantize w f (0 : ℂ)
    simpa only [OBCChainTensor.forwardLetter, dite_eq_right hk, Matrix.zero_apply] using
      (⟨constant _ c.1, constant _ c.2⟩ : ComplexWordRef _ (fun _ ↦ c))

/-- Compute and rescale a Choi coefficient directly from sitewise input bits.
Letter selection, contraction, and rescaling extend the same graph with at
most `N * D² * (60w² + 78w) + 30w² + 6w` new nodes. -/
noncomputable def selectedChoiCoefficient {D N : ℕ} (B : OBCChainTensor 4 D N) (f : ℕ)
    (signal : ℕ → AIG.Ref aig) (lo hi : ℕ → Fin 4) :
    Built aig (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w))
      (fun g ↦ ComplexWordRef g (fun a ↦ ComplexWord.rescaleChoi f N
        (B.roundedCoefficient (selectedChoiWord signal lo hi a) w f))) :=
  ((selectedChoiLetters B f signal lo hi).bind fun _ r ↦
    roundedChoiCoefficient B f (selectedChoiWord signal lo hi) r).enlarge (by ring_nf; omega)

/-- Compute every entry of a target block in the same graph. The original
control references remain available as each entry is computed. -/
noncomputable def selectedChoiBlock {D N : ℕ} {ρ : Type} [Fintype ρ]
    (B : OBCChainTensor 4 D N) (f : ℕ) (signal : ℕ → AIG.Ref aig) (lo hi : ρ → ρ → ℕ → Fin 4) :
    Built aig (Fintype.card ρ ^ 2 *
      (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)))
      (fun g ↦ ∀ i j, ComplexWordRef g (fun a ↦ ComplexWord.rescaleChoi f N
        (B.roundedCoefficient (selectedChoiWord signal (lo i j) (hi i j) a) w f))) := by
  let e := Fintype.equivFin (ρ × ρ)
  let v (k : Fin (Fintype.card (ρ × ρ))) (a : α → Bool) :=
    let x := e.symm k
    ComplexWord.rescaleChoi f N
      (B.roundedCoefficient (selectedChoiWord signal (lo x.1 x.2) (hi x.1 x.2) a) w f)
  let out : Built aig (Fintype.card (ρ × ρ) *
      (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)))
      (fun g ↦ ∀ k, ComplexWordRef g (v k)) :=
    makeComplexWordFamily fun k g h ↦ by
      let i := (e.symm k).1
      let j := (e.symm k).2
      let signal' (l : ℕ) := (signal l).cast h.size_le
      have hs : selectedChoiWord signal' (lo i j) (hi i j) =
          selectedChoiWord signal (lo i j) (hi i j) := by
        funext a l
        have he : ⟦g, signal' l, a⟧ = ⟦aig, signal l, a⟧ :=
          AIG.denote.eq_of_isPrefix ⟨aig, signal l⟩ g h
        simp only [selectedChoiWord, he]
      simpa only [v, hs] using selectedChoiCoefficient (w := w) B f signal' (lo i j) (hi i j)
  exact (out.map (fun _ r i j ↦ by
    have hv : v (e (i, j)) = (fun a ↦ ComplexWord.rescaleChoi f N
        (B.roundedCoefficient (selectedChoiWord signal (lo i j) (hi i j) a) w f)) := by
      funext a
      unfold v
      rw [e.symm_apply_apply]
    exact hv ▸ r (e (i, j)))).enlarge (by simp only [Fintype.card_prod, pow_two, le_refl])

/-- At the prescribed precision, all evaluated matrix entries of the target
block form a matrix within `2⁻ᵖ` of the selected operator block. The bound is
uniform in the assignments of the original control bits. -/
theorem selectedChoiBlock_error {N D : ℕ} {ρ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (hU : ‖U‖ ≤ 1)
    (B : OBCChainTensor 4 D N) (hB : ∀ i j, ‖B.tensor i j‖ ≤ 1)
    (hcoeff : B.coeff = (choiScale N)⁻¹ • operatorCoefficientTensor U)
    (signal : ℕ → AIG.Ref aig) (lo hi : ρ → ρ → ℕ → Fin 4)
    (row col : (α → Bool) → ρ → Fin N → Fin 2)
    (hrow : ∀ a, Function.Injective (row a)) (hcol : ∀ a, Function.Injective (col a))
    (hs : ∀ a i j (k : Fin N), selectedChoiWord signal (lo i j) (hi i j) a k.val =
      finProdFinEquiv (row a i k, col a j k)) (p : ℕ) :
    let q := Fintype.card ρ
    let f := choiFractionBits N D q p
    let w := choiWordWidth N D q p
    let out := selectedChoiBlock (w := w) B f signal lo hi
    out.graph.decls.size ≤ aig.decls.size + q ^ 2 *
      (N * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)) ∧
    ∀ a, ‖(Matrix.of fun i j ↦ ComplexWord.decode f (evalRefs (out.output i j).real.refs a,
        evalRefs (out.output i j).imag.refs a)) -
      U.submatrix (row a) (col a)‖ ≤ (2 ^ p : ℝ)⁻¹ := by
  intro q f w out
  refine ⟨out.size_le, fun a ↦ ?_⟩
  have he : (Matrix.of fun i j ↦ ComplexWord.decode f (evalRefs (out.output i j).real.refs a,
        evalRefs (out.output i j).imag.refs a)) =
      Matrix.of (fun i j ↦ (roundedOperatorBlock B (row a) (col a) w f i j).decode f) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [(out.output i j).evalRefs_eq]
    have hword := B.roundedCoefficient_congr
      (selectedChoiWord signal (lo i j) (hi i j) a) (pairedQubitWord (row a i) (col a j))
      (fun k ↦ by simpa only [pairedQubitWord, dite_eq_left k.isLt] using hs a i j k) w f
    rw [hword]
    rfl
  rw [he]
  have hD : 1 ≤ D := B.left_dim ▸ B.bondDim_le 0
  have hq : 1 ≤ q := Fintype.card_pos
  obtain ⟨hf, hletter, hwidth, hscale, hδN, hsmall, hfinal⟩ :=
    choiPrecision_correct N D q p hD hq
  exact (norm_decode_roundedOperatorBlock_sub_le U hU B hB hcoeff (row a) (col a)
    (hrow a) (hcol a) w f hf hletter hwidth hscale hδN hsmall).trans hfinal

/-- Write the control and target words as a qubit configuration on their
concatenation, with the control sites first. -/
def controlTargetConfiguration {n t : ℕ} (x : Fin n → Bool) (y : Fin t → Bool) :
    Fin (n + t) → Fin 2 :=
  Fin.addCases (fun k ↦ finTwoEquiv.symm (x k)) (fun k ↦ finTwoEquiv.symm (y k))

/-- For a fixed control word, the target configurations are distinct. -/
theorem controlTargetConfiguration_injective {n t : ℕ} (x : Fin n → Bool) :
    Function.Injective (controlTargetConfiguration (t := t) x) := by
  intro a b hab
  funext k
  apply finTwoEquiv.symm.injective
  have hk := congrFun hab (Fin.natAdd n k)
  simpa only [controlTargetConfiguration, Fin.addCases_right] using hk

/-- The measured letter chooses its control reference at a control site.
At a target site the reference is unused because the two choices agree. -/
def controlTargetSignal {n : ℕ} (control : Fin n → AIG.Ref aig) (k : ℕ) : AIG.Ref aig :=
  if hk : k < n then control ⟨k, hk⟩ else (constant aig (0 : BitVec 1)).refs.get 0 (by decide)

/-- Paired physical letters, with the given bit on both indices of each
control site and the fixed target letters on the target sites. -/
def controlTargetPairLetter {n t : ℕ} (z : Bool) (i j : Fin t → Bool) (k : ℕ) : Fin 4 :=
  if h : k < n + t then
    finProdFinEquiv (controlTargetConfiguration (fun _ : Fin n ↦ z) i ⟨k, h⟩,
      controlTargetConfiguration (fun _ : Fin n ↦ z) j ⟨k, h⟩)
  else 0

/-- The two choices of paired letters read the given control word in both
indices and fix the prescribed target indices. -/
theorem selectedChoiWord_controlTarget {n t : ℕ} (control : Fin n → AIG.Ref aig)
    (i j : Fin t → Bool) (x : α → Bool) (k : Fin (n + t)) :
    selectedChoiWord (controlTargetSignal control) (controlTargetPairLetter (n := n) false i j)
      (controlTargetPairLetter (n := n) true i j) x k.val =
      finProdFinEquiv
        (controlTargetConfiguration (fun l ↦ ⟦aig, control l, x⟧) i k,
         controlTargetConfiguration (fun l ↦ ⟦aig, control l, x⟧) j k) := by
  refine Fin.addCases ?_ ?_ k
  · intro l
    have hl (z : Bool) : controlTargetPairLetter (n := n) z i j l.val =
        finProdFinEquiv (finTwoEquiv.symm z, finTwoEquiv.symm z) := by
      rw [controlTargetPairLetter, dite_eq_left (show l.val < n + t by omega)]
      change finProdFinEquiv (controlTargetConfiguration (fun _ : Fin n ↦ z) i (l.castAdd t),
        controlTargetConfiguration (fun _ : Fin n ↦ z) j (l.castAdd t)) = _
      simp only [controlTargetConfiguration, Fin.addCases_left]
    simp only [selectedChoiWord, controlTargetSignal, Fin.val_castAdd, dite_eq_left l.isLt,
      hl, controlTargetConfiguration, Fin.addCases_left]
    cases ⟦aig, control l, x⟧ <;> rfl
  · intro l
    have hl (z : Bool) : controlTargetPairLetter (n := n) z i j (n + l.val) =
        finProdFinEquiv (finTwoEquiv.symm (i l), finTwoEquiv.symm (j l)) := by
      rw [controlTargetPairLetter, dite_eq_left (show n + l.val < n + t by omega)]
      change finProdFinEquiv (controlTargetConfiguration (fun _ : Fin n ↦ z) i (Fin.natAdd n l),
        controlTargetConfiguration (fun _ : Fin n ↦ z) j (Fin.natAdd n l)) = _
      simp only [controlTargetConfiguration, Fin.addCases_right]
    simp only [selectedChoiWord, Fin.val_natAdd, hl, controlTargetConfiguration,
      Fin.addCases_right, ite_self]

/-- The selected Choi entries of each controlled target block have uniform
operator-norm error and an explicit Boolean node count. The control
register is read on both physical indices. -/
theorem controlTargetChoiBlock_error {n t D : ℕ}
    (U : Matrix (Fin (n + t) → Fin 2) (Fin (n + t) → Fin 2) ℂ) (hU : ‖U‖ ≤ 1)
    (B : OBCChainTensor 4 D (n + t)) (hB : ∀ i j, ‖B.tensor i j‖ ≤ 1)
    (hcoeff : B.coeff = (choiScale (n + t))⁻¹ • operatorCoefficientTensor U)
    (control : Fin n → AIG.Ref aig) (p : ℕ) :
    let q := Fintype.card (Fin t → Bool)
    let f := choiFractionBits (n + t) D q p
    let w := choiWordWidth (n + t) D q p
    let out := selectedChoiBlock (w := w) B f (controlTargetSignal control)
      (controlTargetPairLetter (n := n) false) (controlTargetPairLetter (n := n) true)
    out.graph.decls.size ≤ aig.decls.size + q ^ 2 *
      ((n + t) * D ^ 2 * (60 * w ^ 2 + 78 * w) + (30 * w ^ 2 + 6 * w)) ∧
    ∀ x : α → Bool,
      let c := controlTargetConfiguration (t := t) (fun k ↦ ⟦aig, control k, x⟧)
      ‖(Matrix.of fun i j ↦ ComplexWord.decode f (evalRefs (out.output i j).real.refs x,
        evalRefs (out.output i j).imag.refs x)) - U.submatrix c c‖ ≤ (2 ^ p : ℝ)⁻¹ := by
  let row (x : α → Bool) := controlTargetConfiguration (t := t) (fun k ↦ ⟦aig, control k, x⟧)
  exact selectedChoiBlock_error U hU B hB hcoeff (controlTargetSignal control)
    (controlTargetPairLetter (n := n) false) (controlTargetPairLetter (n := n) true) row row
    (fun x ↦ controlTargetConfiguration_injective (fun k ↦ ⟦aig, control k, x⟧))
    (fun x ↦ controlTargetConfiguration_injective (fun k ↦ ⟦aig, control k, x⟧))
    (fun x i j k ↦ selectedChoiWord_controlTarget control i j x k) p

end MPUCircuit.ArctanCircuit
