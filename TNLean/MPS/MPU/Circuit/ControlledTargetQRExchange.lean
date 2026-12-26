/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Swap
public import TNLean.MPS.MPU.Circuit.ControlledTargetAIGSelection
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRPivot
import TNLean.MPS.MPU.Circuit.ControlledTargetPivots
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Pivot exchanges for rounded QR

A computed index enables exactly one row exchange. Its equality
references select the same transposition in the fixed-point matrix
and on the physical target. The exchange preserves operator-norm
error, and the residual-column estimate controls the pivot it places
in the designated row.

This realizes the pivot exchange in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- Exchange two rows without changing any entries. This applies to both
complex matrices and matrices of complex words. -/
def rowExchange {ρ κ R : Type*} [DecidableEq ρ] (p q : ρ) (M : Matrix ρ κ R) : Matrix ρ κ R :=
  M.submatrix (Equiv.swap p q) id

/-- Reading a row exchange as matrix multiplication gives the swap matrix on the left. -/
theorem rowExchange_eq_swap_mul {ρ κ R : Type*} [DecidableEq ρ] [Fintype ρ] [Semiring R]
    (p q : ρ) (M : Matrix ρ κ R) : rowExchange p q M = Matrix.swap R p q * M := by
  ext i j
  change M (Equiv.swap p q i) j = _
  by_cases hp : i = p
  · subst i
    rw [Equiv.swap_apply_left, Matrix.swap_mul_apply_left]
  by_cases hq : i = q
  · subst i
    rw [Equiv.swap_apply_right, Matrix.swap_mul_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hp hq, Matrix.swap_mul_of_ne hp hq]

/-- A fixed exchange of rows of two matrices preserves their difference in operator norm. -/
theorem norm_rowExchange_sub {ρ : Type*} [DecidableEq ρ] [Fintype ρ] (p q : ρ)
    (M A : Matrix ρ ρ ℂ) : ‖rowExchange p q M - rowExchange p q A‖ = ‖M - A‖ := by
  rw [rowExchange_eq_swap_mul, rowExchange_eq_swap_mul, ← Matrix.mul_sub]
  exact CStarRing.norm_mem_unitary_mul _ (Equiv.swap p q).permMatrix_mem_unitaryGroup

private theorem foldr_ite_skip {ι R : Type*} [DecidableEq ι] (l : List ι) (i : ι)
    (h : i ∉ l) (F : ι → R → R) (z : R) :
    l.foldr (fun j y ↦ if j = i then F j y else y) z = z := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldr_cons, ite_eq_right (fun he ↦ h.1 he.symm), ih h.2]

private theorem foldr_ite_single {ι R : Type*} [DecidableEq ι] (l : List ι) (i : ι)
    (hnd : l.Nodup) (hi : i ∈ l) (F : ι → R → R) (z : R) :
    l.foldr (fun j y ↦ if j = i then F j y else y) z = F i z := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : j = i
    · subst j
      rw [List.foldr_cons, ite_eq_left rfl, foldr_ite_skip l i hnd.1]
    · rw [List.foldr_cons, ite_eq_right h, ih hnd.2]
      exact (List.mem_cons.mp hi).resolve_left (fun he ↦ h he.symm)

/-- Apply the enabled exchanges, where all exchanges use the same pivot row. -/
def conditionalRowExchanges {ρ κ R : Type*} [DecidableEq ρ] {m : ℕ}
    (p : ρ) (e : Fin m → ρ) (b : Fin m → Bool) (l : List (Fin m)) (M : Matrix ρ κ R) :
    Matrix ρ κ R :=
  l.foldr (fun j X ↦ if b j then rowExchange p (e j) X else X) M

/-- If the flags specify one valid index exactly, the exchanges perform
precisely its transposition. -/
theorem conditionalRowExchanges_eq {ρ κ R : Type*} [DecidableEq ρ] {m : ℕ}
    (p : ρ) (e : Fin m → ρ) (b : Fin m → Bool) (i : Fin m) (hb : ∀ j, b j = decide (j = i))
    (M : Matrix ρ κ R) :
    conditionalRowExchanges p e b (List.finRange m) M = rowExchange p (e i) M := by
  simp only [conditionalRowExchanges, hb, decide_eq_true_eq]
  exact foldr_ite_single _ _ (List.nodup_finRange _) (List.mem_finRange _) _ _

/-- The selected largest computed entry puts an exact entry of comparable
size into the pivot row. The residual after subtracting previous columns
is supported on the candidate rows and agrees with the column there. -/
theorem norm_pivot_after_rowExchange_ge {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {m : ℕ}
    (A M : Matrix ρ ρ ℂ) (e : Fin m → ρ) (i : Fin m) (p k : ρ) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x : EuclideanSpace ℂ ρ, c * ‖x‖ ≤ ‖toEuclideanLin A x‖)
    {I : Set ρ} (hk : k ∉ I) {u : EuclideanSpace ℂ ρ}
    (hu : u ∈ Submodule.span ℂ ((fun j ↦ toEuclideanLin A (EuclideanSpace.single j 1)) '' I))
    (hu₀ : ∀ j, u (e j) = 0) (hzero : ∀ j ∉ Set.range e, A j k = u j)
    (hmax : ∀ j, ‖M (e j) k‖ ≤ ‖M (e i) k‖) :
    c / Real.sqrt (Fintype.card ρ) - 2 * ‖M - A‖ ≤ ‖rowExchange p (e i) A p k‖ := by
  let : Nonempty ρ := ⟨p⟩
  obtain ⟨j, hj⟩ := exists_column_residual_pivot_ge A hc.le hA hk hu
  change c / Real.sqrt (Fintype.card ρ) ≤
    ‖toEuclideanLin A (EuclideanSpace.single k 1) j - u j‖ at hj
  rw [toEuclideanLin_single_one_apply] at hj
  have hy : j ∈ Set.range e := by
    by_contra hn
    have hpos : 0 < c / Real.sqrt (Fintype.card ρ : ℝ) := by positivity
    simp [hzero j hn, not_le.mpr hpos] at hj
  obtain ⟨a, rfl⟩ := hy
  rw [hu₀ a, sub_zero] at hj
  have herr (r : ρ) : |‖M r k‖ - ‖A r k‖| ≤ ‖M - A‖ :=
    (abs_norm_sub_norm_le _ _).trans (norm_apply_le_l2_opNorm (M - A) r k)
  rw [rowExchange, Matrix.submatrix_apply, Equiv.swap_apply_left, id_eq]
  linarith [neg_le_of_abs_le (herr (e a)), le_of_abs_le (herr (e i)), hmax a]

end MPUCircuit

namespace MPUCircuit.ArctanCircuit

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

variable {α : Type} [Hashable α] [DecidableEq α] {aig : AIG α} {w : ℕ}

/-- Compare the selected index against each candidate index in one graph. -/
def indexEqualityFlags {aig : AIG α} {z : (α → Bool) → BitVec w} (r : Word aig z) :
    (m : ℕ) → Built aig (m * (4 * w)) (fun g ↦
      ∀ i : Fin m, Bit g (fun a ↦ z a == BitVec.ofNat w i.val))
  | 0 => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, fun i ↦ Fin.elim0 i⟩
  | m + 1 => by
    let out := (indexEqualityFlags r m).bind fun {g} h prev ↦
      (eqBit (r.cast h) (constant g (BitVec.ofNat w m))).map fun h' last ↦
        (Fin.lastCases last (fun i ↦ (prev i).cast h') : ∀ i : Fin (m + 1),
          Bit _ (fun a ↦ z a == BitVec.ofNat w i.val))
    exact out.enlarge (by simp only [Nat.add_mul, one_mul, le_refl])

/-- A valid index word enables just its own candidate. -/
theorem indexEqualityFlag_eq_decide {m : ℕ} (z : BitVec w) (i j : Fin m)
    (hi : z.toNat = i.val) (hm : m ≤ 2 ^ w) :
    (z == BitVec.ofNat w j.val) = decide (j = i) := by
  have hj : (BitVec.ofNat w j.val).toNat = j.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (j.isLt.trans_le hm)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply Fin.ext
    exact hj.symm.trans ((congrArg BitVec.toNat h.symm).trans hi)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hi, hj, h]

/-- Conditionally exchange two rows. Only the two changed rows need new
word selectors, and the remaining references are preserved. -/
noncomputable def conditionalRowExchangeCircuit {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    {d : (α → Bool) → Bool} (flag : Bit aig d) (p q : ρ) :
    Built aig (Fintype.card ρ * (12 * w)) (fun g ↦ ∀ i j,
      ComplexWordRef g (fun a ↦ if d a then v (Equiv.swap p q i) j a else v i j a)) := by
  let e := Fintype.equivFin (Fin 2 × ρ)
  let first (i : Fin 2) : ρ := if i = 0 then p else q
  let second (i : Fin 2) : ρ := if i = 0 then q else p
  let x (k : Fin (Fintype.card (Fin 2 × ρ))) (a : α → Bool) :=
    let (i, j) := e.symm k
    if d a then v (second i) j a else v (first i) j a
  let out : Built aig (Fintype.card (Fin 2 × ρ) * (6 * w))
      (fun g ↦ ∀ k, ComplexWordRef g (x k)) :=
    makeComplexWordFamily fun k _ h ↦
      let i := (e.symm k).1
      let j := (e.symm k).2
      complexSelect (flag.cast h) ((r (second i) j).cast h) ((r (first i) j).cast h)
  refine (out.map fun h z i j ↦ ?_).enlarge ?_
  · have hs (b : Fin 2) : x (e (b, j)) =
        (fun a ↦ if d a then v (second b) j a else v (first b) j a) := by
      funext a
      unfold x
      rw [e.symm_apply_apply]
    by_cases hp : i = p
    · have h0 := hs 0 ▸ z (e (0, j))
      simpa only [hp, Equiv.swap_apply_left, first, second, ite_eq_left rfl] using h0
    by_cases hq : i = q
    · have h1 := hs 1 ▸ z (e (1, j))
      simpa only [hq, Equiv.swap_apply_right, first, second,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using h1
    · simpa only [Equiv.swap_apply_of_ne_of_ne hp hq, ite_self] using (r i j).cast h
  · simp only [Fintype.card_prod, Fintype.card_fin]
    ring_nf
    exact le_rfl

/-- The row exchanges controlled by the bits `d`, one after another, as a circuit. -/
noncomputable def conditionalRowExchangesCircuit {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    {aig : AIG α} {m : ℕ} {d : Fin m → (α → Bool) → Bool} (b : ∀ i, Bit aig (d i))
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (p : ρ) (e : Fin m → ρ) : (l : List (Fin m)) →
    Built aig (l.length * (Fintype.card ρ * (12 * w))) (fun g ↦ ∀ i j, ComplexWordRef g
      (fun a ↦ conditionalRowExchanges p e (fun k ↦ d k a) l (Matrix.of fun i j ↦ v i j a) i j))
  | [] => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, r⟩
  | k :: l => by
    let out := (conditionalRowExchangesCircuit b r p e l).bind fun h u ↦
      conditionalRowExchangeCircuit u ((b k).cast h) p (e k)
    refine (out.map fun _ u i j ↦ ?_).enlarge ?_
    · have he (a : α → Bool) :
          conditionalRowExchanges p e (fun k ↦ d k a) (k :: l) (Matrix.of fun i j ↦ v i j a) i j =
          if d k a then conditionalRowExchanges p e (fun k ↦ d k a) l
            (Matrix.of fun i j ↦ v i j a) (Equiv.swap p (e k) i) j
          else conditionalRowExchanges p e (fun k ↦ d k a) l (Matrix.of fun i j ↦ v i j a) i j := by
        unfold conditionalRowExchanges
        rw [List.foldr_cons]
        split <;> rfl
      simpa only [he] using u i j
    · simp only [List.length_cons, Nat.add_mul, one_mul, le_refl]

/-- Exchange the selected row with the pivot row. The equality references
remain available for a physical swap on the same pair of target states. -/
noncomputable def indexedRowExchangeCircuit {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    {m : ℕ} {z : (α → Bool) → BitVec w} (chosen : Word aig z)
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (p : ρ) (e : Fin m → ρ) :
    Built aig (m * (4 * w) + m * (Fintype.card ρ * (12 * w))) (fun g ↦
      (∀ j : Fin m, Bit g (fun a ↦ z a == BitVec.ofNat w j.val)) ×
      (∀ i j, ComplexWordRef g (fun a ↦ conditionalRowExchanges p e
        (fun k ↦ z a == BitVec.ofNat w k.val) (List.finRange m)
          (Matrix.of fun i j ↦ v i j a) i j))) := by
  let out := (indexEqualityFlags chosen m).bind fun h b ↦
    (conditionalRowExchangesCircuit b (fun i j ↦ (r i j).cast h) p e (List.finRange m)).map
      fun h' u ↦ (fun j ↦ (b j).cast h', u)
  simpa only [List.length_finRange] using out

/-- Scan the active column entries, exchange the selected row with the
pivot row, and retain the selection flags for the physical operation. -/
noncomputable def pivotedRowExchangeCircuit {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (p k : ρ) (e : Fin (n + 1) → ρ) :
    let idx (a : α → Bool) := largestScoreWord n (fun j ↦ (v (e j) k a).modulusSqWord) |>.1
    Built aig ((n + 1) * (30 * w ^ 2 + 22 * w + Fintype.card ρ * (12 * w)) + n * (12 * w))
      (fun g ↦ (∀ j : Fin (n + 1), Bit g (fun a ↦ idx a == BitVec.ofNat w j.val)) ×
        (∀ i j, ComplexWordRef g (fun a ↦ conditionalRowExchanges p e
          (fun b ↦ idx a == BitVec.ofNat w b.val) (List.finRange (n + 1))
            (Matrix.of fun i j ↦ v i j a) i j))) := by
  intro idx
  let out := (largestModulusCircuit (fun j ↦ r (e j) k)).bind fun h best ↦
    indexedRowExchangeCircuit best.1 (fun i j ↦ (r i j).cast h) p e
  exact out.enlarge (by ring_nf; omega)

/-- The selected flags and the exchanged matrix refer to the same
largest-modulus entry, uniformly in the input assignment. -/
theorem pivotedRowExchangeCircuit_correct {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n f : ℕ}
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (p k : ρ) (e : Fin (n + 1) → ρ) (hV : ∀ a i, ‖(v (e i) k a).decode f‖ ≤ 2)
    (hw : 2 * f + 2 < w) (hm : n + 1 ≤ 2 ^ w) :
    let out := pivotedRowExchangeCircuit r p k e
    out.graph.decls.size ≤ aig.decls.size +
      ((n + 1) * (30 * w ^ 2 + 22 * w + Fintype.card ρ * (12 * w)) + n * (12 * w)) ∧
    ∀ a, ∃ i : Fin (n + 1), (∀ j, ‖(v (e j) k a).decode f‖ ≤ ‖(v (e i) k a).decode f‖) ∧
      (∀ j, ⟦out.graph, (out.output.1 j).ref, a⟧ = decide (j = i)) ∧
      ∀ p' q', (evalRefs (out.output.2 p' q').real.refs a,
        evalRefs (out.output.2 p' q').imag.refs a) =
          rowExchange p (e i) (Matrix.of fun j l ↦ v j l a) p' q' := by
  intro out
  refine ⟨out.size_le, fun a ↦ ?_⟩
  let idx := (largestScoreWord n (fun j ↦ (v (e j) k a).modulusSqWord)).1
  obtain ⟨i, hi, hmax⟩ := largestModulusWord_correct n (fun j ↦ v (e j) k a) (hV a) hw hm
  have hflag (j : Fin (n + 1)) : (idx == BitVec.ofNat w j.val) = decide (j = i) :=
    indexEqualityFlag_eq_decide idx i j hi hm
  refine ⟨i, hmax, fun j ↦ ((out.output.1 j).correct a).trans (hflag j), fun j l ↦ ?_⟩
  rw [(out.output.2 j l).evalRefs_eq, conditionalRowExchanges_eq p e _ i hflag]

end MPUCircuit.ArctanCircuit

namespace MPUCircuit

open ManyBody QuantumCircuit Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

variable {α T : Type} [Hashable α] [DecidableEq α] [Fintype α] [Fintype T] [DecidableEq T]

/-- The guarded target swap conditioned on one computed equality reference. -/
noncomputable def targetRowExchangeFromRef (aig : AIG α) (r : AIG.Ref aig) (p q : T → Bool)
    (c : α ⊕ Fin aig.decls.size → Bool) : Matrix (T → Bool) (T → Bool) ℂ :=
  if guardValue c [aigLiteral aig r true] then Matrix.swap ℂ p q else 1

/-- A list of equality references specifying exactly one candidate implements
its selected swap with the pivot. Graph evaluation is shared across all
swaps, and the scratch sites return to zero. -/
theorem isCleanImplementation_evaluatedRowExchange {m : ℕ} [Nonempty T] (aig : AIG α)
    (b : Fin m → AIG.Ref aig) (p : T → Bool) (e : Fin m → T → Bool)
    (chosen : (α → Bool) → Fin m)
    (hb : ∀ a j, ⟦aig, b j, a⟧ = decide (j = chosen a)) :
    let P := (liftAIGPerm (β := T) aig
      (fun x ↦ evaluateAIGPrefix aig x aig.decls.size (Nat.le_refl _))).permMatrix ℂ
    let W := ((List.finRange m).map fun j ↦
      targetByControlWord (targetRowExchangeFromRef aig (b j) p (e j))).prod
    IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      (m * (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4) + 49152 * aig.decls.size) (P * W * Pᴴ) ∧
    IsCleanImplementation
      (basisInclusion (zeroAIGScratchEmbedding (T := T) aig)) (P * W * Pᴴ)
      (targetByControlWord (fun a ↦ Matrix.swap ℂ p (e (chosen a)))) := by
  intro P W
  let V (j : Fin m) := targetRowExchangeFromRef aig (b j) p (e j)
  let c := 6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4
  have hcost (j : Fin m) : IsGateProduct (Geometry.sitesAndPairs (AIGSites T aig) 1 1)
      c (targetByControlWord (V j)) :=
    isGateProduct_targetByControlWord_guard [aigLiteral aig (b j) true]
      (Equiv.swap p (e j)).permMatrix_mem_unitaryGroup
  have hstage := isCleanImplementation_evaluatedAIG_sequence aig (List.finRange m) V
    (fun _ ↦ c) (fun j _ ↦ hcost j)
  have he (a : α → Bool) (j : Fin m) : V j (evaluatedAIGControl aig a) =
      if j = chosen a then Matrix.swap ℂ p (e j) else 1 := by
    have hl (v : Bool) : (v == true) = v := by cases v <;> rfl
    simp only [V, targetRowExchangeFromRef, guardValue, List.all_cons, List.all_nil,
      Bool.and_true, literalValue_aigLiteral, hl, hb, decide_eq_true_eq]
  have hprod (a : α → Bool) : ((List.finRange m).map fun j ↦ V j (evaluatedAIGControl aig a)).prod =
      Matrix.swap ℂ p (e (chosen a)) := by
    simp_rw [he]
    rw [List.prod_eq_foldr, List.foldr_map]
    simp only [ite_mul, one_mul]
    rw [foldr_ite_single _ _ (List.nodup_finRange _) (List.mem_finRange _), mul_one]
  have hall : (fun a ↦ ((List.finRange m).map fun j ↦ V j (evaluatedAIGControl aig a)).prod) =
      fun a ↦ Matrix.swap ℂ p (e (chosen a)) := funext hprod
  rw [hall] at hstage
  simpa only [List.map_const', List.length_finRange, List.sum_replicate_nat] using hstage

end MPUCircuit
