/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Symmetry.TimeReversal.PrintedBlockingContraction
import TNLean.MPS.MPU.Symmetry.TimeReversal.IntrinsicBlockingParity
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalBlockingParity
import TNLean.MPS.MPU.StandardForm.SuppliedTwoBlockStandardForm

/-!
# Half-word coordinates and the printed blocked half factors

Source: arXiv:1703.09188, StandardForm, lines 603--617, and the
arbitrary-blocking representatives, lines 1689--1698.

**Scope restriction (square supplied gates):** The supplied-form applications
start with both intermediate spaces equal to the original spin space.
Reduction from a general rectangular standard form is separate; see
`docs/paper-gaps/mpu_printed_blocking_square_scope.tex`. Applies to
`printedBlockedInputGate`, `printedBlockedOutputGate`,
`printedBlockedHalfLeft`, `printedBlockedHalfRight`,
`printedBlockedGates_isUnitaryBetween`, `printedBlockedOutputGate_apply`,
`TwoSiteStandardFormData.printedBlocked_output_contraction`,
`TwoSiteStandardFormData.printedBlocked_input_contraction`,
`TwoSiteStandardFormData.printedBlock`,
`TwoSiteStandardFormData.printedBlocking_trace_eq_intrinsic`,
`TwoSiteStandardFormData.printed_blocking_trace_parity`.

It also contains the following results.

* `MPOTensor.TwoSiteStandardFormData.printedBlocking_trace_eq_intrinsic`,
  `MPOTensor.TwoSiteStandardFormData.printed_blocking_trace_parity`: the trace of the actual printed
  arbitrary-blocking gates.
-/

open Matrix
open scoped BigOperators

namespace MPOTensor

section PrintedBlockingHalfFactors

/-- Concatenate two half words into the original ordered spins.
Source: arXiv:1703.09188, lines 1689--1698. -/
def printedHalfWordEquiv (d k : ℕ) :
    ((Fin k → Fin d) × (Fin k → Fin d)) ≃ (Fin (2 * k) → Fin d) :=
  (Fin.appendEquiv k k).trans
    (Equiv.arrowCongr (finCongr (by omega : k + k = 2 * k)) (Equiv.refl (Fin d)))

private theorem halfWord_left {d k : ℕ}
    (a b : Fin k → Fin d) (p : Fin k) :
    printedHalfWordEquiv d k (a, b) ⟨p.val, by have := p.isLt; omega⟩ = a p := by
  change Fin.append a b (Fin.castAdd k p) = _
  exact Fin.addCases_left p

private theorem halfWord_right {d k : ℕ}
    (a b : Fin k → Fin d) (p : Fin k) :
    printedHalfWordEquiv d k (a, b) ⟨k + p.val, by have := p.isLt; omega⟩ = b p := by
  change Fin.append a b (Fin.natAdd k p) = _
  exact Fin.addCases_right p

/-- The actual printed input circuit in the two ordered half-word bases.
Source: arXiv:1703.09188, lines 1689--1694. -/
noncomputable def printedBlockedInputGate {d : ℕ} (k : ℕ) (hk : 0 < k)
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin (Fintype.card (Fin k → Fin d)) × Fin (Fintype.card (Fin k → Fin d)))
      ((Fin k → Fin d) × (Fin k → Fin d)) ℂ :=
  let eH := Fintype.equivFin (Fin k → Fin d)
  Matrix.reindex ((printedHalfWordEquiv d k).symm.trans (eH.prodCongr eH))
    (printedHalfWordEquiv d k).symm (printedInputCircuit k hk u v)

/-- The centered output circuit in the same two ordered half-word bases.
Source: arXiv:1703.09188, lines 1695--1698. -/
noncomputable def printedBlockedOutputGate {d : ℕ} (k : ℕ) (hk : 0 < k)
    (v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix ((Fin k → Fin d) × (Fin k → Fin d))
      (Fin (Fintype.card (Fin k → Fin d)) × Fin (Fintype.card (Fin k → Fin d))) ℂ :=
  let eH := Fintype.equivFin (Fin k → Fin d)
  Matrix.reindex (printedHalfWordEquiv d k).symm
    ((printedHalfWordEquiv d k).symm.trans (eH.prodCongr eH)) (printedOutputCircuit k hk v)

/-- Extend the supplied left half factor by identity on its following
spectator spins. Source: arXiv:1703.09188, lines 1689--1698. -/
noncomputable def printedBlockedHalfLeft {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    Matrix (Fin D × (Fin (k + 1) → Fin d)) (Fin (Fintype.card (Fin (k + 1) → Fin d))) ℂ :=
  fun i t ↦
    let wt := (Fintype.equivFin (Fin (k + 1) → Fin d)).symm t
    if Fin.tail i.2 = Fin.tail wt then S.X₂ (i.1, i.2 0) (wt 0) else 0

/-- Extend the supplied right half factor by identity on its preceding
spectator spins. Source: arXiv:1703.09188, lines 1689--1698. -/
noncomputable def printedBlockedHalfRight {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    Matrix ((Fin (k + 1) → Fin d) × Fin D) (Fin (Fintype.card (Fin (k + 1) → Fin d))) ℂ :=
  fun i s ↦
    let ws := (Fintype.equivFin (Fin (k + 1) → Fin d)).symm s
    if Fin.init i.1 = Fin.init ws then S.X₁ (i.1 (Fin.last k), i.2) (ws (Fin.last k)) else 0

/-- The two half-word versions of the literal circuits remain unitary.
Source: arXiv:1703.09188, lines 1689--1698. -/
theorem printedBlockedGates_isUnitaryBetween {d : ℕ} (k : ℕ) (hk : 0 < k)
    (u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hv : v ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    (printedBlockedInputGate k hk u v).IsUnitaryBetween ∧
      (printedBlockedOutputGate k hk v).IsUnitaryBetween := by
  obtain ⟨hi, ho⟩ := printedBlockingCircuits_mem_unitaryGroup k hk u v hu hv
  exact ⟨((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr hi).reindex _ _ _,
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr ho).reindex _ _ _⟩

/-- In half-word coordinates the centered printed gate fixes precisely
all spectator entries outside the last spin of the first half and the
first spin of the second half.
Source: arXiv:1703.09188, lines 1695--1698. -/
theorem printedBlockedOutputGate_apply {d k : ℕ}
    (v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (a b : Fin (k + 1) → Fin d) (s t : Fin (Fintype.card (Fin (k + 1) → Fin d))) :
    let ws := (Fintype.equivFin (Fin (k + 1) → Fin d)).symm s
    let wt := (Fintype.equivFin (Fin (k + 1) → Fin d)).symm t
    printedBlockedOutputGate (k + 1) (by omega) v (a, b) (s, t) =
      if Fin.init a = Fin.init ws ∧ Fin.tail b = Fin.tail wt then
        v (a (Fin.last k), b 0) (ws (Fin.last k), wt 0) else 0 := by
  intro ws wt
  have hout : (∀ p : Fin (2 * (k + 1)), p.val < k ∨ k + 2 ≤ p.val →
      printedHalfWordEquiv d (k + 1) (a, b) p =
        printedHalfWordEquiv d (k + 1) (ws, wt) p) ↔
      Fin.init a = Fin.init ws ∧ Fin.tail b = Fin.tail wt := by
    constructor
    · intro h
      constructor
      · funext p
        have hh := h ⟨p.val, by have := p.isLt; omega⟩ (Or.inl p.isLt)
        change a p.castSucc = ws p.castSucc
        exact (halfWord_left a b p.castSucc).symm.trans
          (hh.trans (halfWord_left ws wt p.castSucc))
      · funext p
        have hh := h ⟨k + 1 + p.succ.val, by have := p.isLt; omega⟩
          (Or.inr (by change k + 2 ≤ k + 1 + p.succ.val; simp; omega))
        change b p.succ = wt p.succ
        exact (halfWord_right a b p.succ).symm.trans
          (hh.trans (halfWord_right ws wt p.succ))
    · rintro ⟨hleft, hright⟩ p hp
      have hpn := p.isLt
      by_cases hi : p.val < k + 1
      · let q : Fin k := ⟨p.val, by rcases hp with hp | hp <;> omega⟩
        have he : p = ⟨q.castSucc.val, by have := q.isLt; omega⟩ := rfl
        rw [he, halfWord_left, halfWord_left]
        exact congrFun hleft q
      · let q : Fin k := ⟨p.val - (k + 2), by omega⟩
        have he : p = ⟨k + 1 + q.succ.val, by have := q.isLt; omega⟩ := by
          apply Fin.ext
          dsimp only [q, Fin.val_succ]
          rcases hp with hp | hp <;> omega
        rw [he, halfWord_right, halfWord_right]
        exact congrFun hright q
  unfold printedBlockedOutputGate printedOutputCircuit
  change printedPairGate (2 * (k + 1)) k (by omega) v
    (printedHalfWordEquiv d (k + 1) (a, b))
    (printedHalfWordEquiv d (k + 1) (ws, wt)) = _
  rw [printedPairGate_apply]
  have hfirst (x y : Fin (k + 1) → Fin d) :
      printedHalfWordEquiv d (k + 1) (x, y) ⟨k, by omega⟩ = x (Fin.last k) :=
    halfWord_left x y (Fin.last k)
  have hlast (x y : Fin (k + 1) → Fin d) :
      printedHalfWordEquiv d (k + 1) (x, y) ⟨k + 1, by omega⟩ = y 0 := by
    simpa only [Fin.val_zero, Nat.add_zero] using halfWord_right x y 0
  simp only [hout, hfirst, hlast]

/-- Contracting the actual identity-spectator half factors gives the
literal centered printed output gate at every positive blocking length.
Source: arXiv:1703.09188, StandardForm, lines 603--617 and 1695--1698. -/
theorem TwoSiteStandardFormData.printedBlocked_output_contraction {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (a b : Fin (k + 1) → Fin d) (s t : Fin (Fintype.card (Fin (k + 1) → Fin d))) :
    printedBlockedOutputGate (k + 1) (by omega) v (a, b) (s, t) =
      ∑ β : Fin D, printedBlockedHalfRight S (a, β) s *
        printedBlockedHalfLeft S (β, b) t := by
  rw [printedBlockedOutputGate_apply]
  let ws := (Fintype.equivFin (Fin (k + 1) → Fin d)).symm s
  let wt := (Fintype.equivFin (Fin (k + 1) → Fin d)).symm t
  by_cases hleft : Fin.init a = Fin.init ws <;>
    by_cases hright : Fin.tail b = Fin.tail wt <;>
    simp only [printedBlockedHalfRight, printedBlockedHalfLeft, ws, wt, hleft, hright,
      ite_true, ite_false, and_self, false_and, and_false, mul_zero, zero_mul,
      Finset.sum_const_zero, S.v_apply]

/-- Relabel the actual k-block physical alphabet by its first and last
k original spins, each encoded as a half word. The original physical
pairs are preserved before this middle cut.
Source: arXiv:1703.09188, lines 1689--1698. -/
noncomputable def printedBlockedPhysicalEquiv (d k : ℕ) :
    (Fin 2 → Fin k → Fin d) ≃ (Fin k → Fin 2 → Fin d) :=
  (finTwoArrowEquiv (Fin k → Fin d)).trans (printedHalfWordEquiv d k) |>.trans
    (Equiv.arrowCongr (finCongr (Nat.mul_comm k 2)) (Equiv.refl (Fin d))).symm |>.trans
    (twoSiteChainConfigEquiv (Fin d) k).symm |>.trans
    (twoSitePairConfigEquiv (Fin d) k)

private theorem sum_blocked_half_left {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (α : Fin D) (a : Fin (k + 1) → Fin d)
    (F : Fin (Fintype.card (Fin (k + 1) → Fin d)) → ℂ) :
    (∑ t, printedBlockedHalfLeft S (α, a) t * F t) =
      ∑ x : Fin d, S.X₂ (α, a 0) x *
        F (Fintype.equivFin (Fin (k + 1) → Fin d) (Fin.cons x (Fin.tail a))) := by
  rw [← (Fintype.equivFin (Fin (k + 1) → Fin d)).sum_comp
    (fun t ↦ printedBlockedHalfLeft S (α, a) t * F t)]
  simp only [printedBlockedHalfLeft, Equiv.symm_apply_apply]
  rw [Matrix.sum_fin_cons]
  simp only [Fin.tail_cons, Fin.cons_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem sum_blocked_half_right {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (γ : Fin D) (b : Fin (k + 1) → Fin d)
    (F : Fin (Fintype.card (Fin (k + 1) → Fin d)) → ℂ) :
    (∑ s, F s * printedBlockedHalfRight S (b, γ) s) =
      ∑ y : Fin d, F (Fintype.equivFin (Fin (k + 1) → Fin d) (Fin.snoc (Fin.init b) y)) *
        S.X₁ (b (Fin.last k), γ) y := by
  rw [← (Fintype.equivFin (Fin (k + 1) → Fin d)).sum_comp
    (fun s ↦ F s * printedBlockedHalfRight S (b, γ) s)]
  simp only [printedBlockedHalfRight, Equiv.symm_apply_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin d)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem halfWord_boundary {d k : ℕ}
    (a b : Fin (k + 1) → Fin d) (x y : Fin d) :
    printedHalfWordEquiv d (k + 1) (Fin.cons x (Fin.tail a), Fin.snoc (Fin.init b) y) =
      fun q ↦ if q.val = 0 then x else if q.val = 2 * k + 1 then y else
        printedHalfWordEquiv d (k + 1) (a, b) q := by
  have hcons (w : Fin (k + 1) → Fin d) :
      Fin.cons x (Fin.tail w) = fun p ↦ if p.val = 0 then x else w p := by
    have h := congrArg (fun z ↦ Function.update z 0 x) (Fin.cons_self_tail w)
    calc
      _ = Function.update w 0 x := by simpa only [Fin.update_cons_zero] using h
      _ = _ := by funext p; simp only [Function.update_apply, Fin.ext_iff, Fin.val_zero]
  have hsnoc (w : Fin (k + 1) → Fin d) :
      Fin.snoc (Fin.init w) y = fun p ↦ if p.val = k then y else w p := by
    have h := congrArg (fun z ↦ Function.update z (Fin.last k) y) (Fin.snoc_init_self w)
    calc
      _ = Function.update w (Fin.last k) y := by
        simpa only [Fin.update_snoc_last] using h
      _ = _ := by funext p; simp only [Function.update_apply, Fin.ext_iff, Fin.val_last]
  funext q
  by_cases hq : q.val < k + 1
  · let p : Fin (k + 1) := ⟨q.val, hq⟩
    have he : q = ⟨p.val, by have := p.isLt; omega⟩ := rfl
    rw [he, halfWord_left, halfWord_left, hcons]
    have hlast : p.val ≠ 2 * k + 1 := by have := p.isLt; omega
    simp only [hlast, ite_false]
  · let p : Fin (k + 1) := ⟨q.val - (k + 1), by have := q.isLt; omega⟩
    have he : q = ⟨k + 1 + p.val, by have := p.isLt; omega⟩ := by
      apply Fin.ext
      dsimp only [p]
      omega
    rw [he, halfWord_right, halfWord_right, hsnoc]
    have hfirst : k + 1 + p.val ≠ 0 := by omega
    have hlast : k + 1 + p.val = 2 * k + 1 ↔ p.val = k := by omega
    simp only [hfirst, hlast, ite_false]

private theorem blocked_halves_contract_input {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (α γ : Fin D) (a b c e : Fin (k + 1) → Fin d) :
    (∑ t, ∑ s, printedBlockedHalfLeft S (α, a) t *
      printedBlockedInputGate (k + 1) (by omega) u v (t, s) (c, e) *
        printedBlockedHalfRight S (b, γ) s) =
      ∑ x : Fin d, ∑ y : Fin d, S.X₂ (α, a 0) x *
        printedInputCircuit (k + 1) (by omega) u v
          (fun p ↦ if p.val = 0 then x else if p.val = 2 * k + 1 then y else
            printedHalfWordEquiv d (k + 1) (a, b) p)
          (printedHalfWordEquiv d (k + 1) (c, e)) *
            S.X₁ (b (Fin.last k), γ) y := by
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_blocked_half_left]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_blocked_half_right]
  refine congrArg (S.X₂ (α, a 0) x * ·) ?_
  apply Finset.sum_congr rfl
  intro y _
  unfold printedBlockedInputGate
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.symm_apply_apply, halfWord_boundary]

/-- The original tensor at arbitrary positive blocking has the open
standard-form contraction through the literal printed input gate and
identity-spectator half factors, in the stated physical half-word basis.
Source: arXiv:1703.09188, StandardForm, lines 603--617 and 1689--1698. -/
theorem TwoSiteStandardFormData.printedBlocked_input_contraction {d D k : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (I J : Fin 2 → Fin (k + 1) → Fin d) (α γ : Fin D) :
    reindexPhysical (printedBlockedPhysicalEquiv d (k + 1))
        (W.blockOp (k + 1)) (I, J) α γ =
      ∑ t, ∑ s, printedBlockedHalfLeft S (α, I 0) t *
        printedBlockedInputGate (k + 1) (by omega) u v (t, s) (J 0, J 1) *
          printedBlockedHalfRight S (I 1, γ) s := by
  let e := (twoSiteChainConfigEquiv (Fin d) (k + 1)).trans
    (Equiv.arrowCongr (finCongr (Nat.mul_comm (k + 1) 2)) (Equiv.refl (Fin d)))
  let i := e.symm (printedHalfWordEquiv d (k + 1) (I 0, I 1))
  let j := e.symm (printedHalfWordEquiv d (k + 1) (J 0, J 1))
  have hp (K : Fin 2 → Fin (k + 1) → Fin d) :
      printedBlockedPhysicalEquiv d (k + 1) K =
        fun p ↦ (finTwoArrowEquiv (Fin d)).symm
          (e.symm (printedHalfWordEquiv d (k + 1) (K 0, K 1)) p) := rfl
  have hfirst (a b : Fin (k + 1) → Fin d) :
      printedHalfWordEquiv d (k + 1) (a, b) ⟨0, by omega⟩ = a 0 := by
    simpa only [Fin.val_zero] using halfWord_left a b 0
  have hlast (a b : Fin (k + 1) → Fin d) :
      printedHalfWordEquiv d (k + 1) (a, b) ⟨2 * k + 1, by omega⟩ = b (Fin.last k) := by
    have hh := halfWord_right a b (Fin.last k)
    simpa only [Fin.val_last, show k + 1 + k = 2 * k + 1 from by omega] using hh
  calc
    _ = evalWord W (List.ofFn fun p ↦ (finTwoArrowEquiv (Fin d)).symm (i p))
        (List.ofFn fun p ↦ (finTwoArrowEquiv (Fin d)).symm (j p)) α γ := by
      simp only [reindexPhysical, blockOp_apply_eq_evalWord]
      exact congrArg₂ (fun f g ↦ evalWord W (List.ofFn f) (List.ofFn g) α γ) (hp I) (hp J)
    _ = _ := by
      have h := S.evalWord_eq_printedInputCircuit i j α γ
      simpa only [i, j, e, Equiv.apply_symm_apply, hfirst, hlast] using h
    _ = _ := (blocked_halves_contract_input S α γ (I 0) (I 1) (J 0) (J 1)).symm

/-- The actual arbitrary positive block has the literal printed two-site
standard form after splitting its original spins into two half words.
The original virtual bond space and explicit identity-spectator half
factors are retained; no canonical representative or comparison gauge
is assumed.
Source: arXiv:1703.09188, StandardForm, lines 603--617 and 1689--1698. -/
noncomputable def TwoSiteStandardFormData.printedBlock {d D : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k) :
    TwoSiteStandardFormData
      (reindexPhysical (printedBlockedPhysicalEquiv d k) (W.blockOp k))
      (printedBlockedInputGate k hk u v) (printedBlockedOutputGate k hk v) := by
  obtain ⟨hu, hv⟩ := printedBlockedGates_isUnitaryBetween k hk u v
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup u).mp S.u_unitary)
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup v).mp S.v_unitary)
  have hne : Nonempty (Fin k → Fin d) :=
    ⟨fun _ ↦ Classical.choice S.phys_nonempty⟩
  have hpos : 0 < Fintype.card (Fin k → Fin d) := Fintype.card_pos_iff.mpr hne
  cases k with
  | zero => omega
  | succ k =>
    exact {
      phys_nonempty := hne
      bond_pos := S.bond_pos
      left_pos := hpos
      right_pos := hpos
      X₁ := printedBlockedHalfRight S
      X₂ := printedBlockedHalfLeft S
      u_unitary := hu
      v_unitary := hv
      v_apply := S.printedBlocked_output_contraction
      W_apply := S.printedBlocked_input_contraction
    }

end PrintedBlockingHalfFactors

section PrintedBlockingTrace

/-!
## The trace of the actual printed arbitrary-blocking gates

The constructed standard form identifies the printed gate trace with the
intrinsic trace of the actual blocked tensor. The existing intrinsic
parity theorem then applies to these particular representatives.

Source: arXiv:1703.09188, `prop:sigma1-and-sigma2-equal`, lines 1643--1733.
The input is supplied square standard-form data; extracting square gates
from a general symmetry-invariant presentation remains separate.
-/

/-- The trace of the literal printed k-block gates is the intrinsic
trace of the actual k-blocked input tensor. The identification uses the
constructed open standard form and its explicit physical relabelling.
No canonical presentation or symmetry premise is needed for this equality.
Source: arXiv:1703.09188, lines 1689--1705. -/
theorem TwoSiteStandardFormData.printedBlocking_trace_eq_intrinsic {d D : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (k : ℕ) (hk : 0 < k) :
    timeReversalSign (printedBlockedInputGate k hk u v) (printedBlockedOutputGate k hk v) =
      intrinsicTimeReversalSign (W.blockOp k) := by
  rw [(S.printedBlock k hk).timeReversalSign_eq_intrinsic]
  exact intrinsicTimeReversalSign_reindexPhysical _ _

/-- The actual printed blocked representatives have the source odd/even
trace parity whenever the supplied square standard form has adjoint
symmetry on every even ring of length greater than one. No canonical
ambient hypothesis is used. This reuses the intrinsic parity theorem and
the newly constructed actual blocked standard forms.
Source: arXiv:1703.09188, lines 1643--1733. -/
theorem TwoSiteStandardFormData.printed_blocking_trace_parity {d D : ℕ}
    {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ)
    (k : ℕ) (hk : 0 < k) :
    (Odd k → timeReversalSign (printedBlockedInputGate k hk u v)
      (printedBlockedOutputGate k hk v) = timeReversalSign u v) ∧
    (Even k → timeReversalSign (printedBlockedInputGate k hk u v)
      (printedBlockedOutputGate k hk v) =
        timeReversalSign (twoBlockInputGate u v) (twoBlockOutputGate v)) := by
  have : Nonempty (Fin 2 → Fin d) := ⟨fun _ ↦ Classical.choice S.phys_nonempty⟩
  let : NeZero D := ⟨S.bond_pos.ne'⟩
  obtain ⟨ho, he⟩ := S.isMPU.intrinsic_blocking_trace_parity hTR k hk
  have htwo : timeReversalSign (twoBlockInputGate u v) (twoBlockOutputGate v) =
      intrinsicTimeReversalSign (W.blockOp 2) :=
    S.blockOp_two.timeReversalSign_eq_intrinsic
  rw [S.printedBlocking_trace_eq_intrinsic k hk]
  constructor
  · intro hodd
    exact (ho hodd).trans S.timeReversalSign_eq_intrinsic.symm
  · intro heven
    exact (he heven).trans htwo.symm

end PrintedBlockingTrace

end MPOTensor
