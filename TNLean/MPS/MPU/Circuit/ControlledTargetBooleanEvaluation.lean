/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic
public import Std.Sat.AIG.Lemmas
public import TNLean.MPS.MPU.Circuit.ControlledTargetCleanup
public import QICLean.Circuit.Protocol.ZeroRegister.GateCount
public import QICLean.ManyBody.Sites.ConfigurationMap

/-!
# Reversible evaluation of a Boolean controller

Allocate one scratch bit per node. In increasing order, add each
node's value modulo two to its scratch bit. A node uses only the
input bits and earlier scratch bits, so each update is an involution.
The resulting permutation computes the Boolean values from a zero
workspace, and reversing it restores that workspace after a target
operation controlled by the computed values.

Source: the computation and uncomputation in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Std.Sat Matrix QuantumCircuit
open scoped Std.Sat.AIG

namespace MPUCircuit

/-- One scratch bit for each node of the Boolean circuit. -/
abbrev AIGScratch {α : Type} [Hashable α] [DecidableEq α] (aig : AIG α) :=
  Fin aig.decls.size → Bool

/-- The value of node `i` from the values of the nodes before it. -/
def nodeValue {α : Type} [Hashable α] [DecidableEq α] (aig : AIG α) (input : α → Bool)
    (i : Fin aig.decls.size) (s : AIGScratch aig) : Bool :=
  match h : aig.decls[i.val] with
  | .false => false
  | .atom a => input a
  | .gate p q =>
    let hp := (aig.hdag i.isLt h).1
    let hq := (aig.hdag i.isLt h).2
    (s ⟨p.gate, Nat.lt_trans hp i.isLt⟩ ^^ p.invert) &&
      (s ⟨q.gate, Nat.lt_trans hq i.isLt⟩ ^^ q.invert)

private theorem nodeValue_update_self {α : Type} [Hashable α] [DecidableEq α]
    (aig : AIG α) (input : α → Bool) (i : Fin aig.decls.size) (s : AIGScratch aig) (b : Bool) :
    nodeValue aig input i (Function.update s i b) = nodeValue aig input i s := by
  unfold nodeValue
  split
  · rfl
  · rfl
  · rename_i p q h
    have hg := aig.hdag i.isLt h
    have hp : (⟨p.gate, Nat.lt_trans hg.1 i.isLt⟩ : Fin aig.decls.size) ≠ i :=
      fun he ↦ (Nat.ne_of_lt hg.1) (congrArg Fin.val he)
    have hq : (⟨q.gate, Nat.lt_trans hg.2 i.isLt⟩ : Fin aig.decls.size) ≠ i :=
      fun he ↦ (Nat.ne_of_lt hg.2) (congrArg Fin.val he)
    simp only [Function.update_of_ne hp, Function.update_of_ne hq]

private theorem xor_xor_cancel (x y : Bool) : ((x ^^ y) ^^ y) = x := by cases x <;> cases y <;> rfl

/-- A reversible update of the scratch bit associated with one Boolean
node. Its controls are the inputs or predecessor bits. -/
def aigNodeToggle {α : Type} [Hashable α] [DecidableEq α] (aig : AIG α)
    (input : α → Bool) (i : Fin aig.decls.size) : Equiv.Perm (AIGScratch aig) :=
  Function.Involutive.toPerm (fun s ↦ Function.update s i (s i ^^ nodeValue aig input i s)) (by
    intro s
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, nodeValue_update_self]
      exact xor_xor_cancel _ _
    · simp only [Function.update_of_ne hj])

/-- Apply the node toggles in increasing order up to the indicated prefix. -/
def evaluateAIGPrefix {α : Type} [Hashable α] [DecidableEq α] (aig : AIG α)
    (input : α → Bool) : (k : ℕ) → k ≤ aig.decls.size → Equiv.Perm (AIGScratch aig)
  | 0, _ => Equiv.refl _
  | k + 1, hk => (evaluateAIGPrefix aig input k (by omega)).trans
    (aigNodeToggle aig input ⟨k, by omega⟩)

private theorem nodeValue_correct {α : Type} [Hashable α] [DecidableEq α]
    (aig : AIG α) (input : α → Bool) (i : Fin aig.decls.size) (s : AIGScratch aig)
    (hs : ∀ j : Fin aig.decls.size, j < i →
      s j = ⟦aig, ⟨j.val, false, j.isLt⟩, input⟧) :
    nodeValue aig input i s = ⟦aig, ⟨i.val, false, i.isLt⟩, input⟧ := by
  unfold nodeValue
  split
  · rename_i h
    exact (AIG.denote_idx_false h).symm
  · rename_i a h
    rw [AIG.denote_idx_atom h]
    simp
  · rename_i p q h
    have hg := aig.hdag i.isLt h
    rw [AIG.denote_idx_gate h]
    rw [hs ⟨p.gate, Nat.lt_trans hg.1 i.isLt⟩ hg.1, hs ⟨q.gate, Nat.lt_trans hg.2 i.isLt⟩ hg.2]
    cases p.invert <;> cases q.invert <;> simp

/-- Every evaluated node carries its Boolean value, and every as-yet
unevaluated node remains zero. -/
theorem evaluateAIGPrefix_apply_zero {α : Type} [Hashable α] [DecidableEq α]
    (aig : AIG α) (input : α → Bool) (k : ℕ) (hk : k ≤ aig.decls.size)
    (i : Fin aig.decls.size) :
    evaluateAIGPrefix aig input k hk (fun _ ↦ false) i =
      if i.val < k then ⟦aig, ⟨i.val, false, i.isLt⟩, input⟧ else false := by
  induction k generalizing i with
  | zero => simp [evaluateAIGPrefix]
  | succ k ih =>
    let j : Fin aig.decls.size := ⟨k, by omega⟩
    let s := evaluateAIGPrefix aig input k (by omega) (fun _ ↦ false)
    change Function.update s j (s j ^^ nodeValue aig input j s) i = _
    by_cases hij : i = j
    · subst i
      have hs : ∀ l : Fin aig.decls.size, l < j → s l =
          ⟦aig, ⟨l.val, false, l.isLt⟩, input⟧ := by
        intro l hl
        simp only [s, ih, ite_eq_left (show l.val < k from hl)]
      have hz : s j = false := by simp [s, j, ih]
      have hj : j.val < k + 1 := Nat.lt_succ_self _
      simp only [Function.update_self, hz, Bool.false_xor,
        nodeValue_correct aig input j s hs, ite_eq_left hj]
    · have hlt : i.val < k + 1 ↔ i.val < k := by
        have hne : i.val ≠ k := fun he ↦ hij (Fin.ext he)
        omega
      simp only [Function.update_of_ne hij, hlt, s, ih]


/-- A prefix of length `k` uses exactly `k` reversible node toggles.
Reversing the sequence gives its inverse permutation. -/
theorem evaluateAIGPrefix_has_schedule {α : Type} [Hashable α] [DecidableEq α]
    (aig : AIG α) (input : α → Bool) (k : ℕ) (hk : k ≤ aig.decls.size) :
    ∃ schedule : List (Fin aig.decls.size), schedule.length = k ∧
      ∀ s : AIGScratch aig, evaluateAIGPrefix aig input k hk s =
        schedule.foldl (fun s i ↦ aigNodeToggle aig input i s) s := by
  induction k with
  | zero => exact ⟨[], rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨schedule, hlen, heval⟩ := ih (by omega)
    let i : Fin aig.decls.size := ⟨k, by omega⟩
    refine ⟨schedule ++ [i], by simp [hlen], fun s ↦ ?_⟩
    change aigNodeToggle aig input i (evaluateAIGPrefix aig input k (by omega) s) = _
    rw [heval, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Evaluate every Boolean node on a scratch register initialized to zero. -/
theorem evaluateAIG_apply_zero {α : Type} [Hashable α] [DecidableEq α]
    (aig : AIG α) (input : α → Bool) :
    evaluateAIGPrefix aig input aig.decls.size (Nat.le_refl _) (fun _ ↦ false) =
      fun i ↦ ⟦aig, ⟨i.val, false, i.isLt⟩, input⟧ := by
  funext i
  rw [evaluateAIGPrefix_apply_zero, ite_eq_left i.isLt]


/-- Evaluating a Boolean circuit, applying the target operator selected by
the computed node values, and reversing the evaluation returns the scratch
register exactly to zero. This uses the Boolean circuit as a controller
in Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem isCleanImplementation_evaluatedAIG {α : Type} [Hashable α] [DecidableEq α]
    {T C : Type*} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C]
    (aig : AIG α) (input : C → α → Bool) (V : C × AIGScratch aig → Matrix T T ℂ) :
    let p (c : C) := evaluateAIGPrefix aig (input c) aig.decls.size (Nat.le_refl _)
    let P := (controlledScratchPerm p).permMatrix ℂ
    IsCleanImplementation
      (basisInclusion (controlledWorkspaceEmbedding (fun _ : Fin aig.decls.size ↦ false)))
      (P * blockDiagonal V * Pᴴ)
      (blockDiagonal fun c ↦ V (c, fun i ↦ ⟦aig, ⟨i.val, false, i.isLt⟩, input c⟧)) := by
  let p (c : C) := evaluateAIGPrefix aig (input c) aig.decls.size (Nat.le_refl _)
  simpa only [p, evaluateAIG_apply_zero] using
    isCleanImplementation_computedTargetBlock p (fun _ ↦ false) V


section QuantumGates

open ManyBody

variable {α β : Type} [Hashable α] [DecidableEq α]

/-- The target, input and scratch sites of a Boolean controller. -/
abbrev AIGSites (β : Type) (aig : AIG α) := β ⊕ (α ⊕ Fin aig.decls.size)

/-- Identify the site configuration of the three registers with the
target, input and scratch words. -/
def aigRegisterEquiv (aig : AIG α) :
    Config (fun _ : AIGSites β aig ↦ Bool) ≃
      (β → Bool) × ((α → Bool) × AIGScratch aig) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))

/-- Run the reversible scratch computation on the site configuration,
with the target and input registers unchanged. -/
def liftAIGPerm (aig : AIG α) (p : (α → Bool) → Equiv.Perm (AIGScratch aig)) :
    Equiv.Perm (Config (fun _ : AIGSites β aig ↦ Bool)) :=
  (aigRegisterEquiv aig).trans ((controlledScratchPerm p).trans (aigRegisterEquiv aig).symm)


private theorem nodeValue_false (aig : AIG α) (input : α → Bool)
    (i : Fin aig.decls.size) (s : AIGScratch aig) (h : aig.decls[i.val] = .false) :
    nodeValue aig input i s = false := by
  unfold nodeValue
  split <;> simp_all

private theorem nodeValue_atom (aig : AIG α) (input : α → Bool)
    (i : Fin aig.decls.size) (s : AIGScratch aig) {a : α} (h : aig.decls[i.val] = .atom a) :
    nodeValue aig input i s = input a := by
  unfold nodeValue
  split <;> simp_all

private theorem nodeValue_gate (aig : AIG α) (input : α → Bool)
    (i : Fin aig.decls.size) (s : AIGScratch aig) {p q : AIG.Fanin}
    (h : aig.decls[i.val] = .gate p q) :
    nodeValue aig input i s =
      ((s ⟨p.gate, Nat.lt_trans (aig.hdag i.isLt h).1 i.isLt⟩ ^^ p.invert) &&
        (s ⟨q.gate, Nat.lt_trans (aig.hdag i.isLt h).2 i.isLt⟩ ^^ q.invert)) := by
  unfold nodeValue
  split
  · simp_all
  · simp_all
  · rename_i p' q' h'
    have hgate := AIG.Decl.gate.inj (h'.symm.trans h)
    obtain ⟨rfl, rfl⟩ := hgate
    rfl

private theorem liftAIGPerm_nodeToggle_local (aig : AIG α) (i : Fin aig.decls.size)
    (S : Finset (AIGSites β aig)) (hi : Sum.inr (Sum.inr i) ∈ S)
    (hread : ∀ x y : Config (fun _ : AIGSites β aig ↦ Bool),
      (∀ j ∈ S, x j = y j) →
      nodeValue aig (fun a ↦ x (.inr (.inl a))) i (fun j ↦ x (.inr (.inr j))) =
        nodeValue aig (fun a ↦ y (.inr (.inl a))) i (fun j ↦ y (.inr (.inr j)))) :
    IsLocalPerm S (liftAIGPerm aig (β := β) (fun x ↦ aigNodeToggle aig x i)) := by
  constructor
  · intro x j hj
    rcases j with a | (a | j)
    · rfl
    · rfl
    · change Function.update (fun j ↦ x (.inr (.inr j))) i _ j = _
      exact Function.update_of_ne (show j ≠ i by rintro rfl; exact hj hi) _ _
  · intro x y he j hj
    have h := he j hj
    rcases j with a | (a | j)
    · exact h
    · exact h
    · change Function.update (fun j ↦ x (.inr (.inr j))) i
          (x (.inr (.inr i)) ^^ nodeValue aig (fun a ↦ x (.inr (.inl a))) i
            (fun j ↦ x (.inr (.inr j)))) j =
        Function.update (fun j ↦ y (.inr (.inr j))) i
          (y (.inr (.inr i)) ^^ nodeValue aig (fun a ↦ y (.inr (.inl a))) i
            (fun j ↦ y (.inr (.inr j)))) j
      by_cases hj' : j = i
      · subst j
        simp only [Function.update_self, he _ hi, hread x y he]
      · simp only [Function.update_of_ne hj', h]

private theorem liftAIGPerm_nodeToggle_small_support (aig : AIG α) (i : Fin aig.decls.size) :
    ∃ S : Finset (AIGSites β aig), S.Nonempty ∧ S.card ≤ 3 ∧
      IsLocalPerm S (liftAIGPerm aig (β := β) (fun x ↦ aigNodeToggle aig x i)) := by
  classical
  let t : AIGSites β aig := .inr (.inr i)
  cases h : aig.decls[i.val] with
  | false =>
    refine ⟨{t}, ⟨t, by simp⟩, by simp,
      liftAIGPerm_nodeToggle_local aig i _ (by simp [t]) ?_⟩
    intro x y he
    rw [nodeValue_false _ _ _ _ h, nodeValue_false _ _ _ _ h]
  | atom a =>
    let u : AIGSites β aig := .inr (.inl a)
    refine ⟨{t, u}, ⟨t, by simp⟩, (Finset.card_insert_le _ _).trans (by simp),
      liftAIGPerm_nodeToggle_local aig i _ (by simp [t]) ?_⟩
    intro x y he
    rw [nodeValue_atom _ _ _ _ h, nodeValue_atom _ _ _ _ h]
    exact he u (by simp)
  | gate p q =>
    have hg := aig.hdag i.isLt h
    let u : AIGSites β aig := .inr (.inr ⟨p.gate, Nat.lt_trans hg.1 i.isLt⟩)
    let v : AIGSites β aig := .inr (.inr ⟨q.gate, Nat.lt_trans hg.2 i.isLt⟩)
    refine ⟨{t, u, v}, ⟨t, by simp⟩,
      (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ (Finset.card_insert_le _ _)).trans (by simp)),
      liftAIGPerm_nodeToggle_local aig i _ (by simp [t]) ?_⟩
    intro x y he
    rw [nodeValue_gate _ _ _ _ h, nodeValue_gate _ _ _ _ h]
    change ((x u ^^ p.invert) && (x v ^^ q.invert)) =
      ((y u ^^ p.invert) && (y v ^^ q.invert))
    rw [he u (by simp), he v (by simp)]

private theorem liftAIGPerm_refl (aig : AIG α) :
    liftAIGPerm aig (β := β) (fun _ ↦ Equiv.refl _) = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  simp [liftAIGPerm, controlledScratchPerm]

private theorem liftAIGPerm_trans (aig : AIG α)
    (p q : (α → Bool) → Equiv.Perm (AIGScratch aig)) :
    liftAIGPerm aig (β := β) (fun x ↦ (p x).trans (q x)) =
      (liftAIGPerm aig (β := β) p).trans (liftAIGPerm aig (β := β) q) := by
  apply Equiv.ext
  intro x
  simp [liftAIGPerm, controlledScratchPerm]

variable [Fintype α] [Fintype β] [DecidableEq β]

private theorem aigNodeToggle_gateCount (aig : AIG α) (i : Fin aig.decls.size) :
    IsGateProduct (Geometry.sitesAndPairs (AIGSites β aig) 1 1) 24576
      ((liftAIGPerm aig (β := β) (fun x ↦ aigNodeToggle aig x i)).permMatrix ℂ) := by
  classical
  obtain ⟨S, hne, hcard, hlocal⟩ := liftAIGPerm_nodeToggle_small_support (β := β) aig i
  have h := IsGateProduct.sitesAndPairs_of_mem_supportedOperators 1 1 hne
    (Equiv.Perm.permMatrix_mem_unitaryGroup _) hlocal.permMatrix_mem_supportedOperators
  refine h.mono ?_
  rw [mul_one]
  refine (unitaryGateCount_le (fun _ ↦ by simp)).trans ?_
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  apply le_trans (b := 6 * (2 ^ 3 : ℕ) ^ 4)
  · gcongr
  · decide


/-- A prefix of `k` nodes of a Boolean controller can be computed on its
input and scratch qubits, with an arbitrary untouched target register,
using at most `24576 * k` one- and two-qubit gates. -/
theorem isGateProduct_liftAIGPrefix (aig : AIG α) (k : ℕ) (hk : k ≤ aig.decls.size) :
    IsGateProduct (Geometry.sitesAndPairs (AIGSites β aig) 1 1) (24576 * k)
      ((liftAIGPerm aig (β := β) (fun x ↦ evaluateAIGPrefix aig x k hk)).permMatrix ℂ) := by
  classical
  induction k with
  | zero =>
    simp only [evaluateAIGPrefix, liftAIGPerm_refl, Matrix.permMatrix_refl]
    exact IsGateProduct.one _ _ _
  | succ k ih =>
    let j : Fin aig.decls.size := ⟨k, by omega⟩
    change IsGateProduct _ _ ((liftAIGPerm aig (β := β)
      (fun x ↦ (evaluateAIGPrefix aig x k (by omega)).trans (aigNodeToggle aig x j))).permMatrix ℂ)
    rw [liftAIGPerm_trans, ← Equiv.Perm.mul_def, Matrix.permMatrix_mul, Nat.mul_succ]
    exact (ih (by omega)).mul (aigNodeToggle_gateCount aig j)

/-- If the target stage costs at most `K` gates, computing the controller
and reversing it after the target stage adds at most `49152` gates per
Boolean node. -/
theorem isGateProduct_liftAIG_compute_uncompute (aig : AIG α) {K : ℕ}
    {U : Matrix (AIGSites β aig → Bool) (AIGSites β aig → Bool) ℂ}
    (hU : IsGateProduct (Geometry.sitesAndPairs (AIGSites β aig) 1 1) K U) :
    let P := (liftAIGPerm aig (β := β)
      (fun x ↦ evaluateAIGPrefix aig x aig.decls.size (Nat.le_refl _))).permMatrix ℂ
    IsGateProduct (Geometry.sitesAndPairs (AIGSites β aig) 1 1)
      (K + 49152 * aig.decls.size) (P * U * Pᴴ) := by
  let hP := isGateProduct_liftAIGPrefix (β := β) aig aig.decls.size (Nat.le_refl _)
  exact ((hP.mul hU).mul hP.conjTranspose).mono (by omega)

end QuantumGates

end MPUCircuit
