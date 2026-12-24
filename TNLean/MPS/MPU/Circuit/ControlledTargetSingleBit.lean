/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Core.Qudit
public import QICLean.Circuit.Model.Unitary
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Circuit.Protocol.ZeroRegister.GateCount

/-!
# A target gate selected by one qubit

A fixed target unitary selected by one computed bit acts on the target
and that bit alone. Synthesis on these sites bounds the cost independently
of the number of input or scratch qubits. This gives the gate bound for an
individual selected operation in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit

namespace MPUCircuit

variable {T C : Type} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C]

/-- The target wires together with the single control wire `b`. -/
def targetAndControl (b : C) : T ⊕ Unit ↪ T ⊕ C where
  toFun := Sum.elim Sum.inl (fun _ ↦ Sum.inr b)
  inj' := by
    intro x y h
    rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · contradiction
    · contradiction
    · rfl

/-- Configurations of the target wires and one control wire, as a control label and a target
configuration. -/
def targetAndControlEquiv : (T ⊕ Unit → Bool) ≃ Fin 2 × (T → Bool) :=
  ((Equiv.sumArrowEquivProdArrow T Unit Bool).trans (Equiv.prodComm _ _)).trans
    (((Equiv.funUnique Unit Bool).trans finTwoEquiv.symm).prodCongr (Equiv.refl _))

/-- The gate on the target register selected by the single control qubit `b`. -/
noncomputable def targetControlledByBit (b : C) (U : Matrix (T → Bool) (T → Bool) ℂ) :
    Matrix (T ⊕ C → Bool) (T ⊕ C → Bool) ℂ :=
  placeAlong (X := fun _ ↦ Bool) (targetAndControl b)
    (reindex targetAndControlEquiv.symm targetAndControlEquiv.symm (Qubit.controlled U))

/-- Matrix entries preserve the control word and select the target
operator according to the value of the distinguished qubit. -/
theorem targetControlledByBit_apply (b : C) (U : Matrix (T → Bool) (T → Bool) ℂ)
    (x y : T ⊕ C → Bool) :
    targetControlledByBit b U x y =
      if (fun j ↦ x (.inr j)) = (fun j ↦ y (.inr j)) then
        (if x (.inr b) then U else 1) (fun j ↦ x (.inl j)) (fun j ↦ y (.inl j))
      else 0 := by
  classical
  have hoff : (∀ v, (∀ u, targetAndControl (T := T) b u ≠ v) → x v = y v) ↔
      (∀ j ≠ b, x (.inr j) = y (.inr j)) := by
    constructor
    · intro h j hj
      refine h (.inr j) ?_
      rintro (a | ⟨⟩) he
      · contradiction
      · exact hj (Sum.inr.inj he).symm
    · intro h v hv
      rcases v with v | j
      · exact (hv (.inl v) rfl).elim
      · exact h j (fun he ↦ hv (.inr ()) (congrArg Sum.inr he.symm))
  rw [targetControlledByBit, placeAlong_apply]
  by_cases h : ∀ j ≠ b, x (Sum.inr j) = y (Sum.inr j)
  · rw [ite_eq_left (hoff.mpr h), reindex_apply, submatrix_apply, Qubit.controlled_apply]
    have heq : ((fun j ↦ x (Sum.inr j)) = fun j ↦ y (Sum.inr j)) ↔
        x (.inr b) = y (.inr b) := by
      refine ⟨fun hxy ↦ congrFun hxy b, fun hb ↦ funext fun j ↦ ?_⟩
      by_cases hj : j = b
      · simpa only [hj] using hb
      · exact h j hj
    rw [if_congr heq rfl rfl]
    change (if finTwoEquiv.symm (x (.inr b)) = finTwoEquiv.symm (y (.inr b)) then
        (if finTwoEquiv.symm (x (.inr b)) = 1 then
          U (fun j ↦ x (.inl j)) (fun j ↦ y (.inl j))
        else (1 : Matrix (T → Bool) (T → Bool) ℂ)
          (fun j ↦ x (.inl j)) (fun j ↦ y (.inl j))) else 0) = _
    simp only [Equiv.apply_eq_iff_eq]
    cases x (Sum.inr b) <;> simp [finTwoEquiv]
  · have hne : (fun j ↦ x (.inr j)) ≠ (fun j ↦ y (.inr j)) :=
      fun he ↦ h (fun j _ ↦ congrFun he j)
    rw [ite_eq_right (fun ha ↦ h (hoff.mp ha)), ite_eq_right hne]

/-- A target unitary controlled by one qubit has a synthesis cost bounded
in terms of the target register alone. -/
theorem isGateProduct_targetControlledByBit (b : C) {U : Matrix (T → Bool) (T → Bool) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) :
    IsGateProduct (X := fun _ ↦ Bool) (Geometry.sitesAndPairs (T ⊕ C) 1 1)
      (6 * (2 ^ (Fintype.card T + 1) : ℕ) ^ 4) (targetControlledByBit b U) := by
  classical
  let w : T ⊕ Unit ↪ T ⊕ C := targetAndControl b
  let V : Matrix (T ⊕ Unit → Bool) (T ⊕ Unit → Bool) ℂ :=
    reindex targetAndControlEquiv.symm targetAndControlEquiv.symm (Qubit.controlled U)
  have hV : V ∈ unitaryGroup _ ℂ :=
    reindex_mem_unitaryGroup _ _ (Qubit.controlled_mem_unitaryGroup hU)
  have hne : (Finset.univ.map w).Nonempty := ⟨w (.inr ()), by simp⟩
  change IsGateProduct _ _ (placeAlong (X := fun _ ↦ Bool) w V)
  have hVu : placeAlong (X := fun _ ↦ Bool) w V ∈ unitaryGroup _ ℂ :=
    placeAlong_mem_unitaryGroup w hV
  have hVs : placeAlong (X := fun _ ↦ Bool) w V ∈
      supportedOperators (fun _ ↦ Bool) (Finset.univ.map w) :=
    placeAlong_mem_supportedOperators (X := fun _ ↦ Bool) w V
  refine (IsGateProduct.sitesAndPairs_of_mem_supportedOperators
    (X := fun _ ↦ Bool) 1 1 hne hVu hVs).mono ?_
  rw [mul_one]
  simpa only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_map, Fintype.card_sum, Fintype.card_unit] using
    (unitaryGateCount_le (X := fun _ : ↥(Finset.univ.map w) ↦ Bool) (fun _ ↦
      show 2 ≤ Fintype.card Bool by simp))

end MPUCircuit
