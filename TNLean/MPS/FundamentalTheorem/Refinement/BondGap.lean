/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.ProductTest
public import TNLean.MPS.FundamentalTheorem.Refinement.BondCut
import QICLean.Channel.Schmidt.Rank
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

/-!
# A gap above the minimum intermediate bond

Suppose independent bases on the two virtual legs exhibit a qubit stack
as a grid of four different local product probes per layer. If a physical
isometry fails to distribute the input qubits between the two registers,
its intermediate bond costs at least \(2^k\) more than the original \(4^k\).
This concerns two arbitrary tensors with an arbitrary rectangular inner bond.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι α β ν : Type*} [Fintype ι] [DecidableEq ι]

local notation "Bits" => (ι → Fin 2)
local notation "Cfg" => (ι → Fin 4)
local notation "Map" => Matrix (α × β) Bits ℂ

/-- The two subregisters give a complete input label. -/
def registers (A : Finset ι) : Bits ≃ (A → Fin 2) × (↥Aᶜ → Fin 2) where
  toFun x := (fun i ↦ x i.val, fun i ↦ x i.val)
  invFun u i := if h : i ∈ A then u.1 ⟨i, h⟩ else u.2 ⟨i, mem_compl.mpr h⟩
  left_inv x := by ext i; simp
  right_inv := by
    rintro ⟨u, v⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [i.property]
    · simp [mem_compl.mp i.property]

theorem probe_restrict (A : Finset ι) (z : ι → ℂ) (x : Bits) :
    probe (fun i : A ↦ z i.val) (registers A x).1 *
    probe (fun i : ↥Aᶜ ↦ z i.val) (registers A x).2 = probe z x := by
  let f (i : ι) := if x i = 0 then 1 - z i else z i
  change (∏ i : A, f i.val) * (∏ i : ↥Aᶜ, f i.val) = ∏ i, f i
  rw [← Finset.prod_subtype A (p := fun i ↦ i ∈ A) (fun _ ↦ Iff.rfl),
    ← Finset.prod_subtype Aᶜ (p := fun i ↦ i ∈ Aᶜ) (fun _ ↦ Iff.rfl),
    Finset.prod_mul_prod_compl]

theorem Splits.rank_output_le_one [Finite β] {W : Map} {A : Finset ι}
    (h : Splits W A) (z : ι → ℂ) : (output W z).rank ≤ 1 := by
  obtain ⟨L, R, he⟩ := h
  let l := L *ᵥ probe (fun i : A ↦ z i.val)
  let r := R *ᵥ probe (fun i : ↥Aᶜ ↦ z i.val)
  have hw : output W z = vecMulVec l r := by
    ext a b
    simp only [output, of_apply, vecMulVec_apply, l, r, mulVec, dotProduct,
      sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (registers A) _ _ fun x ↦ ?_
    rw [he, ← probe_restrict A z x]
    change _ * _ * (_ * _) = L a (fun i ↦ x i.val) * _ * (R b (fun i ↦ x i.val) * _)
    ring
  rw [hw]
  exact Matrix.rank_vecMulVec_le _ _

section Cost

variable [Fintype α] [Fintype β] {W : Matrix (α × β) (ι → Fin 2) ℂ}

/-- An isometric encoding never annihilates a probe. -/
theorem rank_output_pos (hW : Wᴴ * W = 1) (z : ι → ℂ) : 0 < (output W z).rank := by
  by_contra! hn
  obtain ⟨L, R, h⟩ := Matrix.exists_mul_eq_of_rank_le _ hn
  have he : W *ᵥ probe z = 0 := by
    funext ⟨a, b⟩
    change output W z a b = 0
    rw [← h, Matrix.mul_apply]
    simp
  apply probe_ne_zero z
  simpa only [mulVec_mulVec, hW, one_mulVec, mulVec_zero] using congrArg (Wᴴ *ᵥ ·) he

/-- The minimum bond cost given a grid of local rays. -/
noncomputable def cost (W : Map) (z : ι → Fin 4 → ℂ) : ℕ :=
  ∑ x : Cfg, (output W (fun i ↦ z i (x i))).rank

theorem cost_eq_of_splits (hW : Wᴴ * W = 1) (z : ι → Fin 4 → ℂ)
    {A : Finset ι} (h : Splits W A) : cost W z = 4 ^ Fintype.card ι := by
  have hr (x : Cfg) : (output W (fun i ↦ z i (x i))).rank = 1 :=
    le_antisymm (h.rank_output_le_one _) (rank_output_pos hW _)
  simp [cost, hr]

/-- **Bond gap.** If the input qubits cannot be distributed intact, the cost
exceeds the original virtual dimension by at least the full input dimension. -/
theorem cost_gap (hW : Wᴴ * W = 1) {z : ι → Fin 4 → ℂ}
    (hz : ∀ i, Function.Injective (z i)) (h : ¬ ∃ A, Splits W A) :
    4 ^ Fintype.card ι + 2 ^ Fintype.card ι ≤ cost W z := by
  classical
  let r (x : Cfg) := (output W (fun i ↦ z i (x i))).rank
  have hq : 2 ^ Fintype.card ι ≤ ∑ x, if 1 < r x then 1 else 0 := by
    simpa only [r, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole, Nat.cast_id] using
      le_entangled_card z hz h
  refine (Nat.add_le_add_left hq _).trans ?_
  have hc : 4 ^ Fintype.card ι = ∑ _ : Cfg, (1 : ℕ) := by simp
  rw [hc, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  change 1 + _ ≤ r x
  have hr : 0 < r x := rank_output_pos hW _
  split <;> omega

end Cost

variable [Fintype ν] [DecidableEq ν]

/-- Exact minimum bond for a stack with a diagonal representation by probes.
No isometry assumption is needed for the rank formula. -/
theorem fitsBond_iff_cost [Finite β] {B : Bits → Matrix ν ν ℂ}
    {U V : Matrix ν ν ℂ} (hu : IsUnit U) (hv : IsUnit V)
    (e : Cfg ≃ ν) (z : ι → Fin 4 → ℂ)
    (hB : ∀ c, U * B c * V = diagonal fun x ↦ probe (fun i ↦ z i (e.symm x i)) c)
    (W : Map) (r : ℕ) :
    FitsBond (fun a b ↦ ∑ c, W (a, b) c • B c) r ↔ cost W z ≤ r := by
  let M (x : ν) := output W (fun i ↦ z i (e.symm x i))
  have he : cost W z = ∑ x, (M x).rank := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp [M]
  rw [he]
  refine fitsBond_iff_sum_rank hu hv M (fun a b ↦ ?_) _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hB]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, M, output]
  · simp [Matrix.sum_apply, h]

end MPSTensor.LayerCut
