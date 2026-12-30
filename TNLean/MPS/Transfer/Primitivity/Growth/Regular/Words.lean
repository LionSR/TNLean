/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Conjugation
public import TNLean.MPS.Transfer.Primitivity.Growth.Commutator

/-!
# Word spaces divided by a unit

For an invertible letter `B` write `Fⱼ = B⁻ʲ Sʲ`. These spaces are
nested, and `Fᵢ₊ⱼ = Δʲ(Fᵢ) Fⱼ` with `Δ(X)=B⁻¹XB`. The difference
image of `Fⱼ` lies in `Fⱼ₊₁`, and it already lies in `Fⱼ` exactly
when the shifts coincide.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {B : (End F V)ˣ} {i j : ℕ}

omit [Module.Finite F V]

/-- Words with the reference power divided out on the left. -/
def layer (S : Submodule F (End F V)) (B : (End F V)ˣ) (j : ℕ) : Submodule F (End F V) :=
  (S ^ j).comap (mulLeft F (B.val ^ j))

/-- Differences of conjugate words in a layer. -/
def flag (S : Submodule F (End F V)) (B : (End F V)ˣ) (j : ℕ) : Submodule F (End F V) :=
  (layer S B j).map (diff B)

/-- Restore the reference power. -/
theorem mem_layer : X ∈ layer S B j ↔ B.val ^ j * X ∈ S ^ j := Iff.rfl

/-- The first layer is the relative letter space. -/
theorem mem_one : X ∈ layer S B 1 ↔ B.val * X ∈ S := by rw [mem_layer, pow_one, pow_one]

/-- Division by the reference power takes a word to its layer. -/
theorem divide_mem (hx : X ∈ S ^ j) (B : (End F V)ˣ) :
    (B⁻¹).val ^ j * X ∈ layer S B j := by
  rw [mem_layer, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    inv_pow, Units.mul_inv, one_mul]
  exact hx

/-- At length zero the reference power has no effect. -/
theorem layer_zero (S : Submodule F (End F V)) (B : (End F V)ˣ) : layer S B 0 = 1 := by
  ext X
  simp only [mem_layer, pow_zero, one_mul]

/-- Fullness can be tested after division. -/
theorem layer_eq_top : layer S B j = ⊤ ↔ S ^ j = ⊤ := by
  constructor
  · intro ht
    apply top_unique
    intro X _
    have h := mem_layer.mp (show (B⁻¹).val ^ j * X ∈ layer S B j from ht.symm ▸ Submodule.mem_top)
    rwa [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
      Units.mul_inv, one_mul] at h
  intro ht
  exact top_unique fun _ _ ↦ mem_layer.mpr (ht.symm ▸ Submodule.mem_top)

/-- Conjugation moves a letter across the reference power. -/
theorem slide (B : (End F V)ˣ) (j : ℕ) (X : End F V) :
    B.val ^ j * (turn B ^ j) X = X * B.val ^ j := by
  rw [turn_pow, ← mul_assoc, ← mul_assoc, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv, one_mul]

/-- The product rule for two divided words. -/
theorem product_mem (hx : X ∈ layer S B i) (hy : Y ∈ layer S B j) :
    (turn B ^ j) X * Y ∈ layer S B (i + j) := by
  rw [mem_layer, pow_add, pow_add, mul_assoc, ← mul_assoc (B.val ^ j), slide,
    mul_assoc X, ← mul_assoc]
  exact Submodule.mul_mem_mul (mem_layer.mp hx) (mem_layer.mp hy)

/-- Every divided word is a linear combination of these products. -/
theorem layer_add (S : Submodule F (End F V)) (B : (End F V)ˣ) (i j : ℕ) :
    layer S B (i + j) = (layer S B i).map (turn B ^ j) * layer S B j := by
  apply le_antisymm
  · let U := (layer S B i).map (turn B ^ j) * layer S B j
    have hl (Z : End F V) (hz : Z ∈ S ^ i * S ^ j) : (B⁻¹).val ^ (i + j) * Z ∈ U := by
      refine Submodule.mul_induction_on hz
        (C := fun Z ↦ (B⁻¹).val ^ (i + j) * Z ∈ U) (fun X hx Y hy ↦ ?_) ?_
      · have hm := Submodule.mul_mem_mul
          (Submodule.mem_map_of_mem (f := turn B ^ j) (divide_mem hx B)) (divide_mem hy B)
        rw [turn_pow] at hm
        simpa only [← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_cancel_left, mul_assoc,
          pow_add, add_comm i j] using hm
      · intro X Y hx hy
        rw [mul_add]
        exact U.add_mem hx hy
    intro X hx
    have hm := hl _ (by rw [← pow_add]; exact mem_layer.mp hx)
    rwa [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
      Units.inv_mul, one_mul] at hm
  intro Z hz
  refine Submodule.mul_induction_on hz (fun A ha C hc ↦ ?_)
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  obtain ⟨X, hx, rfl⟩ := ha
  exact product_mem hx hc

/-- Each layer contains the identity when the reference is a letter. -/
theorem identity_mem (hb : B.val ∈ S) (i : ℕ) : 1 ∈ layer S B i := by
  rw [mem_layer, mul_one]
  exact S.pow_mem_pow hb _

/-- Extending on the left gives nested layers. -/
theorem layer_step (hb : B.val ∈ S) (j : ℕ) : layer S B j ≤ layer S B (j + 1) := by
  intro X hx
  rw [mem_layer, pow_succ', pow_succ', mul_assoc]
  exact Submodule.mul_mem_mul hb (mem_layer.mp hx)

/-- Extending on the right gives conjugation by the reference letter. -/
theorem turn_mem (hb : B.val ∈ S) (hx : X ∈ layer S B j) : turn B X ∈ layer S B (j + 1) := by
  simpa only [pow_one, mul_one] using product_mem hx (identity_mem hb 1)

/-- The difference flag lies in the next layer. -/
theorem flag_le (hb : B.val ∈ S) (j : ℕ) : flag S B j ≤ layer S B (j + 1) := by
  rintro _ ⟨X, hx, rfl⟩
  exact Submodule.sub_mem _ (turn_mem hb hx) (layer_step hb j hx)

/-- Separation forces a new difference outside the current layer. -/
theorem flag_not_le (h : Separates S B.val B.val j) : ¬ flag S B j ≤ layer S B j := by
  intro hl
  apply h
  rintro _ ⟨X, hx, rfl⟩
  have hu := divide_mem hx B
  have hv : turn B ((B⁻¹).val ^ j * X) ∈ layer S B j := by
    simpa only [diff_apply, sub_add_cancel] using Submodule.add_mem _
      (hl (Submodule.mem_map_of_mem hu)) hu
  refine ⟨_, mem_layer.mp hv, ?_⟩
  rw [mulLeft_apply, mulRight_apply, ← mul_assoc, ← pow_succ' B.val j]
  rw [turn_apply, pow_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.mul_inv_cancel_right,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv, one_mul]

end MPSTensor.WordGrowth.Regular
