/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Projections
public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Binary
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Choosing the side of a relative letter

The conjugate relative letter spaces occur in order as the factors
of a divided word space. A normalized algebra puts each such space
entirely in the algebra or entirely in its commutant. Each side that
occurs then contains three complementary projections.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular Pencil

variable {A : Subalgebra F (End F V)} {B : (End F V)ˣ} {D j : ℕ}

section
omit [Module.Finite F V]

/-- The first divided layer shifted by `j` conjugations. -/
def letters (S : Submodule F (End F V)) (B : (End F V)ˣ) (j : ℕ) :
    Submodule F (End F V) := (layer S B 1).map (turn B ^ j)

/-- Prepending a letter after division by the reference power. -/
theorem layer_succ (S : Submodule F (End F V)) (B : (End F V)ˣ) (j : ℕ) :
    layer S B (j + 1) = letters S B j * layer S B j := by
  rw [add_comm, layer_add]
  rfl

/-- Every shifted letter space contains the identity. -/
theorem one_mem_letters (hb : B.val ∈ S) (j : ℕ) : 1 ∈ letters S B j := by
  refine ⟨1, identity_mem hb 1, ?_⟩
  rw [turn_pow, mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
    Units.inv_mul]

private theorem shift_eigen {μ : F} {v : V} (h : X v = μ • v) :
    turn B X ((B⁻¹).val v) = μ • (B⁻¹).val v := by
  rw [turn_apply, mul_apply_eq_comp, ← mul_apply_eq_comp B.val, Units.mul_inv,
    one_apply_eq_self, mul_apply_eq_comp, h, map_smul]

private theorem shift_diagonal (B : (End F V)ˣ) (h : Diagonal X) :
    Diagonal (turn B X) := by
  apply top_unique
  have hl : (⨆ μ : F, X.eigenspace μ) ≤
      (⨆ μ : F, (turn B X).eigenspace μ).comap (B⁻¹).val :=
    iSup_le fun μ _ hv ↦ Submodule.mem_iSup_of_mem μ
      (End.mem_eigenspace_iff.mpr (shift_eigen (End.mem_eigenspace_iff.mp hv)))
  rw [h] at hl
  intro v _
  have hm := hl (show B.val v ∈ (⊤ : Submodule F V) from Submodule.mem_top)
  rwa [Submodule.mem_comap, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at hm

private theorem shift_three (B : (End F V)ˣ) (h : HasThree X) : HasThree (turn B X) := by
  have hh (μ : F) (hm : X.HasEigenvalue μ) : (turn B X).HasEigenvalue μ := by
    obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
    refine End.hasEigenvalue_of_hasEigenvector (x := (B⁻¹).val v)
      ⟨End.mem_eigenspace_iff.mpr (shift_eigen hv.apply_eq_smul), fun hz ↦ hv.2 ?_⟩
    exact (End.isUnit_iff _).mp (B⁻¹).isUnit |>.1 (hz.trans (map_zero _).symm)
  obtain ⟨a, b, c, ha, hb, hc, hh'⟩ := h
  exact ⟨a, b, c, hh a ha, hh b hb, hh c hc, hh'⟩

private theorem side {U W : Submodule F (End F V)} (hs : ∀ Z ∈ T, Z ∈ U ∨ Z ∈ W) :
    T ≤ U ∨ T ≤ W := by
  by_cases h : T ≤ U
  · exact .inl h
  obtain ⟨X, hx, hu⟩ := Set.not_subset.mp h
  have hw := (hs X hx).resolve_left hu
  right
  intro Y hy
  rcases hs Y hy with hy' | hy'
  · exact (W.add_mem_iff_right hw).mp
      ((hs _ (T.add_mem hx hy)).resolve_left fun hh ↦ hu ((U.add_mem_iff_left hy').mp hh))
  exact hy'

end

variable (h : Failure S D N) (hb : B.val ∈ S)

include hb in
/-- Powers of a shifted relative letter remain in the normalizer. -/
theorem shifted_powers [Infinite F] (ht : IsNormalizedBy T S) (hx : X ∈ layer S B 1)
    (j n : ℕ) : ((turn B ^ j) X) ^ n ∈ lieNormalizer T := by
  induction j with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact relative_powers ht hb hx n
  | succ j ih =>
    have he (Y : End F V) (n : ℕ) : (turn B Y) ^ n = turn B (Y ^ n) := by
      induction n with
      | zero => simp [turn_apply]
      | succ n ih => rw [pow_succ, ih, pow_succ, turn_mul]
    rw [pow_succ', mul_apply_eq_comp, he]
    exact ht.lie_conj hb ih

include h hb
variable [IsAlgClosed F] [CharZero F]

/-- The entire letter space at a given position chooses a single
side of the commutant pair. -/
theorem letters_side (ht : IsNormalizedBy T S)
    (hl : lieNormalizer T ≤ lieNormalizer A.toSubmodule) (j : ℕ) :
    letters S B j ≤ A.toSubmodule ∨ letters S B j ≤ (commutant A).toSubmodule := by
  apply side
  rintro _ ⟨X, hx, rfl⟩
  apply spectral_choice (ht.lie_pow_eq_top hb h.full) hl _ (shifted_powers hb ht hx j)
  induction j with
  | zero => simpa using h.diagonal hb hx
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact shift_diagonal B ih

/-- Any algebra containing one shifted letter space contains a
three-way splitting. -/
theorem letters_split (hj : letters S B j ≤ A.toSubmodule) : Nonempty (Split A.toSubmodule) := by
  obtain ⟨X, hx, ht⟩ := h.exists_three hb
  have hm : (turn B ^ j) X ∈ A := hj (Submodule.mem_map_of_mem hx)
  have hd := h.diagonal hb hx
  have hh (n : ℕ) : Diagonal ((turn B ^ n) X) ∧ HasThree ((turn B ^ n) X) := by
    induction n with
    | zero => simpa using And.intro hd ht
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ⟨shift_diagonal B ih.1, shift_three B ih.2⟩
  exact split_of_three (hh j).1 (hh j).2 (A.pow_mem hm)

end MPSTensor.WordGrowth.Corners
