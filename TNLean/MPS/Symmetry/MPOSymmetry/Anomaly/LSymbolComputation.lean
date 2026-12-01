/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Matrix.ComplexOfRing
import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction

/-!
# Computing action L-symbols from local identities

A local identity between the two action trees determines the selected L-symbol when the
target state is normal and has positive bond dimension. The required nonvanishing follows
from the actual action reduction. Ring-valued local identities can be transported into
the complex matrices before applying uniqueness.
-/

namespace MPOTensor.GroupFamily.ActionData

variable {α : Type*} [Fintype α] {G : Type} [Group G] {D : ℕ} {F : GroupFamily G α}
  {A : MPTensor α (Fin D)}

/-- A dressed scalar between the two action trees equals the selected L-symbol. -/
theorem eq_lSymbol_of_isDressedProportional (fd : FusionData F) (ad : ActionData F A)
    (hA : Kraus.IsNormal A) (hD : 0 < D) (hinv : ∀ g, FixesMPV (F.tensor g) A)
    (g h : G) {z : ℂ}
    (hz : MPTensor.IsDressedProportional (actTensor (mulTensor (F.tensor g) (F.tensor h)) A)
      (ad.actV g h) (ad.fuseV fd g h) z) :
    z = ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h : ℂˣ) : ℂ) := by
  obtain ⟨W, hW⟩ := ad.exists_isReduction_actV g h
  exact hz.eq_of_forall_exists_ne_zero
    (ad.isDressedProportional_lSymbol hA hinv () g h)
    (hW.exists_mul_evalWord_ne_zero hA hD)

end MPOTensor.GroupFamily.ActionData

namespace MPTensor

variable {R : Type*} [CommRing R]

/-- Equality of the dressed boundaries on each letter gives equality on every nonempty
word, by multiplication with its remaining letters. -/
theorem IsDressedProportional.of_forall_mul {α β₁ β₂ : Type*} [Fintype β₂] [DecidableEq β₂]
    {B : MPTensor α β₂} {L R' : Matrix β₁ β₂ ℂ} {z : ℂ}
    (h1 : ∀ i, L * B i = z • (R' * B i)) : IsDressedProportional B L R' z := by
  refine ⟨1, ?_⟩
  intro w hw
  cases w with
  | nil => simp at hw
  | cons i w =>
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc, h1, Matrix.smul_mul]

/-- A one-letter matrix identity over a coefficient ring determines dressed
proportionality after mapping into the complex numbers. -/
theorem isDressedProportional_complexOfRing_of_forall_mul (f : R →+* ℂ)
    {α β₁ β₂ : Type*} [Fintype β₂] [DecidableEq β₂]
    (B : α → Matrix β₂ β₂ R) (L R' : Matrix β₁ β₂ R) (z : R)
    (h1 : ∀ i, L * B i = z • (R' * B i)) :
    IsDressedProportional (fun i ↦ Matrix.complexOfRing f (B i))
      (Matrix.complexOfRing f L) (Matrix.complexOfRing f R') (f z) := by
  apply IsDressedProportional.of_forall_mul
  intro i
  rw [← Matrix.complexOfRing_mul, ← Matrix.complexOfRing_mul, h1, Matrix.complexOfRing_smul]

end MPTensor
