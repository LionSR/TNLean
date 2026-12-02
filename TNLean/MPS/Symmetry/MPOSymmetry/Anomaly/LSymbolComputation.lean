/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Matrix.ComplexOfRing
import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction
import TNLean.MPS.Transfer.ReductionExistence

/-!
# Computing action L-symbols from local identities

A local identity between the two action trees determines the selected L-symbol when the
target state is normal and has positive bond dimension. The required nonvanishing follows
from the actual action reduction. Ring-valued local identities can be transported into
the complex matrices before applying uniqueness. In addition, a possibly non-normal
invariant lifting sharing all positive-length periodic vectors with a normal tensor
transports its dressed tree scalars to the normal tensor's selected L-symbol up to a
scalar two-coboundary.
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

/-- **General reduction transport of `L`-symbols**: if an `F`-invariant tensor `B` (not necessarily
normal) has `ActionData` whose double-action trees are dressed proportional with scalars
`lam (g, h)`, and `A` is any normal positive-dimensional MPS tensor with `SameMPV₂Pos B A`, then
the selected `L`-symbol of any `ActionData F A` differs from `lam` by a two-coboundary.
Source: Molnár–Ge–Schuch–Cirac (`arXiv:1706.07329v2`, Proposition 20 and Theorem 22);
Stephen (`arXiv:2404.15883`, Section 6.3). -/
theorem exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos
    {G : Type} [Group G] {d D_B D_A : ℕ} {F : GroupFamily G (Fin d)} (fd : FusionData F)
    {B : MPSTensor d D_B} (adB : ActionData F B) (hinvB : ∀ g, FixesMPV (F.tensor g) B)
    {A : MPSTensor d D_A} (hA : Kraus.IsNormal A) (hDA : 0 < D_A)
    (hSame : MPTensor.SameMPV₂Pos B A) (adA : ActionData F A) (lam : G × G → ℂˣ)
    (hB : ∀ g h, MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) B)
      (adB.actV g h) (adB.fuseV fd g h) (lam (g, h) : ℂ)) :
    ∃ γ : G → ℂˣ, ∀ g h : G,
      PermutationCochains.twoCochainEquiv.symm (adA.lSymbol fd) () g h =
        γ g * γ h * (γ (g * h))⁻¹ * lam (g, h) := by
  have : NeZero D_A := ⟨hDA.ne'⟩
  obtain ⟨P, Q, hPQ⟩ := MPSTensor.exists_isReduction_of_isNormal_of_sameMPV₂Pos A B hA hSame
  have hinvA : ∀ g, FixesMPV (F.tensor g) A := fun g N hN ↦ by
    simpa only [show (fun τ : Fin N → Fin d ↦ MPTensor.mpv B τ) = fun τ ↦ MPTensor.mpv A τ from
      funext (hSame N hN)] using hinvB g N hN
  have hex (g : G) : ∃ z : ℂ, z ≠ 0 ∧
      MPTensor.IsDressedProportional (actTensor (F.tensor g) B)
        (adA.V g * idKron (F.bondDim g) P) (P * adB.V g) z :=
    ((hPQ.actTensor_idKron (F.tensor g)).trans (adA.isReduction g)).exists_isDressedProportional
      ((adB.isReduction g).trans hPQ) hA ((hinvA g).sameMPV₂Pos_actTensor hSame)
  choose z hz hγ using hex
  refine ⟨fun g ↦ Units.mk0 (z g) (hz g), fun g h ↦ ?_⟩
  have hActStep : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) B)
      (adA.actV g h * idKron (F.bondDim g * F.bondDim h) P) (P * adB.actV g h) (z h * z g) := by
    have h1 := ((hγ h).actTensor_idKron (F.tensor g)).mul_left (adA.V g)
    have h2 := (hγ g).pullback ((adB.isReduction h).actTensor_idKron (F.tensor g))
      (((hinvB g).sameMPV₂Pos_actTensor ((hinvB h).sameMPV₂Pos_actTensor (.refl B))).trans
        ((hinvB g).sameMPV₂Pos_actTensor (.refl B)).symm)
    have h12 : MPTensor.IsDressedProportional (actTensor (F.tensor g) (actTensor (F.tensor h) B))
        (adA.V g * idKron (F.bondDim g) (adA.V h) * idKron (F.bondDim g) (idKron (F.bondDim h) P))
        (P * (adB.V g * idKron (F.bondDim g) (adB.V h))) (z h * z g) := by
      simp only [idKron_mul, Matrix.mul_assoc] at h1 h2 ⊢; exact h1.trans h2
    have h3 := h12.of_intertwine (mulTensorAssocMatrix_mul_invMatrix _ _ _)
      (mulTensorAssocInvMatrix_mul_matrix _ _ _)
      (actTensor_mulTensor_mul_assocMatrix (F.tensor g) (F.tensor h) B)
    simpa only [ActionData.actV, Matrix.mul_assoc,
      ← assocInv_mul_idKron (F.bondDim g) (F.bondDim h) P] using h3
  have hFuseStep : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) B)
      (adA.fuseV fd g h * idKron (F.bondDim g * F.bondDim h) P) (P * adB.fuseV fd g h)
      (z (g * h)) := by
    have h0 := (hγ (g * h)).pullback ((fd.isReduction g h).actTensor_kronId B)
      ((((hinvB g).mulTensor (hinvB h)).sameMPV₂Pos_actTensor (.refl B)).trans
        ((hinvB (g * h)).sameMPV₂Pos_actTensor (.refl B)).symm)
    simpa only [ActionData.fuseV, Matrix.mul_assoc, ← kronId_mul_idKron (fd.V g h) P] using h0
  have hPathA := ((adA.isDressedProportional_lSymbol (fd := fd) hA hinvA () g h).pullback
    (hPQ.actTensor_idKron (mulTensor (F.tensor g) (F.tensor h)))
    ((((hinvA g).mulTensor (hinvA h)).sameMPV₂Pos_actTensor hSame).trans
      (((hinvA g).mulTensor (hinvA h)).sameMPV₂Pos_actTensor (.refl A)).symm)).trans hFuseStep
  obtain ⟨Wact, hWact⟩ := adA.exists_isReduction_actV g h
  have hEqVal := hPathA.eq_of_forall_exists_ne_zero (hActStep.trans ((hB g h).mul_left P))
    (((hPQ.actTensor_idKron (mulTensor (F.tensor g) (F.tensor h))).trans
      hWact).exists_mul_evalWord_ne_zero hA hDA)
  apply Units.ext
  have hgh0 : z (g * h) ≠ 0 := hz (g * h)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact mul_right_cancel₀ hgh0 (by
    calc ((PermutationCochains.twoCochainEquiv.symm (adA.lSymbol fd) () g h : ℂˣ) : ℂ) * z (g * h)
        = z h * z g * (lam (g, h) : ℂ) := hEqVal
      _ = z g * z h * (z (g * h))⁻¹ * (lam (g, h) : ℂ) * z (g * h) := by field_simp)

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
