/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocks
import TNLean.MPS.Operator.ActionTensorReduction

/-!
# An anomalous group of matrix product operators has no invariant normal state

Single-block (`X = Unit`) specialization of `PermutedBlocks`: if `g ↦ O_g` is a group of matrix
product operators with normal tensors and the exact operator law `O_g O_h = O_{gh}` on every
nonempty chain, and `A` is a normal matrix product state tensor whose periodic vector is invariant,
`O_g |V_N(A)⟩ = |V_N(A)⟩` for every `g` and every `N > 0`, then viewing `ActionData F A` as a
one-block `BlockActionData F (fun _ : Unit ↦ A)` specializes the permuted-block L-symbol
compatibility (`eq:omega_and_Ls`) to `L(g,hk) L(h,k) = ω(g,h,k) L(g,h) L(gh,k)`, forcing `ω` to
be a multiplicative three-coboundary.

## References

* arXiv:2502.20257, `main.tex` line 1545 and lines 1875--1925 (`eq:defL`, `eq:omega_and_Ls`).
* arXiv:2203.12563, `REsubmission.tex` line 738 and `sec:PBC`, lines 994--1129.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

namespace GroupFamily

universe u

variable {α : Type*} [Fintype α] {G : Type u} [Group G] {F : GroupFamily G α}
  {D : ℕ} {A : MPTensor α (Fin D)}

/-! ### Invariance -/

/-- The periodic operators of `T` fix the periodic vector of `A` at every positive length.

Source: arXiv:2203.12563, line 1064, with `y = x`. -/
def FixesMPV {D₁ : ℕ} (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D)) : Prop :=
  CarriesMPV T A A

/-- A product of two operators fixing a vector fixes it. -/
theorem FixesMPV.mulTensor {D₁ D₂ : ℕ} {M : MPTensor (α × α) (Fin D₁)}
    {N : MPTensor (α × α) (Fin D₂)}
    (hM : FixesMPV M A) (hN : FixesMPV N A) : FixesMPV (mulTensor M N) A :=
  CarriesMPV.mulTensor (B := A) hM hN

/-- An action tensor of an operator fixing `A`, applied to a state with the positive-length
vectors of `A`, again has the positive-length vectors of `A`. -/
theorem FixesMPV.sameMPV₂Pos_actTensor {D₁ D₂ : ℕ} {T : MPTensor (α × α) (Fin D₁)}
    {B : MPTensor α (Fin D₂)}
    (hT : FixesMPV T A) (hB : MPTensor.SameMPV₂Pos B A) :
    MPTensor.SameMPV₂Pos (actTensor T B) A :=
  CarriesMPV.sameMPV₂Pos_actTensor (B := A) hT hB

/-! ### Action tensors -/

/-- A choice of action tensors: for every group element `g`, a reduction `(V_g, W_g)` of the
action tensor `O_g · A` onto `A`.

Source: arXiv:2203.12563, equation `mpoMPSsten`, lines 1066--1090; arXiv:2502.20257,
`eq:action_exterior` and `eq:action_interior`. -/
structure ActionData (F : GroupFamily G α) (A : MPTensor α (Fin D)) where
  /-- The left action tensor of `g`. -/
  V : ∀ g : G, Matrix (Fin D) (Fin (F.bondDim g * D)) ℂ
  /-- The right action tensor of `g`. -/
  W : ∀ g : G, Matrix (Fin (F.bondDim g * D)) (Fin D) ℂ
  isReduction : ∀ g, MPTensor.IsReduction (actTensor (F.tensor g) A) A (V g) (W g)

omit [Group G] in
/-- **Existence of action tensors** for a normal state of positive bond dimension fixed by
every operator of the family (arXiv:2203.12563, `mpoMPSsten`, citing arXiv:1706.07329v2,
Proposition 20). -/
theorem nonempty_actionData (hA : Kraus.IsNormal A) (hD : 0 < D)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) : Nonempty (ActionData F A) := by
  choose V W h using fun g ↦
    exists_isReduction_actTensor_of_isNormal (F.tensor g) A A hA hD (hinv g)
  exact ⟨⟨V, W, fun g ↦ (h g).1⟩⟩

namespace ActionData

variable (fd : FusionData F) (ad : ActionData F A)

/-- View a single invariant state's action reductions as a one-block action. -/
def toBlockActionData (ad : ActionData F A) : BlockActionData F (fun _ : Unit ↦ A) where
  V g _ := ad.V g
  W g _ := ad.W g
  isReduction g _ := ad.isReduction g

/-- The left boundary of the reduction of `(O_g O_h) · A` onto `A` by two successive action
tensors: `V_g (1 ⊗ V_h) a⁻¹`, with `a` the bond associator.

Source: arXiv:2502.20257, `eq:defL`, `main.tex` lines 1905--1913. -/
noncomputable def actV (g h : G) :
    Matrix (Fin D) (Fin (F.bondDim g * F.bondDim h * D)) ℂ :=
  ad.V g * idKron (F.bondDim g) (ad.V h) * mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D

/-- The left boundary of the reduction of `(O_g O_h) · A` onto `A` by the fusion tensor of
`(g, h)` followed by the action tensor of `gh`: `V_{gh} (V_{g,h} ⊗ 1)`.

Source: arXiv:2502.20257, `eq:defL`, `main.tex` lines 1905--1913. -/
noncomputable def fuseV (g h : G) :
    Matrix (Fin D) (Fin (F.bondDim g * F.bondDim h * D)) ℂ :=
  ad.V (g * h) * kronId (fd.V g h) D

private theorem toBlockActionData_actV (x : Unit) (g h : G) :
    ad.toBlockActionData.actV g h x = ad.actV g h := rfl

private theorem toBlockActionData_fuseV (x : Unit) (g h : G) :
    ad.toBlockActionData.fuseV fd g h x = ad.fuseV fd g h := by
  have hc : castIndex (fun _ : Unit ↦ D) (mul_smul g h x) = 1 := by
    ext a b; simp [castIndex, PEquiv.toMatrix_apply, Matrix.one_apply]
  rw [BlockActionData.fuseV, hc, Matrix.one_mul]; rfl

omit [Group G] in
/-- Acting with `h` and then with `g` gives a reduction of `(O_g O_h) · A` onto `A` with left
boundary `actV g h`. -/
theorem exists_isReduction_actV (g h : G) : ∃ W, MPTensor.IsReduction
    (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) A (ad.actV g h) W :=
  ⟨_, (((ad.isReduction h).actTensor_idKron (F.tensor g)).trans
    (ad.isReduction g)).actTensor_assoc_left⟩

/-- Fusing `g` with `h` and then acting with `gh` gives a reduction of `(O_g O_h) · A` onto `A`
with left boundary `fuseV g h`. -/
theorem exists_isReduction_fuseV (g h : G) : ∃ W, MPTensor.IsReduction
    (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) A (ad.fuseV fd g h) W := by
  simpa only [toBlockActionData_fuseV] using ad.toBlockActionData.exists_isReduction_fuseV fd g h ()

end ActionData

end GroupFamily

/-! ### The L-symbol

L-symbols are indexed by groups in `Type`, the universe of Mathlib's group cohomology. -/

namespace GroupFamily

open scoped ScalarCohomology

variable {α : Type*} [Fintype α] {G : Type} [Group G] {F : GroupFamily G α}
  {D : ℕ} {A : MPTensor α (Fin D)}

namespace ActionData

variable (fd : FusionData F) (ad : ActionData F A)

/-- **The L-symbol of a single invariant block**: the permutation two-cochain
whose label value `L(g,h)` is the nonzero scalar with
`actV g h ~ L(g,h) · fuseV g h` against long words of `(O_g O_h) · A`
(`MPOTensor.GroupFamily.ActionData.isDressedProportional_lSymbol`). It is set to
one if no such scalar exists, which does not happen for a normal invariant state.

Source: arXiv:2502.20257, `eq:defL`, `main.tex` lines 1905--1913; arXiv:2203.12563,
`sec:PBC`, line 1091. -/
noncomputable def lSymbol : G × G → PermutationCochains.representation G Unit ℂˣ :=
  ad.toBlockActionData.lSymbol fd

/-- Label-coordinate evaluation of the single-block L-symbol. -/
@[simp]
theorem twoCochainEquiv_symm_lSymbol (x : Unit) (g h : G) :
    PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h =
      MPSTensor.dressedScalar (actTensor (mulTensor (F.tensor g) (F.tensor h)) A) (ad.actV g h)
        (ad.fuseV fd g h) := by
  rw [lSymbol, BlockActionData.twoCochainEquiv_symm_lSymbol, toBlockActionData_fuseV]; rfl

variable {fd ad}

/-- **The defining relation of the L-symbol**: for a normal state fixed by every operator of the
family, `actV g h ~ L(g,h) · fuseV g h` against long words of `(O_g O_h) · A`.

Source: arXiv:2502.20257, `eq:defL`, `main.tex` lines 1905--1913. -/
theorem isDressedProportional_lSymbol (hA : Kraus.IsNormal A)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (x : Unit) (g h : G) :
    MPTensor.IsDressedProportional (actTensor (mulTensor (F.tensor g) (F.tensor h)) A)
      (ad.actV g h) (ad.fuseV fd g h)
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) := by
  simpa only [toBlockActionData_actV, toBlockActionData_fuseV, lSymbol] using
    ad.toBlockActionData.isDressedProportional_lSymbol (fd := fd) (fun _ ↦ hA) (fun g _ ↦ hinv g)
      x g h

/-- **Compatibility of the L-symbols with the anomaly three-cocycle** for a single invariant
block (arXiv:2502.20257, `eq:omega_and_Ls`, `main.tex` lines 1920--1923; arXiv:2203.12563,
`pentagongroups` and line 1129): `d₂₃ L = constCochain ω`, that is,
`L(g,hk) L(h,k) = ω(g,h,k) L(g,h) L(gh,k)`. -/
theorem d₂₃_lSymbol (hF : F.IsNormalRepresentation) (hA : Kraus.IsNormal A)
    (hD : 0 < D) (hinv : ∀ g, FixesMPV (F.tensor g) A) :
    groupCohomology.d₂₃ (PermutationCochains.representation G Unit ℂˣ) (ad.lSymbol fd) =
      PermutationCochains.constCochain (G := G) (X := Unit) fd.omega :=
  ad.toBlockActionData.d₂₃_lSymbol hF (fun _ ↦ hA) (fun _ ↦ hD) (fun g _ ↦ hinv g)

/-- **An invariant normal state forces a trivial anomaly.** If a group of matrix product
operators with normal tensors fixes the periodic vector of a normal matrix product state of
positive bond dimension at every positive length, then the anomaly three-cocycle of every
choice of fusion tensors is a multiplicative three-coboundary.

Source: arXiv:2502.20257, `main.tex` line 1545 and lines 1920--1925; arXiv:2203.12563,
`REsubmission.tex` line 738 and `sec:PBC`, lines 1064--1129. -/
theorem _root_.MPOTensor.GroupFamily.IsNormalRepresentation.isMulCoboundary₃_omega_of_invariant
    (hF : F.IsNormalRepresentation) (fd : FusionData F) (hA : Kraus.IsNormal A) (hD : 0 < D)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) :
    groupCohomology.IsMulCoboundary₃ fd.omega := by
  simpa using hF.isMulCoboundary₃_comap_omega_of_fixed fd (X := Unit) (D := fun _ ↦ D)
    (A := fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ hD) (fun g _ ↦ hinv g) (MonoidHom.id G) ()
    fun _ ↦ rfl

end ActionData

/-- **An anomalous group has no invariant normal state.** If the anomaly three-cocycle of some
choice of fusion tensors is not a three-coboundary, then no normal matrix product state of
positive bond dimension has its periodic vector fixed by every operator of the group at every
positive length.

Source: arXiv:2502.20257, `main.tex` line 1545; arXiv:2203.12563, `REsubmission.tex`
line 738. -/
theorem IsNormalRepresentation.not_exists_invariant_of_not_isMulCoboundary₃
    (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (hω : ¬ groupCohomology.IsMulCoboundary₃ fd.omega) :
    ¬ ∃ (D : ℕ) (A : MPTensor α (Fin D)), 0 < D ∧ Kraus.IsNormal A ∧
      ∀ g, FixesMPV (F.tensor g) A :=
  fun ⟨_, _, hD, hA, hinv⟩ ↦ hω (hF.isMulCoboundary₃_omega_of_invariant fd hA hD hinv)

end GroupFamily

end MPOTensor
