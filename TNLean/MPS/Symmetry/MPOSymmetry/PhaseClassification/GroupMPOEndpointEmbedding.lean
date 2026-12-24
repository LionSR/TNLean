/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.ExactGroupAdapter
public import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv
public import TNLean.MPS.Symmetry.GappedPath.GappedInteractionPathComposition
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse
public import TNLean.MPS.Operator.Fusion.BoundaryZipper
public import TNLean.MPS.Operator.BoundaryActionTreeEntries
public import TNLean.MPS.Symmetry.GappedPath.PolarDeformation
public import TNLean.MPS.Operator.Boundary.NormalAdjointBoundary
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPO
public import TNLean.MPS.CanonicalForm.SimpleMPU.GroupRepresentation
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.ArbitraryPhysicalMixedInteraction
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalCanonicalGroundPath
public import TNLean.MPS.Symmetry.GappedPath.CanonicalInjectiveGappedPath
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction
public import TNLean.MPS.Operator.Boundary.BoundaryBlockFusion
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedMPO
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.SingleBlockLSymbolGauge
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
import TNLean.MPS.Operator.ActionTensorReduction
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Algebra.Combinatorics.FinSum

/-!
# Injective states with an exact finite-group MPO symmetry

An injective state with one-dimensional action multiplicities under a finite group of matrix
product operators (`ExactGroupMPOEndpoint`). The entries of its action `L`-matrix are the values
of its action associator, and a change of basis in the multiplicity spaces multiplies the
associator by a two-coboundary. `EndpointFusionEmbedding` transports the state and its associator
along a physical isometry.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Sections 3 and 5 (`defphase`,
lines 538–548, 640–761, 1255–1264, and 1582–1689).
-/

@[expose] public section

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPTensor ScalarCohomology
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)
open scoped BigOperators Matrix MatrixOrder ComplexOrder ScalarCohomology

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-- The one-point type is `Fin 1`. -/
def unitEquivFinOne : Unit ≃ Fin 1 :=
  ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun x => (Fin.eq_zero x).symm⟩

/-- Reindex a single-block biorthogonal action decomposition as a `Fin 1 × Fin m` block family. -/
theorem singleBlockBiorthogonal {d D χ m : ℕ} {O : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ} {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m => A) V W) :
    IsBiorthogonalDecomposition (actTensor O A) (fun _ : (_ : Fin 1) × Fin m => A)
      (fun q => V q.2) (fun q => W q.2) :=
  ⟨fun q => h.retract q.2, fun q₁ q₂ hq => h.orthogonal q₁.2 q₂.2 fun h2 => hq (by
      cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h2)),
    fun p => by rw [h.letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩

private theorem blockActionData_ext {G : Type} [Group G] {d : ℕ} {F : GroupFamily G (Fin d)}
    {X : Type} [MulAction G X] {D : X → ℕ} {A : ∀ x, MPSTensor d (D x)}
    {b₁ b₂ : F.BlockActionData A} (hV : b₁.V = b₂.V) (hW : b₁.W = b₂.W) : b₁ = b₂ := by
  cases b₁; cases b₂; cases hV; cases hW; rfl

/-- Exact finite-group MPO-symmetric single-block MPS endpoint data with biorthogonal fusion and
action decompositions. Source: GLM23, `arXiv:2203.12563v3`, §§3 and 5 (`defphase`). -/
structure ExactGroupMPOEndpoint {r : ℕ} {G : Type} [Group G] (eG : G ≃ Fin r)
    (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) where
  (d D : ℕ) [neZero_D : NeZero D] (χ : Fin r → ℕ) (hχ : ∀ a, 0 < χ a)
  (A : MPSTensor d D) (O : ∀ a : Fin r, MPOTensor d (χ a))
  VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ
  WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ
  VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ
  WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ
  hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
    (fun q : (c : Fin r) × Fin (Nf a b c) => O q.1)
    (fun q => VF a b q.1 q.2) (fun q => WF a b q.1 q.2)
  hA : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) => A) (VA a) (WA a)

attribute [instance] ExactGroupMPOEndpoint.neZero_D

namespace ExactGroupMPOEndpoint

variable {r : ℕ} {G : Type} [Group G] {eG : G ≃ Fin r}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} (E : ExactGroupMPOEndpoint eG Nf m)

/-- Group-indexed MPO family of an `ExactGroupMPOEndpoint`. -/
abbrev groupFamily : GroupFamily G (Fin E.d) := groupFamilyOfEquiv eG E.hχ E.O

/-- Exact closed `GroupFamily.FusionData` of an `ExactGroupMPOEndpoint`. -/
def fusionData (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) :
    E.groupFamily.FusionData :=
  fusionDataOfGroupBiorthogonal eG E.hχ E.O hN E.VF E.WF E.hF

/-- The action data of a single block under a group, with one-dimensional multiplicities. -/
def blockData (hm : ∀ a, m a = 1) :=
  blockActionDataOfGroupBiorthogonal (X := Unit) (D := fun _ : Fin 1 => E.D) (M := fun a _ _ => m a)
    eG unitEquivFinOne E.hχ E.O (fun _ => E.A)
    (fun _ _ y => by rw [Fin.eq_zero y]; simp [unitEquivFinOne, hm])
    (fun a _ _ => E.VA a) (fun a _ _ => E.WA a) (fun a _ => singleBlockBiorthogonal (E.hA a))

/-- Single-block `GroupFamily.ActionData` for a multiplicity-one `ExactGroupMPOEndpoint`. -/
def actionData (hm : ∀ a, m a = 1) : E.groupFamily.ActionData E.A :=
  ⟨fun g => (E.blockData hm).V g (), fun g => (E.blockData hm).W g (),
   fun g => (E.blockData hm).isReduction g ()⟩

/-- Exact multiplicity-one biorthogonal group action implies `FixesMPV`. -/
theorem fixesMPV (hm : ∀ a, m a = 1) (g : G) : FixesMPV (E.groupFamily.tensor g) E.A :=
  carriesMPV_of_groupBiorthogonal (X := Unit) (D := fun _ : Fin 1 => E.D) (M := fun a _ _ => m a)
    eG unitEquivFinOne E.O (fun _ => E.A)
    (fun _ _ y => by rw [Fin.eq_zero y]; simp [unitEquivFinOne, hm])
    (fun a _ _ => E.VA a) (fun a _ _ => E.WA a) (fun a _ => singleBlockBiorthogonal (E.hA a)) g ()

/-- Scalar `L`-symbol of a multiplicity-one `ExactGroupMPOEndpoint`. -/
def lSymbol (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (hm : ∀ a, m a = 1) (p : G × G) : ℂˣ :=
  PermutationCochains.twoCochainEquiv.symm ((E.actionData hm).lSymbol (E.fusionData hN)) () p.1 p.2

/-- Single-block group-indexed `actionLMatrix` equals `E.lSymbol` verbatim.
Source: GLM23, `arXiv:2203.12563v3`, `1Fsymbol` (lines 538–548, 640–720). -/
theorem actionLMatrix_eq_lSymbol (hNormA : Kraus.IsNormal E.A)
    (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) (hm : ∀ a, m a = 1)
    (g h : G) (i : Fin (m (eG g))) (j : Fin (m (eG h)))
    (k : Fin (m (eG (g * h)))) (μ : Fin (Nf (eG g) (eG h) (eG (g * h)))) :
    actionLMatrix (D := fun _ : Fin 1 => E.D) (M := fun a _ _ => m a) E.WF (fun a _ _ => E.VA a)
        (fun a _ _ => E.WA a) (eG g) (eG h) 0 0 ⟨0, i, j⟩ ⟨eG (g * h), k, μ⟩ =
      ((E.lSymbol hN hm (g, h) : ℂˣ) : ℂ) := by
  have hbad : (E.actionData hm).toBlockActionData = E.blockData hm :=
    blockActionData_ext (funext fun _ => funext fun | () => rfl)
      (funext fun _ => funext fun | () => rfl)
  rw [lSymbol, ← ActionData.toBlockActionData_lSymbol, hbad]
  exact actionLMatrix_eq_blockActionData_lSymbol (X := Unit) (D := fun _ : Fin 1 => E.D) (N := Nf)
    (M := fun a _ _ => m a) eG unitEquivFinOne E.hχ (fun _ => NeZero.pos E.D) E.O (fun _ => E.A)
    (fun _ => hNormA) hN (fun _ _ y => by rw [Fin.eq_zero y]; simp [unitEquivFinOne, hm]) E.VF E.WF
    (fun a _ _ => E.VA a) (fun a _ _ => E.WA a) E.hF (fun a _ => singleBlockBiorthogonal (E.hA a))
    () g h i j k μ

/-- Under aligned fusion associators, the ratio of endpoint `L`-symbols is a scalar 2-cocycle.
Source: GLM23, `arXiv:2203.12563v3`, lines 640–761. -/
theorem relativeCocycle (E₀ E₁ : ExactGroupMPOEndpoint eG Nf m)
    (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) (hm : ∀ a, m a = 1)
    (hNormO₀ : ∀ a, Kraus.IsNormal (E₀.O a)) (hNormO₁ : ∀ a, Kraus.IsNormal (E₁.O a))
    (hNormA₀ : Kraus.IsNormal E₀.A) (hNormA₁ : Kraus.IsNormal E₁.A)
    (hω : (E₀.fusionData hN).omega = (E₁.fusionData hN).omega) :
    groupCohomology.IsMulCocycle₂ (E₀.lSymbol hN hm / E₁.lSymbol hN hm) := by
  have hd : groupCohomology.d₂₃ (PermutationCochains.representation G Unit ℂˣ)
      ((E₀.actionData hm).lSymbol (E₀.fusionData hN) -
        (E₁.actionData hm).lSymbol (E₁.fusionData hN)) = 0 := by
    rw [map_sub, (E₀.actionData hm).d₂₃_lSymbol (isNormalRepresentation_of_groupBiorthogonal eG
        E₀.hχ E₀.O hNormO₀ hN E₀.VF E₀.WF E₀.hF) hNormA₀ (NeZero.pos E₀.D) (E₀.fixesMPV hm),
      (E₁.actionData hm).d₂₃_lSymbol (isNormalRepresentation_of_groupBiorthogonal eG E₁.hχ E₁.O
        hNormO₁ hN E₁.VF E₁.WF E₁.hF) hNormA₁ (NeZero.pos E₁.D) (E₁.fixesMPV hm), hω, sub_self]
  refine (isMulCocycle₂_iff _).2 fun g h k => ?_
  have hr := (PermutationCochains.mem_cocycles₂_iff_label _).1 hd () g h k
  rw [show k • () = () from Subsingleton.elim _ _] at hr
  simpa only [lSymbol, PermutationCochains.twoCochainEquiv_symm_sub, Pi.div_apply] using hr.symm

end ExactGroupMPOEndpoint

/-! ### Fusion-compatible endpoint embeddings -/

/-- Fusion-compatible embedding of `(F₀, fd₀)` acting on `A₀` into `(F, fd)` along an isometric
physical inclusion `E`, realizing GLM23's block decomposition `O_g = O^0_g ⊕ O^1_g ⊕ O^{path}_g`
with compatible fusion maps `V_F = V_{F₀} ⊕ V_{F₁}`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1255–1264 and 1600–1685. -/
structure EndpointFusionEmbedding {G : Type} [Group G] {d₀ D₀ d : ℕ}
    (A₀ : MPSTensor d₀ D₀) (F₀ : GroupFamily G (Fin d₀)) (fd₀ : F₀.FusionData)
    (F : GroupFamily G (Fin d)) (fd : F.FusionData) (E : Matrix (Fin d) (Fin d₀) ℂ) where
  isometry : Eᴴ * E = 1
  proj : ∀ g : G, Matrix (Fin (F₀.bondDim g)) (Fin (F.bondDim g)) ℂ
  incl : ∀ g : G, Matrix (Fin (F.bondDim g)) (Fin (F₀.bondDim g)) ℂ
  retract : ∀ g : G, proj g * incl g = 1
  act_restrict : ∀ (g : G) (i : Fin d),
    actTensor (F.tensor g) (rotatePhysical E A₀) i =
      kronId (incl g) D₀ * rotatePhysical E (actTensor (F₀.tensor g) A₀) i * kronId (proj g) D₀
  fusion_restrict : ∀ g h : G,
    proj (g * h) * fd.V g h = fd₀.V g h * stackedBondMap (proj g) (proj h)

/-- Trivial identity embedding of `(F₀, fd₀)` into itself on a fixed physical space. -/
def EndpointFusionEmbedding.refl {G : Type} [Group G] {d₀ D₀ : ℕ} (A₀ : MPSTensor d₀ D₀)
    (F₀ : GroupFamily G (Fin d₀)) (fd₀ : F₀.FusionData) :
    EndpointFusionEmbedding A₀ F₀ fd₀ F₀ fd₀ 1 :=
  ⟨by simp, fun _ => 1, fun _ => 1, fun _ => Matrix.one_mul 1,
    fun _ _ => by rw [rotatePhysical_one, rotatePhysical_one, kronId_one, Matrix.one_mul,
      Matrix.mul_one], fun _ _ => by simp [stackedBondMap_one]⟩

private theorem lSymbol_smul_fuseV_mul_actW {G : Type} [Group G] {d D : ℕ}
    {F : GroupFamily G (Fin d)} (fd : F.FusionData) {A : MPSTensor d D}
    (hInj : Kraus.IsInjective A) (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : F.ActionData A)
    (hClosed : ∀ g i, actTensor (F.tensor g) A i = ad.W g * A i * ad.V g) (g h : G) :
    ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h : ℂˣ) : ℂ) •
      (ad.fuseV fd g h * (mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) D *
        idKron (F.bondDim g) (ad.W h) * ad.W g)) = 1 := by
  let actW := mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) D *
    idKron (F.bondDim g) (ad.W h) * ad.W g
  have hret : ∀ x, ad.V x * ad.W x = 1 := fun x => (ad.isReduction x).mul_eq_one
  have hinter : ∀ i, actTensor (mulTensor (F.tensor g) (F.tensor h)) A i * actW = actW * A i := by
    intro i; have hr : ∀ x j, actTensor (F.tensor x) A j * ad.W x = ad.W x * A j := fun x j => by
      rw [hClosed x j, Matrix.mul_assoc, hret x, Matrix.mul_one]
    simp only [actW, ← Matrix.mul_assoc, actTensor_mulTensor_mul_assocMatrix]
    rw [Matrix.mul_assoc (mulTensorAssocMatrix _ _ _),
      show idKron (F.bondDim g) (ad.W h) = stackedBondMap 1 (ad.W h) from rfl,
      actTensor_intertwine_stackedBondMap (F.tensor g) (actTensor (F.tensor h) A) (F.tensor g) A
        1 (ad.W h) (fun _ _ => by simp) (hr h) i,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (actTensor (F.tensor g) A i), hr g i]
    simp only [Matrix.mul_assoc]
  have hactVW : ad.actV g h * actW = 1 := by
    simp only [ActionData.actV, actW, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mulTensorAssocInvMatrix _ _ _), mulTensorAssocInvMatrix_mul_matrix,
      Matrix.one_mul, ← Matrix.mul_assoc (idKron _ _), idKron_mul, hret h, idKron_one,
      Matrix.one_mul, hret g]
  obtain ⟨N₀, hN₀⟩ := ad.isDressedProportional_lSymbol (fd := fd) hInj.isNormal hinv () g h
  have hSpan : Kraus.wordSpan A (max N₀ 1) = ⊤ := Kraus.isNBlkInjective_of_le Nat.one_pos
    (by rwa [Kraus.IsNBlkInjective, Kraus.wordSpan_one]) (le_max_right N₀ 1)
  have hall : ∀ Z ∈ Kraus.wordSpan A (max N₀ 1),
      (((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h : ℂˣ) : ℂ) •
        (ad.fuseV fd g h * actW)) * Z = Z := fun Z hZ => by
    induction hZ using Submodule.span_induction with
    | mem _ hY =>
      obtain ⟨w, rfl⟩ := hY
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← Kraus.evalWord_intertwine _ _ _ hinter,
        ← Matrix.mul_assoc, ← Matrix.smul_mul,
        ← hN₀ (List.ofFn w) (by rw [List.length_ofFn]; exact le_max_left N₀ 1),
        Matrix.mul_assoc, Kraus.evalWord_intertwine _ _ _ hinter, ← Matrix.mul_assoc, hactVW,
        Matrix.one_mul]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [Matrix.mul_add, ih₁, ih₂]
    | smul _ _ _ ih => rw [Matrix.mul_smul, ih]
  simpa only [Matrix.mul_one] using hall 1 (hSpan ▸ Submodule.mem_top)

/-- **Transport of `FixesMPV` and exact `L`-symbols along an `EndpointFusionEmbedding`:**
any exact letterwise endpoint `ActionData` on `(A₀, F₀, fd₀)` induces `FixesMPV` and `ActionData`
on `rotatePhysical E A₀` under `(F, fd)` with the exact same `L`-symbol verbatim.
Source: GLM23, `arXiv:2203.12563v3`, §5, `defphase` and lines 1632–1685. -/
theorem EndpointFusionEmbedding.exists_actionData_lSymbol_eq {G : Type} [Group G] {d₀ D₀ d : ℕ}
    {A₀ : MPSTensor d₀ D₀} {F₀ : GroupFamily G (Fin d₀)} {fd₀ : F₀.FusionData}
    {F : GroupFamily G (Fin d)} {fd : F.FusionData} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (emb : EndpointFusionEmbedding A₀ F₀ fd₀ F fd E) (hInj₀ : Kraus.IsInjective A₀) (hD₀ : 0 < D₀)
    (hinv₀ : ∀ g, FixesMPV (F₀.tensor g) A₀) (ad₀ : F₀.ActionData A₀)
    (hClosed₀ : ∀ g i, actTensor (F₀.tensor g) A₀ i = ad₀.W g * A₀ i * ad₀.V g) :
    (∀ g, FixesMPV (F.tensor g) (rotatePhysical E A₀)) ∧
      ∃ ad' : F.ActionData (rotatePhysical E A₀), ∀ g h : G,
        PermutationCochains.twoCochainEquiv.symm (ad'.lSymbol fd) () g h =
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd₀) () g h := by
  have hInj' : Kraus.IsInjective (rotatePhysical E A₀) :=
    isInjective_kraus_isometry A₀ E emb.isometry hInj₀
  have hPI : ∀ g, kronId (emb.proj g) D₀ * kronId (emb.incl g) D₀ = 1 := fun g => by
    rw [kronId_mul, emb.retract g, kronId_one]
  let V' := fun g => ad₀.V g * kronId (emb.proj g) D₀
  let W' := fun g => kronId (emb.incl g) D₀ * ad₀.W g
  have hret' : ∀ g, V' g * W' g = 1 := fun g => by
    simp only [V', W', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId _ _), hPI g, Matrix.one_mul, (ad₀.isReduction g).mul_eq_one]
  have hClosed' : ∀ g i, actTensor (F.tensor g) (rotatePhysical E A₀) i =
      W' g * rotatePhysical E A₀ i * V' g := fun g i => by
    rw [emb.act_restrict g i]; simp only [rotatePhysical_apply, hClosed₀ g, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, V', W', Matrix.mul_assoc]
  let ad' : F.ActionData (rotatePhysical E A₀) := ⟨V', W', fun g => ⟨hret' g, fun w => by
    have hinter : ∀ p, rotatePhysical E A₀ p * V' g =
        V' g * actTensor (F.tensor g) (rotatePhysical E A₀) p := fun p => by
      calc _ = (V' g * W' g) * rotatePhysical E A₀ p * V' g := by rw [hret' g, Matrix.one_mul]
        _ = _ := by rw [hClosed' g p]; simp only [Matrix.mul_assoc]
    rw [← Kraus.evalWord_intertwine _ _ _ hinter w, Matrix.mul_assoc, hret' g, Matrix.mul_one]⟩⟩
  have hinv' : ∀ g, FixesMPV (F.tensor g) (rotatePhysical E A₀) := fun g N hN => by
    rw [mpo_mulVec_mpv]; funext σ
    have hbi : IsBiorthogonalDecomposition (actTensor (F.tensor g) (rotatePhysical E A₀))
        (fun _ : Fin 1 => rotatePhysical E A₀) (fun _ => V' g) (fun _ => W' g) :=
      ⟨fun _ => hret' g, fun i j h => (h (Subsingleton.elim i j)).elim,
        fun p => by rw [Fin.sum_univ_one, hClosed' g p]⟩
    simpa [mpv, coeff, Matrix.mul_one, hret' g] using
      hbi.trace_mul_evalWord 1 (List.ofFn σ) (by rw [Ne, List.ofFn_eq_nil_iff]; omega)
  refine ⟨hinv', ad', fun g h => Units.ext ?_⟩
  have h1 := lSymbol_smul_fuseV_mul_actW fd hInj' hinv' ad' hClosed' g h
  have h0 := lSymbol_smul_fuseV_mul_actW fd₀ hInj₀ hinv₀ ad₀ hClosed₀ g h
  have hstack : idKron (F₀.bondDim g) (emb.proj h) * kronId (emb.proj g) (F.bondDim h) =
      stackedBondMap (emb.proj g) (emb.proj h) := by
    ext x y; obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [stackedBondMap, kronId, idKron, Matrix.one_apply, mul_comm]
  have hcomm : kronId (stackedBondMap (emb.proj g) (emb.proj h)) D₀ *
      mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) D₀ =
      mulTensorAssocMatrix (F₀.bondDim g) (F₀.bondDim h) D₀ *
        idKron (F₀.bondDim g) (kronId (emb.proj h) D₀) *
        kronId (emb.proj g) (F.bondDim h * D₀) := by
    have h' := congrArg (fun M => mulTensorAssocMatrix (F₀.bondDim g) (F₀.bondDim h) D₀ * M *
      mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) D₀) (show mulTensorAssocInvMatrix
        (F₀.bondDim g) (F₀.bondDim h) D₀ * kronId (stackedBondMap (emb.proj g) (emb.proj h)) D₀ =
        idKron (F₀.bondDim g) (kronId (emb.proj h) D₀) * kronId (emb.proj g) (F.bondDim h * D₀) *
          mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) D₀ by
        rw [← hstack, ← kronId_mul, ← Matrix.mul_assoc, assocInv_mul_kronId_idKron,
          Matrix.mul_assoc, assocInv_mul_kronId_kronId, Matrix.mul_assoc])
    simp only [← Matrix.mul_assoc, mulTensorAssocMatrix_mul_invMatrix, Matrix.one_mul] at h'
    simpa only [Matrix.mul_assoc, mulTensorAssocInvMatrix_mul_matrix, Matrix.mul_one] using h'
  have hEq : ad'.fuseV fd g h * (mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) D₀ *
        idKron (F.bondDim g) (ad'.W h) * ad'.W g) =
      ad₀.fuseV fd₀ g h * (mulTensorAssocMatrix (F₀.bondDim g) (F₀.bondDim h) D₀ *
        idKron (F₀.bondDim g) (ad₀.W h) * ad₀.W g) := by
    change ad₀.V (g * h) * kronId (emb.proj (g * h)) D₀ * kronId (fd.V g h) D₀ *
        (_ * idKron _ (kronId _ _ * _) * (kronId _ _ * _)) = _
    rw [Matrix.mul_assoc (ad₀.V _), kronId_mul, emb.fusion_restrict g h, ← kronId_mul,
      ← Matrix.mul_assoc (ad₀.V _)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (stackedBondMap _ _) D₀), hcomm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (emb.proj g) _), kronId_mul_idKron, Matrix.mul_assoc,
      ← Matrix.mul_assoc (idKron (F₀.bondDim g) _), idKron_mul,
      ← Matrix.mul_assoc (kronId (emb.proj h) D₀), hPI h, Matrix.one_mul,
      ← Matrix.mul_assoc (kronId (emb.proj g) D₀), hPI g, Matrix.one_mul, ← Matrix.mul_assoc]; rfl
  rw [hEq] at h1
  have h1' : (1 : Matrix (Fin D₀) (Fin D₀) ℂ) ≠ 0 := fun hz =>
    one_ne_zero (α := ℂ) (by simpa using congrFun (congrFun hz ⟨0, hD₀⟩) ⟨0, hD₀⟩)
  exact smul_left_injective ℂ h1' (by dsimp only; conv_lhs => rw [← h0]; rw [smul_comm, h1])

/-! ### Left and right endpoint embeddings into `arbitraryPhysicalMixedMPO` -/

section
variable {D₀ D₁ χ₀ χ₁ m : ℕ} {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₁ : MPOTensor (D₁ * D₁) χ₁}
  {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ} {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
  {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ} {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}

end

section MixedEndpointEmbeddings

variable {r : ℕ} {G : Type} [Group G] {eG : G ≃ Fin r}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} (E₀ E₁ : ExactGroupMPOEndpoint eG Nf m)
  (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
  (hInj₀ : Kraus.IsInjective E₀.A) (hInj₁ : Kraus.IsInjective E₁.A)
  (hL : ∀ a b,
    actionLMatrix (D := fun _ : Fin 1 => E₀.D) (M := fun c _ _ => m c) E₀.WF
        (fun c _ _ => E₀.VA c) (fun c _ _ => E₀.WA c) a b 0 0 =
      actionLMatrix (D := fun _ : Fin 1 => E₁.D) (M := fun c _ _ => m c) E₁.WF
        (fun c _ _ => E₁.VA c) (fun c _ _ => E₁.WA c) a b 0 0)

end MixedEndpointEmbeddings
end MPSTensor.MPOSymmetry
