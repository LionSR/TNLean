/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.CoefficientTransfer
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.SingleBondPair
public import TNLean.PEPS.Injectivity.Region.NormalEdgeBlockingData
public import TNLean.PEPS.Injectivity.Region.UnionClosure
public import TNLean.PEPS.Tensor.Region.CrossingEdge
import TNLean.PEPS.Injectivity.Region.UnionInjectivity
import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGaugeFamily

/-!
# The gauge on an edge around which two PEPS are blocked

Let `e` be the only edge between the injective regions `R` and `T`, and let the complement of
`R ∪ T` be injective. A physical operation `O` on `R` *realizes* a matrix `M` on `e` when
applying it to the blocked tensor of `R` is the same as inserting `M` on `e`. Injectivity of `R`
realizes every matrix, and applying `O` to the state inserts `M` in the network.

Comparing the two sides of `e` characterizes the operations that arise in this way by the state
alone: operations `O₁` on `R` and `O₃` on `T` realize one common matrix on `e` exactly when
`O₁ ψ = O₃ ψ` (`exists_realizes_iff`). Hence, if `A` and `B` generate the same state, an
operation that realizes a matrix on `e` for `A` realizes one for `B`
(`exists_common_operation`). This is the correspondence `X ↦ Y` of the source. It is linear and
injective, so the bond dimensions on `e` agree, and it is multiplicative because operations
compose, so it is a conjugation. No injectivity of a single vertex is used.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--586, and the blocking
around an edge in the proof of Theorem 3, lines 1449--1500 of
`Papers/1804.04964/paper_normal.tex`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### Physical operations on a region -/

/-- The operation `O` on the physical legs of `R`, applied to a state of the whole network. -/
def applyOnRegion (R : Finset V)
    (O : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ)) (ψ : (V → Fin d) → ℂ) :
    (V → Fin d) → ℂ := fun σ ↦
  O (fun ρ ↦ ψ (assembleRegionσ (V := V) (d := d) R ρ (restrictRegionσ (Finset.univ \ R) σ)))
    (restrictRegionσ R σ)

/-- Applying an operation to the blocked tensor of `R` applies it to the state, up to the
multiplicity of the contraction of `R` with its complement. -/
theorem deformedRegionState_operation (A : Tensor G d) (R : Finset V)
    (O : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ)) :
    deformedRegionStateAssembled (G := G) A R (fun μ ↦ O (regionBlockedWeight (G := G) A R μ)) =
      (regionInteriorBondProd (G := G) A R : ℂ) • applyOnRegion R O (stateCoeff A) := by
  funext σ
  have hψ : ((regionInteriorBondProd (G := G) A R : ℂ) • fun ρ ↦ stateCoeff A
      (assembleRegionσ (V := V) (d := d) R ρ (restrictRegionσ (Finset.univ \ R) σ))) =
      ∑ μ, regionBlockedWeight (G := G) A (Finset.univ \ R)
        (regionComplementBoundaryConfig (G := G) A R μ) (restrictRegionσ (Finset.univ \ R) σ) •
          regionBlockedWeight (G := G) A R μ := by
    funext ρ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← nsmul_eq_mul,
      ← sum_regionBlockedWeight_mul_complement]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Pi.smul_apply, applyOnRegion, ← Pi.smul_apply, ← map_smul, hψ, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The operation `O` on the physical legs of `R` realizes the matrix `M` on the boundary bond
`f`: applying it to the blocked tensor of `R` inserts `M` on `f`. -/
def Realizes (A : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (O : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ))
    (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ) : Prop :=
  ∀ η, IsO1VirtualOperation (fun k ↦ regionBlockedWeight (G := G) A R
    ((regionBoundaryConfigSplitAt A R f).symm (k, η))) O M

/-- Every matrix on a boundary bond of an injective region is realized by an operation. -/
theorem RegionBlockedTensorInjective.exists_realizes {A : Tensor G d} {R : Finset V}
    (hR : RegionBlockedTensorInjective (G := G) A R)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ) :
    ∃ O, Realizes A R f O M := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℂ (regionBlockedWeight (G := G) A R))
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hR))
  have hg (μ) : g (regionBlockedWeight (G := G) A R μ) = Pi.single μ 1 := by
    simpa using LinearMap.congr_fun hg (Pi.single μ 1)
  refine ⟨Fintype.linearCombination ℂ (fun μ ↦ ∑ k, M k (μ f) • regionBlockedWeight (G := G) A R
    ((regionBoundaryConfigSplitAt A R f).symm (k, (regionBoundaryConfigSplitAt A R f μ).2))) ∘ₗ g,
    fun η k ↦ ?_⟩
  rw [LinearMap.comp_apply, hg, Fintype.linearCombination_apply_single, one_smul,
    Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (regionBoundaryConfigSplitAt A R f).symm (k, η) f = k from
    congrArg Prod.fst ((regionBoundaryConfigSplitAt A R f).apply_symm_apply (k, η))]

/-- The coefficient with `M` inserted on `f` is the state to which an operation realizing `M`
has been applied. -/
theorem Realizes.regionInsertedCoeff_eq {A : Tensor G d} {R : Finset V}
    {f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f}}
    {O : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ)}
    {M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ} (h : Realizes A R f O M)
    (σ : RegionPhysicalConfig (V := V) (d := d) R)
    (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)) :
    regionInsertedCoeff (G := G) A R f M σ τ = (regionInteriorBondProd (G := G) A R : ℂ) *
      applyOnRegion R O (stateCoeff A) (assembleRegionσ (V := V) (d := d) R σ τ) := by
  classical
  have hO (ν : RegionBoundaryConfig (G := G) A R) : O (regionBlockedWeight (G := G) A R ν) σ =
      ∑ μ, (if SameAwayFromBond f μ ν then M (μ f) (ν f) else 0) *
        regionBlockedWeight (G := G) A R μ σ := by
    obtain ⟨⟨k, η⟩, rfl⟩ := (regionBoundaryConfigSplitAt A R f).symm.surjective ν
    rw [h η k, Finset.sum_apply, ← (regionBoundaryConfigSplitAt A R f).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf (j η) : (regionBoundaryConfigSplitAt A R f).symm (j, η) f = j :=
      congrArg Prod.fst ((regionBoundaryConfigSplitAt A R f).apply_symm_apply (j, η))
    have hη (j η) (c : {c // c ≠ f}) :
        (regionBoundaryConfigSplitAt A R f).symm (j, η) c.val = η c :=
      congrFun (congrArg Prod.snd ((regionBoundaryConfigSplitAt A R f).apply_symm_apply (j, η))) c
    have hs (η') : SameAwayFromBond f ((regionBoundaryConfigSplitAt A R f).symm (j, η'))
        ((regionBoundaryConfigSplitAt A R f).symm (k, η)) ↔ η' = η :=
      ⟨fun hs ↦ funext fun c ↦ (hη j η' c).symm.trans ((hs c.val c.property).trans (hη k η c)),
        fun hs c hc ↦ (hη j η' ⟨c, hc⟩).trans (hs ▸ (hη k η ⟨c, hc⟩).symm)⟩
    simp only [hs, hf]
    simp
  have hstate := congrFun (deformedRegionState_operation A R O)
    (assembleRegionσ (V := V) (d := d) R σ τ)
  rw [deformedRegionStateAssembled, restrictRegionσ_assembleRegionσ,
    restrictRegionσ_compl_assembleRegionσ] at hstate
  rw [← smul_eq_mul, ← Pi.smul_apply, ← hstate, deformedRegionState, PEPS.regionInsertedCoeff_eq,
    Finset.sum_comm]
  simp only [hO, Finset.sum_mul]

/-! ### Comparison of the two sides of the bond -/

namespace IsSingleBondPair

variable {A B : Tensor G d} {R T S : Finset V} {e : Edge G}
variable (h : IsSingleBondPair (G := G) R T S e)
include h

/-- **The two sides of a bond.** Let `e` be the only edge between the injective regions `R` and
`T`, and let the complement of their union be injective. Operations on `R` and on `T` realize one
common matrix on `e`, read in the transposed orientation on `T`, exactly when they act in the
same way on the state.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 355--486 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_realizes_iff (hpos : ∀ f, 0 < A.bondDim f)
    (hR : RegionBlockedTensorInjective (G := G) A R)
    (hT : RegionBlockedTensorInjective (G := G) A T)
    (hS : RegionBlockedTensorInjective (G := G) A (Finset.univ \ S))
    (O₁ : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ))
    (O₃ : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) T → ℂ)) :
    (∃ M, Realizes A R h.bond O₁ M ∧ Realizes A T h.symm.bond O₃ Mᵀ) ↔
      applyOnRegion R O₁ (stateCoeff A) = applyOnRegion T O₃ (stateCoeff A) := by
  have hc (R : Finset V) : (regionInteriorBondProd (G := G) A R : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (regionInteriorBondProd_pos A R hpos).ne'
  have hnorm : (regionInteriorBondProd (G := G) A R : ℂ) * h.extensionNorm A =
      regionInteriorBondProd (G := G) A T * h.symm.extensionNorm A := by
    exact_mod_cast h.interiorBondProd_mul_extensionNorm A hpos
  -- the state with an operation applied, as a contraction over the boundary of `S`
  have key {R T : Finset V} (h : IsSingleBondPair (G := G) R T S e)
      (O : Module.End ℂ (RegionPhysicalConfig (V := V) (d := d) R → ℂ)) :
      deformedRegionStateAssembled (G := G) A S ((h.extensionNorm A : ℂ) •
        extendInsert (G := G) h.subset fun μ ↦ O (regionBlockedWeight (G := G) A R μ)) =
      ((regionInteriorBondProd (G := G) A R : ℂ) * h.extensionNorm A) •
        applyOnRegion R O (stateCoeff A) := by
    funext σ
    refine (deformedRegionStateAssembled_const_smul A S _ _ σ).trans ?_
    rw [← deformedRegionState_extend h.subset hpos, deformedRegionState_operation,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  constructor
  · rintro ⟨M, h₁, h₃⟩
    have heq := (h.extendInsert_eq_iff A hpos
      (fun μ ↦ O₁ (regionBlockedWeight (G := G) A R μ))
      (fun μ ↦ O₃ (regionBlockedWeight (G := G) A T μ))).mpr fun η σ η' σ' ↦ by
        simp only [h₁ η _, h₃ η' _, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have := congrArg (deformedRegionStateAssembled (G := G) A S) heq
    rw [key h, key h.symm, ← hnorm] at this
    exact smul_right_injective _
      (mul_ne_zero (hc R) (h.extensionNorm_ne_zero A hpos)) this
  · intro heq
    obtain ⟨M, ⟨h₁, h₃⟩, -⟩ := h.existsUnique_virtualOperation_of_smul_eq A hpos hR hT O₁ O₃
      (deformedRegionStateAssembled_insert_eq_of_complementInjective A S hS _ _
        (by rw [key h, key h.symm, hnorm, heq]))
    exact ⟨M, h₁, h₃⟩

/-- **Transfer of insertions between two tensors with the same state.** Every matrix on the
common bond for `A` is realized by an operation that also realizes a matrix for `B`.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--582 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_common_operation (hAB : SameState A B)
    (hposA : ∀ f, 0 < A.bondDim f) (hposB : ∀ f, 0 < B.bondDim f)
    (hRA : RegionBlockedTensorInjective (G := G) A R)
    (hTA : RegionBlockedTensorInjective (G := G) A T)
    (hSA : RegionBlockedTensorInjective (G := G) A (Finset.univ \ S))
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hTB : RegionBlockedTensorInjective (G := G) B T)
    (hSB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ S))
    (M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    ∃ O N, Realizes A R h.bond O M ∧ Realizes B R h.bond O N := by
  obtain ⟨O₁, h₁⟩ := hRA.exists_realizes h.bond M
  obtain ⟨O₃, h₃⟩ := hTA.exists_realizes h.symm.bond Mᵀ
  have heq := (h.exists_realizes_iff hposA hRA hTA hSA O₁ O₃).mp ⟨M, h₁, h₃⟩
  rw [show stateCoeff A = stateCoeff B from funext hAB] at heq
  obtain ⟨N, hN, -⟩ := (h.exists_realizes_iff hposB hRB hTB hSB O₁ O₃).mpr heq
  exact ⟨O₁, N, h₁, hN⟩

end IsSingleBondPair

/-! ### Two one-edge blocking data -/

variable {A B : Tensor G d}

/-- The red and blue regions of a blocking around `e` in which `e` is the only edge between them
form a pair joined by a single bond. -/
theorem NormalEdgeBlockingData.isSingleBondPair {e : Edge G}
    (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A D.red D.blue g ↔ g = e) :
    IsSingleBondPair (G := G) D.red D.blue (D.red ∪ D.blue) e :=
  ⟨D.red_disjoint_blue, rfl, hsingle⟩

/-- Two blockings around `e` with the same red and blue regions, for tensors with the same
state: every matrix on `e` for one tensor is realized by an operation on the red region that also
realizes a matrix for the other. -/
theorem exists_common_operation_of_blockingData {e : Edge G}
    (DA : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e)
    (DB : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) B) G e)
    (hred : DA.red = DB.red) (hblue : DA.blue = DB.blue) (hAB : SameState A B)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g) (hposB : ∀ g : Edge G, 0 < B.bondDim g)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A DA.red DA.blue g ↔ g = e) :
    let f := singleBoundaryEdge A DA.red DA.blue e hsingle
    (∀ M, ∃ O N, Realizes A DA.red f O M ∧ Realizes B DA.red f O N) ∧
      ∀ N, ∃ O M, Realizes B DA.red f O N ∧ Realizes A DA.red f O M := by
  have hc {A : Tensor G d} (D : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e) :
      RegionBlockedTensorInjective (G := G) A (Finset.univ \ (D.red ∪ D.blue)) := by
    rw [← D.cover_univ, Finset.union_sdiff_cancel_left (Finset.disjoint_union_left.mpr
      ⟨D.red_disjoint_complement, D.blue_disjoint_complement⟩)]
    exact regionBlockedTensorInjective_complement D
  have hRA := regionBlockedTensorInjective_red DA
  have hTA := regionBlockedTensorInjective_blue DA
  have hRB : RegionBlockedTensorInjective (G := G) B DA.red :=
    hred ▸ regionBlockedTensorInjective_red DB
  have hTB : RegionBlockedTensorInjective (G := G) B DA.blue :=
    hblue ▸ regionBlockedTensorInjective_blue DB
  have hSB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ (DA.red ∪ DA.blue)) := by
    rw [hred, hblue]
    exact hc DB
  have h := DA.isSingleBondPair hsingle
  exact ⟨h.exists_common_operation hAB hposA hposB hRA hTA (hc DA) hRB hTB hSB,
    h.exists_common_operation (fun σ ↦ (hAB σ).symm) hposB hposA hRB hTB hSB hRA hTA (hc DA)⟩

private theorem bondDim_apply_le_of_blockingData {e : Edge G}
    (DA : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e)
    (DB : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) B) G e)
    (hred : DA.red = DB.red) (hblue : DA.blue = DB.blue) (hAB : SameState A B)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g) (hposB : ∀ g : Edge G, 0 < B.bondDim g)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A DA.red DA.blue g ↔ g = e) :
    A.bondDim e ≤ B.bondDim e := by
  choose O N hA hB using
    (exists_common_operation_of_blockingData DA DB hred hblue hAB hposA hposB hsingle).1
  let f := singleBoundaryEdge A DA.red DA.blue e hsingle
  let cA : ℂ := regionInteriorBondProd (G := G) A DA.red
  let cB : ℂ := regionInteriorBondProd (G := G) B DA.red
  have hcA : cA ≠ 0 := Nat.cast_ne_zero.mpr (regionInteriorBondProd_pos A _ hposA).ne'
  have hcB : cB ≠ 0 := Nat.cast_ne_zero.mpr (regionInteriorBondProd_pos B _ hposB).ne'
  have hcoeff (M σ τ) : cB * regionInsertedCoeff (G := G) A DA.red f M σ τ =
      cA * regionInsertedCoeff (G := G) B DA.red f (N M) σ τ := by
    rw [(hA M).regionInsertedCoeff_eq, (hB M).regionInsertedCoeff_eq,
      show stateCoeff A = stateCoeff B from funext hAB, mul_left_comm]
  have hinjB := regionInsertedCoeff_injective (G := G) B DA.red
    (hred ▸ regionBlockedTensorInjective_red DB)
    (hred ▸ regionBlockedTensorInjective_host DB hposB) hposB f
  let Φ : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ →ₗ[ℂ]
      Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ :=
    { toFun := N
      map_add' := fun M M' ↦ hinjB _ _ fun σ τ ↦ mul_left_cancel₀ hcA <| by
        rw [← hcoeff, regionInsertedCoeff_add, regionInsertedCoeff_add, mul_add, mul_add,
          hcoeff, hcoeff]
      map_smul' := fun z M ↦ hinjB _ _ fun σ τ ↦ mul_left_cancel₀ hcA <| by
        rw [← hcoeff, regionInsertedCoeff_smul, regionInsertedCoeff_smul, mul_left_comm,
          mul_left_comm cA, hcoeff, RingHom.id_apply] }
  have hΦ : Function.Injective Φ := fun M M' hM ↦
    regionInsertedCoeff_injective (G := G) A DA.red (regionBlockedTensorInjective_red DA)
      (regionBlockedTensorInjective_host DA hposA) hposA f _ _ fun σ τ ↦
        mul_left_cancel₀ hcB <| by
          rw [hcoeff, hcoeff, show N M = N M' from hM]
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hle
  exact Nat.mul_self_le_mul_self_iff.mp hle

open scoped Classical in
/-- **Equal bond dimensions on an edge around which two tensors are blocked**
(arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 560--583 of
`Papers/1804.04964/paper_normal.tex`, applied to the blocked chains of the
normal theorem, lines 1449--1500).

Two one-edge blocking data over `A` and `B` sharing the red and blue regions,
with `A` and `B` generating the same state, positive bond
dimensions, and the single-crossing hypothesis on `e`, force
`A.bondDim e = B.bondDim e`. -/
theorem bondDim_apply_eq_of_blockingData {e : Edge G}
    (DA : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e)
    (DB : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) B) G e)
    (hred : DA.red = DB.red) (hblue : DA.blue = DB.blue) (hAB : SameState A B)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g) (hposB : ∀ g : Edge G, 0 < B.bondDim g)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A DA.red DA.blue g ↔ g = e) :
    A.bondDim e = B.bondDim e :=
  (bondDim_apply_le_of_blockingData DA DB hred hblue hAB hposA hposB hsingle).antisymm
    (bondDim_apply_le_of_blockingData DB DA hred.symm hblue.symm (fun σ ↦ (hAB σ).symm) hposB hposA
      (hred ▸ hblue ▸ hsingle))

open scoped Classical in
/-- **The per-edge gauge of two one-edge blocking data.**

Two one-edge blocking data over `A` and `B` (over the respective concrete
region-injectivity predicates) sharing the three regions, with
`A.bondDim = B.bondDim`, `SameState A B`, positive bond dimensions, the
single-crossing hypothesis on `e`, and `B`'s red and host blocked-tensor
injectivities, give the bond dimensions on `e` coinciding and an invertible gauge
matrix `Z` on `e` such that the forward per-edge matrix transfer on `e` is conjugation
by `Z`.

No single-vertex injectivity of `A` or `B` is used: the only injectivity inputs are
the blocked-region injectivities carried by the two blocking data and `B`'s red and
host injectivities.

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 254--586 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_regionEdgeGauge_of_blockingData {e : Edge G}
    (DA : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) A) G e)
    (DB : NormalEdgeBlockingData (regionInjectivityDataOf (G := G) B) G e)
    (hred : DA.red = DB.red) (hblue : DA.blue = DB.blue)
    (hbond : A.bondDim = B.bondDim) (hAB : SameState A B)
    (hposA : ∀ g : Edge G, 0 < A.bondDim g) (hposB : ∀ g : Edge G, 0 < B.bondDim g)
    (hsingle : ∀ g : Edge G, IsCrossingEdge (G := G) A DA.red DA.blue g ↔ g = e)
    (hRB : RegionBlockedTensorInjective (G := G) B DA.red)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ DA.red)) :
      ∃ htransferAB :
          ∀ M : Matrix (Fin (A.bondDim
              (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val))
              (Fin (A.bondDim
                (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val)) ℂ,
            ∃ N : Matrix (Fin (B.bondDim
                (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val))
                (Fin (B.bondDim
                  (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val)) ℂ,
              ∀ (σ : RegionPhysicalConfig (V := V) (d := d) DA.red)
                (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ DA.red)),
                regionInsertedCoeff (G := G) A DA.red
                    (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) M σ τ =
                  regionInsertedCoeff (G := G) B DA.red
                    (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) N σ τ,
        ∃ htransferBA :
          ∀ N : Matrix (Fin (B.bondDim
              (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val))
              (Fin (B.bondDim
                (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val)) ℂ,
            ∃ M : Matrix (Fin (A.bondDim
                (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val))
                (Fin (A.bondDim
                  (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val)) ℂ,
              ∀ (σ : RegionPhysicalConfig (V := V) (d := d) DA.red)
                (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ DA.red)),
                regionInsertedCoeff (G := G) B DA.red
                    (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) N σ τ =
                  regionInsertedCoeff (G := G) A DA.red
                    (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) M σ τ,
        ∃ hmul : ∀ M M' : Matrix (Fin (A.bondDim
              (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val))
              (Fin (A.bondDim
                (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle).val)) ℂ,
            coeffTransferMap (G := G) A B DA.red
                (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle)
                htransferAB (M * M') =
              coeffTransferMap (G := G) A B DA.red
                  (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) htransferAB M *
                coeffTransferMap (G := G) A B DA.red
                  (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) htransferAB M',
        ∃ hEdge : A.bondDim e = B.bondDim e,
          ∃ Z : GL (Fin (B.bondDim e)) ℂ,
            ∀ M : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ,
              (regionInsertionTransfer_of_coeffTransfer A B DA.red
                  (singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle) hRB hCB hAB
                  hposB hbond htransferAB htransferBA hmul).fwd M =
                (Z : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) *
                  Matrix.reindexAlgEquiv ℂ ℂ (finCongr hEdge) M *
                  ((Z⁻¹ : GL (Fin (B.bondDim e)) ℂ) :
                    Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) := by
  set f := singleBoundaryEdge (G := G) A DA.red DA.blue e hsingle with hf
  have hinj := regionInsertedCoeff_injective (G := G) B DA.red hRB hCB hposB f
  have hcoeff {O M N} (hM : Realizes A DA.red f O M) (hN : Realizes B DA.red f O N) (σ τ) :
      regionInsertedCoeff (G := G) A DA.red f M σ τ =
        regionInsertedCoeff (G := G) B DA.red f N σ τ := by
    rw [hM.regionInsertedCoeff_eq, hN.regionInsertedCoeff_eq,
      show stateCoeff A = stateCoeff B from funext hAB, regionInteriorBondProd_congr A B _ hbond]
  obtain ⟨hop, hop'⟩ :=
    exists_common_operation_of_blockingData DA DB hred hblue hAB hposA hposB hsingle
  have htransferAB : ∀ M, ∃ N, ∀ σ τ, regionInsertedCoeff (G := G) A DA.red f M σ τ =
      regionInsertedCoeff (G := G) B DA.red f N σ τ := fun M ↦
    have ⟨_, N, hM, hN⟩ := hop M
    ⟨N, hcoeff hM hN⟩
  have hmul (M M') : coeffTransferMap (G := G) A B DA.red f htransferAB (M * M') =
      coeffTransferMap (G := G) A B DA.red f htransferAB M *
        coeffTransferMap (G := G) A B DA.red f htransferAB M' := by
    have hmap {O M N} (hM : Realizes A DA.red f O M) (hN : Realizes B DA.red f O N) :
        coeffTransferMap (G := G) A B DA.red f htransferAB M = N :=
      hinj _ _ fun σ τ ↦ (coeffTransferMap_coeff A B DA.red f htransferAB M σ τ).symm.trans
        (hcoeff hM hN σ τ)
    obtain ⟨O, N, hM, hN⟩ := hop M
    obtain ⟨O', N', hM', hN'⟩ := hop M'
    rw [hmap hM hN, hmap hM' hN', hmap (O := O * O') (fun η ↦ (hM η).mul (hM' η))
      (fun η ↦ (hN η).mul (hN' η))]
  have htransferBA : ∀ N, ∃ M, ∀ σ τ, regionInsertedCoeff (G := G) B DA.red f N σ τ =
      regionInsertedCoeff (G := G) A DA.red f M σ τ := fun N ↦
    have ⟨_, M, hN, hM⟩ := hop' N
    ⟨M, fun σ τ ↦ (hcoeff hM hN σ τ).symm⟩
  exact ⟨htransferAB, htransferBA, hmul, exists_regionEdgeGauge_of_coeffTransfer A B DA.red f
    (regionBlockedTensorInjective_red DA) (regionBlockedTensorInjective_host DA hposA) hRB hCB
    hAB hposA hposB hbond htransferAB htransferBA hmul⟩

end PEPS
end TNLean
