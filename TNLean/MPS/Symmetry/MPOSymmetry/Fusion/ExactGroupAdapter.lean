/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.StabilizerCocycleReconstruction
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocks
public import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
public import TNLean.MPS.Operator.Fusion.BoundaryFusionFMatrix
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.ClosedFusion
public import TNLean.MPS.Operator.Boundary.BoundaryClosedness
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryMultiplicity
import TNLean.MPS.FundamentalTheorem.Zipper.CompleteZipperFusionBlocked
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Operator.ActionTensorReduction
import TNLean.MPS.Operator.Boundary.BoundaryBlockFusion

/-!
# Exact group fusion and action adapter

This module connects the exact arbitrary-boundary fusion and action
reconstructions (`CompleteZipperFusionBlocked`, `BoundaryMultiplicity`,
`BoundaryFusionFMatrix`, `BoundaryActionLMatrix`) to the one-channel group
machinery (`GroupFamily.FusionData`, `ClosedFusion`, `AssociatorCohomology`,
`PermutedBlocks`, and `StabilizerCocycleReconstruction`), discharging item 3 of
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`:

1. **Exact closed `FusionData` from biorthogonal group fusion decompositions:**
   for group fusion multiplicities `N (eG g) (eG h) c = δ_{c, eG (g * h)}`, exact
   biorthogonal fusion maps `(VF, WF)` directly build `fd : GroupFamily.FusionData F`
   satisfying `fd.IsClosed` and `F.IsNormalRepresentation`, feeding straight into
   `ClosedFusion.bondDim_eq_one_of_closed_fusion`, `ClosedFusion.isOnSite_of_closed_fusion`,
   `ClosedFusion.FusionData.isMulCoboundary₃_omega_of_closed_fusion`, and
   `ClosedFusion.anomalyClass_eq_zero_of_closed_fusion`.
2. **Direct derivation from arbitrary-boundary closedness (`IsBoundaryClosed`):**
   combining `IsBoundaryClosed.exists_blockFusionDecomposition_of_isInjective` with
   `linearIndependent_mpo_of_wordTupleSpanTop` derives the group multiplicities
   `δ_{c, eG (g * h)}` and exact closed `FusionData` directly from
   `IsBoundaryClosed` and the periodic product law `O_g O_h = O_{gh}`, with no
   pre-supplied fusion maps; adding `O_e = 1` immediately gives on-site symmetry,
   bond dimension one, and vanishing `anomalyClass` in `H³(G, ℂˣ)`.
3. **Exact identification of `fusionFMatrix` / `actionLMatrix` with `fd.omega` /
   `ad.lSymbol fd`:** proves that the group-indexed entries of `fusionFMatrix`
   and `actionLMatrix` equal the boundary-dressed associator `(fd.omega (g, h, k) : ℂ)`
   and permuted-block L-symbol `(twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂ)`
   verbatim (with no inversion or phase discrepancy).
4. **Full arbitrary-boundary group action & stabilizer classification:** from
   `IsBoundaryClosed T` and `IsBoundaryCompatible T B` together with periodic
   group action `CarriesMPV`, constructs both exact closed `FusionData` and exact
   `BlockActionData`, proves `d₂₃ (ad.lSymbol fd) = constCochain fd.omega`,
   trivializes `fd.omega` on every block stabilizer `H ≤ G`, and links into the
   `H²(H, ℂˣ)`-torsor classification of `StabilizerRepresentatives`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `REsubmission.tex`,
lines 640–761, 1211–1216, and Appendix A; see
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`, Section "Remaining boundary".
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators Kronecker ScalarCohomology

namespace MPOTensor
namespace GroupFamily

section GroupBiorthogonalFusion

variable {d r : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}
  {G : Type} [Group G] (eG : G ≃ Fin r) (hχ : ∀ a, 0 < χ a)
  (O : ∀ a : Fin r, MPOTensor d (χ a))

/-- Package a finite-indexed family of positive-bond MPO tensors as a `GroupFamily` along
an equivalence `eG : G ≃ Fin r`. -/
@[reducible]
def groupFamilyOfEquiv : GroupFamily G (Fin d) where
  bondDim g := χ (eG g)
  bondDim_pos g := hχ (eG g)
  tensor g := O (eG g)

/-- The only fusion channel of two group elements. -/
def exactGroupFusionIdx
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (g h : G) : Fin (N (eG g) (eG h) (eG (g * h))) :=
  ⟨0, by rw [hN]; simp⟩

private theorem subsingleton_exactGroupFusion
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (a b c : Fin r) : Subsingleton (Fin (N a b c)) := by
  rw [Fin.subsingleton_iff_le_one, ← eG.apply_symm_apply a, ← eG.apply_symm_apply b, hN]
  split_ifs <;> omega

/-- Exact closed letterwise factorization extracted from a biorthogonal group fusion
decomposition. Source: GLM23, `fusiontensorG`, lines 641–656. -/
theorem mulTensor_eq_of_groupBiorthogonal
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (g h : G) (ij : Fin d × Fin d) :
    mulTensor (O (eG g)) (O (eG h)) ij =
      WF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) *
        O (eG (g * h)) ij *
        VF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) := by
  have := subsingleton_exactGroupFusion eG hN
  rw [(hF (eG g) (eG h)).letter ij, Fintype.sum_sigma, Finset.sum_eq_single (eG (g * h))]
  · exact Fintype.sum_subsingleton _ (exactGroupFusionIdx eG hN g h)
  · intro c _ hc
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    exact (Fin.cast (by rw [hN]; simp [hc]) μ : Fin 0).elim0
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Construct exact `GroupFamily.FusionData` from biorthogonal group fusion decompositions
`(VF, WF, hF)`. Source: GLM23, `fusiontensorG` and Appendix A. -/
def fusionDataOfGroupBiorthogonal
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    (groupFamilyOfEquiv eG hχ O).FusionData where
  V g h := VF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h)
  W g h := WF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h)
  isReduction g h := by
    have hret : VF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) *
        WF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) = 1 :=
      (hF (eG g) (eG h)).retract ⟨eG (g * h), exactGroupFusionIdx eG hN g h⟩
    refine ⟨hret, fun w ↦ ?_⟩
    have hinter : ∀ ij : Fin d × Fin d,
        O (eG (g * h)) ij * VF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) =
          VF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) *
            mulTensor (O (eG g)) (O (eG h)) ij := fun ij ↦ by
      rw [mulTensor_eq_of_groupBiorthogonal eG O hN VF WF hF g h ij,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hret, Matrix.one_mul]
    rw [← Kraus.evalWord_intertwine _ _ _ hinter w, Matrix.mul_assoc, hret, Matrix.mul_one]

/-- The `FusionData` built from exact biorthogonal group fusion decompositions is closed
(`FusionData.IsClosed`). Source: GLM23, `fusiontensorG`, lines 641–656. -/
theorem isClosed_fusionDataOfGroupBiorthogonal
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    (fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF).IsClosed :=
  fun g h ij ↦ mulTensor_eq_of_groupBiorthogonal eG O hN VF WF hF g h ij

/-- Exact biorthogonal group fusion decompositions of normal MPO blocks yield a
`GroupFamily.IsNormalRepresentation` (periodic product law `O_g O_h = O_{gh}`). -/
theorem isNormalRepresentation_of_groupBiorthogonal
    (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    (groupFamilyOfEquiv eG hχ O).IsNormalRepresentation where
  isNormal g := hNorm (eG g)
  operator_mul g h L hL := by
    have hfus := isMPOFusionAlgebra_of_biorthogonalDecompositions VF WF hF (eG g) (eG h) L hL
    rw [hfus, Finset.sum_eq_single (eG (g * h))]
    · simp [hN]
    · intro c _ hc; simp [hN, hc]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Closed-fusion consequence from exact biorthogonal group fusion decompositions:**
for injective group-indexed MPO blocks with `U_e = 1` and exact biorthogonal group fusion
decompositions, every bond dimension is one, the representation is on-site, and its
anomaly class in `H³(G, ℂˣ)` vanishes. Source: GLM23, lines 1211–1216. -/
theorem isOnSite_and_anomalyClass_eq_zero_of_groupBiorthogonal
    (hInj : ∀ a, Kraus.IsInjective (O a))
    (hone : ∀ L, 0 < L → mpo (O (eG 1)) L = 1)
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    let F := groupFamilyOfEquiv eG hχ O
    let hRep := isNormalRepresentation_of_groupBiorthogonal eG hχ O
      (fun a ↦ (hInj a).isNormal) hN VF WF hF
    F.IsOnSite ∧ (∀ g, χ (eG g) = 1) ∧ hRep.anomalyClass = 0 := by
  let F := groupFamilyOfEquiv eG hχ O
  let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
  have hcl : fd.IsClosed := isClosed_fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
  have hRep := isNormalRepresentation_of_groupBiorthogonal eG hχ O
    (fun a ↦ (hInj a).isNormal) hN VF WF hF
  exact ⟨isOnSite_of_closed_fusion (F := F) (fun g ↦ hInj (eG g)) hone hcl,
    fun g ↦ bondDim_eq_one_of_closed_fusion (F := F) (fun g ↦ hInj (eG g)) hone hcl g,
    anomalyClass_eq_zero_of_closed_fusion (F := F) hRep (fun g ↦ hInj (eG g)) hone hcl⟩

/-- **Exact closed `FusionData` directly from arbitrary-boundary closedness (`IsBoundaryClosed`).**
Given an arbitrary-boundary closed block-sum MPO tensor `T = toTensorFromBlocks (fun _ ↦ 1) O`
with individually injective, positive-dimensional, gauge-phase-separated blocks obeying the
periodic group product law `O_g O_h = O_{gh}`, block-fusion reconstruction
(`IsBoundaryClosed.exists_blockFusionDecomposition_of_isInjective`) and simultaneous linear
independence force group fusion multiplicities `δ_{c, eG (g * h)}` and yield an exact closed
`FusionData`. Source: GLM23, Appendix A and lines 641–656, 1211–1216. -/
theorem exists_closed_fusionData_of_isBoundaryClosed_group
    {T : MPOTensor d (∑ a : Fin r, χ a)} (hT : IsBoundaryClosed T)
    (hBlocks : T = MPTensor.toTensorFromBlocks (fun _ ↦ 1) O)
    (hInj : ∀ a, Kraus.IsInjective (O a))
    (hne : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (hmul : ∀ g h L, 0 < L → mpo (O (eG g)) L * mpo (O (eG h)) L = mpo (O (eG (g * h))) L) :
    ∃ fd : (groupFamilyOfEquiv eG hχ O).FusionData, fd.IsClosed := by
  classical
  obtain ⟨L, hL, hSpan⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal (fun a ↦ (hInj a).isNormal) hχ hne
  have hli := linearIndependent_mpo_of_wordTupleSpanTop hSpan hχ
  choose m V W hVW using fun a b ↦
    hT.exists_blockFusionDecomposition_of_isInjective O hBlocks hInj hχ hne a b
  have hm_eq : ∀ g h c, m (eG g) (eG h) c = if c = eG (g * h) then 1 else 0 := by
    intro g h c
    have hfus := isMPOFusionAlgebra_of_biorthogonalDecompositions V W hVW (eG g) (eG h) L hL
    have heq : ∑ k : Fin r, ((m (eG g) (eG h) k : ℕ) : ℂ) • mpo (O k) L =
        ∑ k : Fin r, ((if k = eG (g * h) then (1 : ℕ) else 0 : ℕ) : ℂ) • mpo (O k) L := by
      rw [← hfus, hmul g h L hL, Finset.sum_eq_single (eG (g * h))]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact_mod_cast Fintype.linearIndependent_iffₛ.1 hli _ _ heq c
  exact ⟨fusionDataOfGroupBiorthogonal eG hχ O hm_eq V W hVW,
    isClosed_fusionDataOfGroupBiorthogonal eG hχ O hm_eq V W hVW⟩

/-- **Arbitrary-boundary closedness with `U_e = 1` forces on-site symmetry and zero anomaly.**
Directly connects `IsBoundaryClosed` of an unweighted group-labelled block sum (with injective,
positive-dimensional, pairwise distinct blocks, `O_g O_h = O_{gh}`, and `O_e = 1`) into
`ClosedFusion`: every bond dimension is one, the representation is on-site, and its anomaly
class in `H³(G, ℂˣ)` vanishes. Source: GLM23, lines 1211–1216 and Appendix A. -/
theorem isOnSite_and_anomalyClass_eq_zero_of_isBoundaryClosed_group
    {T : MPOTensor d (∑ a : Fin r, χ a)} (hT : IsBoundaryClosed T)
    (hBlocks : T = MPTensor.toTensorFromBlocks (fun _ ↦ 1) O)
    (hInj : ∀ a, Kraus.IsInjective (O a))
    (hne : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (hmul : ∀ g h L, 0 < L → mpo (O (eG g)) L * mpo (O (eG h)) L = mpo (O (eG (g * h))) L)
    (hone : ∀ L, 0 < L → mpo (O (eG 1)) L = 1) :
    let F := groupFamilyOfEquiv eG hχ O
    let hRep : F.IsNormalRepresentation := ⟨fun g ↦ (hInj (eG g)).isNormal, hmul⟩
    F.IsOnSite ∧ (∀ g, χ (eG g) = 1) ∧ hRep.anomalyClass = 0 := by
  let F := groupFamilyOfEquiv eG hχ O
  let hRep : F.IsNormalRepresentation := ⟨fun g ↦ (hInj (eG g)).isNormal, hmul⟩
  obtain ⟨fd, hcl⟩ := exists_closed_fusionData_of_isBoundaryClosed_group eG hχ O hT hBlocks
    hInj hne hmul
  exact ⟨isOnSite_of_closed_fusion (F := F) (fun g ↦ hInj (eG g)) hone hcl,
    fun g ↦ bondDim_eq_one_of_closed_fusion (F := F) (fun g ↦ hInj (eG g)) hone hcl g,
    anomalyClass_eq_zero_of_closed_fusion (F := F) hRep (fun g ↦ hInj (eG g)) hone hcl⟩

end GroupBiorthogonalFusion

/-! ### Identification of exact `fusionFMatrix` and `actionLMatrix` with `omega` and `lSymbol` -/

section ExactScalarIdentification

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {G : Type} [Group G] {X : Type*} [MulAction G X]
  (eG : G ≃ Fin r) (eX : X ≃ Fin s)
  (hχ : ∀ a, 0 < χ a) (hD : ∀ x, 0 < D x)
  (O : ∀ a : Fin r, MPOTensor d (χ a)) (A : ∀ x : Fin s, MPSTensor d (D x))

/-- Exact right-intertwining for closed fusion trees: `evalWord (tripleTensor) w * rightW =
rightW * evalWord (F.tensor (g * h * k)) w`. -/
private theorem evalWord_tripleTensor_mul_rightW
    {F : GroupFamily G (Fin d)} {fd : F.FusionData} (hcl : fd.IsClosed) (g h k : G)
    (w : List (Fin d × Fin d)) :
    Kraus.evalWord (F.tripleTensor g h k) w * fd.rightW g h k =
      fd.rightW g h k * Kraus.evalWord (F.tensor (g * h * k)) w := by
  refine Kraus.evalWord_intertwine _ _ _ (fun ij ↦ ?_) w
  have hr (a b : G) (xy : Fin d × Fin d) :
      mulTensor (F.tensor a) (F.tensor b) xy * fd.W a b = fd.W a b * F.tensor (a * b) xy := by
    rw [hcl a b xy, Matrix.mul_assoc, (fd.isReduction a b).mul_eq_one, Matrix.mul_one]
  have hcast : ∀ {a b : G} (e : a = b) (xy : Fin d × Fin d),
      F.tensor a xy * F.castMat e.symm = F.castMat e.symm * F.tensor b xy := by
    rintro a _ rfl xy; simp
  change mulTensor (mulTensor (F.tensor g) (F.tensor h)) (F.tensor k) (ij.1, ij.2) *
      (mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
        (idKron (F.bondDim g) (fd.W h k) * fd.W g (h * k)) *
        F.castMat (mul_assoc g h k)) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mulTensor_mul_assocMatrix (F.tensor g) (F.tensor h) (F.tensor k) ij.1 ij.2]
  have hid : mulTensor (F.tensor g) (mulTensor (F.tensor h) (F.tensor k)) (ij.1, ij.2) *
      idKron (F.bondDim g) (fd.W h k) =
      idKron (F.bondDim g) (fd.W h k) * mulTensor (F.tensor g) (F.tensor (h * k)) (ij.1, ij.2) := by
    simpa only [idKron, stackedBondMap] using
      mulTensor_intertwine_stackedBondMap (F.tensor g) (mulTensor (F.tensor h) (F.tensor k))
        (F.tensor g) (F.tensor (h * k)) 1 (fd.W h k) (fun _ _ ↦ by simp)
        (fun i j ↦ hr h k (i, j)) ij.1 ij.2
  calc
    mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
        mulTensor (F.tensor g) (mulTensor (F.tensor h) (F.tensor k)) (ij.1, ij.2) *
        (idKron (F.bondDim g) (fd.W h k) * fd.W g (h * k)) * F.castMat (mul_assoc g h k)
      = mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
          ((mulTensor (F.tensor g) (mulTensor (F.tensor h) (F.tensor k)) (ij.1, ij.2) *
            idKron (F.bondDim g) (fd.W h k)) * fd.W g (h * k)) * F.castMat (mul_assoc g h k) := by
        simp only [Matrix.mul_assoc]
    _ = mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
          (idKron (F.bondDim g) (fd.W h k) *
            (mulTensor (F.tensor g) (F.tensor (h * k)) (ij.1, ij.2) * fd.W g (h * k))) *
          F.castMat (mul_assoc g h k) := by
        rw [hid]; simp only [Matrix.mul_assoc]
    _ = mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
          (idKron (F.bondDim g) (fd.W h k) * fd.W g (h * k)) *
          (F.tensor (g * (h * k)) ij * F.castMat (mul_assoc g h k)) := by
        rw [hr g (h * k) ij]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcast (mul_assoc g h k).symm ij]
        simp only [FusionData.rightW, Matrix.mul_assoc]

private theorem mul_castMat_apply_exactGroup
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    {a b c₁ c₂ : G} (he : c₁ = c₂)
    (ν₁ : Fin (N (eG a) (eG b) (eG c₁))) (ν₂ : Fin (N (eG a) (eG b) (eG c₂)))
    (p : Fin (χ (eG a) * χ (eG b))) (z : Fin (χ (eG c₂))) :
    (WF (eG a) (eG b) (eG c₁) ν₁ *
        (groupFamilyOfEquiv eG hχ O).castMat he.symm) p z =
      WF (eG a) (eG b) (eG c₂) ν₂ p z := by
  subst he
  have hsub := subsingleton_exactGroupFusion eG hN (eG a) (eG b) (eG c₁)
  have hν : ν₁ = ν₂ := Subsingleton.elim _ _
  subst hν
  simp [castMat, castIndex_rfl]

/-- **Exact `fusionFMatrix` equals the periodic associator `FusionData.omega`.**
For exact biorthogonal group fusion decompositions of normal MPO blocks, the group-indexed
`fusionFMatrix` entry (which is definitionally `groupFScalar`) equals
`((fusionDataOfGroupBiorthogonal ...).omega (g, h, k) : ℂ)` verbatim.
Source: GLM23, `Fsymbolsdef`, lines 640–720, and `arXiv:2502.20257`, lines 1506–1535. -/
theorem fusionFMatrix_eq_fusionData_omega
    (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (g h k : G)
    (η : Fin (N (eG g) (eG h) (eG (g * h))))
    (χ' : Fin (N (eG (g * h)) (eG k) (eG (g * h * k))))
    (μ : Fin (N (eG h) (eG k) (eG (h * k))))
    (ν : Fin (N (eG g) (eG (h * k)) (eG (g * h * k)))) :
    fusionFMatrix VF WF (eG g) (eG h) (eG k) (eG (g * h * k))
        ⟨eG (g * h), η, χ'⟩ ⟨eG (h * k), μ, ν⟩ =
      ((fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF).omega (g, h, k) : ℂ) := by
  let F := groupFamilyOfEquiv eG hχ O
  let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
  have hcl : fd.IsClosed := isClosed_fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
  have hRep : F.IsNormalRepresentation :=
    isNormalRepresentation_of_groupBiorthogonal eG hχ O hNorm hN VF WF hF
  have hsub := subsingleton_exactGroupFusion eG hN
  -- Step 1: `fd.leftV g h k * fd.rightW g h k = ω(g,h,k) • 1`.
  have hprod : fd.leftV g h k * fd.rightW g h k = (fd.omega (g, h, k) : ℂ) • 1 := by
    obtain ⟨L₀, hL₀⟩ := fd.isAssociator_omega hRep g h k
    obtain ⟨L₁, hL₁, hSpan⟩ := hNorm (eG (g * h * k))
    let L := max L₀ L₁
    have hSpanL : Kraus.wordSpan (F.tensor (g * h * k)) L = ⊤ :=
      Kraus.isNBlkInjective_of_le hL₁ hSpan (le_max_right L₀ L₁)
    have hcomm (w : List (Fin d × Fin d)) (hw : w.length = L) :
        (fd.leftV g h k * fd.rightW g h k) * Kraus.evalWord (F.tensor (g * h * k)) w =
          ((fd.omega (g, h, k) : ℂ) • (1 : Matrix _ _ ℂ)) *
            Kraus.evalWord (F.tensor (g * h * k)) w := by
      rw [Matrix.mul_assoc, ← evalWord_tripleTensor_mul_rightW hcl g h k w, ← Matrix.mul_assoc,
        hL₀ w (hw ▸ le_max_left L₀ L₁), Matrix.smul_mul,
        (fd.isReduction_right g h k).evalWord w, Matrix.smul_mul, Matrix.one_mul]
    have h1 : (1 : Matrix (Fin (F.bondDim (g * h * k))) (Fin (F.bondDim (g * h * k))) ℂ) ∈
        Kraus.wordSpan (F.tensor (g * h * k)) L := hSpanL ▸ Submodule.mem_top
    have hall : ∀ X ∈ Kraus.wordSpan (F.tensor (g * h * k)) L,
        (fd.leftV g h k * fd.rightW g h k) * X =
          ((fd.omega (g, h, k) : ℂ) • (1 : Matrix _ _ ℂ)) * X := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨w, rfl⟩ := hY
        exact hcomm (List.ofFn w) List.length_ofFn
      | zero => simp
      | add X₁ X₂ _ _ ih₁ ih₂ => rw [Matrix.mul_add, Matrix.mul_add, ih₁, ih₂]
      | smul c X₁ _ ih₁ => rw [Matrix.mul_smul, Matrix.mul_smul, ih₁]
    simpa only [Matrix.mul_one] using hall 1 h1
  -- Step 2: `fusionFMatrix` trace matches `(χ (g*h*k))⁻¹ * trace (fd.leftV * fd.rightW)`.
  have htrace :
      fusionFMatrix VF WF (eG g) (eG h) (eG k) (eG (g * h * k))
          ⟨eG (g * h), η, χ'⟩ ⟨eG (h * k), μ, ν⟩ =
        (χ (eG (g * h * k)) : ℂ)⁻¹ * Matrix.trace (fd.leftV g h k * fd.rightW g h k) := by
    have hη : η = exactGroupFusionIdx eG hN g h := Subsingleton.elim _ _
    have hχ' : χ' = exactGroupFusionIdx eG hN (g * h) k := Subsingleton.elim _ _
    have hμ : μ = exactGroupFusionIdx eG hN h k := Subsingleton.elim _ _
    subst hη hχ' hμ
    dsimp only [fusionFMatrix]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change ∑ v : (Fin (χ (eG g)) × Fin (χ (eG h))) × Fin (χ (eG k)),
        (∑ t : Fin (χ (eG (g * h))),
          VF (eG (g * h)) (eG k) (eG (g * h * k)) (exactGroupFusionIdx eG hN (g * h) k) z
            (finProdFinEquiv (t, v.2)) *
            VF (eG g) (eG h) (eG (g * h)) (exactGroupFusionIdx eG hN g h) t
              (finProdFinEquiv v.1)) *
        (∑ t : Fin (χ (eG (h * k))),
          WF (eG h) (eG k) (eG (h * k)) (exactGroupFusionIdx eG hN h k)
            (finProdFinEquiv (v.1.2, v.2)) t *
            WF (eG g) (eG (h * k)) (eG (g * h * k)) ν (finProdFinEquiv (v.1.1, t)) z) =
      ∑ v : Fin (F.bondDim g * F.bondDim h * F.bondDim k),
        fd.leftV g h k z v * fd.rightW g h k v z
    let eqv : ((Fin (χ (eG g)) × Fin (χ (eG h))) × Fin (χ (eG k))) ≃
        Fin (F.bondDim g * F.bondDim h * F.bondDim k) :=
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
    refine Fintype.sum_equiv eqv _ _ fun ⟨⟨a, b⟩, c⟩ ↦ ?_
    congr 1
    · simp only [FusionData.leftV, kronId, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, eqv, Equiv.trans_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rfl
    · rw [FusionData.rightW, Matrix.mul_assoc, Matrix.mul_assoc, mulTensorAssocMatrix,
        PEquiv.toMatrix_toPEquiv_mul]
      simp only [Matrix.submatrix_apply, id, eqv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, mulTensorAssocEquiv, Equiv.symm_apply_apply,
        Equiv.prodAssoc_apply]
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
        rw [← mul_castMat_apply_exactGroup eG hχ O hN WF (mul_assoc g h k).symm
          (exactGroupFusionIdx eG hN g (h * k)) ν (finProdFinEquiv (a, t)) z]
        rfl
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp [idKron, Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hχne : (χ (eG (g * h * k)) : ℂ) ≠ 0 := by exact_mod_cast (hχ (eG (g * h * k))).ne'
  rw [htrace, hprod, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  change (χ (eG (g * h * k)) : ℂ)⁻¹ * ((fd.omega (g, h, k) : ℂ) * (χ (eG (g * h * k)) : ℂ)) =
    (fd.omega (g, h, k) : ℂ)
  field_simp [hχne]

/-- Exact group fusion scalar `fusionFMatrix` forms a multiplicative three-cocycle
`IsMulCocycle₃` directly, with no nonemptiness of a state family required.
Source: GLM23, lines 640–720; `arXiv:2502.20257`, `eq:3-cocycle`. -/
theorem isMulCocycle₃_of_exactGroupFusion
    (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
    groupCohomology.IsMulCocycle₃ fd.omega ∧
      ∀ g h k
        (η : Fin (N (eG g) (eG h) (eG (g * h))))
        (χ' : Fin (N (eG (g * h)) (eG k) (eG (g * h * k))))
        (μ : Fin (N (eG h) (eG k) (eG (h * k))))
        (ν : Fin (N (eG g) (eG (h * k)) (eG (g * h * k)))),
        fusionFMatrix VF WF (eG g) (eG h) (eG k) (eG (g * h * k))
            ⟨eG (g * h), η, χ'⟩ ⟨eG (h * k), μ, ν⟩ = (fd.omega (g, h, k) : ℂ) :=
  ⟨(fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF).isMulCocycle₃_omega
      (isNormalRepresentation_of_groupBiorthogonal eG hχ O hNorm hN VF WF hF),
    fun g h k η χ' μ ν ↦ fusionFMatrix_eq_fusionData_omega eG hχ O hNorm hN VF WF hF g h k η χ' μ ν⟩

/-! ### Exact group action adapter and `actionLMatrix` = `BlockActionData.lSymbol` -/

/-- The only channel of the action of a group element on a block. -/
def exactGroupActionIdx
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (g : G) (x : X) : Fin (M (eG g) (eX x) (eX (g • x))) :=
  ⟨0, by rw [hM]; simp⟩

private theorem subsingleton_exactGroupAction
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (a : Fin r) (x y : Fin s) : Subsingleton (Fin (M a x y)) := by
  rw [Fin.subsingleton_iff_le_one, ← eG.apply_symm_apply a, ← eX.apply_symm_apply x, hM]
  split_ifs <;> omega

/-- Exact letterwise group action equation extracted from a biorthogonal group action
decomposition. Source: GLM23, `MPOsymG`, lines 660–683. -/
theorem actTensor_eq_of_groupBiorthogonal
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (g : G) (x : X) (p : Fin d) :
    actTensor (O (eG g)) (A (eX x)) p =
      WA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x) *
        A (eX (g • x)) p *
        VA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x) := by
  have := subsingleton_exactGroupAction eG eX hM
  rw [(hA (eG g) (eX x)).letter p, Fintype.sum_sigma, Finset.sum_eq_single (eX (g • x))]
  · exact Fintype.sum_subsingleton _ (exactGroupActionIdx eG eX hM g x)
  · intro y _ hy
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    exact (Fin.cast (by rw [hM]; simp [hy]) μ : Fin 0).elim0
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Construct exact `GroupFamily.BlockActionData` from biorthogonal group action
decompositions `(VA, WA, hA)`. Source: GLM23, `MPOsymG` and `mpoMPSsten`. -/
def blockActionDataOfGroupBiorthogonal
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2)) :
    BlockActionData (groupFamilyOfEquiv eG hχ O) (fun x : X ↦ A (eX x)) where
  V g x := VA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x)
  W g x := WA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x)
  isReduction g x := by
    have hret : VA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x) *
        WA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x) = 1 :=
      (hA (eG g) (eX x)).retract ⟨eX (g • x), exactGroupActionIdx eG eX hM g x⟩
    refine ⟨hret, fun w ↦ ?_⟩
    have hinter : ∀ p : Fin d,
        A (eX (g • x)) p * VA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x) =
          VA (eG g) (eX x) (eX (g • x)) (exactGroupActionIdx eG eX hM g x) *
            actTensor (O (eG g)) (A (eX x)) p := fun p ↦ by
      rw [actTensor_eq_of_groupBiorthogonal eG eX O A hM VA WA hA g x p,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hret, Matrix.one_mul]
    rw [← Kraus.evalWord_intertwine _ _ _ hinter w, Matrix.mul_assoc, hret, Matrix.mul_one]

/-- Exact biorthogonal group action decompositions imply periodic permutation covariance
`CarriesMPV (O (eG g)) (A (eX x)) (A (eX (g • x)))`. -/
theorem carriesMPV_of_groupBiorthogonal
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (g : G) (x : X) :
    CarriesMPV (O (eG g)) (A (eX x)) (A (eX (g • x))) := by
  intro L hL
  have hsym := isMPOSymmetricFamily_of_biorthogonalDecompositions VA WA hA (eG g) (eX x) L hL
  rw [hsym]
  funext σ
  rw [Finset.sum_eq_single (eX (g • x))]
  · simp [hM]
  · intro y _ hy; simp [hM, hy]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Exact right-intertwining for the fusion-then-action synthesis tree. -/
private theorem evalWord_actTensor_mul_fuseW
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (g h : G) (x : X) (w : List (Fin d)) :
    let F := groupFamilyOfEquiv eG hχ O
    let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
    let ad := blockActionDataOfGroupBiorthogonal eG eX hχ O A hM VA WA hA
    let fuseW : Matrix (Fin (F.bondDim g * F.bondDim h * D (eX x))) (Fin (D (eX (g • h • x)))) ℂ :=
      (kronId (fd.W g h) (D (eX x)) * ad.W (g * h) x) *
        castIndex (fun y : X ↦ D (eX y)) (mul_smul g h x).symm
    Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A (eX x))) w * fuseW =
      fuseW * Kraus.evalWord (A (eX (g • h • x))) w := by
  let F := groupFamilyOfEquiv eG hχ O
  let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
  let ad := blockActionDataOfGroupBiorthogonal eG eX hχ O A hM VA WA hA
  refine Kraus.evalWord_intertwine _ _ _ (fun p ↦ ?_) w
  have hrF : ∀ i j, mulTensor (F.tensor g) (F.tensor h) (i, j) * fd.W g h =
      fd.W g h * F.tensor (g * h) (i, j) := fun i j ↦ by
    rw [isClosed_fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF g h (i, j),
      Matrix.mul_assoc, (fd.isReduction g h).mul_eq_one, Matrix.mul_one]
  have hrA : actTensor (F.tensor (g * h)) (A (eX x)) p * ad.W (g * h) x =
      ad.W (g * h) x * A (eX ((g * h) • x)) p := by
    have hact : actTensor (F.tensor (g * h)) (A (eX x)) p =
        ad.W (g * h) x * A (eX ((g * h) • x)) p * ad.V (g * h) x :=
      actTensor_eq_of_groupBiorthogonal eG eX O A hM VA WA hA (g * h) x p
    rw [hact, Matrix.mul_assoc, (ad.isReduction (g * h) x).mul_eq_one, Matrix.mul_one]
  have hkron : actTensor (mulTensor (F.tensor g) (F.tensor h)) (A (eX x)) p *
      kronId (fd.W g h) (D (eX x)) =
      kronId (fd.W g h) (D (eX x)) * actTensor (F.tensor (g * h)) (A (eX x)) p := by
    simpa only [kronId, stackedBondMap] using
      actTensor_intertwine_stackedBondMap (mulTensor (F.tensor g) (F.tensor h)) (A (eX x))
        (F.tensor (g * h)) (A (eX x)) (fd.W g h) 1 hrF (fun _ ↦ by simp) p
  have hcast : ∀ {y z : X} (e : y = z),
      A (eX y) p * castIndex (fun u : X ↦ D (eX u)) e.symm =
        castIndex (fun u : X ↦ D (eX u)) e.symm * A (eX z) p := by
    rintro y _ rfl; simp
  calc
    actTensor (mulTensor (F.tensor g) (F.tensor h)) (A (eX x)) p *
        ((kronId (fd.W g h) (D (eX x)) * ad.W (g * h) x) *
          castIndex (fun y : X ↦ D (eX y)) (mul_smul g h x).symm)
      = ((actTensor (mulTensor (F.tensor g) (F.tensor h)) (A (eX x)) p *
          kronId (fd.W g h) (D (eX x))) * ad.W (g * h) x) *
          castIndex (fun y : X ↦ D (eX y)) (mul_smul g h x).symm := by
        simp only [Matrix.mul_assoc]
    _ = (kronId (fd.W g h) (D (eX x)) *
          (actTensor (F.tensor (g * h)) (A (eX x)) p * ad.W (g * h) x)) *
          castIndex (fun y : X ↦ D (eX y)) (mul_smul g h x).symm := by
        rw [hkron]; simp only [Matrix.mul_assoc]
    _ = (kronId (fd.W g h) (D (eX x)) * ad.W (g * h) x) *
          (A (eX ((g * h) • x)) p * castIndex (fun y : X ↦ D (eX y)) (mul_smul g h x).symm) := by
        rw [hrA]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcast (mul_smul g h x)]; simp only [Matrix.mul_assoc]; rfl

private theorem sequentialActionAnalysis_eq_castIndex_actV
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (g h : G) (x : X) {y : X} (hy : y = g • h • x)
    (i : Fin (M (eG g) (eX (h • x)) (eX y))) :
    sequentialActionAnalysis VA (eG g) (eG h) (eX x)
        ⟨⟨eX (h • x), exactGroupActionIdx eG eX hM h x⟩, eX y, i⟩ =
      castIndex (fun u : X ↦ D (eX u)) hy.symm *
        (blockActionDataOfGroupBiorthogonal eG eX hχ O A hM VA WA hA).actV g h x := by
  subst hy
  have hsubM := subsingleton_exactGroupAction eG eX hM (eG g) (eX (h • x)) (eX (g • h • x))
  have hi : i = exactGroupActionIdx eG eX hM g (h • x) := Subsingleton.elim _ _
  subst hi
  simp only [castIndex_rfl, Matrix.one_mul]
  rfl

private theorem trace_castIndex_mul_comm {n : ℕ} {y₁ y₂ : X} (hy : y₁ = y₂)
    (P : Matrix (Fin (D (eX y₂))) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin (D (eX y₁))) ℂ) :
    (D (eX y₁) : ℂ)⁻¹ *
        Matrix.trace (castIndex (fun u : X ↦ D (eX u)) hy.symm * P * Q) =
      (D (eX y₂) : ℂ)⁻¹ *
        Matrix.trace (P * (Q * castIndex (fun u : X ↦ D (eX u)) hy.symm)) := by
  subst hy
  simp [castIndex_rfl]

include hD in
/-- **Exact `actionLMatrix` equals the permuted-block L-symbol `BlockActionData.lSymbol`.**
For exact biorthogonal group fusion and action decompositions of normal state blocks, the
group-indexed `actionLMatrix` entry (definitionally `groupLScalar`) equals
`((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)` verbatim.
Source: GLM23, `1Fsymbol` (lines 538–548, 640–720) and `arXiv:2502.20257`, `eq:defL`. -/
theorem actionLMatrix_eq_blockActionData_lSymbol
    (hNormA : ∀ x, Kraus.IsNormal (A x))
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (x : X) (g h : G)
    (i : Fin (M (eG g) (eX (h • x)) (eX ((g * h) • x))))
    (j : Fin (M (eG h) (eX x) (eX (h • x))))
    (k : Fin (M (eG (g * h)) (eX x) (eX ((g * h) • x))))
    (μ : Fin (N (eG g) (eG h) (eG (g * h)))) :
    let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
    let ad := blockActionDataOfGroupBiorthogonal eG eX hχ O A hM VA WA hA
    actionLMatrix WF VA WA (eG g) (eG h) (eX x) (eX ((g * h) • x))
        ⟨eX (h • x), i, j⟩ ⟨eG (g * h), k, μ⟩ =
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) := by
  let F := groupFamilyOfEquiv eG hχ O
  let fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF
  let ad := blockActionDataOfGroupBiorthogonal eG eX hχ O A hM VA WA hA
  let fuseW : Matrix (Fin (F.bondDim g * F.bondDim h * D (eX x))) (Fin (D (eX (g • h • x)))) ℂ :=
    (kronId (fd.W g h) (D (eX x)) * ad.W (g * h) x) *
      castIndex (fun y : X ↦ D (eX y)) (mul_smul g h x).symm
  have hredFuse : MPTensor.IsReduction
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A (eX x)))
      (A (eX (g • h • x))) (ad.fuseV fd g h x) fuseW :=
    isReduction_castIndex (A := fun y : X ↦ A (eX y))
      (((fd.isReduction g h).actTensor_kronId (A (eX x))).trans (ad.isReduction (g * h) x))
      (mul_smul g h x)
  have hprod : ad.actV g h x * fuseW =
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) • 1 := by
    obtain ⟨L₀, hL₀⟩ := ad.isDressedProportional_lSymbol (fd := fd)
      (fun y ↦ hNormA (eX y)) (carriesMPV_of_groupBiorthogonal eG eX O A hM VA WA hA) x g h
    obtain ⟨L₁, hL₁, hSpan⟩ := hNormA (eX (g • h • x))
    let L := max L₀ L₁
    have hSpanL : Kraus.wordSpan (A (eX (g • h • x))) L = ⊤ :=
      Kraus.isNBlkInjective_of_le hL₁ hSpan (le_max_right L₀ L₁)
    have hcomm (w : List (Fin d)) (hw : w.length = L) :
        (ad.actV g h x * fuseW) * Kraus.evalWord (A (eX (g • h • x))) w =
          (((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) •
            (1 : Matrix _ _ ℂ)) * Kraus.evalWord (A (eX (g • h • x))) w := by
      rw [Matrix.mul_assoc,
        ← evalWord_actTensor_mul_fuseW eG eX hχ O A hN hM VF WF VA WA hF hA g h x w,
        ← Matrix.mul_assoc, hL₀ w (hw ▸ le_max_left L₀ L₁), Matrix.smul_mul,
        hredFuse.evalWord w, Matrix.smul_mul, Matrix.one_mul]
    have h1 : (1 : Matrix (Fin (D (eX (g • h • x)))) (Fin (D (eX (g • h • x)))) ℂ) ∈
        Kraus.wordSpan (A (eX (g • h • x))) L := hSpanL ▸ Submodule.mem_top
    have hall : ∀ Z ∈ Kraus.wordSpan (A (eX (g • h • x))) L,
        (ad.actV g h x * fuseW) * Z =
          (((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) •
            (1 : Matrix _ _ ℂ)) * Z := by
      intro Z hZ
      induction hZ using Submodule.span_induction with
      | mem Y hY => obtain ⟨w, rfl⟩ := hY; exact hcomm (List.ofFn w) List.length_ofFn
      | zero => simp
      | add Z₁ Z₂ _ _ ih₁ ih₂ => rw [Matrix.mul_add, Matrix.mul_add, ih₁, ih₂]
      | smul c Z₁ _ ih₁ => rw [Matrix.mul_smul, Matrix.mul_smul, ih₁]
    simpa only [Matrix.mul_one] using hall 1 h1
  have hsubN := subsingleton_exactGroupFusion eG hN
  have hsubM := subsingleton_exactGroupAction eG eX hM
  have hj : j = exactGroupActionIdx eG eX hM h x := Subsingleton.elim _ _
  have hk : k = exactGroupActionIdx eG eX hM (g * h) x := Subsingleton.elim _ _
  have hμ : μ = exactGroupFusionIdx eG hN g h := Subsingleton.elim _ _
  subst hj hk hμ
  -- Trace invariance under `castIndex (fun y ↦ D (eX y)) (mul_smul g h x)`.
  have htrace :
      actionLMatrix WF VA WA (eG g) (eG h) (eX x) (eX ((g * h) • x))
          ⟨eX (h • x), i, exactGroupActionIdx eG eX hM h x⟩
          ⟨eG (g * h), exactGroupActionIdx eG eX hM (g * h) x,
            exactGroupFusionIdx eG hN g h⟩ =
        (D (eX (g • h • x)) : ℂ)⁻¹ * Matrix.trace (ad.actV g h x * fuseW) := by
    have hmul_s : (g * h) • x = g • h • x := mul_smul g h x
    have hseq := sequentialActionAnalysis_eq_castIndex_actV eG eX hχ O A hM VA WA hA g h x hmul_s i
    have hfus :
        fusionThenActionSynthesis WF WA (eG g) (eG h) (eX x)
            ⟨⟨eG (g * h), exactGroupFusionIdx eG hN g h⟩, eX ((g * h) • x),
              exactGroupActionIdx eG eX hM (g * h) x⟩ =
          kronId (fd.W g h) (D (eX x)) * ad.W (g * h) x := by
      rfl
    change (D (eX ((g * h) • x)) : ℂ)⁻¹ *
        Matrix.trace (sequentialActionAnalysis VA (eG g) (eG h) (eX x)
            ⟨⟨eX (h • x), exactGroupActionIdx eG eX hM h x⟩, eX ((g * h) • x), i⟩ *
          fusionThenActionSynthesis WF WA (eG g) (eG h) (eX x)
            ⟨⟨eG (g * h), exactGroupFusionIdx eG hN g h⟩, eX ((g * h) • x),
              exactGroupActionIdx eG eX hM (g * h) x⟩) = _
    rw [hseq, hfus]
    exact trace_castIndex_mul_comm eX hmul_s (ad.actV g h x)
      (kronId (fd.W g h) (D (eX x)) * ad.W (g * h) x)
  have hDne : (D (eX (g • h • x)) : ℂ) ≠ 0 := by exact_mod_cast (hD (eX (g • h • x))).ne'
  rw [htrace, hprod, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  change (D (eX (g • h • x)) : ℂ)⁻¹ *
      (((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) *
        (D (eX (g • h • x)) : ℂ)) =
    ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)
  field_simp [hDne]

include hD in
/-- **Complete arbitrary-boundary group-action adapter and stabilizer classification.**
From arbitrary-boundary closedness (`IsBoundaryClosed T`) and compatibility
(`IsBoundaryCompatible T B`) of unweighted block sums with injective, positive-dimensional,
gauge-phase-separated blocks obeying periodic group fusion `O_g O_h = O_{gh}` and periodic
block permutation `CarriesMPV`, constructs exact closed `FusionData` and exact
`BlockActionData`, proves `d₂₃ (ad.lSymbol fd) = constCochain fd.omega`, trivializes
`fd.omega` on every subgroup fixing a block, and (for a transitive action) gives the
`H²(Stab_G(x₀), ℂˣ)`-torsor bijection on action-gauge solution classes.
Source: GLM23, `arXiv:2203.12563v3`, lines 640–761 and Appendix A. -/
theorem exists_closed_fusion_and_exact_lSymbol_of_isBoundaryCompatible_group
    {T : MPOTensor d (∑ a : Fin r, χ a)} {B : MPSTensor d (∑ x : Fin s, D x)}
    (hT : IsBoundaryClosed T) (hB : IsBoundaryCompatible T B)
    (hOp : T = MPTensor.toTensorFromBlocks (fun _ ↦ 1) O)
    (hState : B = MPTensor.toTensorFromBlocks (fun _ ↦ 1) A)
    (hInjO : ∀ a, Kraus.IsInjective (O a)) (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (hInjA : ∀ x, Kraus.IsInjective (A x)) (hneA : MPSTensor.BlocksNotGaugePhaseEquiv A)
    (hmul : ∀ g h L, 0 < L → mpo (O (eG g)) L * mpo (O (eG h)) L = mpo (O (eG (g * h))) L)
    (hperm : ∀ g x, CarriesMPV (O (eG g)) (A (eX x)) (A (eX (g • x)))) :
    ∃ (fd : (groupFamilyOfEquiv eG hχ O).FusionData)
      (ad : BlockActionData (groupFamilyOfEquiv eG hχ O) (fun x : X ↦ A (eX x))),
      fd.IsClosed ∧
      groupCohomology.IsMulCocycle₃ fd.omega ∧
      groupCohomology.d₂₃ (PermutationCochains.representation G X ℂˣ) (ad.lSymbol fd) =
        PermutationCochains.constCochain (G := G) (X := X) fd.omega ∧
      (∀ (x₀ : X) (H : Subgroup G), (∀ h ∈ H, h • x₀ = x₀) →
        groupCohomology.IsMulCoboundary₃
          (fd.omega ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))) := by
  classical
  let F := groupFamilyOfEquiv eG hχ O
  have hRep : F.IsNormalRepresentation := ⟨fun g ↦ (hInjO (eG g)).isNormal, hmul⟩
  obtain ⟨fd, hcl⟩ := exists_closed_fusionData_of_isBoundaryClosed_group eG hχ O hT hOp
    hInjO hneO hmul
  obtain ⟨L, hL, hSpanA⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal (fun x ↦ (hInjA x).isNormal) hD hneA
  have hliA := hSpanA.linearIndependent_mpv hD
  choose M VA WA hA using fun a x ↦
    hB.exists_blockActionDecomposition_of_isInjective O A hOp hState hInjA hD hneA a x
  have hM_eq : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0 := by
    intro g x y
    have hsym := isMPOSymmetricFamily_of_biorthogonalDecompositions VA WA hA (eG g) (eX x) L hL
    have heq : ∑ z : Fin s, ((M (eG g) (eX x) z : ℕ) : ℂ) • (fun w : Fin L → Fin d ↦ mpv (A z) w) =
        ∑ z : Fin s, ((if z = eX (g • x) then (1 : ℕ) else 0 : ℕ) : ℂ) •
          (fun w : Fin L → Fin d ↦ mpv (A z) w) := by
      funext w
      have hw := congrFun ((hperm g x L hL).symm.trans hsym) w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
      rw [← hw, Finset.sum_eq_single (eX (g • x))]
      · simp
      · intro z _ hz; simp [hz]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact_mod_cast Fintype.linearIndependent_iffₛ.1 hliA _ _ heq y
  let ad := blockActionDataOfGroupBiorthogonal eG eX hχ O A hM_eq VA WA hA
  refine ⟨fd, ad, hcl, fd.isMulCocycle₃_omega hRep,
    ad.d₂₃_lSymbol hRep (fun x ↦ (hInjA (eX x)).isNormal) (fun x ↦ hD (eX x)) hperm,
    fun x₀ H hfix ↦ ?_⟩
  exact hRep.isMulCoboundary₃_comap_omega_of_fixed fd
    (fun x ↦ (hInjA (eX x)).isNormal) (fun x ↦ hD (eX x)) hperm H.subtype x₀
    (fun h ↦ hfix h h.property)

end ExactScalarIdentification

section TransitiveTorsor

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {G X : Type} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
  (eG : G ≃ Fin r) (eX : X ≃ Fin s)
  (hχ : ∀ a, 0 < χ a) (hD : ∀ x, 0 < D x)
  (O : ∀ a : Fin r, MPOTensor d (χ a)) (A : ∀ x : Fin s, MPSTensor d (D x))

include hD in
/-- **Transitive-action `H²(Stab_G(x₀), ℂˣ)`-torsor classification from exact arbitrary-boundary
group decompositions:** for a transitive `G`-set `X` with basepoint `x₀`, the exact
L-symbol solution classes compatible with the exact fusion associator `fd.omega` are in
explicit bijection with Mathlib's `H²(Stab_G(x₀), ℂˣ)` via
`StabilizerRepresentatives.h2EquivSolutionClasses`.
Source: GLM23, `arXiv:2203.12563v3`, lines 740–761. -/
noncomputable def exactGroup_h2EquivSolutionClasses
    (hNormO : ∀ a, Kraus.IsNormal (O a)) (hNormA : ∀ x, Kraus.IsNormal (A x))
    (hN : ∀ g h c, N (eG g) (eG h) c = if c = eG (g * h) then 1 else 0)
    (hM : ∀ g x y, M (eG g) (eX x) y = if y = eX (g • x) then 1 else 0)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hF : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
        (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x,
      MPSTensor.IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (x₀ : X) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction (MulAction.stabilizer G x₀) ℂˣ) ≃
      Quotient (StabilizerRepresentatives.solutionSetoid (G := G) (X := X)
        (fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF).omega) :=
  (StabilizerRepresentatives.ofPretransitive x₀).h2EquivSolutionClasses
    ((blockActionDataOfGroupBiorthogonal eG eX hχ O A hM VA WA hA).d₂₃_lSymbol
      (fd := fusionDataOfGroupBiorthogonal eG hχ O hN VF WF hF)
      (isNormalRepresentation_of_groupBiorthogonal eG hχ O hNormO hN VF WF hF)
      (fun x ↦ hNormA (eX x)) (fun x ↦ hD (eX x))
      (carriesMPV_of_groupBiorthogonal eG eX O A hM VA WA hA))

end TransitiveTorsor

end GroupFamily
end MPOTensor
