/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNT.Transport
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.CanonicalForm.SimpleMPO.HorizontalBNT
import TNLean.MPS.MPDO.Vertical.GroupedSectorGram
import TNLean.MPS.MPDO.Vertical.NormalizedGroupedSectorMaps
import TNLean.MPS.MPDO.Vertical.VerticalBNT
import TNLean.MPS.MPDO.Vertical.CPSVOriginalSpaceLemmaL
import TNLean.MPS.MPDO.Vertical.CPSVPeriodicExclusion
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.PhysicalReindex
import QICLean.Algebra.Combinatorics.FinSum
import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF
import QICLean.Algebra.Unitary.IsometricFrameEmbedding

/-!
# Predicate-neutral vertical canonical form

A grouped vertical BNT decomposition and pairwise grouped-corner Gram dressing
supply all data needed for vertical canonical form. The grouped representatives
form a BNT, Gram rigidity normalizes the physical sector maps, and their block
row gives the required coisometry and exact reconstruction.

## Main results

* `MPOTensor.verticalCF_of_grouping_and_gramDressing`: grouped vertical BNT
  data and the pairwise Figure 8 hypothesis imply vertical canonical form.
* `MPOTensor.isCanonicalForm_blockOp`: literal CPSV canonical form and MPO physical
  blocking.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Proposition 4.13, lines 1863--1921.

## Inputs of the grouped vertical decomposition

The grouped vertical construction of Proposition 4.13 consumes exactly two
properties of a matrix product density operator: the phase-class grouping of
its normal vertical sectors with their physical isometries, and the pairwise
Figure 8 comparison of two positive corners of a common representative. This
file names that pair of inputs and the additional blocked-tensor properties
needed for product decomposition. Both literal CPSV canonical form and
BNT-refined horizontal form supply them.

The two canonical-form predicates stay independent: each one proves the two
inputs from its own grouping and Figure 8 theorems, and no implication
between them is used or asserted.

### Main definitions

* `MPOTensor.HasVerticalBNTGroupingInputs`: the grouping and the
  grouped-corner Gram dressing of a matrix product density operator.
* `MPOTensor.HasVerticalBNTProductInputs`: grouping data at one and two
  sites, together with blocked projector closure, periodic exclusion, and
  sector-compression separation.

### Main results

* `MPOTensor.IsHorizontalCF.hasVerticalBNTGroupingInputs` and
  `MPTensor.IsCanonicalForm.hasVerticalBNTGroupingInputs`: each
  canonical form supplies both inputs.
* `MPOTensor.HasVerticalBNTGroupingInputs.verticalCF`: the two inputs give
  vertical canonical form.
* `MPOTensor.IsHorizontalCF.hasVerticalBNTProductInputs` and
  `MPTensor.IsCanonicalForm.hasVerticalBNTProductInputs`: each canonical
  form supplies the product inputs directly.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Proposition 4.13, lines 1863--1921.

## Vertical canonical form of matrix product density operators

The grouped vertical decomposition of a matrix product density operator in
BNT-refined horizontal form supplies a basis of normal tensors and
normalized physical sector maps. The resulting positive weights and sector
maps give the coisometry and the two exact block-diagonal identities of the
vertical canonical form.

### Main result

* `MPOTensor.verticalCF_of_horizontalCF`: every matrix product density operator
  in BNT-refined horizontal form is in vertical canonical form.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Proposition 4.13, lines 1863--1921.

## Vertical canonical form before and after two-site blocking

For a matrix product density operator in BNT-refined horizontal
form, the current Proposition 4.13 specialization applies both to the original
tensor and to its two-site physical blocking.
This is the first step of the two-site comparison in Appendix C.4 of
arXiv:1606.00608.

## Vertical canonical form from literal CPSV canonical form

The literal CPSV canonical-form decomposition groups the normal vertical
corners by matrix-product-vector phase class.  The grouped Figure 8 identity
normalizes their internal gauges, after which the orthogonal physical sector
maps assemble into the coisometry of the vertical canonical form.

### Main result

* `MPOTensor.verticalCF_of_canonicalForm`: every matrix product density
  operator in literal CPSV canonical form is in vertical canonical form.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Proposition 4.13, lines 1863--1921.
-/

section

/-!
## Coisometries from orthogonal vertical sectors

For a finite family of isometries with mutually orthogonal ranges, this file
forms the block-row coisometry whose rows are their adjoints.  If a tensor
intertwines each isometry with a sector tensor, conjugation by this coisometry
is the direct sum of the sector tensors.  A literal sum over the sector
corners gives the reverse reconstruction identity.

These matrix identities isolate the finite-dimensional construction needed for
the coisometry and direct-sum conclusion of arXiv:1606.00608,
Proposition 4.13, lines 1863--1870.  The reverse identity proved here is the
conditional consequence of an assumed literal sum over the sector corners.

## Main definitions

* `Matrix.sigmaBlockRow`: the block row formed from the adjoints of a family
  of rectangular matrices.
* `MPOTensor.flattenGroupedSectorMap`: the same family reindexed by its finite
  copy label.

## Main results

* `Matrix.sigmaBlockRow_isCoisometry`: orthogonal isometries give a
  coisometry.
* `Matrix.sigmaBlockRow_conjugation`: sector intertwinings give a
  block-diagonal conjugation identity.
* `Matrix.sigmaBlockRow_reconstruction`: a sum of sector corners equals the
  reverse block-diagonal compression.
* `MPOTensor.isVerticalCF_of_grouped_orthogonal_sectors`: positive grouped
  orthogonal sectors with an exact reconstruction give vertical canonical form.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Proposition 4.13, lines 1863--1870
-/

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d D : ℕ}

/-- Reindex a family of sector maps indexed by the dependent pair
$(\alpha,q)$ by the copy index used in the vertical direct sum. -/
def flattenGroupedSectorMap {g : ℕ} (dim : Fin g → ℕ) (mult : Fin g → ℕ)
    (W : (p : (α : Fin g) × Fin (mult α)) →
      Matrix (Fin d) (Fin (dim p.1)) ℂ) :
    (q : Fin (∑ α, mult α)) →
      Matrix (Fin d) (Fin (verticalCopyDim dim mult q)) ℂ :=
  fun q ↦ W (finSigmaFinEquiv.symm q)

/-- Orthogonal grouped vertical sectors assemble to the vertical canonical form.

The sector label is the dependent pair $(\alpha,q)$, where $\alpha$ labels a
normal tensor and $q$ labels one diagonal entry of its positive multiplicity
matrix.  The two canonical finite-sum equivalences identify these labels and
their bond indices with the coordinates of the vertical direct sum.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1870. -/
theorem isVerticalCF_of_grouped_orthogonal_sectors
    (M : MPOTensor d D) {g : ℕ} (dim : Fin g → ℕ) (mult : Fin g → ℕ)
    (hMult : ∀ α, 0 < mult α)
    (ω : (α : Fin g) → Fin (mult α) → ℂ)
    (hω : ∀ α q, (0 : ℂ) < ω α q)
    (A : (α : Fin g) → MPOTensor D (dim α))
    (hBNT : MPSTensor.IsBasisOfNormalTensors (verticalTensor M) (fun α ↦ ⟨dim α, A α⟩))
    (W : (p : (α : Fin g) × Fin (mult α)) →
      Matrix (Fin d) (Fin (dim p.1)) ℂ)
    (hiso : ∀ p, (W p)ᴴ * W p = 1)
    (horth : ∀ p q, p ≠ q → (W p)ᴴ * W q = 0)
    (hinter : ∀ p v, verticalTensor M v * W p =
      W p * ((ω p.1 p.2) • A p.1 v))
    (hreconstruct : ∀ v, verticalTensor M v =
      ∑ q : Fin (∑ α, mult α),
        flattenGroupedSectorMap dim mult W q *
          ((verticalCopyWeights mult ω q) • verticalCopyBlocks dim mult A q v) *
          (flattenGroupedSectorMap dim mult W q)ᴴ) :
    IsVerticalCF M := by
  classical
  let Wflat : (q : Fin (∑ α, mult α)) →
      Matrix (Fin d) (Fin (verticalCopyDim dim mult q)) ℂ :=
    flattenGroupedSectorMap dim mult W
  let B : (q : Fin (∑ α, mult α)) →
      MPOTensor D (verticalCopyDim dim mult q) :=
    fun q v ↦ verticalCopyWeights mult ω q • verticalCopyBlocks dim mult A q v
  let rowEquiv : ((q : Fin (∑ α, mult α)) ×
      Fin (verticalCopyDim dim mult q)) ≃
      Fin (∑ q : Fin (∑ α, mult α), verticalCopyDim dim mult q) :=
    finSigmaFinEquiv
  let U : Matrix
      (Fin (∑ q : Fin (∑ α, mult α), verticalCopyDim dim mult q)) (Fin d) ℂ :=
    Matrix.reindex rowEquiv (Equiv.refl _) (Matrix.sigmaBlockRow Wflat)
  have hisoFlat : ∀ q, (Wflat q)ᴴ * Wflat q = 1 := by
    intro q
    exact hiso (finSigmaFinEquiv.symm q)
  have horthFlat : ∀ q l, q ≠ l → (Wflat q)ᴴ * Wflat l = 0 := by
    intro q l hql
    exact horth (finSigmaFinEquiv.symm q) (finSigmaFinEquiv.symm l)
      (finSigmaFinEquiv.symm.injective.ne hql)
  have hinterFlat : ∀ q v, verticalTensor M v * Wflat q = Wflat q * B q v := by
    intro q v
    exact hinter (finSigmaFinEquiv.symm q) v
  have hreconstructFlat : ∀ v, verticalTensor M v =
      ∑ q, Wflat q * B q v * (Wflat q)ᴴ := by
    intro v
    exact hreconstruct v
  refine ⟨g, dim, mult, ω, A, U, hMult, hω, ?_, hBNT, ?_, ?_⟩
  · dsimp only [U]
    rw [Matrix.conjTranspose_reindex,
      show Matrix.reindex rowEquiv (Equiv.refl (Fin d))
          (Matrix.sigmaBlockRow Wflat) =
          Matrix.reindexLinearEquiv ℂ ℂ rowEquiv (Equiv.refl _)
            (Matrix.sigmaBlockRow Wflat) by rfl,
      show Matrix.reindex (Equiv.refl (Fin d)) rowEquiv
          (Matrix.sigmaBlockRow Wflat)ᴴ =
          Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) rowEquiv
            (Matrix.sigmaBlockRow Wflat)ᴴ by rfl,
      Matrix.reindexLinearEquiv_mul ℂ ℂ rowEquiv (Equiv.refl _) rowEquiv,
      Matrix.sigmaBlockRow_isCoisometry Wflat hisoFlat horthFlat,
      Matrix.reindexLinearEquiv_one]
  · intro v
    have hsigma := Matrix.sigmaBlockRow_conjugation (verticalTensor M) B Wflat
      hisoFlat horthFlat hinterFlat v
    dsimp only [U]
    rw [Matrix.conjTranspose_reindex,
      show Matrix.reindex rowEquiv (Equiv.refl (Fin d))
          (Matrix.sigmaBlockRow Wflat) =
          Matrix.reindexLinearEquiv ℂ ℂ rowEquiv (Equiv.refl _)
            (Matrix.sigmaBlockRow Wflat) by rfl,
      show verticalTensor M v =
          Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (Equiv.refl _)
            (verticalTensor M v) by rfl,
      Matrix.reindexLinearEquiv_mul ℂ ℂ rowEquiv (Equiv.refl _) (Equiv.refl _),
      show Matrix.reindex (Equiv.refl (Fin d)) rowEquiv
          (Matrix.sigmaBlockRow Wflat)ᴴ =
          Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) rowEquiv
            (Matrix.sigmaBlockRow Wflat)ᴴ by rfl,
      Matrix.reindexLinearEquiv_mul ℂ ℂ rowEquiv (Equiv.refl _) rowEquiv,
      hsigma]
    rfl
  · intro v
    have hsigma := Matrix.sigmaBlockRow_reconstruction (verticalTensor M) B Wflat
      hreconstructFlat v
    rw [hsigma]
    dsimp only [U]
    rw [Matrix.conjTranspose_reindex]
    change (Matrix.sigmaBlockRow Wflat)ᴴ * Matrix.blockDiagonal' (fun q ↦ B q v) *
        Matrix.sigmaBlockRow Wflat =
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) rowEquiv
          (Matrix.sigmaBlockRow Wflat)ᴴ *
        Matrix.reindexLinearEquiv ℂ ℂ rowEquiv rowEquiv
          (Matrix.blockDiagonal' (fun q ↦ B q v)) *
        Matrix.reindexLinearEquiv ℂ ℂ rowEquiv (Equiv.refl _)
          (Matrix.sigmaBlockRow Wflat)
    rw [Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) rowEquiv rowEquiv,
      Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) rowEquiv (Equiv.refl _)]
    rfl

end MPOTensor

end

section CPSVBlocking

/-!
## Literal CPSV canonical form and MPO physical blocking

This module specializes the MPS-level literal CPSV blocking theorem to MPO
tensors on the pair alphabet.

### Main results

* `MPOTensor.isCanonicalForm_blockOp`

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Section 2.3 and
  Appendix C.4, lines 1951--1956.
-/

open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Literal CPSV canonical form is preserved by arbitrary positive MPO physical
blocking.

Source: arXiv:1606.00608, lines 636--659 define MPDO coarse graining by
physical blocking and its two-site tensor maps; arbitrary positive blocking is
the iterated form of the same operation. -/
theorem isCanonicalForm_blockOp {M : MPTensor (α × α) (Fin D)}
    (hM : MPTensor.IsCanonicalForm M) (p : ℕ) (hp : 0 < p) :
    MPTensor.IsCanonicalForm (M.blockOp p) := by
  rw [MPTensor.blockOp_eq_reindexPhysical_block]
  exact (hM.block p hp).reindexPhysical _

/-- Bijective relabelling of the physical alphabet preserves the MPDO condition. -/
theorem IsMPDO.reindexPhysical {α' : Type*} [Fintype α']
    {M : MPTensor (α × α) (Fin D)} (hM : IsMPDO M) (e : α' ≃ α) :
    IsMPDO (reindexPhysical e M) := by
  intro N hN
  rw [mpo_reindexPhysical]
  exact (hM N hN).submatrix _

end MPOTensor

end CPSVBlocking

section HorizontalBlockingAndBNT

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Bijective relabelling of the physical alphabet preserves BNT-refined horizontal form. -/
theorem IsHorizontalCF.reindexPhysical {α' : Type*} [Fintype α']
    {M : MPTensor (α × α) (Fin D)} (hHorizontal : IsHorizontalCF M) (e : α' ≃ α) :
    IsHorizontalCF (reindexPhysical e M) := by
  classical
  obtain ⟨S, hCF, hTotal, Xcopy, hX⟩ := hHorizontal
  subst D
  let S' := S.reindexPhysical (Equiv.prodCongr e e)
  have hCF' : MPSTensor.IsLeftCanonicalBNTPresentation S' :=
    MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hCF
      (Equiv.prodCongr e e)
  refine ⟨S', hCF', rfl, ?_⟩
  simp only [S', MPSTensor.SectorDecomposition.reindexPhysical_totalCopies,
    MPSTensor.SectorDecomposition.reindexPhysical_toTensor, Kraus.reindexPhysical]
  exact ⟨Xcopy, fun i ↦ hX (e i.1, e i.2)⟩

/-- Positive-length physical blocking preserves BNT-refined horizontal form.

The proof blocks the BNT sector decomposition, transports it through the
canonical ket--bra physical-index equivalence, and uses the same block-diagonal
virtual gauge on every blocked word.

Source: arXiv:1606.00608, Appendix C.4, lines 1951--1956. -/
theorem IsHorizontalCF.blockOp {M : MPTensor (α × α) (Fin D)}
    (hHorizontal : IsHorizontalCF M) (L : ℕ) (hL : 0 < L) :
    IsHorizontalCF (M.blockOp L) := by
  classical
  obtain ⟨S, hCF, hTotal, Xcopy, hX⟩ := hHorizontal
  subst D
  let e : (Fin L → α) × (Fin L → α) ≃ (Fin L → α × α) :=
    (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ α) (fun _ ↦ α)).symm
  let S' := (S.block L).reindexPhysical e
  have hCF' : MPSTensor.IsLeftCanonicalBNTPresentation S' :=
    MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical
      (MPSTensor.SectorDecomposition.IsLeftCanonicalBNTPresentation.block hCF hL) e
  refine ⟨S', hCF', rfl, ?_⟩
  simp only [S', MPSTensor.SectorDecomposition.reindexPhysical_totalCopies,
    MPSTensor.SectorDecomposition.block_totalCopies,
    MPSTensor.SectorDecomposition.reindexPhysical_toTensor,
    Kraus.reindexPhysical]
  rw [← MPSTensor.SectorDecomposition.block_toTensor]
  refine ⟨Xcopy, ?_⟩
  let X := MPSTensor.globalGaugeOfBlocks Xcopy
  intro i
  change Kraus.evalWord M (List.ofFn (e i)) =
    (X : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ) *
      Kraus.evalWord S.toTensor (List.ofFn (e i)) *
        (((X)⁻¹ : GL (Fin S.totalDim) ℂ) : Matrix (Fin S.totalDim) (Fin S.totalDim) ℂ)
  exact MPTensor.evalWord_gauge X (fun k ↦ (hX k).trans (cast_eq _ _)) (List.ofFn (e i))

end MPOTensor

namespace MPSTensor

variable {d D : ℕ}

/-- Word evaluation respects a left intertwining by the adjoint of a sector
isometry. -/
private lemma conjTranspose_mul_evalWord_of_intertwining
    {κ : Type*} {n : ℕ} (T : MPTensor κ (Fin d)) (B : MPTensor κ (Fin n))
    (V : Matrix (Fin d) (Fin n) ℂ)
    (hinter : ∀ v, Vᴴ * T v = B v * Vᴴ) :
    ∀ w, Vᴴ * Kraus.evalWord T w = Kraus.evalWord B w * Vᴴ := by
  intro w
  induction w with
  | nil => simp
  | cons v w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ← Matrix.mul_assoc,
        hinter v, Matrix.mul_assoc, ih]
      exact (Matrix.mul_assoc _ _ _).symm

/-- A literal reconstruction by isometric intertwined sectors gives the
positive-length matrix product vector of their weighted direct sum.

This is the trace decomposition underlying the canonical form
$A^i=\bigoplus_k \mu_k A_k^i$: the adjoint intertwining moves the closing word
into each corner, and the isometry removes the two adjacent inclusion maps.

Source: arXiv:1606.00608, eq:II_CF1 and lines 237--242. -/
lemma sameMPV₂Pos_toTensorFromBlocks_of_reconstruction
    {κ : Type*} {r : ℕ} {dim : Fin r → ℕ}
    (T : MPTensor κ (Fin d)) (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPTensor κ (Fin (dim k)))
    (V : (k : Fin r) → Matrix (Fin d) (Fin (dim k)) ℂ)
    (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hinter : ∀ k v, (V k)ᴴ * T v = (μ k • blocks k v) * (V k)ᴴ)
    (hreconstruct : ∀ v, T v = ∑ k, V k * (μ k • blocks k v) * (V k)ᴴ) :
    MPTensor.SameMPV₂Pos T
      (MPTensor.toTensorFromBlocks (α := κ) (μ := μ) blocks) := by
  intro N hN σ
  rw [MPSTensor.mpv_toTensorFromBlocks_eq_sum]
  simp only [MPTensor.mpv, MPTensor.coeff]
  have hword : List.ofFn σ ≠ [] := by
    intro hzero
    have hlength := congrArg List.length hzero
    simp only [List.length_ofFn, List.length_nil] at hlength
    omega
  obtain ⟨v, w, hw⟩ := List.exists_cons_of_ne_nil hword
  rw [hw, Kraus.evalWord_cons, hreconstruct v, Finset.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinterWord := conjTranspose_mul_evalWord_of_intertwining
    T (fun x => μ k • blocks k x) (V k) (hinter k) w
  calc
    Matrix.trace ((V k * (μ k • blocks k v) * (V k)ᴴ) *
        Kraus.evalWord T w) =
        Matrix.trace ((V k * (μ k • blocks k v)) *
          ((V k)ᴴ * Kraus.evalWord T w)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Matrix.trace (((V k)ᴴ * Kraus.evalWord T w) *
          (V k * (μ k • blocks k v))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Kraus.evalWord (fun x => μ k • blocks k x) w *
          (V k)ᴴ) * (V k * (μ k • blocks k v))) := by rw [hinterWord]
    _ = Matrix.trace (Kraus.evalWord (fun x => μ k • blocks k x) w *
          (μ k • blocks k v)) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V k)ᴴ (V k)
              (μ k • blocks k v), hiso k, Matrix.one_mul]
    _ = Matrix.trace ((μ k • blocks k v) *
          Kraus.evalWord (fun x => μ k • blocks k x) w) :=
            Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          (Kraus.evalWord (fun x => μ k • blocks k x) (v :: w)) := by
            rfl
    _ = (μ k) ^ N * Matrix.trace (Kraus.evalWord (blocks k) (v :: w)) := by
      rw [Kraus.evalWord_smul, Matrix.trace_smul]
      simp only [smul_eq_mul]
      have hlength := congrArg List.length hw
      simp only [List.length_ofFn, List.length_cons] at hlength
      simp only [List.length_cons, hlength]

end MPSTensor

namespace MPOTensor

variable {d D : ℕ}

/-- The BNT representatives in a particular grouped vertical decomposition
form a basis of normal tensors of the vertical tensor.

The hypotheses are precisely the isometry, intertwining, reconstruction, and
spectral-BNT clauses returned by
`IsHorizontalCF.exists_verticalBNTGrouping_with_isometry`.  Positivity of the
block dimensions follows from the spectral BNT hypothesis, so it is not an
independent assumption.  The proof does not choose a second vertical grouping.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
theorem isBasisOfNormalTensors_verticalTensor_of_grouping
    (M : MPOTensor d D)
    {r : ℕ} {dim : Fin r → ℕ} (μ : Fin r → ℂ)
    (blocks : (k : Fin r) → MPOTensor D (dim k))
    (V : (k : Fin r) → Matrix (Fin d) (Fin (dim k)) ℂ)
    (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hinter : ∀ k v,
      (V k)ᴴ * verticalTensor M v = (μ k • blocks k v) * (V k)ᴴ)
    (hreconstruct : ∀ v,
      verticalTensor M v = ∑ k, V k * (μ k • blocks k v) * (V k)ᴴ)
    (hBNT : let C := MPSTensor.mpvPhaseClassData blocks
      MPSTensor.IsBasisOfNormalTensors
        (MPTensor.toTensorFromBlocks (α := Fin D × Fin D) (μ := μ) blocks)
        (fun j => ⟨dim (C.repr j), blocks (C.repr j)⟩)) :
    let C := MPSTensor.mpvPhaseClassData blocks
    MPSTensor.IsBasisOfNormalTensors (verticalTensor M)
      (fun j => ⟨dim (C.repr j), blocks (C.repr j)⟩) := by
  classical
  let C := MPSTensor.mpvPhaseClassData blocks
  have hPositive : MPTensor.SameMPV₂Pos (verticalTensor M)
      (MPTensor.toTensorFromBlocks (α := Fin D × Fin D) (μ := μ) blocks) :=
    MPSTensor.sameMPV₂Pos_toTensorFromBlocks_of_reconstruction
      (verticalTensor M) μ blocks V hiso hinter hreconstruct
  exact hBNT.of_sameMPV₂Pos hPositive.symm

end MPOTensor

end HorizontalBlockingAndBNT

section VerticalCanonicalForm

section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {d D : ℕ}

/-- Grouped vertical BNT data with pairwise Figure 8 comparison determine a
vertical canonical form.

The grouping contains the normal representatives, positive grouped weights,
orthogonal physical corners, and exact reconstruction. The Gram-dressing
hypothesis is the only canonical-form-specific input.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
theorem verticalCF_of_grouping_and_gramDressing (M : MPOTensor d D)
    (hGrouping : HasVerticalBNTGroupingWithIsometry M)
    (hDressing : HasGroupedCornerGramDressing M) :
    IsVerticalCF M := by
  classical
  obtain ⟨r, dim, mu, blocks, V, hDimPos, _, hNormal, hIso, _, _, hInterStar,
    _, hReconstruct, hdim, X, zeta, _, _, hXDist, _, _, hSpectralBNT, _, _, _, _,
    hCoeffPos, hGroupedIso, hGroupedOrth, hGroupedInter, _, hGroupedCorner,
    hGroupedReconstruct⟩ := hGrouping
  let C := MPSTensor.mpvPhaseClassData blocks
  have hBNT : MPSTensor.IsBasisOfNormalTensors (verticalTensor M)
      (fun j ↦ ⟨dim (C.repr j), blocks (C.repr j)⟩) :=
    isBasisOfNormalTensors_verticalTensor_of_grouping M mu blocks V hIso
      hInterStar hReconstruct hSpectralBNT
  have hGram : ∀ j q, ∃ omega : ℝ, 0 < omega ∧
      (X j q : Matrix (Fin (dim (C.enum j q))) (Fin (dim (C.enum j q))) ℂ)ᴴ *
          X j q = (omega : ℂ) • 1 := by
    intro j q
    apply grouped_sector_gram_eq_pos_smul_one_of_dressing blocks
      (M := M) (μ := mu) (V := V) (_hDimPos := hDimPos) (hdim := hdim)
        (X := X) (ζ := zeta) (hXDist := hXDist) (hCoeffPos := hCoeffPos)
        (hCorner := hGroupedCorner) (j := j) (q := q)
    · exact hDressing
    · intro l p
      exact ((MPSTensor.isNormalTensor_cast_iff (hdim l p)
        (blocks (C.repr l))).2 (hNormal (C.repr l))).isNormal
  obtain ⟨_, W, _, hWIso, hWOrth, hWInter, hWReconstruct⟩ :=
    exists_normalized_grouped_sector_maps_of_gram blocks mu V hdim X zeta
      hGram hGroupedIso hGroupedOrth hGroupedInter hGroupedReconstruct
  apply isVerticalCF_of_grouped_orthogonal_sectors M
    (fun j ↦ dim (C.repr j)) C.copies C.copies_pos
    (fun j q ↦ mu (C.enum j q) * zeta j q) hCoeffPos
    (fun j ↦ blocks (C.repr j)) hBNT W hWIso hWOrth hWInter
  intro v
  rw [hWReconstruct v]
  let f : ((j : Fin C.g) × Fin (C.copies j)) → Matrix (Fin d) (Fin d) ℂ :=
    fun p ↦ W p *
      ((mu (C.enum p.1 p.2) * zeta p.1 p.2) • blocks (C.repr p.1) v) *
      (W p)ᴴ
  change (∑ j, ∑ q, f ⟨j, q⟩) = ∑ q, f (finSigmaFinEquiv.symm q)
  exact (Fintype.sum_finSigmaFinEquiv f).symm

end MPOTensor

end

section

open scoped Matrix ComplexOrder

namespace MPOTensor

private theorem reindexPhysical_symm_self {α α' : Type*} {D : ℕ} (e : α ≃ α')
    (M : MPTensor (α × α) (Fin D)) :
    reindexPhysical e (reindexPhysical e.symm M) = M := by
  funext ⟨i, j⟩
  simp [reindexPhysical]

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The two canonical-form-specific inputs of the grouped vertical
construction.

The first field groups the normal vertical sectors by matrix-product-vector
phase class while retaining their physical reducing isometries (after
identifying the physical alphabet with `Fin n`). The second field compares the
Gram dressings of any two positive vertical corners of a common representative.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
structure HasVerticalBNTGroupingInputs (M : MPTensor (α × α) (Fin D)) : Prop where
  /-- The phase-class grouping with physical reducing isometries on an
  equivalent finite alphabet. -/
  grouping : ∃ (n : ℕ) (e : α ≃ Fin n),
    HasVerticalBNTGroupingWithIsometry (reindexPhysical e.symm M)
  /-- The pairwise Figure 8 comparison of two positive vertical corners. -/
  gramDressing : HasGroupedCornerGramDressing M

/-- Construct grouped vertical inputs directly on `Fin d`. -/
theorem HasVerticalBNTGroupingInputs.of_fin {d : ℕ} {M : MPOTensor d D}
    (hGrouping : HasVerticalBNTGroupingWithIsometry M)
    (hDressing : HasGroupedCornerGramDressing M) :
    HasVerticalBNTGroupingInputs M := by
  refine ⟨⟨d, Equiv.refl (Fin d), ?_⟩, hDressing⟩
  have hEq : reindexPhysical (Equiv.refl (Fin d)).symm M = M := by
    funext ⟨i, j⟩; rfl
  rwa [hEq]

/-- Bijective relabelling of the physical alphabet preserves the grouped
vertical inputs. -/
theorem HasVerticalBNTGroupingInputs.reindexPhysical {α' : Type*}
    [Fintype α'] {M : MPTensor (α × α) (Fin D)}
    (h : HasVerticalBNTGroupingInputs M) (e : α' ≃ α) :
    HasVerticalBNTGroupingInputs (MPOTensor.reindexPhysical e M) := by
  obtain ⟨⟨n, e₀, hG⟩, hD⟩ := h
  refine ⟨⟨n, e.trans e₀, ?_⟩, hD.reindexPhysical e⟩
  have hEq : MPOTensor.reindexPhysical (e.trans e₀).symm (MPOTensor.reindexPhysical e M) =
      MPOTensor.reindexPhysical e₀.symm M := by
    funext ⟨i, j⟩
    simp [MPOTensor.reindexPhysical]
  rwa [hEq]

/-- Both inputs of the grouped vertical construction give vertical canonical
form.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
theorem HasVerticalBNTGroupingInputs.verticalCF [DecidableEq α]
    {M : MPTensor (α × α) (Fin D)}
    (h : HasVerticalBNTGroupingInputs M) : IsVerticalCF M := by
  obtain ⟨⟨n, e, hG⟩, hD⟩ := h
  have hCF := verticalCF_of_grouping_and_gramDressing (MPOTensor.reindexPhysical e.symm M)
    hG (hD.reindexPhysical e.symm)
  simpa [reindexPhysical_symm_self] using hCF.reindexPhysical e

/-- BNT-refined horizontal form compares the Gram dressings of two
positive vertical corners of a common representative.

Source: arXiv:1606.00608, proof of Proposition 4.13, Figures 7--8 and lines
1909--1919. -/
theorem IsHorizontalCF.hasGroupedCornerGramDressing (M : MPTensor (α × α) (Fin D))
    (hHorizontal : IsHorizontalCF M) (hM : IsMPDO M) :
    HasGroupedCornerGramDressing M := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M' : MPOTensor (Fintype.card α) D := MPOTensor.reindexPhysical e.symm M
  have hH' : IsHorizontalCF M' := hHorizontal.reindexPhysical e.symm
  have hM' : IsMPDO M' := hM.reindexPhysical e.symm
  have hD' : HasGroupedCornerGramDressing M' := fun A VX VY X Y cX cY hcX hcY hX hY ↦
    hH'.gramDressing_eq_of_two_grouped_corners M' hM' A VX VY X Y cX cY hcX hcY hX hY
  have hEq : MPOTensor.reindexPhysical e M' = M := reindexPhysical_symm_self e M
  intro n A VX VY X Y cX cY hcX hcY hX hY
  exact hD'.reindexPhysical e A VX VY X Y cX cY hcX hcY
    (by simpa [hEq] using hX) (by simpa [hEq] using hY)

/-- A matrix product density operator in BNT-refined horizontal
form supplies both inputs of the grouped vertical construction.

Source: arXiv:1606.00608, Proposition 4.13, lines 1895--1919. -/
theorem IsHorizontalCF.hasVerticalBNTGroupingInputs (M : MPTensor (α × α) (Fin D))
    (hHorizontal : IsHorizontalCF M) (hM : IsMPDO M) :
    HasVerticalBNTGroupingInputs M := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M' : MPOTensor (Fintype.card α) D := MPOTensor.reindexPhysical e.symm M
  have hH' : IsHorizontalCF M' := hHorizontal.reindexPhysical e.symm
  have hM' : IsMPDO M' := hM.reindexPhysical e.symm
  exact ⟨⟨Fintype.card α, e, hH'.exists_verticalBNTGrouping_with_isometry M' hM'⟩,
    hHorizontal.hasGroupedCornerGramDressing M hM⟩

end MPOTensor

namespace MPTensor.IsCanonicalForm

open MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Literal CPSV canonical form compares the Gram dressings of two positive
vertical corners of a common representative.

Source: arXiv:1606.00608, proof of Proposition 4.13, Figures 7--8 and lines
1909--1919. -/
theorem hasGroupedCornerGramDressing (M : MPTensor (α × α) (Fin D))
    (hCanonical : IsCanonicalForm M) (hM : MPOTensor.IsMPDO M) :
    MPOTensor.HasGroupedCornerGramDressing M := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M' : MPOTensor (Fintype.card α) D := MPOTensor.reindexPhysical e.symm M
  have hC' : IsCanonicalForm M' :=
    hCanonical.reindexPhysical (Equiv.prodCongr e.symm e.symm)
  have hM' : MPOTensor.IsMPDO M' := hM.reindexPhysical e.symm
  have hD' : MPOTensor.HasGroupedCornerGramDressing M' :=
    fun A VX VY X Y cX cY hcX hcY hX hY ↦
      hC'.gramDressing_eq_of_two_grouped_corners M' hM' A VX VY X Y cX cY hcX hcY hX hY
  have hEq : MPOTensor.reindexPhysical e M' = M := by
    funext ⟨i, j⟩
    simp [M', MPOTensor.reindexPhysical]
  intro n A VX VY X Y cX cY hcX hcY hX hY
  exact hD'.reindexPhysical e A VX VY X Y cX cY hcX hcY
    (by simpa [hEq] using hX) (by simpa [hEq] using hY)

/-- A matrix product density operator in literal CPSV canonical form supplies
both inputs of the grouped vertical construction.

Source: arXiv:1606.00608, Proposition 4.13, lines 1895--1919. -/
theorem hasVerticalBNTGroupingInputs (M : MPTensor (α × α) (Fin D))
    (hCanonical : IsCanonicalForm M) (hM : MPOTensor.IsMPDO M) :
    MPOTensor.HasVerticalBNTGroupingInputs M := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M' : MPOTensor (Fintype.card α) D := MPOTensor.reindexPhysical e.symm M
  have hC' : IsCanonicalForm M' :=
    hCanonical.reindexPhysical (Equiv.prodCongr e.symm e.symm)
  have hM' : MPOTensor.IsMPDO M' := hM.reindexPhysical e.symm
  exact ⟨⟨Fintype.card α, e, hC'.exists_verticalBNTGrouping_with_isometry M' hM'⟩,
    hCanonical.hasGroupedCornerGramDressing M hM⟩

end MPTensor.IsCanonicalForm

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The grouped vertical data together with the three properties of the
two-site vertical tensor used in the product decomposition. The separate
fields keep the source hypotheses visible in each application.

Source: CPSV16, Proposition 4.13, lines 1873--1921, and Appendix C.4,
lines 2020--2029. -/
structure HasVerticalBNTProductInputs (M : MPTensor (α × α) (Fin D)) : Prop where
  /-- Grouping and comparison of positive vertical corners.
  Source: CPSV16, Proposition IV.12, equation `UMU-appendix` and the
  Gram comparison preceding equation `eq3:proof.IV.12`. -/
  groupingInputs : HasVerticalBNTGroupingInputs M
  /-- Grouping and pairwise Gram comparison for the two-site tensor, obtained
  by applying Proposition IV.12 after blocking. Source: CPSV16,
  Proposition IV.12, equation `UMU-appendix`. -/
  blockedGroupingInputs : HasVerticalBNTGroupingInputs (M.blockOp 2)
  /-- Orthogonal invariant projectors of the two-site vertical tensor are
  reducing projectors. Source: CPSV16, proof of Proposition IV.12,
  first paragraph after equation `UMU-appendix`. -/
  projectorClosure : MPSTensor.HasInvariantProjectorClosure (verticalTensor (M.blockOp 2))
  /-- The two-site vertical tensor has no nontrivial periodic vectors.
  Source: CPSV16, proof of Proposition IV.12, equation `eq2:proof.IV.12`
  and the preceding paragraph. -/
  noPeriodicVectors : MPSTensor.HasNoPeriodicVectors (verticalTensor (M.blockOp 2))
  /-- A nonzero two-site corner has a nonzero sector compression at some
  length. Source: CPSV16, proof of Proposition IV.12, paragraph beginning
  "Since ... CF in the horizontal direction" before equation
  `eq3:proof.IV.12`. -/
  sectorCompressionSeparation :
    ∀ P : Matrix (Fin 2 → α) (Fin 2 → α) ℂ,
      (∃ v, P * verticalTensor (M.blockOp 2) v * P ≠ 0) →
        ∃ N, sectorCompression (M.blockOp 2) P N ≠ 0

private theorem sectorCompressionSeparation_of_reindex {α' : Type*}
    [Fintype α'] [DecidableEq α'] {M : MPTensor (α × α) (Fin D)} (e : α ≃ α')
    (hSep : ∀ P : Matrix α' α' ℂ,
      (∃ v, P * verticalTensor (MPOTensor.reindexPhysical e.symm M) v * P ≠ 0) →
        ∃ N, sectorCompression (MPOTensor.reindexPhysical e.symm M) P N ≠ 0) :
    ∀ P : Matrix α α ℂ,
      (∃ v, P * verticalTensor M v * P ≠ 0) →
        ∃ N, sectorCompression M P N ≠ 0 := by
  intro P ⟨v, hv⟩
  let Q : Matrix α' α' ℂ := P.submatrix e.symm e.symm
  have hQ : ∃ v, Q * verticalTensor (MPOTensor.reindexPhysical e.symm M) v * Q ≠ 0 := by
    refine ⟨v, fun h0 ↦ hv ?_⟩
    have hsub : (P * verticalTensor M v * P).submatrix e.symm e.symm = 0 := by
      simpa [Q, verticalTensor_reindexPhysical, Matrix.submatrix_mul_equiv] using h0
    ext i j
    have hij := congrArg (fun X ↦ X (e i) (e j)) hsub
    simpa [Matrix.submatrix_apply] using hij
  obtain ⟨N, hN⟩ := hSep Q hQ
  refine ⟨N, fun h0 ↦ hN ?_⟩
  rw [show Q = P.submatrix e.symm e.symm from rfl, sectorCompression_reindexPhysical, h0]
  simp

/-- BNT-refined horizontal form supplies the product inputs.

Source: CPSV16, Proposition 4.13, lines 1873--1921. -/
theorem IsHorizontalCF.hasVerticalBNTProductInputs (M : MPTensor (α × α) (Fin D))
    (hHorizontal : IsHorizontalCF M) (hM : IsMPDO M) :
    HasVerticalBNTProductInputs M := by
  let hTwo := hHorizontal.blockOp 2 (by omega)
  let hMTwo := hM.blockOp 2 (by omega)
  let e : (Fin 2 → α) ≃ Fin (Fintype.card (Fin 2 → α)) := Fintype.equivFin (Fin 2 → α)
  let M₂' : MPOTensor (Fintype.card (Fin 2 → α)) D :=
    MPOTensor.reindexPhysical e.symm (M.blockOp 2)
  have hTwo' : IsHorizontalCF M₂' := hTwo.reindexPhysical e.symm
  have hMTwo' : IsMPDO M₂' := hMTwo.reindexPhysical e.symm
  have hVert : (fun v ↦ (verticalTensor M₂' v).submatrix e e) =
      verticalTensor (M.blockOp 2) := by
    funext v
    ext i j
    simp [M₂', verticalTensor_reindexPhysical]
  exact ⟨hHorizontal.hasVerticalBNTGroupingInputs M hM,
    hTwo.hasVerticalBNTGroupingInputs (M.blockOp 2) hMTwo,
    hVert ▸ (hTwo'.hasInvariantProjectorClosure_verticalTensor M₂' hMTwo').reindexBond e,
    hVert ▸ (hasNoPeriodicVectors_verticalTensor_of_horizontalCF M₂' hMTwo' hTwo').reindexBond e,
    sectorCompressionSeparation_of_reindex e (fun P hP ↦
      hTwo'.exists_sectorCompression_ne_zero_of_corner M₂' P hP)⟩

end MPOTensor

namespace MPTensor.IsCanonicalForm

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Literal CPSV canonical form supplies the product inputs independently of
BNT-refined horizontal form.

Source: CPSV16, Proposition 4.13, lines 1873--1921. -/
theorem hasVerticalBNTProductInputs (M : MPTensor (α × α) (Fin D))
    (hCanonical : IsCanonicalForm M) (hM : MPOTensor.IsMPDO M) :
    MPOTensor.HasVerticalBNTProductInputs M := by
  let hTwo := MPOTensor.isCanonicalForm_blockOp hCanonical 2 (by omega)
  let hMTwo := hM.blockOp 2 (by omega)
  let e : (Fin 2 → α) ≃ Fin (Fintype.card (Fin 2 → α)) := Fintype.equivFin (Fin 2 → α)
  let M₂' : MPOTensor (Fintype.card (Fin 2 → α)) D :=
    MPOTensor.reindexPhysical e.symm (M.blockOp 2)
  have hTwo' : IsCanonicalForm M₂' :=
    hTwo.reindexPhysical (Equiv.prodCongr e.symm e.symm)
  have hMTwo' : MPOTensor.IsMPDO M₂' := hMTwo.reindexPhysical e.symm
  have hVert : (fun v ↦ (MPOTensor.verticalTensor M₂' v).submatrix e e) =
      MPOTensor.verticalTensor (M.blockOp 2) := by
    funext v
    ext i j
    simp [M₂', MPOTensor.verticalTensor_reindexPhysical]
  exact ⟨hCanonical.hasVerticalBNTGroupingInputs M hM,
    hTwo.hasVerticalBNTGroupingInputs (M.blockOp 2) hMTwo,
    hVert ▸ (hTwo'.hasInvariantProjectorClosure_verticalTensor M₂' hMTwo').reindexBond e,
    hVert ▸ (MPOTensor.hasNoPeriodicVectors_verticalTensor_of_canonicalForm
      M₂' hMTwo' hTwo').reindexBond e,
    MPOTensor.sectorCompressionSeparation_of_reindex e (fun P hP ↦
      hTwo'.exists_sectorCompression_ne_zero_of_corner M₂' P hP)⟩

end MPTensor.IsCanonicalForm

end

section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A matrix product density operator in BNT-refined horizontal form
is also in vertical canonical form.

The same grouped vertical decomposition supplies both the algebraic basis of
normal tensors and the normalized physical sector maps.  Their positive
weights, orthogonal isometric ranges, intertwinings, and exact reconstruction
then combine to give the vertical coisometry.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
theorem verticalCF_of_horizontalCF (M : MPTensor (α × α) (Fin D))
    (hHorizontal : IsHorizontalCF M) (hM : IsMPDO M) :
    IsVerticalCF M :=
  (hHorizontal.hasVerticalBNTGroupingInputs M hM).verticalCF

end MPOTensor

end

section

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A matrix product density operator in BNT-refined horizontal form
and its two-site blocking are both in vertical canonical form.

Source: arXiv:1606.00608, Appendix C.4, lines 1951--1956. -/
theorem verticalCF_and_blockOp_two_of_horizontalCF (M : MPTensor (α × α) (Fin D))
    (hHorizontal : IsHorizontalCF M) (hM : IsMPDO M) :
    IsVerticalCF M ∧ IsVerticalCF (M.blockOp 2) :=
  ⟨verticalCF_of_horizontalCF M hHorizontal hM,
    verticalCF_of_horizontalCF (M.blockOp 2)
      (hHorizontal.blockOp 2 (by omega)) (hM.blockOp 2 (by omega))⟩

end MPOTensor

end

section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A matrix product density operator in literal CPSV canonical form is also
in vertical canonical form.

The literal grouped decomposition supplies a basis of normal representatives
and positive grouped coefficients.  Gram normalization gives orthogonal
isometric physical sector maps.  Their block row is the required coisometry,
with orientation $U U^\dagger=I$, and the two direct-sum identities follow from
the exact letterwise reconstruction.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1921. -/
theorem verticalCF_of_canonicalForm (M : MPTensor (α × α) (Fin D))
    (hCanonical : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) :
    IsVerticalCF M :=
  (hCanonical.hasVerticalBNTGroupingInputs M hM).verticalCF

end MPOTensor

end

end VerticalCanonicalForm
