/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.Algebra.OrthogonalSectors
import TNLean.MPS.CanonicalForm.BNT.Transport
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.Tensor.DirectSum.BlockAssembly

/-!
# Vertical canonical form of matrix product operator tensors

The vertical direction of a matrix product operator tensor is obtained by exchanging the notion of
physical and virtual indices (arXiv:1606.00608, line 943): the vertically viewed tensor `M̃` has
letters indexed by the horizontal bond pair and matrices acting on the physical space. A vertical
canonical decomposition consists of a basis of normal tensors `M_α` of `M̃`, positive diagonal
matrices `μ_α` and a coisometry `U` on the physical space with
`M̃ = Uᴴ (⨁_α μ_α ⊗ M_α) U`; it follows that `U M̃ Uᴴ = ⨁_α μ_α ⊗ M_α`.

That a matrix product density operator in canonical form is also in vertical canonical form is
proved in `TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm`.

## Main definitions

* `MPOTensor.verticalTensor`: the vertically viewed tensor.
* `MPOTensor.verticalAssembledTensor`: the direct sum `⨁_α μ_α ⊗ M_α`.
* `MPOTensor.CPSVVerticalDecomposition`: a chosen vertical canonical decomposition.
* `MPOTensor.IsVerticalCF`: such a decomposition exists.

## Main results

* `MPOTensor.CPSVVerticalDecomposition.forward`: `U M̃ Uᴴ = ⨁_α μ_α ⊗ M_α`.
* `MPOTensor.CPSVVerticalDecomposition.reindexPhysical`: transport along a relabelling of the
  physical alphabet.
* `MPOTensor.CPSVVerticalDecomposition.ofSectors`: isometries with orthogonal ranges, one for each
  copy of each normal tensor, assemble to a vertical canonical decomposition;
  `MPOTensor.CPSVVerticalDecomposition.exists_sectors` is the converse, and
  `MPOTensor.CPSVVerticalDecomposition.ofNormalTensor` the case of one normal tensor.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, line 943 and Proposition 4.13,
  lines 943--951 and 1863--1921.
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor

variable {α : Type*} {D : ℕ}

/-! ### The vertically viewed tensor -/

/-- The **vertically viewed tensor** of an MPO tensor.  The vertical direction
is obtained by exchanging the notion of physical and virtual indices
(arXiv:1606.00608, line 943): the letters of the vertical tensor are indexed
by the horizontal bond pair $(a, b)$, and each letter is the operator on the
physical space with matrix elements $(\widetilde M_{ab})_{ij} = M^{ij}_{ab}$.
Concatenating this tensor vertically generates the matrix product vectors of
the vertical direction, and the vertical canonical form of
arXiv:1606.00608, Proposition 4.13, is a statement about this tensor. -/
def verticalTensor (M : MPTensor (α × α) (Fin D)) : MPTensor (Fin D × Fin D) α :=
  fun ab i j => M (i, j) ab.1 ab.2

@[simp] lemma verticalTensor_apply (M : MPTensor (α × α) (Fin D)) (ab : Fin D × Fin D)
    (i j : α) : verticalTensor M ab i j = M (i, j) ab.1 ab.2 :=
  rfl

/-- Relabelling both physical indices of an MPO tensor reindexes both matrix indices
of every vertical letter. -/
@[simp] theorem verticalTensor_reindexPhysical {α' : Type*} (e : α' ≃ α)
    (M : MPTensor (α × α) (Fin D)) (ab : Fin D × Fin D) :
    verticalTensor (reindexPhysical e M) ab = (verticalTensor M ab).submatrix e e :=
  rfl

/-- Relabelling both physical indices of an MPO tensor preserves the full matrix-product-vector
family of its vertically viewed tensor. -/
theorem sameMPV_verticalTensor_reindexPhysical {α' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (e : α' ≃ α) (M : MPTensor (α × α) (Fin D)) :
    MPTensor.SameMPV (verticalTensor M) (verticalTensor (reindexPhysical e M)) := by
  have heval : ∀ w : List (Fin D × Fin D),
      Kraus.evalWord (verticalTensor (reindexPhysical e M)) w =
        (Kraus.evalWord (verticalTensor M) w).submatrix e e := by
    intro w
    induction w with
    | nil =>
        simp [Kraus.evalWord, Matrix.submatrix_one_equiv]
    | cons v vs ih =>
        rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, verticalTensor_reindexPhysical]
        exact Matrix.submatrix_mul_equiv (verticalTensor M v)
          (Kraus.evalWord (verticalTensor M) vs) e e e
  intro N σ
  rw [MPTensor.mpv_eq, MPTensor.coeff_eq, MPTensor.mpv_eq, MPTensor.coeff_eq, heval]
  exact (Matrix.trace_reindex e.symm (Kraus.evalWord (verticalTensor M) (List.ofFn σ))).symm

/-- The vertical tensor of two blocked sites is the product of two copies of the one-site vertical
tensor, up to the identification of the two-site physical index.

Source: arXiv:1606.00608, Appendix C.4, lines 2011--2018. -/
theorem verticalTensor_blockOp_two {d : ℕ} (M : MPOTensor d D) (ab : Fin D × Fin D) :
    verticalTensor (M.blockOp 2) ab =
      (mulTensor (verticalTensor M) (verticalTensor M) ab).submatrix
        (finProdFinEquiv ∘ finTwoArrowEquiv (Fin d))
        (finProdFinEquiv ∘ finTwoArrowEquiv (Fin d)) := by
  ext x y
  simp [verticalTensor, blockOp_apply, mulTensor, Matrix.mul_apply, Matrix.sum_apply,
    finTwoArrowEquiv]

/-! ### Direct sums with positive diagonal multiplicity matrices -/

/-- The direct sum $\bigoplus_\alpha \mu_\alpha \otimes M_\alpha$ with diagonal matrices
$\mu_\alpha = \operatorname{diag}(\omega_{\alpha,0}, \dots)$. Since $\mu_\alpha$ is diagonal, it is
block diagonal with one block $\omega_{\alpha,q} M_\alpha$ for every copy $(\alpha, q)$, in the
coordinates $((\alpha, q), x)$.

Source: arXiv:1606.00608, Proposition 4.13, lines 943--951. -/
def verticalAssembledTensor {κ : Type*} {g : ℕ} {dim mult : Fin g → ℕ}
    (ω : (k : Fin g) → Fin (mult k) → ℂ) (A : (k : Fin g) → MPTensor κ (Fin (dim k))) :
    MPTensor κ ((p : (k : Fin g) × Fin (mult k)) × Fin (dim p.1)) :=
  fun v ↦ Matrix.blockDiagonal' fun p ↦ ω p.1 p.2 • A p.1 v

/-- The matrix product vectors of the direct sum: `∑_α (∑_q ω_{α,q}^N) V^{(N)}(A_α)`. -/
theorem mpv_verticalAssembledTensor {κ : Type*} {g : ℕ} {dim mult : Fin g → ℕ}
    (ω : (k : Fin g) → Fin (mult k) → ℂ) (A : (k : Fin g) → MPTensor κ (Fin (dim k)))
    {N : ℕ} (σ : Fin N → κ) :
    mpv (verticalAssembledTensor ω A) σ = ∑ k, (∑ q, ω k q ^ N) * mpv (A k) σ := by
  refine (MPSTensor.mpv_blockDiagonal'_smul (fun p : (k : Fin g) × Fin (mult k) ↦ ω p.1 p.2)
    (fun p ↦ A p.1) σ).trans ?_
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_mul]

/-! ### Vertical canonical decompositions -/

variable [Fintype α] [DecidableEq α]

/-- **Vertical canonical decomposition** of a matrix product operator tensor (arXiv:1606.00608,
Proposition 4.13, lines 943--951 and 1863--1870), as data.

There are a basis of normal tensors $\{M_\alpha\}$ of the vertically viewed tensor, positive
diagonal matrices $\mu_\alpha = \operatorname{diag}(\omega_{\alpha,0}, \dots)$, and a map $U$ from
the physical space onto the retained sectors such that, letter by letter over the horizontal bond
pairs $(a, b)$, $\widetilde M_{ab} = U^\dagger (\bigoplus_\alpha \mu_\alpha \otimes M_\alpha)_{ab}
U$ and $U U^\dagger = 1$. The identity $U \widetilde M_{ab} U^\dagger = (\bigoplus_\alpha \mu_\alpha
\otimes M_\alpha)_{ab}$ of the source follows and is `CPSVVerticalDecomposition.forward`.

The retained space has the coordinates $((\alpha, q), x)$ of
`MPOTensor.verticalAssembledTensor`. The trace coefficients
$m_\alpha = \operatorname{tr}\,\mu_\alpha$ of this decomposition are the ones used by the
renormalization fixed-point characterization at arXiv:1606.00608, line 1956. Every basis tensor
appears with at least one copy, matching arXiv:1606.00608, line 1901, where the sector
$(\alpha, 1)$ exists for every $\alpha$.

**Local fix (zero-sector complement):** The source's general canonical-form construction permits
zero sectors and only requires the sum of the nonzero block dimensions to be at most the original
dimension (arXiv:1606.00608, lines 214--225). So $U^\dagger U$ is in general only the support
projection on the physical space, not the identity. The correction and a two-dimensional example are
recorded in `docs/paper-gaps/cpgsv17_vertical_isometry_zero_sector.tex`. -/
structure CPSVVerticalDecomposition (M : MPTensor (α × α) (Fin D)) where
  /-- Number of labels of the chosen basis of normal tensors. -/
  labelCount : ℕ
  /-- Bond dimension of each normal tensor. -/
  bondDim : Fin labelCount → ℕ
  /-- Dimension of the positive diagonal matrix \(\mu_\alpha\). -/
  multiplicity : Fin labelCount → ℕ
  /-- Positive diagonal entries of \(\mu_\alpha\). -/
  weight : (k : Fin labelCount) → Fin (multiplicity k) → ℂ
  /-- The chosen vertical basis of normal tensors \(M_\alpha\). -/
  tensor : (k : Fin labelCount) → MPOTensor D (bondDim k)
  /-- The coisometry from the physical space onto the retained sectors. -/
  verticalCoisometry : Matrix
    ((p : (k : Fin labelCount) × Fin (multiplicity k)) × Fin (bondDim p.1)) α ℂ
  /-- Every label occurs with a nonempty multiplicity space. -/
  multiplicity_pos : ∀ k, 0 < multiplicity k
  /-- Every diagonal entry of \(\mu_\alpha\) is positive. -/
  weight_pos : ∀ k q, (0 : ℂ) < weight k q
  /-- The chosen tensors form a basis of normal tensors of the vertical tensor. -/
  isBasisOfNormalTensors : MPSTensor.IsBasisOfNormalTensors (verticalTensor M)
    (fun k ↦ ⟨bondDim k, tensor k⟩)
  /-- The vertical change of basis is a coisometry onto the retained sectors. -/
  coisometry : verticalCoisometry * verticalCoisometryᴴ = 1
  /-- The weighted direct sum reconstructs the vertical tensor, including the possible zero-sector
  complement. -/
  reconstruction : ∀ ab, verticalTensor M ab = verticalCoisometryᴴ *
    verticalAssembledTensor weight tensor ab * verticalCoisometry

/-- **Vertical canonical form**: a vertical canonical decomposition exists.

Source: arXiv:1606.00608, Proposition 4.13, lines 943--951 and 1863--1870. -/
def IsVerticalCF (M : MPTensor (α × α) (Fin D)) : Prop :=
  Nonempty (CPSVVerticalDecomposition M)

namespace CPSVVerticalDecomposition

variable {M : MPTensor (α × α) (Fin D)}

/-- Conjugating the vertical tensor by the coisometry gives the weighted direct sum of the normal
tensors.

Source: arXiv:1606.00608, Proposition 4.13, lines 948--951. -/
theorem forward (dec : CPSVVerticalDecomposition M) (ab : Fin D × Fin D) :
    dec.verticalCoisometry * verticalTensor M ab * dec.verticalCoisometryᴴ =
      verticalAssembledTensor dec.weight dec.tensor ab := by
  rw [dec.reconstruction, Matrix.mul_assoc, Matrix.mul_assoc _ _ dec.verticalCoisometryᴴ,
    dec.coisometry, Matrix.mul_one, ← Matrix.mul_assoc, dec.coisometry, Matrix.one_mul]

/-- Bijective relabelling of the physical alphabet transports a vertical canonical decomposition,
reindexing only the columns of the coisometry. -/
def reindexPhysical {α' : Type*} [Fintype α'] [DecidableEq α']
    (dec : CPSVVerticalDecomposition M) (e : α' ≃ α) :
    CPSVVerticalDecomposition (reindexPhysical e M) where
  __ := dec
  verticalCoisometry := dec.verticalCoisometry.submatrix id e
  isBasisOfNormalTensors := dec.isBasisOfNormalTensors.of_sameMPV₂Pos
    (sameMPV_verticalTensor_reindexPhysical e M).toSameMPV₂Pos
  coisometry := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, dec.coisometry,
      Matrix.submatrix_id_id]
  reconstruction ab := by
    rw [verticalTensor_reindexPhysical, dec.reconstruction ab]
    rfl

/-- A coisometric reconstruction of the vertical tensor by a weighted direct sum expands its matrix
product vectors in those of the summands.

Source: arXiv:1606.00608, Appendix C.4, lines 2011--2018. -/
theorem _root_.MPOTensor.mpv_verticalTensor_eq_sum_of_reconstruction {g : ℕ} {dim mult : Fin g → ℕ}
    {ω : (k : Fin g) → Fin (mult k) → ℂ} {A : (k : Fin g) → MPOTensor D (dim k)}
    {U : Matrix ((p : (k : Fin g) × Fin (mult k)) × Fin (dim p.1)) α ℂ} (hU : U * Uᴴ = 1)
    (hrec : ∀ ab, verticalTensor M ab = Uᴴ * verticalAssembledTensor ω A ab * U)
    {N : ℕ} (hN : 0 < N) (σ : Fin N → Fin D × Fin D) :
    mpv (verticalTensor M) σ = ∑ k, (∑ q, ω k q ^ N) * mpv (A k) σ := by
  rw [MPSTensor.sameMPV₂Pos_of_coisometry_reconstruction _ _ U hU hrec N hN,
    mpv_verticalAssembledTensor]

/-- The matrix product vectors of the vertical tensor in terms of the normal tensors of a vertical
decomposition.

Source: arXiv:1606.00608, Appendix C.4, lines 2011--2018. -/
theorem mpv_verticalTensor (dec : CPSVVerticalDecomposition M) {N : ℕ} (hN : 0 < N)
    (σ : Fin N → Fin D × Fin D) :
    mpv (verticalTensor M) σ =
      ∑ k, (∑ q, dec.weight k q ^ N) * mpv (dec.tensor k) σ :=
  mpv_verticalTensor_eq_sum_of_reconstruction dec.coisometry dec.reconstruction hN σ

/-- Isometries `W (k, q)` with pairwise orthogonal ranges, one for each copy `q` of each normal
tensor `A k`, whose corners reconstruct the vertical tensor, assemble to a vertical canonical
decomposition.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1870. -/
def ofSectors {g : ℕ} {dim mult : Fin g → ℕ} {ω : (k : Fin g) → Fin (mult k) → ℂ}
    {A : (k : Fin g) → MPOTensor D (dim k)} (hMult : ∀ k, 0 < mult k) (hω : ∀ k q, 0 < ω k q)
    (hNormal : ∀ k, (A k).IsNormalTensor) (hDistinct : MPSTensor.BlocksNotGaugePhaseEquiv A)
    (W : (p : (k : Fin g) × Fin (mult k)) → Matrix α (Fin (dim p.1)) ℂ)
    (hiso : ∀ p, (W p)ᴴ * W p = 1) (horth : ∀ p q, p ≠ q → (W p)ᴴ * W q = 0)
    (hrec : ∀ ab, verticalTensor M ab = ∑ p, W p * (ω p.1 p.2 • A p.1 ab) * (W p)ᴴ) :
    CPSVVerticalDecomposition M := by
  have hU := Matrix.sectorCoordinates_mul_conjTranspose (Equiv.refl _) hiso horth
  have hrec' := fun ab ↦ (hrec ab).trans
    (Matrix.conjTranspose_sectorCoordinates_mul_mul W (Equiv.refl _)
      fun p ↦ ω p.1 p.2 • A p.1 ab).symm
  exact
    { labelCount := g
      bondDim := dim
      multiplicity := mult
      weight := ω
      tensor := A
      verticalCoisometry := Matrix.sectorCoordinates W (Equiv.refl _)
      multiplicity_pos := hMult
      weight_pos := hω
      coisometry := hU
      reconstruction := hrec'
      isBasisOfNormalTensors :=
        { blocks_normal := hNormal
          spans_mpv := fun N hN ↦ ⟨fun k ↦ ∑ q, ω k q ^ N,
            mpv_verticalTensor_eq_sum_of_reconstruction hU hrec' hN⟩
          eventually_li := by
            have : ∀ k, NeZero (dim k) := fun k ↦ ⟨(hNormal k).bondDim_ne_zero⟩
            exact MPSTensor.exists_eventually_linearIndependent_of_isNormal A
              (fun k ↦ (hNormal k).isNormal) hDistinct } }

/-- A vertical tensor which is a positive multiple of one normal tensor, up to an isometry into the
physical space, has a vertical canonical decomposition with one label and one copy.

Source: arXiv:1606.00608, Proposition 4.13, lines 943--951. -/
def ofNormalTensor {n : ℕ} {A : MPOTensor D n} (hA : A.IsNormalTensor) {ω : ℂ} (hω : 0 < ω)
    (V : Matrix α (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hrec : ∀ ab, verticalTensor M ab = V * (ω • A ab) * Vᴴ) : CPSVVerticalDecomposition M :=
  ofSectors (g := 1) (dim := fun _ ↦ n) (mult := fun _ ↦ 1) (ω := fun _ _ ↦ ω) (A := fun _ ↦ A)
    (fun _ ↦ Nat.one_pos) (fun _ _ ↦ hω) (fun _ ↦ hA)
    (fun i j h ↦ absurd (Subsingleton.elim i j) h) (fun _ ↦ V) (fun _ ↦ hV)
    (fun _ _ h ↦ absurd ((Equiv.sigmaUnique (Fin 1) fun _ ↦ Fin 1).injective
      (Subsingleton.elim _ _)) h)
    fun ab ↦ by simp [hrec, Fintype.sum_sigma]

/-- The sectors of a vertical canonical decomposition: isometries with pairwise orthogonal ranges,
one for each copy of each normal tensor, whose corners reconstruct the vertical tensor. This is the
converse of `CPSVVerticalDecomposition.ofSectors`.

Source: arXiv:1606.00608, Proposition 4.13, lines 1863--1870. -/
theorem exists_sectors (dec : CPSVVerticalDecomposition M) :
    ∃ W : (p : (k : Fin dec.labelCount) × Fin (dec.multiplicity k)) →
        Matrix α (Fin (dec.bondDim p.1)) ℂ,
      (∀ p, (W p)ᴴ * W p = 1) ∧ (∀ p q, p ≠ q → (W p)ᴴ * W q = 0) ∧
      ∀ ab, verticalTensor M ab =
        ∑ p, W p * (dec.weight p.1 p.2 • dec.tensor p.1 ab) * (W p)ᴴ := by
  obtain ⟨W, hiso, horth, hU⟩ := Matrix.exists_sectorCoordinates_eq (Equiv.refl _) dec.coisometry
  exact ⟨W, hiso, horth, fun ab ↦ by
    rw [dec.reconstruction, ← hU]
    exact Matrix.conjTranspose_sectorCoordinates_mul_mul W (Equiv.refl _)
      fun p ↦ dec.weight p.1 p.2 • dec.tensor p.1 ab⟩

end CPSVVerticalDecomposition

end MPOTensor
