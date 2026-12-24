/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.BlockMixedMPO
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorCoordinateTransport
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.Physical.PhysicalMatrix
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointBoundaryColumns
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
import Mathlib.LinearAlgebra.FreeModule.PID
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
import TNLean.MPS.Tensor.Physical.BlockedPolar
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Joint polar support compression for block-injective MPS families

Garre-Rubio--Lootens--Molnár (`arXiv:2203.12563v3`, lines 1584–1586 and 1695–1704) restrict each
local physical space to the span of the endpoint MPS tensor before forming the mixed interpolation.
For a single one-site injective block `A : MPSTensor d D`, polar factorization `M = F P` gives an
isometry `F : ℂ^{D²} → ℂ^d` whose compressed tensor `polarPosTensor A` lives on `Fin (D * D)`.

For several simultaneously one-site spanning blocks `A : ∀ x : Fin s, MPSTensor d (D x)`
(`WordTupleSpanTop A 1`) on a common arbitrary physical alphabet `Fin d`, this module establishes
the exact mathematical structure of the joint polar restriction:

1. **Joint polar compression without sector separation:** stacking the physical matrices of all
   blocks into `jointPhysicalMatrix A : Matrix (Fin d) (Fin (∑ x, D x * D x)) ℂ` gives an
   injective matrix whose polar factorization `M = F P` yields an isometry
   `F = jointPolarIsoMatrix A` (`Fᴴ * F = 1`) and compressed blocks `jointPolarPosTensor A x` on
   `Fin (∑ x, D x * D x)` with `WordTupleSpanTop (jointPolarPosTensor A) 1`. Every MPO with an
   exact block action decomposition on `A` automatically preserves the joint physical support
   (`F Fᴴ s F = s F`), so both exact action decompositions and exact fusion decompositions
   compress cleanly to `jointPolarSupportMPO`.
2. **Obstruction to isometric sector separation:** isometric restriction to `span(A)` does **not**
   force the compressed blocks into disjoint physical sectors `sectorTensor`. The minimal example
   `s = 2`, `D₀ = D₁ = 1`, `d = 2`, `A₀ = (1, 1)`, `A₁ = (0, 1)` satisfies `WordTupleSpanTop A 1`
   with `d = ∑ x (D x)² = 2`, yet `⟨A₀, A₁⟩ = 1 ≠ 0`, so no isometry can place them in disjoint
   sectors (`exists_wordTupleSpanTop_not_isometrically_sectorSeparated`).
3. **Exact orthogonality characterization:** the joint polar compression produces sector-separated
   blocks `sectorTensor (fun y => polarPosTensor (A y))` **if and only if** the blocks have
   pairwise orthogonal physical supports:
   `∀ x ≠ y, (physicalMatrix (A x))ᴴ * physicalMatrix (A y) = 0`.

Without sector separation, the full arbitrary-alphabet block-injective mixed path (common MPO
action, fusion, ground space, and endpoint gaps) is constructed directly on `JointMixedPhysical` in
`JointMixedMPO.lean`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`, lines 1584–1586 and
1695–1777; see `docs/paper-gaps/glm23_block_injective_mixed_path.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder

open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

namespace MPSTensor.MPOSymmetry

section JointPolar

variable {d s : ℕ} {D : Fin s → ℕ}

/-- Total dimension of the joint one-site span `∑ x, (D x)²`. -/
abbrev jointPhysicalDim (D : Fin s → ℕ) : ℕ := ∑ x : Fin s, D x * D x

/-- The joint physical matrix of a family of blocks `A : ∀ x : Fin s, MPSTensor d (D x)`, whose
columns are the physical vectors of every virtual matrix entry `(x, a, b)`. -/
noncomputable def jointPhysicalMatrix (A : ∀ x : Fin s, MPSTensor d (D x)) :
    Matrix (Fin d) (Fin (jointPhysicalDim D)) ℂ :=
  fun i p =>
    let q := finSigmaFinEquiv.symm p
    let ab := finProdFinEquiv.symm q.2
    A q.1 i ab.1 ab.2

/-- The polar partial isometry `F = polarIso (jointPhysicalMatrix A)` mapping `ℂ^{∑ x (D x)²}`
into the ambient physical space `ℂ^d`. -/
noncomputable def jointPolarIsoMatrix (A : ∀ x : Fin s, MPSTensor d (D x)) :
    Matrix (Fin d) (Fin (jointPhysicalDim D)) ℂ :=
  Matrix.polarIso (jointPhysicalMatrix A)

/-- The joint polar-compressed block family on `Fin (∑ x, D x * D x)`, extracted from the positive
polar factor `P = polarPos (jointPhysicalMatrix A)`. -/
noncomputable def jointPolarPosTensor (A : ∀ x : Fin s, MPSTensor d (D x)) (x : Fin s) :
    MPSTensor (jointPhysicalDim D) (D x) :=
  fun k a b => Matrix.polarPos (jointPhysicalMatrix A) k
    (finSigmaFinEquiv ⟨x, finProdFinEquiv (a, b)⟩)

/-- Compression of an MPO tensor to the joint physical support of `A`: `Fᴴ T F` on the physical
legs. Source: GLM23, lines 1584–1586. -/
noncomputable def jointPolarSupportMPO {χ : ℕ}
    (A : ∀ x : Fin s, MPSTensor d (D x)) (T : MPOTensor d χ) :
    MPOTensor (jointPhysicalDim D) χ :=
  changePhysicalBasis (jointPolarIsoMatrix A)ᴴ T

/-- Unfolding `jointPhysicalMatrix A` at a packed index `⟨x, (a, b)⟩`. -/
theorem jointPhysicalMatrix_apply (A : ∀ x : Fin s, MPSTensor d (D x))
    (i : Fin d) (x : Fin s) (a b : Fin (D x)) :
    jointPhysicalMatrix A i (finSigmaFinEquiv ⟨x, finProdFinEquiv (a, b)⟩) = A x i a b := by
  dsimp only [jointPhysicalMatrix]
  rw [Equiv.symm_apply_apply]
  simp

/-- Rotating the joint positive polar blocks back by the polar isometry recovers `A` verbatim; no
spanning or orthogonality hypothesis is needed. -/
theorem rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor
    (A : ∀ x : Fin s, MPSTensor d (D x)) (x : Fin s) :
    rotatePhysical (jointPolarIsoMatrix A) (jointPolarPosTensor A x) = A x := by
  funext i
  ext a b
  have hfac := congrFun (congrFun (Matrix.polarIso_mul_polarPos (jointPhysicalMatrix A)) i)
    (finSigmaFinEquiv ⟨x, finProdFinEquiv (a, b)⟩)
  rw [jointPhysicalMatrix_apply] at hfac
  simpa [rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, jointPolarIsoMatrix, jointPolarPosTensor] using hfac

/-- Simultaneous one-site spanning makes `jointPhysicalMatrix A` injective. -/
theorem injective_mulVec_jointPhysicalMatrix_of_wordTupleSpanTop
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) :
    Function.Injective (jointPhysicalMatrix A).mulVec := by
  let e : ((x : Fin s) × (Fin (D x) × Fin (D x))) ≃ Fin (jointPhysicalDim D) :=
    (Equiv.sigmaCongrRight fun x => finProdFinEquiv (m := D x) (n := D x)).trans finSigmaFinEquiv
  intro v w hvw
  have hcol := injective_jointOneSiteColumns_of_wordTupleSpanTop A hA
  have heq : (fun (i : Fin d) (p : (x : Fin s) × (Fin (D x) × Fin (D x))) =>
      A p.1 i p.2.1 p.2.2) *ᵥ (v ∘ e) =
    (fun (i : Fin d) (p : (x : Fin s) × (Fin (D x) × Fin (D x))) =>
      A p.1 i p.2.1 p.2.2) *ᵥ (w ∘ e) := by
    funext i
    have hi := congrFun hvw i
    simp only [Matrix.mulVec, dotProduct] at hi ⊢
    rw [← e.sum_comp (fun p => jointPhysicalMatrix A i p * v p),
      ← e.sum_comp (fun p => jointPhysicalMatrix A i p * w p)] at hi
    have hcoeff (p : (x : Fin s) × (Fin (D x) × Fin (D x))) :
        jointPhysicalMatrix A i (e p) = A p.1 i p.2.1 p.2.2 := by
      rcases p with ⟨y, a, b⟩
      exact jointPhysicalMatrix_apply A i y a b
    simpa only [hcoeff, Function.comp_apply] using hi
  have hcomp := hcol heq
  funext p
  simpa [Function.comp_apply] using congrFun hcomp (e.symm p)

/-- Under `WordTupleSpanTop A 1`, the joint polar factor `jointPolarIsoMatrix A` is an isometry:
`Fᴴ * F = 1`. -/
theorem isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) :
    (jointPolarIsoMatrix A)ᴴ * jointPolarIsoMatrix A = 1 :=
  Matrix.isIsometry_polarIso_of_injective _
    (injective_mulVec_jointPhysicalMatrix_of_wordTupleSpanTop A hA)

/-- Under `WordTupleSpanTop A 1`, the adjoint polar isometry compresses `A x` to
`jointPolarPosTensor A x`. -/
theorem rotatePhysical_conjTranspose_jointPolarIsoMatrix
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) (x : Fin s) :
    rotatePhysical (jointPolarIsoMatrix A)ᴴ (A x) = jointPolarPosTensor A x := by
  calc rotatePhysical (jointPolarIsoMatrix A)ᴴ (A x)
      = rotatePhysical (jointPolarIsoMatrix A)ᴴ
          (rotatePhysical (jointPolarIsoMatrix A) (jointPolarPosTensor A x)) := by
          rw [rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor]
    _ = jointPolarPosTensor A x := by
          rw [rotatePhysical_rotatePhysical,
            isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A hA, rotatePhysical_one]

/-- Under `WordTupleSpanTop A 1`, the joint polar support projection `F * Fᴴ` fixes every block
`A x`. -/
theorem rotatePhysical_jointPolarIsoMatrix_mul_conjTranspose
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) (x : Fin s) :
    rotatePhysical (jointPolarIsoMatrix A * (jointPolarIsoMatrix A)ᴴ) (A x) = A x := by
  rw [← rotatePhysical_rotatePhysical, rotatePhysical_conjTranspose_jointPolarIsoMatrix A hA,
    rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor]

/-- The compressed family `jointPolarPosTensor A` inherits simultaneous one-site spanning
`WordTupleSpanTop (jointPolarPosTensor A) 1`. -/
theorem wordTupleSpanTop_jointPolarPosTensor
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) :
    WordTupleSpanTop (jointPolarPosTensor A) 1 := by
  rw [wordTupleSpanTop_one_iff] at hA ⊢
  rw [eq_top_iff, ← hA, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change (fun x => A x i) ∈ Submodule.span ℂ (Set.range fun j => fun x => jointPolarPosTensor A x j)
  have hdecomp : (fun x => A x i) =
      ∑ k : Fin (jointPhysicalDim D),
        jointPolarIsoMatrix A i k • (fun x => jointPolarPosTensor A x k) := by
    funext x
    rw [← rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor A x]
    simp [rotatePhysical_apply, Finset.sum_apply]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The `∑ x, (D x)²` physical tuples `(jointPolarPosTensor A x k)_x` are linearly independent in
`∏ x, M_{D x}(ℂ)`. -/
theorem linearIndependent_jointPolarPosTensor
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) :
    LinearIndependent ℂ (fun k : Fin (jointPhysicalDim D) => fun x : Fin s =>
      jointPolarPosTensor A x k) := by
  have hspan := (wordTupleSpanTop_one_iff (jointPolarPosTensor A)).mp
    (wordTupleSpanTop_jointPolarPosTensor A hA)
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_
  simp [jointPhysicalDim, Module.finrank_pi_fintype, Module.finrank_matrix]

/-- Multi-block support invariance: if `T` has an exact block action decomposition on `A` and
`WordTupleSpanTop A 1` holds, then every physical slice of `T` leaves the joint physical support
invariant: `F * Fᴴ * physicalSlice T β α * F = physicalSlice T β α * F`.
Source: GLM23, lines 1584–1586, derived for several blocks without sector separation. -/
theorem jointPolarIsoMatrix_mul_physicalSlice_of_isBiorthogonalDecomposition
    {χ : ℕ} {M : Fin s → Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hA : WordTupleSpanTop A 1)
    {T : MPOTensor d χ}
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ}
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ}
    (h : ∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor T (A x))
      (fun q : (y : Fin s) × Fin (M x y) => A q.1)
      (fun q => V x q.1 q.2) (fun q => W x q.1 q.2))
    (β α : Fin χ) :
    jointPolarIsoMatrix A * (jointPolarIsoMatrix A)ᴴ * MPOTensor.physicalSlice T β α *
        jointPolarIsoMatrix A =
      MPOTensor.physicalSlice T β α * jointPolarIsoMatrix A := by
  let F := jointPolarIsoMatrix A
  let G := F * Fᴴ
  have hG (x : Fin s) : rotatePhysical G (A x) = A x :=
    rotatePhysical_jointPolarIsoMatrix_mul_conjTranspose A hA x
  have hfix (x : Fin s) :
      rotatePhysical G (MPOTensor.actTensor T (rotatePhysical F (jointPolarPosTensor A x))) =
        MPOTensor.actTensor T (rotatePhysical F (jointPolarPosTensor A x)) := by
    rw [rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor]
    funext p
    rw [((h x).rotatePhysical G).letter p, (h x).letter p]
    simp only [hG]
  ext p k
  refine Fintype.linearIndependent_iffₛ.mp (linearIndependent_jointPolarPosTensor A hA)
    (fun k => (G * MPOTensor.physicalSlice T β α * F) p k)
    (fun k => (MPOTensor.physicalSlice T β α * F) p k) ?_ k
  funext x
  ext a b
  have hxy := congrArg (fun S => S p (finProdFinEquiv (β, a)) (finProdFinEquiv (α, b))) (hfix x)
  simp only [rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    MPOTensor.actTensor_apply_finProdFinEquiv] at hxy
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, MPOTensor.physicalSlice, Finset.sum_mul, Finset.mul_sum] at hxy ⊢
  calc
    _ = ∑ j, ∑ q, ∑ k, G p j * (T (j, q) β α * (F q k * jointPolarPosTensor A x k a b)) := by
      rw [← Fintype.sum_reverse_three]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ q, ∑ k, T (p, q) β α * (F q k * jointPolarPosTensor A x k a b) := hxy
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- An exact block action decomposition compresses to `jointPolarSupportMPO A T` acting on
`jointPolarPosTensor A` with the exact same analysis and synthesis maps.
Source: GLM23, lines 1584–1586 and 1729–1771. -/
theorem isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO
    {χ : ℕ} {M : Fin s → Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hA : WordTupleSpanTop A 1)
    {T : MPOTensor d χ}
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ}
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ}
    (h : ∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor T (A x))
      (fun q : (y : Fin s) × Fin (M x y) => A q.1)
      (fun q => V x q.1 q.2) (fun q => W x q.1 q.2))
    (x : Fin s) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (jointPolarSupportMPO A T) (jointPolarPosTensor A x))
      (fun q : (y : Fin s) × Fin (M x y) => jointPolarPosTensor A q.1)
      (fun q => V x q.1 q.2) (fun q => W x q.1 q.2) := by
  have h' : IsBiorthogonalDecomposition
      (MPOTensor.actTensor T
        (rotatePhysical (jointPolarIsoMatrix A)ᴴᴴ (jointPolarPosTensor A x)))
      (fun q : (y : Fin s) × Fin (M x y) => A q.1)
      (fun q => V x q.1 q.2) (fun q => W x q.1 q.2) := by
    rw [Matrix.conjTranspose_conjTranspose, rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor]
    exact h x
  simpa only [rotatePhysical_conjTranspose_jointPolarIsoMatrix A hA, jointPolarSupportMPO] using
    h'.actTensor_changePhysicalBasis (jointPolarIsoMatrix A)ᴴ T (jointPolarPosTensor A x)

/-- An exact fusion decomposition compresses to `jointPolarSupportMPO A`, provided the second
operator has an exact block action decomposition on the simultaneously spanning family `A`.
Source: GLM23, lines 1584–1586 and 1708–1726. -/
theorem IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO
    {ι : Type*} [Fintype ι] {δ : ι → ℕ} {D₁ D₂ : ℕ} {M : Fin s → Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hA : WordTupleSpanTop A 1)
    {Mop : MPOTensor d D₁} {Nop : MPOTensor d D₂} {O : ∀ c : ι, MPOTensor d (δ c)}
    {VF : ∀ c, Matrix (Fin (δ c)) (Fin (D₁ * D₂)) ℂ}
    {WF : ∀ c, Matrix (Fin (D₁ * D₂)) (Fin (δ c)) ℂ}
    {VA : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (D₂ * D x)) ℂ}
    {WA : ∀ x y, Fin (M x y) → Matrix (Fin (D₂ * D x)) (Fin (D y)) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.mulTensor Mop Nop) O VF WF)
    (hN : ∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor Nop (A x))
      (fun q : (y : Fin s) × Fin (M x y) => A q.1)
      (fun q => VA x q.1 q.2) (fun q => WA x q.1 q.2)) :
    IsBiorthogonalDecomposition
      (MPOTensor.mulTensor (jointPolarSupportMPO A Mop) (jointPolarSupportMPO A Nop))
      (fun c => jointPolarSupportMPO A (O c)) VF WF :=
  h.mulTensor_changePhysicalBasis _ Mop Nop fun β α => by
    rw [Matrix.conjTranspose_conjTranspose]
    exact jointPolarIsoMatrix_mul_physicalSlice_of_isBiorthogonalDecomposition hA hN β α

end JointPolar

section SectorSeparationCharacterization

variable {d s : ℕ} {D : Fin s → ℕ}

/-- Any isometric physical embedding of sector-separated blocks forces pairwise orthogonal
per-block physical supports in `ℂ^d`. -/
private theorem orthogonality_of_isometry_sectorTensor
    (A : ∀ x : Fin s, MPSTensor d (D x))
    (F : Matrix (Fin d) (Fin (jointPhysicalDim D)) ℂ)
    (B : ∀ x : Fin s, MPSTensor (D x * D x) (D x))
    (hF : Fᴴ * F = 1) (hrot : ∀ x, rotatePhysical F (sectorTensor B x) = A x) :
    ∀ x y : Fin s, x ≠ y → (physicalMatrix (A x))ᴴ * physicalMatrix (A y) = 0 := by
  intro x y hxy
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalMatrix, Matrix.zero_apply]
  have hAx (i : Fin d) : A x i a b = ∑ k, F i k * sectorTensor B x k a b := by
    rw [← hrot x]
    simp [rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hAy (i : Fin d) : A y i c e = ∑ l, F i l * sectorTensor B y l c e := by
    rw [← hrot y]
    simp [rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hAx, hAy, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hinner : ∑ i : Fin d, star (sectorTensor B x k a b) * star (F i k) *
      (F i l * sectorTensor B y l c e) =
      star (sectorTensor B x k a b) * ((Fᴴ * F) k l) * sectorTensor B y l c e := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hinner, hF, Matrix.one_apply]
  split_ifs with hkl
  · subst hkl
    obtain ⟨⟨z, t⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    by_cases hzx : z = x
    · subst hzx
      rw [sectorTensor_of_ne B hxy]; simp
    · rw [sectorTensor_of_ne B hzx]; simp
  · simp

/-- Exact characterization of when joint polar compression produces sector-separated blocks:
under `WordTupleSpanTop A 1`, `jointPolarPosTensor A` equals `sectorTensor B` for some family
`B` (in fact `B y = polarPosTensor (A y)`) **if and only if** the blocks of `A` have pairwise
orthogonal physical supports in `ℂ^d`:
`∀ x ≠ y, (physicalMatrix (A x))ᴴ * physicalMatrix (A y) = 0`.
Source context: GLM23, lines 1584–1586; see
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
theorem exists_sectorTensor_eq_jointPolarPosTensor_iff_orthogonal
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) :
    (∃ B : ∀ x : Fin s, MPSTensor (D x * D x) (D x),
        ∀ x, jointPolarPosTensor A x = sectorTensor B x) ↔
      ∀ x y : Fin s, x ≠ y →
        (physicalMatrix (A x))ᴴ * physicalMatrix (A y) = 0 := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    exact orthogonality_of_isometry_sectorTensor A (jointPolarIsoMatrix A) B
      (isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A hA)
      (fun x => by rw [← hB x, rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor])
  · intro horth
    refine ⟨fun y => polarPosTensor (A y), fun x => ?_⟩
    -- Build the block-diagonal PSD matrix whose `y`-th block is `polarPos (physicalMatrix (A y))`.
    let Q : Matrix (Fin (jointPhysicalDim D)) (Fin (jointPhysicalDim D)) ℂ :=
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun y =>
          Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.polarPos (physicalMatrix (A y))))
    have hQ_psd : Q.PosSemidef := by
      have hblk : (Matrix.blockDiagonal' fun y : Fin s =>
          Matrix.reindex finProdFinEquiv finProdFinEquiv
            (Matrix.polarPos (physicalMatrix (A y)))).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
        · change (Matrix.blockDiagonal' _ )ᴴ = _
          rw [Matrix.blockDiagonal'_conjTranspose]
          congr 1
          funext y
          exact ((Matrix.posSemidef_polarPos (physicalMatrix (A y))).submatrix _).isHermitian.eq
        · have hsplit : star v ⬝ᵥ (Matrix.blockDiagonal' (fun y : Fin s =>
              Matrix.reindex finProdFinEquiv finProdFinEquiv
                (Matrix.polarPos (physicalMatrix (A y))))) *ᵥ v =
              ∑ y : Fin s, star (fun p => v ⟨y, p⟩) ⬝ᵥ
                (Matrix.reindex finProdFinEquiv finProdFinEquiv
                  (Matrix.polarPos (physicalMatrix (A y)))) *ᵥ (fun p => v ⟨y, p⟩) := by
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single y]
            · simp
            · intro z _ hzy; simp [Ne.symm hzy]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rw [hsplit]
          exact Finset.sum_nonneg fun y _ =>
            ((Matrix.posSemidef_polarPos
              (physicalMatrix (A y))).submatrix _).dotProduct_mulVec_nonneg _
      exact hblk.submatrix _
    have hQ_sq : Q * Q = (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A := by
      have hQQ : Q * Q = Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
          (Matrix.blockDiagonal' fun y =>
            Matrix.reindex finProdFinEquiv finProdFinEquiv
              ((physicalMatrix (A y))ᴴ * physicalMatrix (A y))) := by
        simp only [Q, ← Matrix.reindex_mul, ← Matrix.blockDiagonal'_mul]
        congr 1
        ext ⟨y₁, p₁⟩ ⟨y₂, p₂⟩
        simp only [Matrix.blockDiagonal'_apply]
        split_ifs with h12
        · subst h12
          rw [Matrix.polarPos_mul_polarPos]
        · rfl
      rw [hQQ]
      ext p q
      obtain ⟨⟨y₁, t₁⟩, rfl⟩ := finSigmaFinEquiv.surjective p
      obtain ⟨⟨y₂, t₂⟩, rfl⟩ := finSigmaFinEquiv.surjective q
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective t₁
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective t₂
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.blockDiagonal'_apply]
      by_cases hy : y₁ = y₂
      · subst hy
        simp only [↓reduceDIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
          jointPhysicalMatrix_apply, physicalMatrix, cast_eq, Equiv.symm_apply_apply]
      · simp only [hy, ↓reduceDIte]
        have h0 := congrFun (congrFun (horth y₁ y₂ hy) (a₁, b₁)) (a₂, b₂)
        symm
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, jointPhysicalMatrix_apply,
          physicalMatrix] using h0
    have hP_eq : Matrix.polarPos (jointPhysicalMatrix A) = Q :=
      Matrix.polarPos_eq_of_mul_self_eq hQ_psd hQ_sq
    funext k
    ext a b
    obtain ⟨⟨y, t⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    change Matrix.polarPos (jointPhysicalMatrix A) (finSigmaFinEquiv ⟨y, t⟩)
        (finSigmaFinEquiv ⟨x, finProdFinEquiv (a, b)⟩) =
      sectorTensor (fun z => polarPosTensor (A z)) x (finSigmaFinEquiv ⟨y, t⟩) a b
    rw [hP_eq]
    simp only [Q, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceDIte, sectorTensor_self]
      change Matrix.polarPos (physicalMatrix (A y)) (finProdFinEquiv.symm t)
          (finProdFinEquiv.symm (finProdFinEquiv (a, b))) =
        polarPosTensor (A y) t a b
      rw [Equiv.symm_apply_apply]
      rfl
    · simp only [hyx, ↓reduceDIte]
      rw [sectorTensor_of_ne _ hyx]
      rfl

/-- **Exact characterization of arbitrary isometric physical sector separation.**
Under simultaneous one-site spanning `WordTupleSpanTop A 1`, there exists an isometry
`F : Matrix (Fin d) (Fin (jointPhysicalDim D)) ℂ` (`Fᴴ * F = 1`) embedding a sector-separated
family `sectorTensor B` onto `A` (`rotatePhysical F (sectorTensor B x) = A x`, and hence
`rotatePhysical Fᴴ (A x) = sectorTensor B x`) **if and only if** the blocks of `A` have
pairwise orthogonal physical supports in `ℂ^d`.
Source context: GLM23, lines 1584–1586; see
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
theorem exists_isometry_sectorSeparated_iff_orthogonal
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hA : WordTupleSpanTop A 1) :
    (∃ (F : Matrix (Fin d) (Fin (jointPhysicalDim D)) ℂ)
        (B : ∀ x : Fin s, MPSTensor (D x * D x) (D x)),
        Fᴴ * F = 1 ∧ ∀ x, rotatePhysical F (sectorTensor B x) = A x) ↔
      ∀ x y : Fin s, x ≠ y →
        (physicalMatrix (A x))ᴴ * physicalMatrix (A y) = 0 := by
  constructor
  · rintro ⟨F, B, hF, hrot⟩
    exact orthogonality_of_isometry_sectorTensor A F B hF hrot
  · intro horth
    obtain ⟨B, hB⟩ := (exists_sectorTensor_eq_jointPolarPosTensor_iff_orthogonal A hA).mpr horth
    exact ⟨jointPolarIsoMatrix A, B,
      isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A hA,
      fun x => by rw [← hB x, rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor]⟩

/-- **Obstruction to isometric sector separation for several block-injective blocks.**
For `s = 2`, `D₀ = D₁ = 1`, `d = 2`, the two one-dimensional blocks `A₀ = (1, 1)` and
`A₁ = (0, 1)` satisfy simultaneous one-site spanning `WordTupleSpanTop A 1` with `d = ∑ x (D x)²`,
yet no isometry `F : Matrix (Fin 2) (Fin 2) ℂ` can rotate them into disjoint physical sectors
`sectorTensor B` because `⟨A₀, A₁⟩ = 1 ≠ 0`.
Source context: GLM23, lines 1584–1586; see
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
theorem exists_wordTupleSpanTop_not_isometrically_sectorSeparated :
    ∃ (A : ∀ _ : Fin 2, MPSTensor 2 1),
      WordTupleSpanTop A 1 ∧
      ¬ ∃ (F : Matrix (Fin 2) (Fin 2) ℂ) (B : ∀ _ : Fin 2, MPSTensor (1 * 1) 1),
        Fᴴ * F = 1 ∧
          ∀ x : Fin 2, rotatePhysical Fᴴ (A x) = sectorTensor (n := fun _ => 1 * 1) B x := by
  let A : ∀ _ : Fin 2, MPSTensor 2 1 := fun x i _ _ =>
    if x = 0 then 1 else if i = 0 then 0 else 1
  have hSpan : WordTupleSpanTop A 1 := by
    rw [wordTupleSpanTop_one_iff]
    apply top_unique
    intro M _
    have hdecomp : M = (M 0 0 0 - M 1 0 0) • (fun x => A x 0) +
        (M 1 0 0) • (fun x => A x 1) := by
      funext x
      ext a b
      fin_cases a; fin_cases b; fin_cases x
      · change M 0 0 0 = (M 0 0 0 - M 1 0 0) * A 0 0 0 0 + M 1 0 0 * A 0 1 0 0
        simp [A]
      · change M 1 0 0 = (M 0 0 0 - M 1 0 0) * A 1 0 0 0 + M 1 0 0 * A 1 1 0 0
        simp [A]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine ⟨A, hSpan, ?_⟩
  rintro ⟨F, B, hF, hrot⟩
  have hFFH : F * Fᴴ = 1 := mul_eq_one_comm.mp hF
  have hA0 (i : Fin 2) : A 0 i 0 0 =
      ∑ k : Fin 2, F i k * sectorTensor (n := fun _ => 1 * 1) B 0 k 0 0 := by
    have h0 : rotatePhysical F (sectorTensor (n := fun _ => 1 * 1) B 0) = A 0 := by
      rw [← hrot 0, rotatePhysical_rotatePhysical, hFFH, rotatePhysical_one]
    have hi : ∑ k : Fin 2, F i k • sectorTensor (n := fun _ => 1 * 1) B 0 k = A 0 i :=
      congrFun h0 i
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      (congrFun (congrFun hi 0) 0).symm
  have hA1 (i : Fin 2) : A 1 i 0 0 =
      ∑ l : Fin 2, F i l * sectorTensor (n := fun _ => 1 * 1) B 1 l 0 0 := by
    have h1 : rotatePhysical F (sectorTensor (n := fun _ => 1 * 1) B 1) = A 1 := by
      rw [← hrot 1, rotatePhysical_rotatePhysical, hFFH, rotatePhysical_one]
    have hi : ∑ l : Fin 2, F i l • sectorTensor (n := fun _ => 1 * 1) B 1 l = A 1 i :=
      congrFun h1 i
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      (congrFun (congrFun hi 0) 0).symm
  have hLHS : ∑ i : Fin 2, star (A 0 i 0 0) * A 1 i 0 0 = 1 := by
    simp [A, Fin.sum_univ_two]
  have hRHS : ∑ i : Fin 2, star (A 0 i 0 0) * A 1 i 0 0 = 0 := by
    simp_rw [hA0, hA1, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hinner : ∑ i : Fin 2,
        star (sectorTensor (n := fun _ => 1 * 1) B 0 k 0 0) * star (F i k) *
        (F i l * sectorTensor (n := fun _ => 1 * 1) B 1 l 0 0) =
        star (sectorTensor (n := fun _ => 1 * 1) B 0 k 0 0) * ((Fᴴ * F) k l) *
          sectorTensor (n := fun _ => 1 * 1) B 1 l 0 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hinner, hF, Matrix.one_apply]
    split_ifs with hkl
    · subst hkl
      obtain ⟨⟨z, t⟩, rfl⟩ := (finSigmaFinEquiv (n := fun _ : Fin 2 => 1 * 1)).surjective k
      fin_cases z
      · change star (sectorTensor (n := fun _ => 1 * 1) B 0 (finSigmaFinEquiv ⟨0, t⟩) 0 0) * 1 *
          sectorTensor (n := fun _ => 1 * 1) B 1 (finSigmaFinEquiv ⟨0, t⟩) 0 0 = 0
        rw [sectorTensor_of_ne B (by decide : (0 : Fin 2) ≠ 1)]; simp
      · change star (sectorTensor (n := fun _ => 1 * 1) B 0 (finSigmaFinEquiv ⟨1, t⟩) 0 0) * 1 *
          sectorTensor (n := fun _ => 1 * 1) B 1 (finSigmaFinEquiv ⟨1, t⟩) 0 0 = 0
        rw [sectorTensor_of_ne B (by decide : (1 : Fin 2) ≠ 0)]; simp
    · simp
  exact one_ne_zero (hLHS.symm.trans hRHS)

end SectorSeparationCharacterization

end MPSTensor.MPOSymmetry
