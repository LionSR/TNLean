/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.ReductionComposition
public import TNLean.MPS.FundamentalTheorem.OperatorProduct.MPOProduct
public import QICLean.Algebra.Cohomology.CocycleCohomology
public import QICLean.Algebra.Cohomology.GroupCohomologyDegreeThree
public import TNLean.MPS.Tensor.Reduction.ReductionResidualData
import QICLean.Algebra.Cohomology.ScalarThreeCocycle
import TNLean.MPS.FundamentalTheorem.Reduction.ReductionResidualComposition
import TNLean.MPS.Operator.PairAlphabet
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# The anomaly three-cocycle of a group of matrix product operators

Let `g ↦ O_g` be a group-indexed family of matrix product operator tensors with
tensors normal on the pair alphabet, positive bond dimensions, and the exact operator
law `O_g O_h = O_{gh}` on every nonempty chain.  A choice of fusion tensors
(`MPOTensor.GroupFamily.FusionData`) is a reduction `(V_{g,h}, W_{g,h})` of the
stacked product of `O_g` and `O_h` onto `O_{gh}` for every pair; such a choice
exists under the hypothesis `MPOTensor.GroupFamily.IsNormalRepresentation`.

For three elements the triple product reduces onto `O_{ghk}` along the two
fusion trees

* `V^L = V_{gh,k} (V_{g,h} ⊗ 1)`, fusing `g` with `h` first, and
* `V^R = V_{g,hk} (1 ⊗ V_{h,k}) a⁻¹`, fusing `h` with `k` first, where `a` is
  the bond associator.

Two reductions onto a normal tensor agree against long words up to a nonzero
scalar; the scalar comparing these two trees is `ω(g,h,k)`:
`V^L T^w = ω(g,h,k) V^R T^w` for all long words `w` of the triple product `T`.
Equivalently `T^w W^R = ω(g,h,k) T^w W^L`, which is the display defining `ω` in
arXiv:2502.20257, `main.tex` lines 1506--1535, with `F^> = W` and `F^< = V`.

## Main definitions

* `MPOTensor.GroupFamily.FusionData`: a choice of fusion tensors.
* `MPOTensor.GroupFamily.FusionData.IsAssociator`: the left-dressed
  characterization of the value `ω(g,h,k)`.
* `MPOTensor.GroupFamily.FusionData.omega`: the anomaly three-cochain.
* `MPOTensor.GroupFamily.FusionData.rescale`: reciprocal rescaling of fusion
  tensors.

## Main results

* `MPOTensor.GroupFamily.FusionData.isAssociator_omega` and
  `MPOTensor.GroupFamily.FusionData.eq_omega_of_isAssociator`: `ω(g,h,k)` is the
  unique scalar with the dressed identity.
* `MPOTensor.GroupFamily.FusionData.isMulCocycle₃_omega`: the three-cocycle
  equation `eq:3-cocycle`.
* `MPOTensor.GroupFamily.FusionData.omega_eq_d₂₃_mul`: changing the fusion
  tensors changes `ω` by the coboundary of `eq:omegagauge`, so the cohomology
  class is independent of the choice
  (`MPOTensor.GroupFamily.FusionData.isMulCoboundary₃_omega_div`), and
  rescaling by `β` realizes that coboundary
  (`MPOTensor.GroupFamily.FusionData.omega_rescale`).

The three-cochain is not normalized here.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

variable {α : Type*} [Fintype α]

namespace GroupFamily

universe u

variable {G : Type u} [Group G]

variable {F : GroupFamily G α}

/-- The permutation matrix identifying the spaces `Fin (f a)` and `Fin (f b)` attached to two
equal indices `a = b` of a family of dimensions `f`, such as the bond spaces of the tensors
indexed by `g * (h * k)` and `g * h * k`, or of two blocks at equal points of a set. -/
noncomputable def castIndex {ι : Type*} (f : ι → ℕ) {a b : ι} (e : a = b) :
    Matrix (Fin (f b)) (Fin (f a)) ℂ :=
  (finCongr (congrArg f e.symm)).toPEquiv.toMatrix

/-- Identifying a space with itself is the identity. -/
@[simp] theorem castIndex_rfl {ι : Type*} (f : ι → ℕ) (a : ι) :
    castIndex f (rfl : a = a) = 1 := by
  simp [castIndex]

/-- Identifications compose, against a trailing factor. -/
@[simp] theorem castIndex_mul_castIndex_assoc {ι : Type*} {f : ι → ℕ} {a b c : ι} {n : ℕ}
    (e₁ : a = b) (e₂ : b = c) (X : Matrix (Fin (f a)) (Fin n) ℂ) :
    castIndex f e₂ * (castIndex f e₁ * X) = castIndex f (e₁.trans e₂) * X := by
  subst e₁ e₂
  simp

/-- A reduction onto the member `a` of a family of tensors is a reduction onto the member
`b = a`, after identifying the bond spaces. -/
theorem isReduction_castIndex {ι : Type*} {f : ι → ℕ} {α : Type*} {n : ℕ}
    {A : (i : ι) → MPTensor α (Fin (f i))} {B : MPTensor α (Fin n)} {a b : ι}
    {V : Matrix (Fin (f a)) (Fin n) ℂ} {W : Matrix (Fin n) (Fin (f a)) ℂ}
    (h : MPTensor.IsReduction B (A a) V W) (e : a = b) :
    MPTensor.IsReduction B (A b) (castIndex f e * V) (W * castIndex f e.symm) := by
  subst e
  simpa using h

/-- Identifying the bond spaces of equal members of a family of tensors preserves a residual
nilpotency bound (arXiv:1706.07329v2, Definition 8, `cornerproblem.tex` lines 3147--3152). -/
theorem isReductionResidualNilpotencyBound_castIndex {ι : Type*} {f : ι → ℕ} {α : Type*}
    {n : ℕ} {A : (i : ι) → MPTensor α (Fin (f i))} {B : MPTensor α (Fin n)} {a b : ι}
    {V : Matrix (Fin (f a)) (Fin n) ℂ} {W : Matrix (Fin n) (Fin (f a)) ℂ} {K : ℕ}
    (hK : MPTensor.IsReductionResidualNilpotencyBound B (A a) V W K) (e : a = b) :
    MPTensor.IsReductionResidualNilpotencyBound B (A b) (castIndex f e * V)
      (W * castIndex f e.symm) K := by
  subst e
  simpa using hK

/-- The permutation matrix identifying the bond spaces of the tensors indexed by
two equal group elements, such as `g * (h * k)` and `g * h * k`. -/
noncomputable def castMat (F : GroupFamily G α) {a b : G} (e : a = b) :
    Matrix (Fin (F.bondDim b)) (Fin (F.bondDim a)) ℂ :=
  castIndex F.bondDim e

omit [Group G] [Fintype α] in
/-- Identifying a bond space with itself is the identity. -/
@[simp] theorem castMat_rfl (a : G) : F.castMat (rfl : a = a) = 1 :=
  castIndex_rfl _ a

omit [Group G] [Fintype α] in
/-- Bond identifications compose. -/
@[simp] theorem castMat_mul_castMat {a b c : G} (e₁ : a = b) (e₂ : b = c) :
    F.castMat e₂ * F.castMat e₁ = F.castMat (e₁.trans e₂) := by
  subst e₁ e₂
  simp

omit [Group G] [Fintype α] in
/-- Bond identifications compose, against a trailing factor. -/
@[simp] theorem castMat_mul_castMat_assoc {a b c : G} {n : ℕ} (e₁ : a = b) (e₂ : b = c)
    (X : Matrix (Fin (F.bondDim a)) (Fin n) ℂ) :
    F.castMat e₂ * (F.castMat e₁ * X) = F.castMat (e₁.trans e₂) * X :=
  castIndex_mul_castIndex_assoc e₁ e₂ X

omit [Group G] [Fintype α] in
/-- A reduction onto the tensor of `a` is a reduction onto the tensor of any
`b = a`, after identifying the bond spaces. -/
theorem isReduction_castMat {D : ℕ} {B : MPTensor (α × α) (Fin D)} {a b : G}
    {V : Matrix (Fin (F.bondDim a)) (Fin D) ℂ} {W : Matrix (Fin D) (Fin (F.bondDim a)) ℂ}
    (h : MPTensor.IsReduction B (F.tensor a) V W) (e : a = b) :
    MPTensor.IsReduction B (F.tensor b) (F.castMat e * V)
      (W * F.castMat e.symm) :=
  isReduction_castIndex (A := fun g ↦ F.tensor g) h e

/-- A choice of fusion tensors: for every pair `g, h`, a reduction `(V, W)` of the
stacked product of the tensors of `g` and `h` onto the tensor of `g * h`.

Source: arXiv:2502.20257, equations `eq:fusion_1` and `eq:fusion_2`, `main.tex`
lines 1403--1497, with `F^<_{g,h} = V g h` and `F^>_{g,h} = W g h`. -/
structure FusionData (F : GroupFamily G α) where
  /-- The left fusion tensor `F^<_{g,h}`. -/
  V : ∀ g h : G, Matrix (Fin (F.bondDim (g * h))) (Fin (F.bondDim g * F.bondDim h)) ℂ
  /-- The right fusion tensor `F^>_{g,h}`. -/
  W : ∀ g h : G, Matrix (Fin (F.bondDim g * F.bondDim h)) (Fin (F.bondDim (g * h))) ℂ
  isReduction : ∀ g h, MPTensor.IsReduction
    (mulTensor (F.tensor g) (F.tensor h)) (F.tensor (g * h))
    (V g h) (W g h)

namespace IsNormalRepresentation

/-- **Existence of fusion tensors** (arXiv:2502.20257, `eq:fusion_2`, citing the
single-block reduction theorem of Molnár--Ge--Schuch--Cirac, arXiv:1706.07329v2,
Proposition 20). -/
theorem nonempty_fusionData (hF : F.IsNormalRepresentation) : Nonempty (FusionData F) := by
  choose V W hVW using hF.exists_fusionTensors
  exact ⟨⟨V, W, fun g h ↦ (hVW g h).1⟩⟩

end IsNormalRepresentation

/-- The stacked triple product `(O_g O_h) O_k`. -/
noncomputable abbrev tripleTensor (F : GroupFamily G α) (g h k : G) :
    MPTensor (α × α) (Fin (F.bondDim g * F.bondDim h * F.bondDim k)) :=
  mulTensor (mulTensor (F.tensor g) (F.tensor h)) (F.tensor k)

namespace FusionData

variable (fd : FusionData F)

/-- The left boundary of the fusion tree fusing `g` with `h` first:
`V_{gh,k} (V_{g,h} ⊗ 1)`.

Source: arXiv:2502.20257, right-hand side of the display preceding
`eq:3-cocycle`, `main.tex` lines 1506--1535. -/
noncomputable def leftV (g h k : G) :
    Matrix (Fin (F.bondDim (g * h * k))) (Fin (F.bondDim g * F.bondDim h * F.bondDim k)) ℂ :=
  fd.V (g * h) k * kronId (fd.V g h) (F.bondDim k)

/-- The right boundary of the fusion tree fusing `g` with `h` first. -/
noncomputable def leftW (g h k : G) :
    Matrix (Fin (F.bondDim g * F.bondDim h * F.bondDim k)) (Fin (F.bondDim (g * h * k))) ℂ :=
  kronId (fd.W g h) (F.bondDim k) * fd.W (g * h) k

/-- The left boundary of the fusion tree fusing `h` with `k` first:
`V_{g,hk} (1 ⊗ V_{h,k}) a⁻¹`, with `a` the bond associator.

Source: arXiv:2502.20257, left-hand side of the display preceding
`eq:3-cocycle`, `main.tex` lines 1506--1535. -/
noncomputable def rightV (g h k : G) :
    Matrix (Fin (F.bondDim (g * h * k))) (Fin (F.bondDim g * F.bondDim h * F.bondDim k)) ℂ :=
  F.castMat (mul_assoc g h k).symm *
    (fd.V g (h * k) * idKron (F.bondDim g) (fd.V h k) *
      mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))

/-- The right boundary of the fusion tree fusing `h` with `k` first. -/
noncomputable def rightW (g h k : G) :
    Matrix (Fin (F.bondDim g * F.bondDim h * F.bondDim k)) (Fin (F.bondDim (g * h * k))) ℂ :=
  mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k) *
      (idKron (F.bondDim g) (fd.W h k) * fd.W g (h * k)) *
    F.castMat (mul_assoc g h k).symm.symm

/-- The fusion tree fusing `g` with `h` first reduces the triple product onto the
tensor of `g * h * k`. -/
theorem isReduction_left (g h k : G) :
    MPTensor.IsReduction (F.tripleTensor g h k)
      (F.tensor (g * h * k)) (fd.leftV g h k) (fd.leftW g h k) :=
  ((fd.isReduction g h).mulTensor_kronId (F.tensor k)).trans (fd.isReduction (g * h) k)

/-- The fusion tree fusing `h` with `k` first reduces the triple product onto the
tensor of `g * h * k`. -/
theorem isReduction_right (g h k : G) :
    MPTensor.IsReduction (F.tripleTensor g h k)
      (F.tensor (g * h * k)) (fd.rightV g h k) (fd.rightW g h k) :=
  isReduction_castMat ((((fd.isReduction h k).mulTensor_idKron (F.tensor g)).trans
    (fd.isReduction g (h * k))).mulTensor_assoc_left) (mul_assoc g h k).symm

/-- **Nilpotent remainder of the first fusion tree.** If the remainder of every fusion tensor
has vanishing words of length `K`, then so does the remainder of the fusion tree fusing `g`
with `h` first, at length `3 K`.

Source: arXiv:2203.12563, lines 1026--1060 (nilpotent off-diagonal tails of the stacked
product and the associator on long words); the fusion trees are those of arXiv:2502.20257,
display preceding `eq:3-cocycle`, `main.tex` lines 1506--1535. -/
theorem isReductionResidualNilpotencyBound_left {K : ℕ}
    (hK : ∀ g h, MPTensor.IsReductionResidualNilpotencyBound
      (mulTensor (F.tensor g) (F.tensor h)) (F.tensor (g * h))
      (fd.V g h) (fd.W g h) K) (g h k : G) :
    MPTensor.IsReductionResidualNilpotencyBound (F.tripleTensor g h k)
      (F.tensor (g * h * k)) (fd.leftV g h k) (fd.leftW g h k) (3 * K) := by
  have hb := MPTensor.IsReduction.isReductionResidualNilpotencyBound_trans
    ((fd.isReduction g h).mulTensor_kronId (F.tensor k))
    (isReductionResidualNilpotencyBound_mulTensor_kronId (F.tensor k) (hK g h)) (hK (g * h) k)
  rwa [show 2 * K + K = 3 * K by ring] at hb

/-- **Nilpotent remainder of the second fusion tree.** If the remainder of every fusion tensor
has vanishing words of length `K`, then so does the remainder of the fusion tree fusing `h`
with `k` first, at length `3 K`.

Source: arXiv:2203.12563, lines 1026--1060; the fusion trees are those of arXiv:2502.20257,
display preceding `eq:3-cocycle`, `main.tex` lines 1506--1535. -/
theorem isReductionResidualNilpotencyBound_right {K : ℕ}
    (hK : ∀ g h, MPTensor.IsReductionResidualNilpotencyBound
      (mulTensor (F.tensor g) (F.tensor h)) (F.tensor (g * h))
      (fd.V g h) (fd.W g h) K) (g h k : G) :
    MPTensor.IsReductionResidualNilpotencyBound (F.tripleTensor g h k)
      (F.tensor (g * h * k)) (fd.rightV g h k) (fd.rightW g h k) (3 * K) := by
  have hb := MPTensor.IsReduction.isReductionResidualNilpotencyBound_trans
    ((fd.isReduction h k).mulTensor_idKron (F.tensor g))
    (isReductionResidualNilpotencyBound_mulTensor_idKron (F.tensor g) (hK h k)) (hK g (h * k))
  rw [show 2 * K + K = 3 * K by ring] at hb
  exact isReductionResidualNilpotencyBound_castIndex (A := fun x ↦ F.tensor x)
    (isReductionResidualNilpotencyBound_mulTensor_assoc_left hb) (mul_assoc g h k).symm

/-- The characterization of the value `ω(g,h,k)`: the two fusion trees of the
triple product satisfy `V^L T^w = z V^R T^w` for all long words `w`.

Source: arXiv:2502.20257, display preceding `eq:3-cocycle`, `main.tex` lines
1506--1535. -/
def IsAssociator (g h k : G) (z : ℂ) : Prop :=
  MPTensor.IsDressedProportional (F.tripleTensor g h k)
    (fd.leftV g h k) (fd.rightV g h k) z

section

variable {fd}

/-- The triple product has the positive-length matrix product vectors of the
tensor of `g * h * k`. -/
theorem _root_.MPOTensor.GroupFamily.IsNormalRepresentation.sameMPV₂Pos_tripleTensor
    (hF : F.IsNormalRepresentation) (g h k : G) :
    MPTensor.SameMPV₂Pos (F.tripleTensor g h k)
      (F.tensor (g * h * k)) :=
  sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
    simp only [mpo_mulTensor, ← hF.operator_mul _ _ N hN]

/-- The left boundary of the first fusion tree is nonzero against arbitrarily long
words of the triple product. -/
theorem exists_leftV_mul_evalWord_ne_zero (hF : F.IsNormalRepresentation) (g h k : G)
    (N : ℕ) : ∃ w, N ≤ w.length ∧
      fd.leftV g h k * Kraus.evalWord (F.tripleTensor g h k) w ≠ 0 :=
  (fd.isReduction_left g h k).exists_mul_evalWord_ne_zero (hF.isNormal _)
    (F.bondDim_pos _) N

/-- Moving a bond identification out of a fusion tensor with a factor on the
right. -/
theorem V_mul_kronId_castMat {a b : G} (e : a = b) (l : G) {n : ℕ}
    (X : Matrix (Fin (F.bondDim a)) (Fin n) ℂ) :
    fd.V b l * kronId (F.castMat e * X) (F.bondDim l) =
      F.castMat (congrArg (· * l) e) * (fd.V a l * kronId X (F.bondDim l)) := by
  subst e
  simp

/-- Moving a bond identification out of a fusion tensor with a factor on the
left. -/
theorem V_mul_idKron_castMat (g : G) {a b : G} (e : a = b) {n : ℕ}
    (X : Matrix (Fin (F.bondDim a)) (Fin n) ℂ) :
    fd.V g b * idKron (F.bondDim g) (F.castMat e * X) =
      F.castMat (congrArg (g * ·) e) * (fd.V g a * idKron (F.bondDim g) X) := by
  subst e
  simp

end

end FusionData

end GroupFamily

/-! ### The anomaly three-cochain

Scalar three-cochains are indexed by groups in `Type`, the universe of Mathlib's
group cohomology, so the declarations below restrict `G` accordingly. -/

namespace GroupFamily

open scoped ScalarCohomology

variable {G : Type} [Group G] {F : GroupFamily G α}

namespace FusionData

variable (fd : FusionData F)

/-- **The anomaly three-cochain of a choice of fusion tensors**: `ω(g,h,k)` is the
nonzero scalar comparing the two fusion trees of the triple product
(`MPOTensor.GroupFamily.FusionData.isAssociator_omega`), chosen by
`MPSTensor.dressedScalar`.  It is set to one if no such scalar exists, which does not
happen for a normal representation.

Source: arXiv:2502.20257, display preceding `eq:3-cocycle`, `main.tex` lines
1506--1535. -/
noncomputable def omega : G × G × G → ℂˣ := fun p ↦
  MPSTensor.dressedScalar (F.tripleTensor p.1 p.2.1 p.2.2)
    (fd.leftV p.1 p.2.1 p.2.2) (fd.rightV p.1 p.2.1 p.2.2)

variable {fd}

/-- `ω(g,h,k)` satisfies the characterizing dressed identity.

Source: arXiv:2502.20257, display preceding `eq:3-cocycle`, `main.tex` lines
1506--1535. -/
theorem isAssociator_omega (hF : F.IsNormalRepresentation) (g h k : G) :
    fd.IsAssociator g h k (fd.omega (g, h, k)) := by
  have hex : ∃ z : ℂ, z ≠ 0 ∧ fd.IsAssociator g h k z :=
    (fd.isReduction_left g h k).exists_isDressedProportional (fd.isReduction_right g h k)
      (hF.isNormal _) (hF.sameMPV₂Pos_tripleTensor g h k)
  exact MPSTensor.isDressedProportional_dressedScalar hex

/-- **Uniqueness of `ω(g,h,k)`**: any scalar satisfying the characterizing dressed
identity is `ω(g,h,k)`. -/
theorem eq_omega_of_isAssociator (hF : F.IsNormalRepresentation) {g h k : G} {z : ℂ}
    (hz : fd.IsAssociator g h k z) : z = fd.omega (g, h, k) :=
  MPTensor.IsDressedProportional.eq_of_forall_exists_ne_zero hz
    (isAssociator_omega hF g h k) (exists_leftV_mul_evalWord_ne_zero hF g h k)

/-- **The anomaly three-cochain is a three-cocycle** (arXiv:2502.20257,
`eq:3-cocycle`, `main.tex` lines 1536--1540):
`ω(gh,k,l) ω(g,h,kl) = ω(g,h,k) ω(g,hk,l) ω(h,k,l)`.

The five fusion trees of the fourfold product are reductions onto the tensor of
`g h k l`; adjacent trees differ by one value of `ω` against long words, and
comparing the two paths around the pentagon on a nonvanishing word gives the
identity. -/
theorem isMulCocycle₃_omega (hF : F.IsNormalRepresentation) :
    groupCohomology.IsMulCocycle₃ fd.omega := by
  rw [ScalarCohomology.isMulCocycle₃_iff]
  intro g h k l
  have hS : ∀ N, 0 < N → ∀ a b : G,
      mpo (F.tensor a) N * mpo (F.tensor b) N = mpo (F.tensor (a * b)) N :=
    fun N hN a b ↦ hF.operator_mul a b N hN
  -- the five pairwise relations
  have h1 := ((isAssociator_omega (fd := fd) hF g h k).mulTensor_kronId
    (F.tensor l)).mul_left (fd.V (g * h * k) l)
  have h5 := (isAssociator_omega (fd := fd) hF (g * h) k l).pullback
    (((fd.isReduction g h).mulTensor_kronId (F.tensor k)).mulTensor_kronId (F.tensor l))
    (sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
      simp only [mpo_mulTensor, ← hS N hN, Matrix.mul_assoc])
  have h4 := (isAssociator_omega (fd := fd) hF g h (k * l)).pullback
    ((fd.isReduction k l).mulTensor_idKron
      (mulTensor (F.tensor g) (F.tensor h))).mulTensor_assoc_left
    (sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
      simp only [mpo_mulTensor, ← hS N hN, Matrix.mul_assoc])
  have h2 := (isAssociator_omega (fd := fd) hF g (h * k) l).pullback
    (((fd.isReduction h k).mulTensor_idKron (F.tensor g)).mulTensor_assoc_left.mulTensor_kronId
      (F.tensor l))
    (sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
      simp only [mpo_mulTensor, ← hS N hN, Matrix.mul_assoc])
  have hPQ : (kronId (mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))
        (F.bondDim l) *
        mulTensorAssocMatrix (F.bondDim g) (F.bondDim h * F.bondDim k) (F.bondDim l)) *
      (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h * F.bondDim k) (F.bondDim l) *
        kronId (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))
          (F.bondDim l)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mulTensorAssocMatrix _ _ _),
      mulTensorAssocMatrix_mul_invMatrix, Matrix.one_mul, kronId_mul,
      mulTensorAssocMatrix_mul_invMatrix, kronId_one]
  have hQP : (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h * F.bondDim k) (F.bondDim l) *
        kronId (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))
          (F.bondDim l)) *
      (kronId (mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))
        (F.bondDim l) *
        mulTensorAssocMatrix (F.bondDim g) (F.bondDim h * F.bondDim k) (F.bondDim l)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kronId _ _), kronId_mul,
      mulTensorAssocInvMatrix_mul_matrix, kronId_one, Matrix.one_mul,
      mulTensorAssocInvMatrix_mul_matrix]
  have h3 := (((isAssociator_omega (fd := fd) hF h k l).mulTensor_idKron
    (F.tensor g)).mul_left (fd.V g (h * k * l))).of_intertwine hPQ hQP (fun i ↦ by
      change mulTensor (mulTensor (mulTensor (F.tensor g) (F.tensor h)) (F.tensor k))
          (F.tensor l) (i.1, i.2) * _ = _ * mulTensor (F.tensor g)
          (mulTensor (mulTensor (F.tensor h) (F.tensor k)) (F.tensor l)) (i.1, i.2)
      rw [← Matrix.mul_assoc, mulTensor_mul_kronId_of_intertwine (F.tensor l)
        (mulTensor_mul_assocMatrix (F.tensor g) (F.tensor h) (F.tensor k)),
        Matrix.mul_assoc, mulTensor_mul_assocMatrix, Matrix.mul_assoc])
  -- identifications of the fusion trees
  have hA5 : fd.leftV (g * h) k l * kronId (kronId (fd.V g h) (F.bondDim k)) (F.bondDim l) =
      fd.V (g * h * k) l * kronId (fd.leftV g h k) (F.bondDim l) := by
    simp only [leftV, Matrix.mul_assoc, kronId_mul]
  have hB2 : fd.V (g * h * k) l * kronId (fd.rightV g h k) (F.bondDim l) =
      F.castMat (by simp only [mul_assoc] : g * (h * k) * l = g * h * k * l) *
        (fd.leftV g (h * k) l * kronId (idKron (F.bondDim g) (fd.V h k) *
          mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k)) (F.bondDim l)) := by
    rw [rightV, V_mul_kronId_castMat]
    congr 1
    simp only [leftV, Matrix.mul_assoc, kronId_mul]
  have hC3 : F.castMat (by simp only [mul_assoc] : g * (h * k) * l = g * h * k * l) *
        (fd.rightV g (h * k) l * kronId (idKron (F.bondDim g) (fd.V h k) *
          mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k)) (F.bondDim l)) =
      F.castMat (by simp only [mul_assoc] : g * (h * k * l) = g * h * k * l) *
        (fd.V g (h * k * l) * idKron (F.bondDim g) (fd.leftV h k l) *
          (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h * F.bondDim k) (F.bondDim l) *
            kronId (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))
              (F.bondDim l))) := by
    rw [rightV, Matrix.mul_assoc (F.castMat _), castMat_mul_castMat_assoc]
    congr 1
    simp only [leftV, ← kronId_mul, ← idKron_mul, Matrix.mul_assoc,
      assocInv_mul_kronId_idKron_assoc]
  have hD4 : F.castMat (by simp only [mul_assoc] : g * (h * k * l) = g * h * k * l) *
        (fd.V g (h * k * l) * idKron (F.bondDim g) (fd.rightV h k l) *
          (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h * F.bondDim k) (F.bondDim l) *
            kronId (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (F.bondDim k))
              (F.bondDim l))) =
      F.castMat (by simp only [mul_assoc] : g * h * (k * l) = g * h * k * l) *
        (fd.rightV g h (k * l) * (idKron (F.bondDim g * F.bondDim h) (fd.V k l) *
          mulTensorAssocInvMatrix (F.bondDim g * F.bondDim h) (F.bondDim k) (F.bondDim l))) := by
    rw [rightV, rightV, V_mul_idKron_castMat]
    simp only [Matrix.mul_assoc, castMat_mul_castMat_assoc]
    congr 1
    simp only [← idKron_mul, Matrix.mul_assoc, assocInv_mul_idKron_assoc]
    rw [← Matrix.mul_assoc (idKron _ (mulTensorAssocInvMatrix _ _ _)), assocInv_pentagon]
  have hE4 : F.castMat (by simp only [mul_assoc] : g * h * (k * l) = g * h * k * l) *
        (fd.leftV g h (k * l) * (idKron (F.bondDim g * F.bondDim h) (fd.V k l) *
          mulTensorAssocInvMatrix (F.bondDim g * F.bondDim h) (F.bondDim k) (F.bondDim l))) =
      fd.rightV (g * h) k l * kronId (kronId (fd.V g h) (F.bondDim k)) (F.bondDim l) := by
    simp only [leftV, rightV, Matrix.mul_assoc]
    congr 1
    rw [kronId_mul_idKron_assoc, assocInv_mul_kronId_kronId]
  -- the two paths around the pentagon
  have hBC := h2.mul_left (F.castMat (by simp only [mul_assoc] :
    g * (h * k) * l = g * h * k * l))
  rw [← hB2, hC3] at hBC
  have hCD := h3.mul_left (F.castMat (by simp only [mul_assoc] :
    g * (h * k * l) = g * h * k * l))
  have hED := h4.mul_left (F.castMat (by simp only [mul_assoc] :
    g * h * (k * l) = g * h * k * l))
  rw [hE4, ← hD4] at hED
  rw [hA5] at h5
  have path₁ := (h1.trans hBC).trans hCD
  have path₂ := h5.trans hED
  have hA := ((fd.isReduction_left g h k).mulTensor_kronId (F.tensor l)).trans
    (fd.isReduction (g * h * k) l)
  have key := path₂.eq_of_forall_exists_ne_zero path₁
    (hA.exists_mul_evalWord_ne_zero (hF.isNormal _) (F.bondDim_pos _))
  apply Units.ext
  simpa only [Units.val_mul] using key

/-- The scalar comparing two choices of fusion tensors: `β(g,h)` is the nonzero
scalar with `V_{g,h} B^w = β(g,h) V'_{g,h} B^w` for all long words `w` of the
stacked product `B` of the tensors of `g` and `h`
(`MPOTensor.GroupFamily.FusionData.isDressedProportional_relativeScalar`).  It
is set to one if no such scalar exists, which does not happen for a normal
representation.

Source: the scalar gauge freedom of the fusion tensors, arXiv:2502.20257,
`eq:scalar_fus_ten`, `main.tex` lines 1500--1504, under which
`F^> ↦ β F^>` and `F^< ↦ β⁻¹ F^<`. -/
noncomputable def relativeScalar (fd fd' : FusionData F) : ScalarCocycle G := fun p ↦
  MPSTensor.dressedScalar (mulTensor (F.tensor p.1) (F.tensor p.2)) (fd.V p.1 p.2)
    (fd'.V p.1 p.2)

/-- Two choices of fusion tensors differ, against long words, by the scalar
`relativeScalar`. -/
theorem isDressedProportional_relativeScalar (hF : F.IsNormalRepresentation)
    (fd fd' : FusionData F) (g h : G) :
    MPTensor.IsDressedProportional (mulTensor (F.tensor g) (F.tensor h))
      (fd.V g h) (fd'.V g h) (fd.relativeScalar fd' (g, h)) := by
  have hex : ∃ z : ℂ, z ≠ 0 ∧ MPTensor.IsDressedProportional
      (mulTensor (F.tensor g) (F.tensor h)) (fd.V g h) (fd'.V g h) z :=
    (fd.isReduction g h).exists_isDressedProportional (fd'.isReduction g h)
      (hF.isNormal _) (hF.sameMPV₂Pos_mulTensor g h)
  exact MPSTensor.isDressedProportional_dressedScalar hex

/-- **Change of fusion tensors changes `ω` by a coboundary** (arXiv:2502.20257,
`eq:omegagauge`, `main.tex` lines 1541--1545): if `β` compares two choices of
fusion tensors, then `ω'(g,h,k) = β(g,hk) β(h,k) / (β(g,h) β(gh,k)) ω(g,h,k)`. -/
theorem omega_eq_d₂₃_mul (hF : F.IsNormalRepresentation) (fd fd' : FusionData F) :
    fd'.omega =
      (fun p ↦ ((ScalarCohomology.scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ ScalarCohomology.scalarRepresentationEquiv G
            (Additive.ofMul (fd.relativeScalar fd' q))) p)).toMul) * fd.omega := by
  funext ⟨g, h, k⟩
  have hβ := isDressedProportional_relativeScalar hF fd fd'
  have hS : ∀ N, 0 < N → ∀ a b : G,
      mpo (F.tensor a) N * mpo (F.tensor b) N = mpo (F.tensor (a * b)) N :=
    fun N hN a b ↦ hF.operator_mul a b N hN
  have hleft : MPTensor.IsDressedProportional (F.tripleTensor g h k)
      (fd.leftV g h k) (fd'.leftV g h k)
      (fd.relativeScalar fd' (g, h) * fd.relativeScalar fd' (g * h, k)) :=
    (((hβ g h).mulTensor_kronId (F.tensor k)).mul_left (fd.V (g * h) k)).trans
      ((hβ (g * h) k).pullback ((fd'.isReduction g h).mulTensor_kronId (F.tensor k))
        (sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
          simp only [mpo_mulTensor, ← hS N hN]))
  have hright : MPTensor.IsDressedProportional (F.tripleTensor g h k)
      (fd.rightV g h k) (fd'.rightV g h k)
      (fd.relativeScalar fd' (h, k) * fd.relativeScalar fd' (g, h * k)) :=
    ((((hβ h k).mulTensor_idKron (F.tensor g)).mul_left (fd.V g (h * k))).trans
      ((hβ g (h * k)).pullback ((fd'.isReduction h k).mulTensor_idKron (F.tensor g))
        (sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
          simp only [mpo_mulTensor, ← hS N hN]))).of_intertwine
      (mulTensorAssocMatrix_mul_invMatrix _ _ _) (mulTensorAssocInvMatrix_mul_matrix _ _ _)
      (fun ⟨i, l⟩ ↦ mulTensor_mul_assocMatrix (F.tensor g) (F.tensor h) (F.tensor k) i l)
      |>.mul_left _
  have hne : ((fd.relativeScalar fd' (h, k) * fd.relativeScalar fd' (g, h * k) : ℂˣ) : ℂ) ≠ 0 :=
    Units.ne_zero _
  have key := eq_omega_of_isAssociator (fd := fd) hF
    ((hleft.trans (isAssociator_omega (fd := fd') hF g h k)).trans (hright.symm (by
      simpa only [Units.val_mul] using hne)))
  rw [Pi.mul_apply, ScalarCohomology.d₂₃_toMul_apply]
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, ← key]
  field_simp

/-- **The cohomology class of `ω` does not depend on the fusion tensors**
(arXiv:2502.20257, `eq:omegagauge` and the sentence following it, `main.tex`
lines 1541--1546). -/
theorem isMulCoboundary₃_omega_div (hF : F.IsNormalRepresentation) (fd fd' : FusionData F) :
    groupCohomology.IsMulCoboundary₃ (fd'.omega / fd.omega) := by
  rw [ScalarCohomology.isMulCoboundary₃_div_iff]
  refine ⟨fd.relativeScalar fd', fun g h k ↦ ?_⟩
  have h := congrFun (omega_eq_d₂₃_mul hF fd fd') (g, h, k)
  rw [Pi.mul_apply, ScalarCohomology.d₂₃_toMul_apply] at h
  exact h.symm

/-- **Reciprocal rescaling of fusion tensors** (arXiv:2502.20257, `eq:scalar_fus_ten`, `main.tex`
lines 1500--1504): `F^>_{g,h} ↦ β_{g,h} F^>_{g,h}` and `F^<_{g,h} ↦ β_{g,h}⁻¹ F^<_{g,h}`. -/
noncomputable def rescale (fd : FusionData F) (β : ScalarCocycle G) : FusionData F where
  V g h := ((β (g, h) : ℂ))⁻¹ • fd.V g h
  W g h := (β (g, h) : ℂ) • fd.W g h
  isReduction g h := (fd.isReduction g h).reciprocal_smul (β (g, h)).ne_zero

/-- The left fusion tensors before and after rescaling by `β` differ by `β`. -/
theorem isDressedProportional_rescale (fd : FusionData F) (β : ScalarCocycle G) (g h : G) :
    MPTensor.IsDressedProportional (mulTensor (F.tensor g) (F.tensor h))
      (fd.V g h) ((fd.rescale β).V g h) (β (g, h)) :=
  ⟨0, fun w _ ↦ by simp [rescale, Matrix.smul_mul, smul_smul, (β (g, h)).ne_zero]⟩

/-- Rescaling the fusion tensors by `β` is compared to the original choice by `β`. -/
theorem relativeScalar_rescale (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (β : ScalarCocycle G) : fd.relativeScalar (fd.rescale β) = β := by
  funext ⟨g, h⟩
  apply Units.ext
  exact (isDressedProportional_relativeScalar hF fd (fd.rescale β) g h)
    |>.eq_of_forall_exists_ne_zero (isDressedProportional_rescale fd β g h)
      ((fd.isReduction g h).exists_mul_evalWord_ne_zero (hF.isNormal _) (F.bondDim_pos _))

/-- Rescaling the fusion tensors by `β` changes `ω` by the coboundary of `β`
(arXiv:2502.20257, `eq:omegagauge`, `main.tex` lines 1541--1545). -/
theorem omega_rescale (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (β : ScalarCocycle G) :
    (fd.rescale β).omega =
      (fun p ↦ ((ScalarCohomology.scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ ScalarCohomology.scalarRepresentationEquiv G
            (Additive.ofMul (β q))) p)).toMul) *
        fd.omega := by
  rw [omega_eq_d₂₃_mul hF fd (fd.rescale β), relativeScalar_rescale hF]

/-- For an exact representation by simple injective tensors, `ω` is a
three-cocycle (arXiv:2502.20257, `eq:3-cocycle`). -/
theorem isMulCocycle₃_omega_of_isRepresentation [DecidableEq α] (hF : F.IsRepresentation) :
    groupCohomology.IsMulCocycle₃ fd.omega :=
  isMulCocycle₃_omega hF.isNormalRepresentation

end FusionData

end GroupFamily

end MPOTensor
