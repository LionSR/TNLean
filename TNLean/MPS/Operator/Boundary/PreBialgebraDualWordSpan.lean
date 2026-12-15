/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWeakHopf
import TNLean.MPS.Operator.Fusion.BoundaryZipper
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.Tensor.Gauge.WordTupleGauge

/-!
# Unblocked dual weak-Hopf representation from finite-length word spanning

In `PreBialgebraDualWeakHopf`, a complete zipper fusion family on a one-site
alphabet yields a dual convolution pre-bialgebra and an unblocked
`WeakHopfRepresentation` when the one-site letters span the boundary algebra
simultaneously. For multi-block families (`r > 1`), simultaneous one-site
spanning can fail for dimensional reasons even when simultaneous length-`L`
word spanning (`MPSTensor.WordTupleSpanTop T L`) holds for some `L > 0`.

This module bridges arbitrary positive-length simultaneous word spanning to an
**unblocked length-1** `WeakHopfRepresentation` on the same boundary algebra
`B = ∏_c M_{D c}(ℂ)`:

1. `CompleteZipperFusionFamily.ofWordSpan` forms the `L`-blocked complete zipper
   fusion family on `Fin L → Fin d` using the exact length-1 biorthogonal fusion
   maps `(V, W)`. Its fusion coproduct `comul` is automatically multiplicative
   and coassociative, satisfies the length-`L` letter formula, and still obeys
   the unblocked length-1 letter formula (`ofWordSpan_comul_singleLetter`).
2. `CompleteZipperFusionFamily.toPreBialgebraOfWordCounit` equips `B` with a
   `PreBialgebra ℂ` instance from any linear functional `ε` satisfying the
   generalized word counit identities
   `∑ w, ε (letter u w) • letter w v = letter u v` and
   `∑ w, ε (letter w v) • letter u w = letter u v`, allowing `ε (letter u v)`
   to vanish on sector-mismatched length-`L` words.
3. `CompleteZipperFusionFamily.boundaryStarOfWordGauge` constructs a
   `PreBialgebraBoundaryStar` from length-1 blockwise physical-adjoint gauge
   relations, swapping both length-1 and length-`L` letters.
4. `CompleteZipperFusionFamily.toWeakHopfRepresentationOfWordUnitBlock` builds
   an unblocked `WeakHopfRepresentation` on `Fin d` whose operator tensor equals
   the reindexed block diagonal of the unblocked length-1 family `T`.

## References

* Molnár et al., arXiv:2204.05940v1, Definitions 3.1, 4.1, and 5.8; Section 4;
  Proposition 5.4.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B,
  lines 2463--2466.
-/

open scoped Matrix BigOperators Kronecker TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

namespace CompleteZipperFusionFamily

/-! ### Generalized word counit and tagged pre-bialgebra -/

section WordCounit

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily Λ α)

/-- Left counit law from a linear functional satisfying the generalized left
word-counit contraction `∑ w, ε (letter u w) • letter w v = letter u v`.
Source: arXiv:2204.05940v1, Definition 3.1. -/
theorem rTensor_counit_comp_comul_of_wordCounit (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v) :
    ε.rTensor Fus.BoundarySpace ∘ₗ
        (Fus.comul : Fus.BoundarySpace →ₗ[ℂ] Fus.BoundarySpace ⊗[ℂ] Fus.BoundarySpace) =
      TensorProduct.mk ℂ ℂ Fus.BoundarySpace 1 := by
  refine LinearMap.ext_on_range Fus.span_letter_eq_top fun ⟨u, v⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, comul_letter, map_sum,
    LinearMap.rTensor_tmul, TensorProduct.mk_apply]
  have hterm : ∀ w : α,
      ε (Fus.letter u w) ⊗ₜ[ℂ] Fus.letter w v =
        (1 : ℂ) ⊗ₜ[ℂ] (ε (Fus.letter u w) • Fus.letter w v) := fun w ↦ by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  simp_rw [hterm, ← TensorProduct.tmul_sum, hε_l u v]

/-- Right counit law from a linear functional satisfying the generalized right
word-counit contraction `∑ w, ε (letter w v) • letter u w = letter u v`.
Source: arXiv:2204.05940v1, Definition 3.1. -/
theorem lTensor_counit_comp_comul_of_wordCounit (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v) :
    ε.lTensor Fus.BoundarySpace ∘ₗ
        (Fus.comul : Fus.BoundarySpace →ₗ[ℂ] Fus.BoundarySpace ⊗[ℂ] Fus.BoundarySpace) =
      (TensorProduct.mk ℂ Fus.BoundarySpace ℂ).flip 1 := by
  refine LinearMap.ext_on_range Fus.span_letter_eq_top fun ⟨u, v⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, comul_letter, map_sum,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  have hterm : ∀ w : α,
      Fus.letter u w ⊗ₜ[ℂ] ε (Fus.letter w v) =
        (ε (Fus.letter w v) • Fus.letter u w) ⊗ₜ[ℂ] (1 : ℂ) := fun w ↦ by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  simp_rw [hterm, ← TensorProduct.sum_tmul, hε_r u v]

/-- Pre-bialgebra structure on `Fus.BoundarySpace` from a generalized word counit.
Source: arXiv:2204.05940v1, Definitions 3.1 and 4.1. -/
@[instance_reducible]
def toPreBialgebraOfWordCounit (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v) :
    PreBialgebra ℂ Fus.BoundarySpace where
  comul := (Fus.comul : Fus.BoundarySpace →ₗ[ℂ] Fus.BoundarySpace ⊗[ℂ] Fus.BoundarySpace)
  counit := ε
  coassoc := Fus.comul_coassoc
  rTensor_counit_comp_comul := Fus.rTensor_counit_comp_comul_of_wordCounit ε hε_l
  lTensor_counit_comp_comul := Fus.lTensor_counit_comp_comul_of_wordCounit ε hε_r
  comul_mul := map_mul Fus.comul

end WordCounit

section WordBoundaryPreBialgebraSection

variable {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable (Fus : CompleteZipperFusionFamily (Fin r) α)

/-- Boundary space of `Fus` tagged with a generalized word counit so that
`Fus.toPreBialgebraOfWordCounit` is a canonical typeclass instance. -/
def WordBoundaryPreBialgebra (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (_hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (_hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v) :
    Type :=
  Fus.BoundarySpace

namespace WordBoundaryPreBialgebra

variable {Fus} {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v}
variable {hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v}

instance instRing : Ring (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  inferInstanceAs (Ring Fus.BoundarySpace)

instance instAlgebra : Algebra ℂ (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  inferInstanceAs (Algebra ℂ Fus.BoundarySpace)

instance instFiniteDimensional :
    FiniteDimensional ℂ (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  inferInstanceAs (FiniteDimensional ℂ Fus.BoundarySpace)

instance instPreBialgebra :
    PreBialgebra ℂ (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  Fus.toPreBialgebraOfWordCounit ε hε_l hε_r

/-- Algebra isomorphism identifying `Fus.WordBoundaryPreBialgebra` with `Fus.BoundarySpace`. -/
def toBoundarySpaceAlgEquiv :
    Fus.WordBoundaryPreBialgebra ε hε_l hε_r ≃ₐ[ℂ] Fus.BoundarySpace :=
  AlgEquiv.refl

/-- A letter of `Fus` viewed in `Fus.WordBoundaryPreBialgebra`. -/
def letter (u v : α) : Fus.WordBoundaryPreBialgebra ε hε_l hε_r :=
  (toBoundarySpaceAlgEquiv (ε := ε) (hε_l := hε_l) (hε_r := hε_r)).symm (Fus.letter u v)

@[simp] theorem toBoundarySpaceAlgEquiv_letter (u v : α) :
    toBoundarySpaceAlgEquiv (letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
      Fus.letter u v := rfl

theorem span_letter_eq_top :
    Submodule.span ℂ
      (Set.range fun uv : α × α ↦
        letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) uv.1 uv.2) = ⊤ :=
  Fus.span_letter_eq_top

theorem comul_letter (u v : α) :
    Coalgebra.comul (R := ℂ) (letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
      ∑ w : α,
        letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u w ⊗ₜ[ℂ]
          letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) w v :=
  Fus.comul_letter u v

theorem counit_apply (X : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :
    Coalgebra.counit (R := ℂ) X = ε (toBoundarySpaceAlgEquiv X) := rfl

end WordBoundaryPreBialgebra

/-- A conjugate-linear multiplicative map swapping the spanning letters of `Fus`
automatically defines a `PreBialgebraBoundaryStar` on `Fus.WordBoundaryPreBialgebra`.
Source: arXiv:2204.05940v1, Section 4 and Definition 5.8. -/
def boundaryStarOfWordLetter (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v)
    (κ : Fus.BoundarySpace →ₛₗ[starRingEnd ℂ] Fus.BoundarySpace)
    (hκ_mul : ∀ X Y : Fus.BoundarySpace, κ (X * Y) = κ X * κ Y)
    (hκ_letter : ∀ u v : α, κ (Fus.letter u v) = Fus.letter v u) :
    PreBialgebraBoundaryStar (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) :=
  let eB := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
    (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  let κ' : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₛₗ[starRingEnd ℂ]
      Fus.WordBoundaryPreBialgebra ε hε_l hε_r :=
    { toFun := fun X ↦ eB.symm (κ (eB X))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hκ'_letter : ∀ u v : α,
      κ' (WordBoundaryPreBialgebra.letter u v) = WordBoundaryPreBialgebra.letter v u :=
    fun u v ↦ by
      change eB.symm (κ (Fus.letter u v)) = eB.symm (Fus.letter v u)
      rw [hκ_letter u v]
  have hinv : Function.Involutive κ' := fun X ↦
    LinearMap.congr_fun
      (LinearMap.ext_on_range WordBoundaryPreBialgebra.span_letter_eq_top fun ⟨u, v⟩ ↦ by
        simp [hκ'_letter] : κ'.comp κ' = LinearMap.id) X
  let e : Fus.WordBoundaryPreBialgebra ε hε_l hε_r ≃ₛₗ[starRingEnd ℂ]
      Fus.WordBoundaryPreBialgebra ε hε_l hε_r :=
    { __ := κ', invFun := κ', left_inv := hinv, right_inv := hinv }
  { equiv := e
    involutive := hinv
    map_mul := fun X Y ↦ by
      change eB.symm (κ (eB (X * Y))) = eB.symm (κ (eB X)) * eB.symm (κ (eB Y))
      rw [map_mul eB, hκ_mul, ← map_mul eB.symm]
    comul_map := fun X ↦ by
      have hX : X ∈ Submodule.span ℂ
          (Set.range fun uv : α × α ↦
            WordBoundaryPreBialgebra.letter
              (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r) uv.1 uv.2) := by
        rw [WordBoundaryPreBialgebra.span_letter_eq_top]; trivial
      induction hX using Submodule.span_induction with
      | mem _ hY =>
        obtain ⟨⟨u, v⟩, rfl⟩ := hY
        change Coalgebra.comul (R := ℂ) (κ' (WordBoundaryPreBialgebra.letter u v)) =
          TensorProduct.comm ℂ _ _
            (TensorProduct.congr e e
              (Coalgebra.comul (R := ℂ) (WordBoundaryPreBialgebra.letter u v)))
        rw [hκ'_letter, WordBoundaryPreBialgebra.comul_letter,
          WordBoundaryPreBialgebra.comul_letter, map_sum, map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [TensorProduct.congr_tmul, TensorProduct.comm_tmul]
        change WordBoundaryPreBialgebra.letter v w ⊗ₜ[ℂ] WordBoundaryPreBialgebra.letter w u =
          κ' (WordBoundaryPreBialgebra.letter w v) ⊗ₜ[ℂ]
            κ' (WordBoundaryPreBialgebra.letter u w)
        rw [hκ'_letter, hκ'_letter]
      | zero => simp
      | add _ _ _ _ hY hZ => simp only [map_add, hY, hZ]
      | smul _ _ _ hY => simp only [map_smulₛₗ, RingHom.id_apply, hY] }

/-! ### Unblocked length-1 dual weak-Hopf representation -/

section UnblockedRepresentation

variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε_l : ∀ u v : α, (∑ w : α, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v}
variable {hε_r : ∀ u v : α, (∑ w : α, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v}
variable (σ : PreBialgebraBoundaryStar (Fus.WordBoundaryPreBialgebra ε hε_l hε_r))

/-- The `ℂ`-linear boundary map `X ↦ (σ X)ᴴ` on `Fus.WordBoundaryPreBialgebra`. -/
def wordBoundaryAntipodeLike :
    Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ]
      Fus.WordBoundaryPreBialgebra ε hε_l hε_r where
  toFun X := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦
    (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ
  map_add' _ _ := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_add, AlgEquiv.apply_symm_apply, Pi.add_apply, Matrix.conjTranspose_add]
  map_smul' _ _ := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun _ ↦ by
    simp only [map_smulₛₗ, AlgEquiv.apply_symm_apply, Pi.smul_apply,
      Matrix.conjTranspose_smul, RingHom.id_apply, starRingEnd_apply, star_star]

@[simp] theorem wordBoundaryAntipodeLike_apply
    (X : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) (c : Fin r) :
    WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
        (Fus.wordBoundaryAntipodeLike σ X) c =
      (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv (σ.equiv X) c)ᴴ := rfl

/-- Unblocked length-1 physical representation `f ↦ (i, k ↦ f (T_c^{ik})_c)` on
`PreBialgebraDual σ`, whenever `T` satisfies the length-1 coproduct and counit
identities inside `Fus.BoundarySpace`.
Source: arXiv:2204.05940v1, Section 4, lines 1419--1421 and 2003--2006. -/
def wordDualPhysAlgHom {d : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0) :
    PreBialgebraDual σ →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  let eB := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
    (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  AlgHom.ofLinearMap
    { toFun := fun f ↦ Matrix.of fun i k ↦ f.toConv (eB.symm fun c ↦ T c (i, k))
      map_add' := fun _ _ ↦ by ext i k; simp
      map_smul' := fun _ _ ↦ by ext i k; simp }
    (by
      ext i k
      change ε (fun c ↦ T c (i, k)) = (1 : Matrix (Fin d) (Fin d) ℂ) i k
      rw [hε₁ i k, Matrix.one_apply])
    (fun f g ↦ by
      ext i k
      have hc : Coalgebra.comul (R := ℂ) (eB.symm fun c ↦ T c (i, k)) =
          ∑ j : Fin d,
            (eB.symm fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (eB.symm fun c ↦ T c (j, k)) :=
        hComul₁ i k
      change LinearMap.mul' ℂ ℂ
        (TensorProduct.map f.toConv.ofConv g.toConv.ofConv
          (Coalgebra.comul (R := ℂ) (eB.symm fun c ↦ T c (i, k)))) =
        ∑ j : Fin d,
          f.toConv (eB.symm fun c ↦ T c (i, j)) * g.toConv (eB.symm fun c ↦ T c (j, k))
      rw [hc, map_sum, map_sum]
      simp)

@[simp] theorem wordDualPhysAlgHom_apply {d : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)
    (f : PreBialgebraDual σ) (i k : Fin d) :
    Fus.wordDualPhysAlgHom σ T hComul₁ hε₁ f i k =
      f.toConv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) :=
  rfl

/-- If `σ` swaps the unblocked length-1 letters, `wordDualPhysAlgHom` is a star
homomorphism. -/
theorem wordDualPhysAlgHom_star {d : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (f : PreBialgebraDual σ) :
    Fus.wordDualPhysAlgHom σ T hComul₁ hε₁ (star f) =
      (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁ f)ᴴ := by
  ext i k
  rw [wordDualPhysAlgHom_apply, PreBialgebraDual.star_apply, hσ₁ i k,
    Matrix.conjTranspose_apply, wordDualPhysAlgHom_apply]

/-- Block-diagonal algebra embedding of `Fus.BoundarySpace` into `D × D` matrices along `e`. -/
def wordBoundaryBlockAlgHom {D : ℕ} (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Fus.BoundarySpace →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.comp
    { toRingHom := Matrix.blockDiagonal'RingHom (fun c ↦ Fin (Fus.bondDim c)) ℂ
      commutes' := fun z ↦ by
        change Matrix.blockDiagonal' (algebraMap ℂ Fus.BoundarySpace z) = _
        simp [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal'_smul] }

/-- Faithful dual representation of `PreBialgebraDual σ` on `Fin D` along any
bond bijection `e`. Source: arXiv:2204.05940v1, Proposition 5.4. -/
def wordDualVirtAlgHomOfEquiv {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    WithConv (PreBialgebraDual σ →ₗ[ℂ] ℂ) →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  ((Fus.wordBoundaryBlockAlgHom e).comp
    WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.toAlgHom).comp
      (PreBialgebraDual.evalAlgEquiv σ).symm.toAlgHom

theorem wordDualVirtAlgHomOfEquiv_injective {D : ℕ}
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    Function.Injective (Fus.wordDualVirtAlgHomOfEquiv σ e) :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).injective.comp
    (Matrix.blockDiagonal'_injective.comp (PreBialgebraDual.evalAlgEquiv σ).symm.injective)

/-- Evaluating `wordDualVirtAlgHomOfEquiv` on the physical coefficients of
`wordDualPhysAlgHom` recovers the exact unblocked reindexed block diagonal of `T`. -/
theorem ofDualRepresentation_wordDualPhysAlgHom_wordDualVirtAlgHomOfEquiv {d D : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D) :
    ofDualRepresentation (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap
        (Fus.wordDualVirtAlgHomOfEquiv σ e) =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ T c ik) := by
  funext ⟨i, k⟩
  let eB := WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
    (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  have hdc :
      dualCoefficient (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap i k =
        PreBialgebraDual.evalAlgEquiv σ (eB.symm fun c ↦ T c (i, k)) :=
    WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  change Fus.wordBoundaryBlockAlgHom e
    (eB ((PreBialgebraDual.evalAlgEquiv σ).symm
      (dualCoefficient (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap i k))) = _
  rw [hdc, (PreBialgebraDual.evalAlgEquiv σ).symm_apply_apply]
  rfl

/-- Assemble an unblocked length-1 `WeakHopfRepresentation` on `PreBialgebraDual σ`
from a boundary integral `Ω` and endomorphism `S` verified on the spanning
word letters of `Fus`.
Source: arXiv:2203.12563v3, Appendix B, lines 2463--2466. -/
def toWeakHopfRepresentationOfWordBoundaryIntegral {d D : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (Ω : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ] ℂ)
    (S : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ]
      Fus.WordBoundaryPreBialgebra ε hε_l hε_r)
    (hΩ : ∀ u v : α,
      Ω (∑ w : α,
        WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u w *
          S (WordBoundaryPreBialgebra.letter w v)) = ε (Fus.letter u v)) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D where
  phys := (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁).toLinearMap
  phys_mul := map_mul (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁)
  phys_one := map_one (Fus.wordDualPhysAlgHom σ T hComul₁ hε₁)
  phys_star := Fus.wordDualPhysAlgHom_star σ T hComul₁ hε₁ hσ₁
  virt := Fus.wordDualVirtAlgHomOfEquiv σ e
  virt_injective := Fus.wordDualVirtAlgHomOfEquiv_injective σ e
  comul_mul := PreBialgebraDual.comul_mul σ
  comul_star := PreBialgebraDual.comul_star σ
  pullThrough := PreBialgebraDual.dualMapOfEnd σ S
  integral := ⟨WithConv.toConv Ω⟩
  mul'_map_comul_integral :=
    PreBialgebraDual.mul'_map_comul_eq_of_mul'_map_eq σ ⟨WithConv.toConv Ω⟩
      (PreBialgebraDual.dualMapOfEnd σ S) <|
      PreBialgebraDual.ext <| LinearMap.congr_fun <|
        LinearMap.ext_on_range WordBoundaryPreBialgebra.span_letter_eq_top fun ⟨u, v⟩ ↦ by
          change (LinearMap.mul' ℂ (PreBialgebraDual σ)
            (TensorProduct.map LinearMap.id (PreBialgebraDual.dualMapOfEnd σ S)
              (Coalgebra.comul (⟨WithConv.toConv Ω⟩ : PreBialgebraDual σ)))).toConv
                (WordBoundaryPreBialgebra.letter u v) =
            Coalgebra.counit (R := ℂ)
              (WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v)
          rw [PreBialgebraDual.mul'_map_dualMapOfEnd_apply,
            WordBoundaryPreBialgebra.counit_apply,
            WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
            WordBoundaryPreBialgebra.comul_letter, map_sum, map_sum]
          simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply] using
            hΩ u v

/-- Assemble an unblocked length-1 `WeakHopfRepresentation` using the unit-block
trace integral `Ω(X) = tr(X e₀)` and `S(X) = (σ X)ᴴ`, whenever block `e₀`
satisfies `tr (∑ w, T_{e₀}^{uw} (T_{e₀}^{vw})ᴴ) = ε (Fus.letter u v)` on the
spanning word alphabet `α`.
Source: arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466. -/
def toWeakHopfRepresentationOfWordUnitBlock {d D : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (hσ_word : ∀ u v : α,
      σ.equiv (WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
        WordBoundaryPreBialgebra.letter v u)
    (e₀ : Fin r)
    (hRowWord : ∀ u v : α,
      (∑ w : α, Fus.tensor e₀ (u, w) * (Fus.tensor e₀ (v, w))ᴴ).trace =
        ε (Fus.letter u v)) :
    WeakHopfRepresentation (PreBialgebraDual σ) d D :=
  let Ω : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv X e₀).trace
      map_add' := fun _ _ ↦ by simp [Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
  Fus.toWeakHopfRepresentationOfWordBoundaryIntegral σ T hComul₁ hε₁ e hσ₁ Ω
    (Fus.wordBoundaryAntipodeLike σ) fun u v ↦ by
      have hsum :
          WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
              (∑ w : α,
                WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u w *
                  Fus.wordBoundaryAntipodeLike σ (WordBoundaryPreBialgebra.letter w v)) e₀ =
            ∑ w : α, Fus.tensor e₀ (u, w) * (Fus.tensor e₀ (v, w))ᴴ := by
        rw [map_sum]
        simp only [Finset.sum_apply, map_mul, Pi.mul_apply,
          WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
          wordBoundaryAntipodeLike_apply, hσ_word, letter]
      change (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv
        (∑ w : α,
          WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u w *
            Fus.wordBoundaryAntipodeLike σ (WordBoundaryPreBialgebra.letter w v)) e₀).trace = _
      rw [hsum]
      exact hRowWord u v

/-- The operator tensor of `toWeakHopfRepresentationOfWordUnitBlock` is the exact
unblocked `e`-reindexed block diagonal of `T`. -/
theorem toWeakHopfRepresentationOfWordUnitBlock_tensor {d D : ℕ}
    (T : ∀ c : Fin r, MPOTensor d (Fus.bondDim c))
    (hComul₁ : ∀ i k : Fin d,
      Fus.comul (fun c ↦ T c (i, k)) =
        ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)))
    (hε₁ : ∀ i k : Fin d, ε (fun c ↦ T c (i, k)) = if i = k then 1 else 0)
    (e : ((c : Fin r) × Fin (Fus.bondDim c)) ≃ Fin D)
    (hσ₁ : ∀ i k : Fin d,
      σ.equiv (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
        WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i))
    (hσ_word : ∀ u v : α,
      σ.equiv (WordBoundaryPreBialgebra.letter (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) =
        WordBoundaryPreBialgebra.letter v u)
    (e₀ : Fin r)
    (hRowWord : ∀ u v : α,
      (∑ w : α, Fus.tensor e₀ (u, w) * (Fus.tensor e₀ (v, w))ᴴ).trace =
        ε (Fus.letter u v)) :
    (Fus.toWeakHopfRepresentationOfWordUnitBlock σ T hComul₁ hε₁ e hσ₁ hσ_word e₀
        hRowWord).tensor =
      fun ik ↦ Matrix.reindex e e (Matrix.blockDiagonal' fun c ↦ T c ik) :=
  Fus.ofDualRepresentation_wordDualPhysAlgHom_wordDualVirtAlgHomOfEquiv σ T hComul₁ hε₁ e

end UnblockedRepresentation

end WordBoundaryPreBialgebraSection

/-! ### Complete zipper fusion family and boundary star from length-`L` spanning -/

section OfWordSpan

variable {r d L : ℕ} {D : Fin r → ℕ}
variable {T : ∀ c : Fin r, MPOTensor d (D c)} {N : Fin r → Fin r → Fin r → ℕ}

private theorem isInjective_blockOp_of_wordTupleSpanTop
    (hSpan : MPSTensor.WordTupleSpanTop T L) (c : Fin r) :
    Kraus.IsInjective ((T c).blockOp L) := by
  classical
  unfold Kraus.IsInjective
  apply top_unique
  intro X _
  let Xc : ∀ b : Fin r, Matrix (Fin (D b)) (Fin (D b)) ℂ :=
    fun b ↦ if h : b = c then h ▸ X else 0
  have hXc : Xc ∈ Submodule.span ℂ (Set.range (MPSTensor.wordTuple T L)) := by
    rw [hSpan]; exact Submodule.mem_top
  have hcomp : Xc c ∈ Submodule.span ℂ (Set.range ((T c).blockOp L)) :=
    Submodule.span_induction
      (p := fun Y _ ↦ Y c ∈ Submodule.span ℂ (Set.range ((T c).blockOp L)))
      (fun _ hY ↦ by
        obtain ⟨w, rfl⟩ := hY
        exact Submodule.subset_span ⟨(fun t ↦ (w t).1, fun t ↦ (w t).2), rfl⟩)
      (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun a _ _ h₁ ↦ Submodule.smul_mem _ a h₁)
      hXc
  simpa [Xc] using hcomp

private theorem exists_blockOp_leftInverse_of_wordTupleSpanTop
    (hSpan : MPSTensor.WordTupleSpanTop T L) :
    ∃ K : Matrix ((c : Fin r) × (Fin (D c) × Fin (D c)))
        ((Fin L → Fin d) × (Fin L → Fin d)) ℂ,
      ∀ (c b : Fin r) (x y : Fin (D c)) (x' y' : Fin (D b)),
        (∑ u : Fin L → Fin d, ∑ v : Fin L → Fin d,
            K ⟨c, x, y⟩ (u, v) * (T b).blockOp L (u, v) x' y') =
          if h : c = b then
            if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
          else 0 := by
  classical
  let target (c : Fin r) (x y : Fin (D c)) :
      ∀ b : Fin r, Matrix (Fin (D b)) (Fin (D b)) ℂ :=
    fun b x' y' ↦
      if h : c = b then
        if _ : h ▸ x = x' then if _ : h ▸ y = y' then 1 else 0 else 0
      else 0
  have hcoeff (c : Fin r) (x y : Fin (D c)) :
      ∃ coeff : (Fin L → Fin d × Fin d) → ℂ,
        ∑ w, coeff w • MPSTensor.wordTuple T L w = target c x y :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hSpan ▸ Submodule.mem_top)
  choose coeff hcoeff_eq using hcoeff
  let e := (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ ↦ Fin d) (fun _ ↦ Fin d)).symm
  refine ⟨fun z uv ↦ coeff z.1 z.2.1 z.2.2 (e uv), fun c b x y x' y' ↦ ?_⟩
  have hprod :
      (∑ u : Fin L → Fin d, ∑ v : Fin L → Fin d,
          coeff c x y (e (u, v)) * (T b).blockOp L (u, v) x' y') =
        ∑ uv : (Fin L → Fin d) × (Fin L → Fin d),
          coeff c x y (e uv) * (T b).blockOp L uv x' y' :=
    (Fintype.sum_prod_type
      (fun uv : (Fin L → Fin d) × (Fin L → Fin d) ↦
        coeff c x y (e uv) * (T b).blockOp L uv x' y')).symm
  change (∑ u : Fin L → Fin d, ∑ v : Fin L → Fin d,
      coeff c x y (e (u, v)) * (T b).blockOp L (u, v) x' y') = _
  rw [hprod]
  have hsum :
      (∑ uv : (Fin L → Fin d) × (Fin L → Fin d),
          coeff c x y (e uv) * (T b).blockOp L uv x' y') =
        ∑ w : Fin L → Fin d × Fin d,
          coeff c x y w * MPSTensor.wordTuple T L w b x' y' :=
    Equiv.sum_comp e (fun w ↦ coeff c x y w * MPSTensor.wordTuple T L w b x' y')
  rw [hsum]
  have hentry := congrArg (fun M ↦ M b x' y') (hcoeff_eq c x y)
  simpa [target, Matrix.sum_apply, Matrix.smul_apply] using hentry

/-- Construct the `L`-blocked `CompleteZipperFusionFamily` on `Fin L → Fin d` from
exact length-1 biorthogonal fusion maps `(V, W)` and simultaneous length-`L`
word spanning (`WordTupleSpanTop T L`).
Source: GLM23 Appendix A; arXiv:1511.08090, lines 181--200 and 269--277. -/
@[reducible] def ofWordSpan (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.1)
        (fun q ↦ V a b q.1 q.2) (fun q ↦ W a b q.1 q.2))
    (hSpan : MPSTensor.WordTupleSpanTop T L) :
    CompleteZipperFusionFamily (Fin r) (Fin L → Fin d) :=
  CompleteZipperFusionFamily.ofBiorthogonal hD
    (isInjective_blockOp_of_wordTupleSpanTop hSpan) V W
    (fun a b ↦ (hVW a b).ofWords
      (fun I : (Fin L → Fin d) × (Fin L → Fin d) ↦ List.ofFn fun t ↦ (I.1 t, I.2 t))
      (fun _ ↦ mt List.ofFn_eq_nil_iff.1 hL.ne')
      (fun I ↦ by rw [← blockOp_mulTensor]; rfl)
      (fun _ _ ↦ rfl))
    (exists_blockOp_leftInverse_of_wordTupleSpanTop hSpan).choose
    (exists_blockOp_leftInverse_of_wordTupleSpanTop hSpan).choose_spec

/-- The fusion coproduct of `ofWordSpan` still obeys the unblocked length-1
letter formula `Δ((T_c^{ik})_c) = ∑_j (T_c^{ij})_c ⊗ (T_c^{jk})_c`. -/
theorem ofWordSpan_comul_singleLetter (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.1)
        (fun q ↦ V a b q.1 q.2) (fun q ↦ W a b q.1 q.2))
    (hSpan : MPSTensor.WordTupleSpanTop T L) (i k : Fin d) :
    (ofWordSpan hL hD V W hVW hSpan).comul (fun c ↦ T c (i, k)) =
      ∑ j : Fin d, (fun c ↦ T c (i, j)) ⊗ₜ[ℂ] (fun c ↦ T c (j, k)) := by
  let Fus := ofWordSpan hL hD V W hVW hSpan
  apply Fus.tensorPairEquiv.injective
  funext a b
  rw [tensorPairEquiv_comul, map_sum]
  simp only [Finset.sum_apply, tensorPairEquiv_tmul]
  exact (pairLetter_eq_biorthogonalSynthesis_mul (hVW a b) i k).symm

private def wordBoundaryGaugeSemilinear {D : Fin r → ℕ}
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ) :
    (∀ c : Fin r, Matrix (Fin (D c)) (Fin (D c)) ℂ) →ₛₗ[starRingEnd ℂ]
      (∀ c : Fin r, Matrix (Fin (D c)) (Fin (D c)) ℂ) where
  toFun X c :=
    (G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) * (H c).map (starRingEnd ℂ)
  map_add' _ _ := by funext c; simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    funext c; ext x y
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem wordBoundaryGaugeSemilinear_mul {D : Fin r → ℕ}
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (X Y : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D c)) ℂ) :
    wordBoundaryGaugeSemilinear dual G H (X * Y) =
      wordBoundaryGaugeSemilinear dual G H X * wordBoundaryGaugeSemilinear dual G H Y := by
  funext c
  change (G c).map (starRingEnd ℂ) * (X (dual c) * Y (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ) =
    ((G c).map (starRingEnd ℂ) * (X (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ)) *
    ((G c).map (starRingEnd ℂ) * (Y (dual c)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ))
  have hHG' : (H c).map (starRingEnd ℂ) * (G c).map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hHG c, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((H c).map (starRingEnd ℂ)), hHG', Matrix.one_mul]

private theorem wordBoundaryGaugeSemilinear_singleLetter
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)
    (i k : Fin d) :
    wordBoundaryGaugeSemilinear dual G H (fun c ↦ T c (i, k)) = fun c ↦ T c (k, i) := by
  funext c
  change (G c).map (starRingEnd ℂ) * (T (dual c) (i, k)).map (starRingEnd ℂ) *
      (H c).map (starRingEnd ℂ) = T c (k, i)
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← hAdj c i k]
  ext x y; simp [physicalAdjointTensor_apply]

private theorem wordBoundaryGaugeSemilinear_blockOp
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)
    {n : ℕ} (hn : 0 < n) (u v : Fin n → Fin d) :
    wordBoundaryGaugeSemilinear dual G H (fun c ↦ (T c).blockOp n (u, v)) =
      fun c ↦ (T c).blockOp n (v, u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero =>
    simpa [MPTensor.blockOp_one] using
      wordBoundaryGaugeSemilinear_singleLetter dual G H hAdj (u 0) (v 0)
  | succ m ih =>
    have hsplit : (fun c ↦ (T c).blockOp (m + 2) (u, v)) =
        (fun c ↦ T c (u 0, v 0)) *
          (fun c ↦ (T c).blockOp (m + 1) (u ∘ Fin.succ, v ∘ Fin.succ)) :=
      funext fun c ↦ MPTensor.blockOp_succ_apply (T c) (m + 1) u v
    have hsplit' : (fun c ↦ (T c).blockOp (m + 2) (v, u)) =
        (fun c ↦ T c (v 0, u 0)) *
          (fun c ↦ (T c).blockOp (m + 1) (v ∘ Fin.succ, u ∘ Fin.succ)) :=
      funext fun c ↦ MPTensor.blockOp_succ_apply (T c) (m + 1) v u
    rw [hsplit, hsplit', wordBoundaryGaugeSemilinear_mul dual G H hHG,
      wordBoundaryGaugeSemilinear_singleLetter dual G H hAdj (u 0) (v 0),
      ih (u ∘ Fin.succ) (v ∘ Fin.succ)]

/-- Construct a `PreBialgebraBoundaryStar` on `(ofWordSpan ...).WordBoundaryPreBialgebra`
from length-1 blockwise physical-adjoint gauge relations. -/
def boundaryStarOfWordGauge (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.1)
        (fun q ↦ V a b q.1 q.2) (fun q ↦ W a b q.1 q.2))
    (hSpan : MPSTensor.WordTupleSpanTop T L)
    (ε : (ofWordSpan hL hD V W hVW hSpan).BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : Fin L → Fin d,
      (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter u w) •
        (ofWordSpan hL hD V W hVW hSpan).letter w v) =
        (ofWordSpan hL hD V W hVW hSpan).letter u v)
    (hε_r : ∀ u v : Fin L → Fin d,
      (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter w v) •
        (ofWordSpan hL hD V W hVW hSpan).letter u w) =
        (ofWordSpan hL hD V W hVW hSpan).letter u v)
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c) :
    PreBialgebraBoundaryStar
      ((ofWordSpan hL hD V W hVW hSpan).WordBoundaryPreBialgebra ε hε_l hε_r) :=
  (ofWordSpan hL hD V W hVW hSpan).boundaryStarOfWordLetter ε hε_l hε_r
    (wordBoundaryGaugeSemilinear dual G H)
    (wordBoundaryGaugeSemilinear_mul dual G H hHG)
    (wordBoundaryGaugeSemilinear_blockOp dual G H hHG hAdj hL)

/-- `boundaryStarOfWordGauge` swaps unblocked length-1 letters. -/
theorem boundaryStarOfWordGauge_singleLetter (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.1)
        (fun q ↦ V a b q.1 q.2) (fun q ↦ W a b q.1 q.2))
    (hSpan : MPSTensor.WordTupleSpanTop T L)
    (ε : (ofWordSpan hL hD V W hVW hSpan).BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : Fin L → Fin d,
      (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter u w) •
        (ofWordSpan hL hD V W hVW hSpan).letter w v) =
        (ofWordSpan hL hD V W hVW hSpan).letter u v)
    (hε_r : ∀ u v : Fin L → Fin d,
      (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter w v) •
        (ofWordSpan hL hD V W hVW hSpan).letter u w) =
        (ofWordSpan hL hD V W hVW hSpan).letter u v)
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)
    (i k : Fin d) :
    (boundaryStarOfWordGauge hL hD V W hVW hSpan ε hε_l hε_r dual G H hHG hAdj).equiv
        (WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (i, k)) =
      WordBoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun c ↦ T c (k, i) :=
  wordBoundaryGaugeSemilinear_singleLetter dual G H hAdj i k

/-- `boundaryStarOfWordGauge` swaps tagged length-`L` letters. -/
theorem boundaryStarOfWordGauge_wordLetter (hL : 0 < L) (hD : ∀ c, 0 < D c)
    (V : ∀ a b c, Fin (N a b c) → Matrix (Fin (D c)) (Fin (D a * D b)) ℂ)
    (W : ∀ a b c, Fin (N a b c) → Matrix (Fin (D a * D b)) (Fin (D c)) ℂ)
    (hVW : ∀ a b,
      MPSTensor.IsBiorthogonalDecomposition (mulTensor (T a) (T b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.1)
        (fun q ↦ V a b q.1 q.2) (fun q ↦ W a b q.1 q.2))
    (hSpan : MPSTensor.WordTupleSpanTop T L)
    (ε : (ofWordSpan hL hD V W hVW hSpan).BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v : Fin L → Fin d,
      (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter u w) •
        (ofWordSpan hL hD V W hVW hSpan).letter w v) =
        (ofWordSpan hL hD V W hVW hSpan).letter u v)
    (hε_r : ∀ u v : Fin L → Fin d,
      (∑ w, ε ((ofWordSpan hL hD V W hVW hSpan).letter w v) •
        (ofWordSpan hL hD V W hVW hSpan).letter u w) =
        (ofWordSpan hL hD V W hVW hSpan).letter u v)
    (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (D c)) (Fin (D (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (D (dual c))) (Fin (D c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (T c) (i, k) = G c * T (dual c) (i, k) * H c)
    (u v : Fin L → Fin d) :
    (boundaryStarOfWordGauge hL hD V W hVW hSpan ε hε_l hε_r dual G H hHG hAdj).equiv
        (WordBoundaryPreBialgebra.letter u v) =
      WordBoundaryPreBialgebra.letter v u :=
  wordBoundaryGaugeSemilinear_blockOp dual G H hHG hAdj hL u v

end OfWordSpan

end CompleteZipperFusionFamily

end MPOTensor
