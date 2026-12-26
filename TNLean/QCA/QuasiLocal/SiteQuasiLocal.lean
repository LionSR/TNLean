/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import QICLean.Analysis.Norm.CStarCompletion
public import TNLean.QCA.LocalAlgebra.SiteLocalAlgebra
public import QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# Algebraic local and quasi-local C⋆-algebras for general spin systems

For a site type `V` with site-dependent finite on-site alphabets `X : V → Type*`, this file
constructs the algebraic local observable algebra `SpinSystem.AlgebraicLocalAlgebra X` as the
direct limit of `SpinSystem.LocalAlgebra X Λ`, equips it with the unique C⋆ operator norm induced
from finite regions, and forms the completed quasi-local C⋆-algebra
`SpinSystem.QuasiLocalAlgebra X`.

It also provides disjoint-support commutation, bipartite matrix embeddings into the quasi-local
algebra, norm-preserving completion lifters, and sitewise alphabet relabeling equivalences.

## Main definitions

* `SpinSystem.AlgebraicLocalAlgebra`, `SpinSystem.localObservable`, `SpinSystem.SupportedIn`,
  `SpinSystem.algebraicLocalAlgebraLift` — the algebraic direct limit and its universal property.
* `SpinSystem.algebraicLocalOperatorNorm` and the normed C⋆-ring instances on
  `SpinSystem.AlgebraicLocalAlgebra`.
* `SpinSystem.QuasiLocalAlgebra`, `SpinSystem.algebraicToQuasiLocal`,
  `SpinSystem.quasiLocalObservable`, `SpinSystem.QuasiLocalSupportedIn`,
  `SpinSystem.matrixToQuasiLocalObservable`, `SpinSystem.bipartiteMatrixToQuasiLocalObservable`.
* `SpinSystem.completionEquivOfNormPreserving`, `SpinSystem.quasiLocalEquivOfLocal`,
  `SpinSystem.quasiLocalEquivOfFibers`, `SpinSystem.relabelQuasiLocalEquiv`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2300.
* Schumacher--Werner, quant-ph/0405174, Definition 1.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Sections 5.2 and 7.2.
-/

@[expose] public section

open scoped ComplexOrder Kronecker

namespace SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-! ### Algebraic local direct limit -/

section DirectLimit

variable {V : Type*} [DecidableEq V]

/-- Transition map in the directed system of finite-region local observable algebras. -/
noncomputable abbrev localAlgebraMap (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (Λ Γ : Finset V) (h : Λ ⊆ Γ) : LocalAlgebra X Λ →⋆ₐ[ℂ] LocalAlgebra X Γ :=
  localInclusion h

/-- The finite-region local algebras and their canonical inclusions form a directed system. -/
instance instDirectedSystemLocalAlgebra (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] :
    DirectedSystem (LocalAlgebra X) (localAlgebraMap X · · ·) where
  map_self {Λ} A := ManyBody.subregionPlace_self (X := X) (R := Λ) A
  map_map {_} {_} {_} hΛΓ hΓΔ A := ManyBody.subregionPlace_subregionPlace (X := X) hΛΓ hΓΔ A

/-- The algebraic local observable algebra `DirectLimit (LocalAlgebra X) (localAlgebraMap X)`. -/
abbrev AlgebraicLocalAlgebra (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] :=
  DirectLimit (LocalAlgebra X) (localAlgebraMap X)

/-! The ring, star and `ℂ`-algebra structures of the direct limit are recorded once under short
names, so that later statements do not carry the directed system inside every instance. -/

section Instances

variable (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

noncomputable instance instRingAlgebraicLocalAlgebra : Ring (AlgebraicLocalAlgebra X) :=
  DirectLimit.instRingOfRingHomClass

noncomputable instance instSemiringAlgebraicLocalAlgebra : Semiring (AlgebraicLocalAlgebra X) :=
  (instRingAlgebraicLocalAlgebra X).toSemiring

noncomputable instance instAlgebraAlgebraicLocalAlgebra : Algebra ℂ (AlgebraicLocalAlgebra X) :=
  inferInstance

noncomputable instance instStarRingAlgebraicLocalAlgebra : StarRing (AlgebraicLocalAlgebra X) :=
  inferInstance

instance instStarModuleAlgebraicLocalAlgebra : StarModule ℂ (AlgebraicLocalAlgebra X) :=
  inferInstance

noncomputable instance instNonUnitalNonAssocSemiringAlgebraicLocalAlgebra :
    NonUnitalNonAssocSemiring (AlgebraicLocalAlgebra X) :=
  (instSemiringAlgebraicLocalAlgebra X).toNonUnitalSemiring.toNonUnitalNonAssocSemiring

noncomputable instance instAddCommMonoidAlgebraicLocalAlgebra :
    AddCommMonoid (AlgebraicLocalAlgebra X) :=
  (instNonUnitalNonAssocSemiringAlgebraicLocalAlgebra X).toAddCommMonoid

noncomputable instance instModuleAlgebraicLocalAlgebra : Module ℂ (AlgebraicLocalAlgebra X) :=
  (instAlgebraAlgebraicLocalAlgebra X).toModule

noncomputable instance instAddAlgebraicLocalAlgebra : Add (AlgebraicLocalAlgebra X) :=
  (instNonUnitalNonAssocSemiringAlgebraicLocalAlgebra X).toAdd

noncomputable instance instMulAlgebraicLocalAlgebra : Mul (AlgebraicLocalAlgebra X) :=
  (instNonUnitalNonAssocSemiringAlgebraicLocalAlgebra X).toMul

noncomputable instance instSMulAlgebraicLocalAlgebra : SMul ℂ (AlgebraicLocalAlgebra X) :=
  (instAlgebraAlgebraicLocalAlgebra X).toSMul

noncomputable instance instStarAlgebraicLocalAlgebra : Star (AlgebraicLocalAlgebra X) :=
  (instStarRingAlgebraicLocalAlgebra X).toStar

end Instances

/-- The canonical inclusion of a finite-region local algebra into `AlgebraicLocalAlgebra X`. -/
noncomputable def localObservable (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (Λ : Finset V) : LocalAlgebra X Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra X where
  __ := DirectLimit.Algebra.of (LocalAlgebra X) (localAlgebraMap X) Λ
  map_star' A := (DirectLimit.star_def Λ A).symm

/-- Canonical inclusions agree after enlarging the finite region. -/
@[simp]
lemma localObservable_localInclusion (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Λ Γ : Finset V} (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ) :
    localObservable X Γ (localInclusion h A) = localObservable X Λ A :=
  DirectLimit.Algebra.of_f h A

/-- Every finite-region inclusion into `AlgebraicLocalAlgebra X` is injective. -/
theorem localObservable_injective (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (Λ : Finset V) :
    Function.Injective (localObservable X Λ) :=
  DirectLimit.mk_injective (f := localAlgebraMap X) (fun _ _ h ↦ localInclusion_injective h) Λ

/-- Reindexing a finite-region observable to two equal target regions yields the same element of
`AlgebraicLocalAlgebra X` whenever the inverse configuration equivalences agree. -/
lemma localObservable_reindex_eq {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Λ U W : Finset V} (h : U = W)
    (e₁ : ManyBody.RegionConfig X Λ ≃ ManyBody.RegionConfig X U)
    (e₂ : ManyBody.RegionConfig X Λ ≃ ManyBody.RegionConfig X W)
    (he : ∀ (x : ManyBody.RegionConfig X W) (i : {v // v ∈ Λ}),
      e₁.symm (restrictConfig h.le x) i = e₂.symm x i) (A : LocalAlgebra X Λ) :
    localObservable X U (CStarMatrix.reindexₐ ℂ ℂ e₁ A) =
      localObservable X W (CStarMatrix.reindexₐ ℂ ℂ e₂ A) := by
  rw [← localObservable_localInclusion X h.le]
  congr 1
  apply CStarMatrix.ext
  intro x y
  change CStarMatrix.ofMatrix.symm (localInclusion h.le (CStarMatrix.reindexₐ ℂ ℂ e₁ A)) x y =
    CStarMatrix.ofMatrix.symm (CStarMatrix.reindexₐ ℂ ℂ e₂ A) x y
  rw [localInclusion_apply, ite_eq_left fun w hw ↦ absurd (h.ge w.property) hw]
  exact congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext (he x)) (funext (he y))

section UniversalProperty

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {B : Type*} [Semiring B] [Star B] [Algebra ℂ B]

/-- Universal star-algebra homomorphism out of `AlgebraicLocalAlgebra X`. -/
noncomputable def algebraicLocalAlgebraLift
    (g : (Λ : Finset V) → LocalAlgebra X Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset V) (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ),
      g Γ (localInclusion h A) = g Λ A) :
    AlgebraicLocalAlgebra X →⋆ₐ[ℂ] B where
  __ := DirectLimit.Algebra.lift (LocalAlgebra X) (localAlgebraMap X) B
    (fun Λ ↦ (g Λ).toAlgHom) hg
  map_star' := DirectLimit.lift_star g fun _ _ h A ↦ (hg _ _ h A).symm

@[simp]
lemma algebraicLocalAlgebraLift_localObservable
    (g : (Λ : Finset V) → LocalAlgebra X Λ →⋆ₐ[ℂ] B)
    (hg : ∀ (Λ Γ : Finset V) (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ),
      g Γ (localInclusion h A) = g Λ A)
    (Λ : Finset V) (A : LocalAlgebra X Λ) :
    algebraicLocalAlgebraLift g hg (localObservable X Λ A) = g Λ A :=
  rfl

@[ext]
lemma algebraicLocalAlgebra_starAlgHom_ext {f g : AlgebraicLocalAlgebra X →⋆ₐ[ℂ] B}
    (h : ∀ Λ, f.comp (localObservable X Λ) = g.comp (localObservable X Λ)) : f = g := by
  ext x
  induction x using DirectLimit.induction with
  | _ Λ A => exact DFunLike.congr_fun (h Λ) A

end UniversalProperty

/-- An algebraic local observable is supported in `Λ` if it has a representative in `Λ`. -/
def SupportedIn {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (A : AlgebraicLocalAlgebra X) (Λ : Finset V) : Prop :=
  ∃ a : LocalAlgebra X Λ, localObservable X Λ a = A

namespace SupportedIn

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {A B : AlgebraicLocalAlgebra X} {Λ Γ : Finset V}

lemma mono (hA : SupportedIn A Λ) (hΛΓ : Λ ⊆ Γ) : SupportedIn A Γ := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨localInclusion hΛΓ a, localObservable_localInclusion X hΛΓ a⟩

lemma union_left (hA : SupportedIn A Λ) : SupportedIn A (Λ ∪ Γ) :=
  hA.mono Finset.subset_union_left

lemma union_right (hA : SupportedIn A Γ) : SupportedIn A (Λ ∪ Γ) :=
  hA.mono Finset.subset_union_right

lemma add (hA : SupportedIn A Λ) (hB : SupportedIn B Γ) : SupportedIn (A + B) (Λ ∪ Γ) := by
  obtain ⟨a, ha⟩ := hA.union_left (Γ := Γ)
  obtain ⟨b, hb⟩ := hB.union_right (Λ := Λ)
  exact ⟨a + b, by rw [map_add, ha, hb]⟩

lemma mul (hA : SupportedIn A Λ) (hB : SupportedIn B Γ) : SupportedIn (A * B) (Λ ∪ Γ) := by
  obtain ⟨a, ha⟩ := hA.union_left (Γ := Γ)
  obtain ⟨b, hb⟩ := hB.union_right (Λ := Λ)
  exact ⟨a * b, by rw [map_mul, ha, hb]⟩

lemma star (hA : SupportedIn A Λ) : SupportedIn (star A) Λ := by
  obtain ⟨a, rfl⟩ := hA
  exact ⟨star a, map_star (localObservable X Λ) a⟩

lemma zero (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (Λ : Finset V) :
    SupportedIn (0 : AlgebraicLocalAlgebra X) Λ :=
  ⟨0, map_zero (localObservable X Λ)⟩

lemma one (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (Λ : Finset V) :
    SupportedIn (1 : AlgebraicLocalAlgebra X) Λ :=
  ⟨1, map_one (localObservable X Λ)⟩

end SupportedIn

lemma exists_supportedIn {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (A : AlgebraicLocalAlgebra X) : ∃ Λ : Finset V, SupportedIn A Λ := by
  obtain ⟨Λ, a, rfl⟩ := DirectLimit.exists_eq_mk (localAlgebraMap X) A
  exact ⟨Λ, a, rfl⟩

end DirectLimit

/-! ### Operator norm and C⋆-ring structure on `AlgebraicLocalAlgebra` -/

section LocalNorm

variable {V : Type*} [DecidableEq V]

/-- Operator norm on `AlgebraicLocalAlgebra X`, defined from any finite-region representative. -/
noncomputable def algebraicLocalOperatorNorm (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    AlgebraicLocalAlgebra X → ℝ :=
  DirectLimit.lift (localAlgebraMap X) (fun _ A ↦ ‖A‖)
    (fun _ _ h A ↦ (localInclusion_norm h A).symm)

@[simp]
lemma algebraicLocalOperatorNorm_localObservable (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (Λ : Finset V) (A : LocalAlgebra X Λ) :
    algebraicLocalOperatorNorm X (localObservable X Λ A) = ‖A‖ :=
  rfl

noncomputable instance instNormAlgebraicLocalAlgebra (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    Norm (AlgebraicLocalAlgebra X) where
  norm := algebraicLocalOperatorNorm X

@[simp]
lemma norm_localObservable (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (Λ : Finset V) (A : LocalAlgebra X Λ) :
    ‖localObservable X Λ A‖ = ‖A‖ :=
  rfl

noncomputable instance instNormedAddCommGroupAlgebraicLocalAlgebra (X : V → Type*)
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    NormedAddCommGroup (AlgebraicLocalAlgebra X) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ)
    { norm_nonneg A := A.induction _ fun _ A ↦ norm_nonneg (E := LocalAlgebra X _) A
      norm_smul c A := A.induction _ fun _ A ↦
        norm_smul (α := ℂ) (β := LocalAlgebra X _) c A
      norm_triangle A B := by
        induction A, B using DirectLimit.induction₂ with
        | _ _ A B => rw [DirectLimit.add_def]; exact norm_add_le (E := LocalAlgebra X _) A B
      norm_eq_zero_iff A := A.induction _ fun Λ A ↦ by
        change ‖A‖ = 0 ↔ localObservable X Λ A = 0
        refine ⟨fun h ↦ by rw [norm_eq_zero.mp h, map_zero], fun h ↦ ?_⟩
        rw [show ‖A‖ = ‖localObservable X Λ A‖ from rfl, h, ← map_zero (localObservable X Λ)]
        exact norm_zero (E := LocalAlgebra X Λ) }

noncomputable instance instNormedRingAlgebraicLocalAlgebra (X : V → Type*)
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    NormedRing (AlgebraicLocalAlgebra X) where
  toRing := instRingAlgebraicLocalAlgebra X
  dist_eq _ _ := rfl
  norm_mul_le A B := by
    induction A, B using DirectLimit.induction₂ with
    | _ _ A B => rw [DirectLimit.mul_def]; exact norm_mul_le (α := LocalAlgebra X _) A B

noncomputable instance instNormedAlgebraAlgebraicLocalAlgebra (X : V → Type*)
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    NormedAlgebra ℂ (AlgebraicLocalAlgebra X) where
  norm_smul_le c A := A.induction _ fun _ A ↦ by
    rw [DirectLimit.smul_def]
    exact (norm_smul (α := ℂ) (β := LocalAlgebra X _) c A).le

lemma norm_star_mul_self (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (A : AlgebraicLocalAlgebra X) :
    ‖star A * A‖ = ‖A‖ * ‖A‖ := by
  induction A using DirectLimit.induction with
  | _ Λ A =>
    rw [DirectLimit.star_def, DirectLimit.mul_def]
    exact CStarRing.norm_star_mul_self (x := A)

instance instCStarRingAlgebraicLocalAlgebra (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    CStarRing (AlgebraicLocalAlgebra X) where
  norm_mul_self_le A := (norm_star_mul_self X A).ge

lemma localObservable_isometry (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (Λ : Finset V) :
    Isometry (localObservable X Λ) :=
  AddMonoidHomClass.isometry_of_norm (localObservable X Λ) (norm_localObservable X Λ)

end LocalNorm

/-! ### Quasi-local C⋆-algebra completion and bipartite embeddings -/

section QuasiLocal

variable {V : Type*} [DecidableEq V]

/-- The quasi-local observable C⋆-algebra is the norm completion of `AlgebraicLocalAlgebra X`. -/
abbrev QuasiLocalAlgebra (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] :=
  UniformSpace.Completion (AlgebraicLocalAlgebra X)

/-! As for the direct limit, the C⋆-algebra structure of the completion is recorded once under
short names. -/

section Instances

variable (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

noncomputable instance instCStarAlgebraQuasiLocalAlgebra : CStarAlgebra (QuasiLocalAlgebra X) :=
  UniformSpace.Completion.instCStarAlgebra

noncomputable instance instRingQuasiLocalAlgebra : Ring (QuasiLocalAlgebra X) :=
  UniformSpace.Completion.ring

noncomputable instance instSemiringQuasiLocalAlgebra : Semiring (QuasiLocalAlgebra X) :=
  (instRingQuasiLocalAlgebra X).toSemiring

noncomputable instance instAlgebraQuasiLocalAlgebra : Algebra ℂ (QuasiLocalAlgebra X) :=
  UniformSpace.Completion.algebra (AlgebraicLocalAlgebra X) ℂ

noncomputable instance instStarRingQuasiLocalAlgebra : StarRing (QuasiLocalAlgebra X) :=
  UniformSpace.Completion.instStarRing

instance instStarModuleQuasiLocalAlgebra : StarModule ℂ (QuasiLocalAlgebra X) :=
  inferInstance

noncomputable instance instNonUnitalNonAssocSemiringQuasiLocalAlgebra :
    NonUnitalNonAssocSemiring (QuasiLocalAlgebra X) :=
  (instSemiringQuasiLocalAlgebra X).toNonUnitalSemiring.toNonUnitalNonAssocSemiring

noncomputable instance instAddCommMonoidQuasiLocalAlgebra : AddCommMonoid (QuasiLocalAlgebra X) :=
  (instNonUnitalNonAssocSemiringQuasiLocalAlgebra X).toAddCommMonoid

noncomputable instance instModuleQuasiLocalAlgebra : Module ℂ (QuasiLocalAlgebra X) :=
  (instAlgebraQuasiLocalAlgebra X).toModule

noncomputable instance instAddQuasiLocalAlgebra : Add (QuasiLocalAlgebra X) :=
  (instNonUnitalNonAssocSemiringQuasiLocalAlgebra X).toAdd

noncomputable instance instMulQuasiLocalAlgebra : Mul (QuasiLocalAlgebra X) :=
  (instNonUnitalNonAssocSemiringQuasiLocalAlgebra X).toMul

noncomputable instance instSMulQuasiLocalAlgebra : SMul ℂ (QuasiLocalAlgebra X) :=
  (instAlgebraQuasiLocalAlgebra X).toSMul

noncomputable instance instStarQuasiLocalAlgebra : Star (QuasiLocalAlgebra X) :=
  (instStarRingQuasiLocalAlgebra X).toStar

end Instances

/-- Dense canonical embedding `AlgebraicLocalAlgebra X →⋆ₐ[ℂ] QuasiLocalAlgebra X`. -/
noncomputable def algebraicToQuasiLocal (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    AlgebraicLocalAlgebra X →⋆ₐ[ℂ] QuasiLocalAlgebra X :=
  UniformSpace.Completion.toComplStarAlgHom

/-- Canonical embedding `LocalAlgebra X Λ →⋆ₐ[ℂ] QuasiLocalAlgebra X`. -/
noncomputable def quasiLocalObservable (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (Λ : Finset V) :
    LocalAlgebra X Λ →⋆ₐ[ℂ] QuasiLocalAlgebra X :=
  (algebraicToQuasiLocal X).comp (localObservable X Λ)

@[simp]
theorem norm_algebraicToQuasiLocal (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (A : AlgebraicLocalAlgebra X) :
    ‖algebraicToQuasiLocal X A‖ = ‖A‖ :=
  UniformSpace.Completion.norm_coe A

@[simp]
theorem norm_quasiLocalObservable (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (Λ : Finset V) (A : LocalAlgebra X Λ) :
    ‖quasiLocalObservable X Λ A‖ = ‖A‖ := by
  rw [quasiLocalObservable, StarAlgHom.comp_apply, norm_algebraicToQuasiLocal, norm_localObservable]

theorem quasiLocalObservable_isometry (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (Λ : Finset V) :
    Isometry (quasiLocalObservable X Λ) :=
  AddMonoidHomClass.isometry_of_norm (quasiLocalObservable X Λ) (norm_quasiLocalObservable X Λ)

theorem quasiLocalObservable_injective (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (Λ : Finset V) :
    Function.Injective (quasiLocalObservable X Λ) :=
  (quasiLocalObservable_isometry X Λ).injective

@[simp]
theorem quasiLocalObservable_localInclusion (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {Λ Γ : Finset V} (h : Λ ⊆ Γ)
    (A : LocalAlgebra X Λ) :
    quasiLocalObservable X Γ (localInclusion h A) = quasiLocalObservable X Λ A := by
  simp only [quasiLocalObservable, StarAlgHom.comp_apply, localObservable_localInclusion]

theorem range_quasiLocalObservable_mono (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] {Λ Γ : Finset V} (hΛΓ : Λ ⊆ Γ) :
    (quasiLocalObservable X Λ).range ≤ (quasiLocalObservable X Γ).range := by
  rintro _ ⟨A, rfl⟩
  exact ⟨localInclusion hΛΓ A, quasiLocalObservable_localInclusion X hΛΓ A⟩

theorem denseRange_algebraicToQuasiLocal (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    DenseRange (algebraicToQuasiLocal X) :=
  UniformSpace.Completion.denseRange_toComplStarAlgHom

theorem dense_iUnion_range_quasiLocalObservable (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] :
    Dense (⋃ Λ : Finset V, Set.range (quasiLocalObservable X Λ)) := by
  apply Dense.mono _ (denseRange_algebraicToQuasiLocal X)
  rintro x ⟨A, rfl⟩
  obtain ⟨Λ, a, ha⟩ := exists_supportedIn A
  rw [← ha]
  exact Set.mem_iUnion.2 ⟨Λ, ⟨a, rfl⟩⟩

/-- A quasi-local observable is supported in `Λ` when it lies in the range of
`quasiLocalObservable X Λ`. -/
def QuasiLocalSupportedIn {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] (x : QuasiLocalAlgebra X) (Λ : Finset V) : Prop :=
  x ∈ Set.range (quasiLocalObservable X Λ)

namespace QuasiLocalSupportedIn

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {x : QuasiLocalAlgebra X} {Λ Γ : Finset V}

lemma quasiLocalObservable (A : LocalAlgebra X Λ) :
    QuasiLocalSupportedIn (SpinSystem.quasiLocalObservable X Λ A) Λ :=
  ⟨A, rfl⟩

lemma iff_exists :
    QuasiLocalSupportedIn x Λ ↔
      ∃ A : LocalAlgebra X Λ, SpinSystem.quasiLocalObservable X Λ A = x :=
  Iff.rfl

lemma mono (hx : QuasiLocalSupportedIn x Λ) (hΛΓ : Λ ⊆ Γ) : QuasiLocalSupportedIn x Γ := by
  obtain ⟨A, rfl⟩ := hx
  exact ⟨localInclusion hΛΓ A, quasiLocalObservable_localInclusion X hΛΓ A⟩

end QuasiLocalSupportedIn

/-- Canonical star-algebra homomorphism from plain finite-region matrices into
`QuasiLocalAlgebra X`. -/
noncomputable def matrixToQuasiLocalObservable (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (Λ : Finset V) :
    Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra X :=
  (quasiLocalObservable X Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom

theorem matrixToQuasiLocalObservable_supportedIn (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] (Λ : Finset V)
    (a : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) :
    QuasiLocalSupportedIn (matrixToQuasiLocalObservable X Λ a) Λ :=
  QuasiLocalSupportedIn.quasiLocalObservable (CStarMatrix.ofMatrixStarAlgEquiv a)

section Bipartite

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {Λ Γ : Finset V}

/-- Canonical star-algebra embedding of ordered bipartite matrices on `Λ ∪ Γ` into
`QuasiLocalAlgebra X`. -/
noncomputable def bipartiteMatrixToQuasiLocalObservable (h : Disjoint Λ Γ) :
    Matrix (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ)
        (ManyBody.RegionConfig X Λ × ManyBody.RegionConfig X Γ) ℂ →⋆ₐ[ℂ]
      QuasiLocalAlgebra X :=
  (quasiLocalObservable X (Λ ∪ Γ)).comp (bipartiteLocalAlgebraEquiv h).symm.toStarAlgHom

theorem bipartiteMatrixToQuasiLocalObservable_injective (h : Disjoint Λ Γ) :
    Function.Injective (bipartiteMatrixToQuasiLocalObservable (X := X) h) :=
  (quasiLocalObservable_injective X (Λ ∪ Γ)).comp (bipartiteLocalAlgebraEquiv h).symm.injective

theorem bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed (h : Disjoint Λ Γ)
    (A : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable h (Matrix.leftKroneckerEmbed A) =
      matrixToQuasiLocalObservable X Λ A := by
  have hi := bipartiteLocalAlgebraEquiv_localInclusion_left h (CStarMatrix.ofMatrix A)
  change (bipartiteLocalAlgebraEquiv h) (localInclusion _ (CStarMatrix.ofMatrix A)) =
    Matrix.leftKroneckerEmbed A at hi
  change quasiLocalObservable X (Λ ∪ Γ)
    ((bipartiteLocalAlgebraEquiv h).symm (Matrix.leftKroneckerEmbed A)) = _
  rw [← hi, StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion]
  rfl

theorem bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed (h : Disjoint Λ Γ)
    (B : Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable h (Matrix.rightKroneckerEmbed B) =
      matrixToQuasiLocalObservable X Γ B := by
  have hi := bipartiteLocalAlgebraEquiv_localInclusion_right h (CStarMatrix.ofMatrix B)
  change (bipartiteLocalAlgebraEquiv h) (localInclusion _ (CStarMatrix.ofMatrix B)) =
    Matrix.rightKroneckerEmbed B at hi
  change quasiLocalObservable X (Λ ∪ Γ)
    ((bipartiteLocalAlgebraEquiv h).symm (Matrix.rightKroneckerEmbed B)) = _
  rw [← hi, StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion]
  rfl

theorem bipartiteMatrixToQuasiLocalObservable_kronecker (h : Disjoint Λ Γ)
    (A : Matrix (ManyBody.RegionConfig X Λ) (ManyBody.RegionConfig X Λ) ℂ)
    (B : Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable h (A ⊗ₖ B) =
      matrixToQuasiLocalObservable X Λ A * matrixToQuasiLocalObservable X Γ B := by
  have hprod : A ⊗ₖ B = Matrix.leftKroneckerEmbed A * Matrix.rightKroneckerEmbed B := by
    simp only [Matrix.leftKroneckerEmbed_apply, Matrix.rightKroneckerEmbed_apply,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hprod, map_mul, bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed,
    bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed]

theorem map_range_leftKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable (h : Disjoint Λ Γ) :
    (Matrix.leftKroneckerEmbed
        (m := ManyBody.RegionConfig X Λ) (n := ManyBody.RegionConfig X Γ)).range.map
      (bipartiteMatrixToQuasiLocalObservable h) = (quasiLocalObservable X Λ).range := by
  ext z
  constructor
  · rintro ⟨M, ⟨A, rfl⟩, rfl⟩
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv A,
      (bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed h A).symm⟩
  · rintro ⟨A, rfl⟩
    refine ⟨Matrix.leftKroneckerEmbed (CStarMatrix.ofMatrixStarAlgEquiv.symm A), ⟨_, rfl⟩, ?_⟩
    change bipartiteMatrixToQuasiLocalObservable h
      (Matrix.leftKroneckerEmbed (CStarMatrix.ofMatrixStarAlgEquiv.symm A)) =
        quasiLocalObservable X Λ A
    rw [bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed]
    change quasiLocalObservable X Λ
      (CStarMatrix.ofMatrixStarAlgEquiv (CStarMatrix.ofMatrixStarAlgEquiv.symm A)) = _
    rw [StarAlgEquiv.apply_symm_apply]

theorem map_range_rightKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable (h : Disjoint Λ Γ) :
    (Matrix.rightKroneckerEmbed
        (m := ManyBody.RegionConfig X Λ) (n := ManyBody.RegionConfig X Γ)).range.map
      (bipartiteMatrixToQuasiLocalObservable h) = (quasiLocalObservable X Γ).range := by
  ext z
  constructor
  · rintro ⟨M, ⟨A, rfl⟩, rfl⟩
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv A,
      (bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed h A).symm⟩
  · rintro ⟨A, rfl⟩
    refine ⟨Matrix.rightKroneckerEmbed (CStarMatrix.ofMatrixStarAlgEquiv.symm A), ⟨_, rfl⟩, ?_⟩
    change bipartiteMatrixToQuasiLocalObservable h
      (Matrix.rightKroneckerEmbed (CStarMatrix.ofMatrixStarAlgEquiv.symm A)) =
        quasiLocalObservable X Γ A
    rw [bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed]
    change quasiLocalObservable X Γ
      (CStarMatrix.ofMatrixStarAlgEquiv (CStarMatrix.ofMatrixStarAlgEquiv.symm A)) = _
    rw [StarAlgEquiv.apply_symm_apply]

end Bipartite

/-! ### Disjoint-support commutation -/

section DisjointSupport

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Λ Γ : Finset V}

theorem localObservable_commute_of_disjoint (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra X Λ) (B : LocalAlgebra X Γ) :
    Commute (localObservable X Λ A) (localObservable X Γ B) := by
  rw [commute_iff_eq, ← localObservable_localInclusion X Finset.subset_union_left A,
    ← localObservable_localInclusion X Finset.subset_union_right B, ← map_mul,
    (localInclusion_commute_of_disjoint hΛΓ A B).eq, map_mul]

theorem SupportedIn.commute_of_disjoint {x y : AlgebraicLocalAlgebra X}
    (hx : SupportedIn x Λ) (hy : SupportedIn y Γ) (hΛΓ : Disjoint Λ Γ) :
    Commute x y := by
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨B, rfl⟩ := hy
  exact localObservable_commute_of_disjoint hΛΓ A B

theorem quasiLocalObservable_commute_of_disjoint [∀ v, Nonempty (X v)] (hΛΓ : Disjoint Λ Γ)
    (A : LocalAlgebra X Λ) (B : LocalAlgebra X Γ) :
    Commute (quasiLocalObservable X Λ A) (quasiLocalObservable X Γ B) := by
  rw [commute_iff_eq, ← quasiLocalObservable_localInclusion X Finset.subset_union_left A,
    ← quasiLocalObservable_localInclusion X Finset.subset_union_right B, ← map_mul,
    (localInclusion_commute_of_disjoint hΛΓ A B).eq, map_mul]

theorem QuasiLocalSupportedIn.commute_of_disjoint [∀ v, Nonempty (X v)]
    {x y : QuasiLocalAlgebra X} (hx : QuasiLocalSupportedIn x Λ)
    (hy : QuasiLocalSupportedIn y Γ) (hΛΓ : Disjoint Λ Γ) :
    Commute x y := by
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨B, rfl⟩ := hy
  exact quasiLocalObservable_commute_of_disjoint hΛΓ A B

end DisjointSupport

/-! ### Completion lifting and sitewise alphabet relabeling -/

section CompletionEquiv

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {Y : W → Type*} [∀ w, Fintype (Y w)] [∀ w, DecidableEq (Y w)] [∀ w, Nonempty (Y w)]

/-- Lift a norm-preserving star-algebra equivalence between algebraic local algebras to their
quasi-local completions. -/
noncomputable def completionEquivOfNormPreserving
    (e : AlgebraicLocalAlgebra X ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra Y)
    (hnorm : ∀ x, ‖e x‖ = ‖x‖) :
    QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra Y :=
  UniformSpace.Completion.mapStarAlgEquiv e
    (AddMonoidHomClass.isometry_of_norm e hnorm).continuous
    (AddMonoidHomClass.isometry_of_norm e.symm fun y ↦ by
      simpa only [StarAlgEquiv.apply_symm_apply] using (hnorm (e.symm y)).symm).continuous

@[simp]
lemma completionEquivOfNormPreserving_algebraicToQuasiLocal
    (e : AlgebraicLocalAlgebra X ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra Y)
    (hnorm : ∀ x, ‖e x‖ = ‖x‖) (x : AlgebraicLocalAlgebra X) :
    completionEquivOfNormPreserving e hnorm (algebraicToQuasiLocal X x) =
      algebraicToQuasiLocal Y (e x) :=
  UniformSpace.Completion.mapStarAlgEquiv_coe _ _ _ x

@[simp]
lemma completionEquivOfNormPreserving_quasiLocalObservable
    (e : AlgebraicLocalAlgebra X ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra Y)
    (hnorm : ∀ x, ‖e x‖ = ‖x‖) (Λ : Finset V) (A : LocalAlgebra X Λ) :
    completionEquivOfNormPreserving e hnorm (quasiLocalObservable X Λ A) =
      algebraicToQuasiLocal Y (e (localObservable X Λ A)) :=
  completionEquivOfNormPreserving_algebraicToQuasiLocal e hnorm (localObservable X Λ A)

end CompletionEquiv

/-! ### Compatible isomorphisms of the local algebras -/

section LocalEquivs

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {Y : W → Type*} [∀ w, Fintype (Y w)] [∀ w, DecidableEq (Y w)] [∀ w, Nonempty (Y w)]
  {R : Finset V → Finset W} (e : ∀ Λ, LocalAlgebra X Λ ≃⋆ₐ[ℂ] LocalAlgebra Y (R Λ))
  (hR : ∀ Λ Γ, Λ ⊆ Γ → R Λ ⊆ R Γ)
  (he : ∀ Λ Γ (h : Λ ⊆ Γ) (A : LocalAlgebra X Λ),
    e Γ (localInclusion h A) = localInclusion (hR Λ Γ h) (e Λ A))
  (hc : ∀ Δ, ∃ Λ, Δ ⊆ R Λ)

/-- Isomorphisms of the local algebras of `Λ` and `R Λ` that commute with inclusions give an
isomorphism of the algebras of local observables, if every region lies in some `R Λ`. -/
noncomputable def algebraicEquivOfLocal :
    AlgebraicLocalAlgebra X ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra Y :=
  let f := algebraicLocalAlgebraLift
    (fun Λ ↦ (localObservable Y (R Λ)).comp (e Λ).toStarAlgHom) fun Λ Γ h A ↦ by
      simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply]
      rw [he Λ Γ h A, localObservable_localInclusion]
  StarAlgEquiv.ofBijective f ⟨(AddMonoidHomClass.isometry_of_norm f fun x ↦
      x.induction _ fun Λ A ↦ StarAlgEquiv.norm_map (e Λ) A).injective, fun x ↦ by
    induction x using DirectLimit.induction with | _ Δ B =>
    obtain ⟨Λ, h⟩ := hc Δ
    refine ⟨localObservable X Λ ((e Λ).symm (localInclusion h B)), ?_⟩
    simp only [f, algebraicLocalAlgebraLift_localObservable, StarAlgHom.comp_apply,
      StarAlgEquiv.toStarAlgHom_apply, StarAlgEquiv.apply_symm_apply,
      localObservable_localInclusion]
    rfl⟩

/-- The isomorphism of quasi-local algebras given by compatible isomorphisms of local algebras. -/
noncomputable def quasiLocalEquivOfLocal : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra Y :=
  completionEquivOfNormPreserving (algebraicEquivOfLocal e hR he hc) fun x ↦
    x.induction _ fun Λ A ↦ StarAlgEquiv.norm_map (e Λ) A

theorem quasiLocalEquivOfLocal_quasiLocalObservable (Λ : Finset V) (A : LocalAlgebra X Λ) :
    quasiLocalEquivOfLocal e hR he hc (quasiLocalObservable X Λ A) =
      quasiLocalObservable Y (R Λ) (e Λ A) :=
  completionEquivOfNormPreserving_quasiLocalObservable _ _ Λ A

/-- The observables of `Λ` are carried onto the observables of `R Λ`. -/
theorem quasiLocalEquivOfLocal_range (Λ : Finset V) :
    (quasiLocalObservable X Λ).range.map (quasiLocalEquivOfLocal e hR he hc).toStarAlgHom =
      (quasiLocalObservable Y (R Λ)).range := by
  ext z
  constructor
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    exact ⟨e Λ A, (quasiLocalEquivOfLocal_quasiLocalObservable e hR he hc Λ A).symm⟩
  · rintro ⟨B, rfl⟩
    exact ⟨_, ⟨(e Λ).symm B, rfl⟩,
      (quasiLocalEquivOfLocal_quasiLocalObservable e hR he hc Λ _).trans
        (congrArg _ ((e Λ).apply_symm_apply B))⟩

end LocalEquivs

section FiberEquiv

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {Y : W → Type*} [∀ w, Fintype (Y w)] [∀ w, DecidableEq (Y w)] [∀ w, Nonempty (Y w)]
  {π : W → V} (e : ∀ v, X v ≃ ((w : {w // π w = v}) → Y w))
  {R : Finset V → Finset W} (hR : ∀ Λ w, w ∈ R Λ ↔ π w ∈ Λ)

/-- If the alphabet of every site `v` is the product of the alphabets of the sites `w` with
`π w = v`, the two quasi-local algebras are isomorphic. -/
noncomputable def quasiLocalEquivOfFibers : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra Y :=
  quasiLocalEquivOfLocal (fun Λ ↦ fiberLocalEquiv e (hR Λ))
    (fun _ _ h w hw ↦ (hR _ w).mpr (h ((hR _ w).mp hw)))
    (fun _ _ h ↦ fiberLocalEquiv_localInclusion e _ _ h _)
    fun Δ ↦ ⟨Δ.image π, fun w hw ↦ (hR _ w).mpr (Finset.mem_image_of_mem π hw)⟩

/-- The observables of `Λ` are carried onto the observables of its preimage. -/
theorem quasiLocalEquivOfFibers_range (Λ : Finset V) :
    (quasiLocalObservable X Λ).range.map (quasiLocalEquivOfFibers e hR).toStarAlgHom =
      (quasiLocalObservable Y (R Λ)).range :=
  quasiLocalEquivOfLocal_range (fun Λ ↦ fiberLocalEquiv e (hR Λ)) _
    (fun _ _ h ↦ fiberLocalEquiv_localInclusion e _ _ h _) _ Λ

end FiberEquiv

section RelabelQuasiLocal

variable {V : Type*} [DecidableEq V]
  {X Y : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]

/-- Star-algebra equivalence on quasi-local algebras induced by sitewise alphabet relabeling. -/
noncomputable def relabelQuasiLocalEquiv [∀ v, Nonempty (X v)] [∀ v, Nonempty (Y v)]
    (e : ∀ v, X v ≃ Y v) : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra Y :=
  quasiLocalEquivOfLocal (R := id) (relabelLocalEquiv e) (fun _ _ ↦ id)
    (fun _ _ ↦ relabelLocalEquiv_localInclusion e) fun Δ ↦ ⟨Δ, subset_rfl⟩

/-- `relabelQuasiLocalEquiv` intertwines finite-region embeddings. -/
theorem relabelQuasiLocalEquiv_quasiLocalObservable [∀ v, Nonempty (X v)] [∀ v, Nonempty (Y v)]
    (e : ∀ v, X v ≃ Y v) (Λ : Finset V) (A : LocalAlgebra X Λ) :
    relabelQuasiLocalEquiv e (quasiLocalObservable X Λ A) =
      quasiLocalObservable Y Λ (relabelLocalEquiv e Λ A) :=
  quasiLocalEquivOfLocal_quasiLocalObservable (R := id) _ _ _ _ Λ A

/-- `relabelQuasiLocalEquiv` carries each finite-region subalgebra onto the corresponding
finite-region subalgebra. -/
theorem relabelQuasiLocalEquiv_range [∀ v, Nonempty (X v)] [∀ v, Nonempty (Y v)]
    (e : ∀ v, X v ≃ Y v) (Λ : Finset V) :
    (quasiLocalObservable X Λ).range.map (relabelQuasiLocalEquiv e).toStarAlgHom =
      (quasiLocalObservable Y Λ).range :=
  quasiLocalEquivOfLocal_range (R := id) _ _ _ _ Λ

end RelabelQuasiLocal

end QuasiLocal

end SpinSystem
