/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.QuasiLocal.QuasiLocal
public import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import TNLean.QCA.SupportAlgebra.GNVWRegroupingEquiv
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Stacked-chain embeddings for spin chains

Constructs the canonical commuting isometric embeddings
`stackLeftHom : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)` and
`stackRightHom : QuasiLocalAlgebra β →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)` and proves that their images
generate the finite-region observables on the stacked chain (GNVW `arXiv:0910.3675v2`, Thm 6).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Pointwise TensorProduct
open UniformSpace (Completion)
open StarSubalgebra (map_map map_mono map_id mem_map mem_comap)
open StarAlgEquiv (toStarAlgHom_apply apply_symm_apply symm_apply_apply trans_apply)
open StarAlgHom (comp_apply range_eq_map_top)
open CStarMatrix (ofMatrixStarAlgEquiv)

namespace SpinChain

open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

private lemma range_comp_equiv {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] [StarRing R] [StarRing S] [StarRing T]
    [StarModule ℂ T] (f : S →⋆ₐ[ℂ] T) (e : R ≃⋆ₐ[ℂ] S) :
    (f.comp e.toStarAlgHom).range = f.range :=
  le_antisymm (fun _ ⟨a, h⟩ ↦ ⟨e a, h⟩) fun _ ⟨b, h⟩ ↦
    ⟨e.symm b, by change f (e (e.symm b)) = _; rw [e.apply_symm_apply]; exact h⟩

/-- If `ψ ∘ g = φ ∘ f ∘ e` with `e` an equivalence, then `ψ (range g) = φ (range f)`. -/
private lemma map_range_eq_map_range {R S T U V : Type*} [Semiring R] [Semiring S] [Semiring T]
    [Semiring U] [Semiring V] [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] [Algebra ℂ U] [Algebra ℂ V]
    [StarRing R] [StarRing S] [StarRing T] [StarRing U] [StarRing V] [StarModule ℂ T]
    [StarModule ℂ U] [StarModule ℂ V] {e : R ≃⋆ₐ[ℂ] S} {f : S →⋆ₐ[ℂ] T} {φ : T →⋆ₐ[ℂ] V}
    {g : R →⋆ₐ[ℂ] U} {ψ : U →⋆ₐ[ℂ] V} (h : ∀ a, ψ (g a) = φ (f (e a))) :
    f.range.map φ = g.range.map ψ := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨g (e.symm b), ⟨_, rfl⟩, (h _).trans (by rw [e.apply_symm_apply]; rfl)⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨f (e a), ⟨_, rfl⟩, (h a).symm⟩

section TensorProduct
attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing
abbrev Mat (m : Type*) := Matrix m m ℂ
section KroneckerAux
variable {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
private lemma sup_range_kroneckerEmbed_eq_top :
    (Matrix.leftKroneckerEmbed (m := m₁) (n := m₂)).range ⊔
      (Matrix.rightKroneckerEmbed (m := m₁) (n := m₂)).range = ⊤ := by
  have htop : (⊤ : StarSubalgebra ℂ (Mat (m₁ × m₂))).toSubmodule ≤
      Matrix.kroneckerSubmodule (⊤ : StarSubalgebra ℂ (Mat m₁)).toSubmodule
        (⊤ : StarSubalgebra ℂ (Mat m₂)).toSubmodule :=
    (Matrix.left_support_algebra_le_iff_le_kronecker_submodule (A := ⊤) (B := ⊤)).mp le_top
  rw [← Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule,
    ← range_eq_map_top, ← range_eq_map_top] at htop; exact top_unique fun _ h ↦ htop h
noncomputable def kroneckerStarAlgHom (f₁ : Mat m₁ →⋆ₐ[ℂ] Mat n₁)
    (f₂ : Mat m₂ →⋆ₐ[ℂ] Mat n₂) : Mat (m₁ × m₂) →⋆ₐ[ℂ] Mat (n₁ × n₂) :=
  let t : Mat m₁ ⊗[ℂ] Mat m₂ →⋆ₐ[ℂ] Mat n₁ ⊗[ℂ] Mat n₂ :=
    { __ := Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom
      map_star' := fun x ↦ by induction x with
        | tmul a b => simp [TensorProduct.star_tmul, map_star]
        | add x y hx hy =>
          change Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom (star (x + y)) =
            star (Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom (x + y))
          rw [star_add, map_add, map_add, star_add]; exact congrArg₂ (· + ·) hx hy }
  (Matrix.kroneckerStarAlgEquiv n₁ n₂ ℂ).toStarAlgHom.comp
    (t.comp (Matrix.kroneckerStarAlgEquiv m₁ m₂ ℂ).symm.toStarAlgHom)
lemma kroneckerStarAlgHom_tmul (f₁ : Mat m₁ →⋆ₐ[ℂ] Mat n₁) (f₂ : Mat m₂ →⋆ₐ[ℂ] Mat n₂)
    (A : Mat m₁) (B : Mat m₂) : kroneckerStarAlgHom f₁ f₂ (A ⊗ₖ B) = f₁ A ⊗ₖ f₂ B := by
  change Matrix.kroneckerStarAlgEquiv n₁ n₂ ℂ (Algebra.TensorProduct.map f₁.toAlgHom f₂.toAlgHom
    ((Matrix.kroneckerStarAlgEquiv m₁ m₂ ℂ).symm
      (Matrix.kroneckerStarAlgEquiv m₁ m₂ ℂ (A ⊗ₜ[ℂ] B)))) = _
  rw [symm_apply_apply, Algebra.TensorProduct.map_tmul]; rfl
private lemma matrixProd_starAlgHom_ext {R : Type*} [Semiring R] [Algebra ℂ R] [StarRing R]
    {F G : Mat (m₁ × m₂) →⋆ₐ[ℂ] R}
    (hL : ∀ A, F (Matrix.leftKroneckerEmbed A) = G (Matrix.leftKroneckerEmbed A))
    (hR : ∀ B, F (Matrix.rightKroneckerEmbed B) = G (Matrix.rightKroneckerEmbed B)) : F = G :=
  StarAlgHom.ext fun _ ↦ (show (⊤ : StarSubalgebra ℂ _) ≤ StarAlgHom.equalizer F G from
    sup_range_kroneckerEmbed_eq_top (m₁ := m₁) (m₂ := m₂) ▸ sup_le
      (by rintro _ ⟨A, rfl⟩; exact hL A) (by rintro _ ⟨B, rfl⟩; exact hR B)) trivial
end KroneckerAux
lemma localAlgebra_starAlgHom_norm {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁]
    [Nonempty γ₁] [Fintype γ₂] [DecidableEq γ₂] [Nonempty γ₂] {Λ Γ : Finset ℤ}
    (f : LocalAlgebra γ₁ Λ →⋆ₐ[ℂ] LocalAlgebra γ₂ Γ) (A : LocalAlgebra γ₁ Λ) : ‖f A‖ = ‖A‖ := by
  let _ : IsSimpleRing (LocalAlgebra γ₁ Λ) :=
    IsSimpleRing.of_ringEquiv ofMatrixStarAlgEquiv.toRingEquiv inferInstance
  let _ : Nontrivial (LocalAlgebra γ₂ Γ) := ofMatrixStarAlgEquiv.symm.injective.nontrivial
  exact NonUnitalStarAlgHom.norm_map f (RingHom.injective f.toRingHom) A
section LiftLocal
variable {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ] [Fintype δ] [DecidableEq δ]
  [Nonempty δ] (f : (Λ : Finset ℤ) → LocalAlgebra γ Λ →⋆ₐ[ℂ] LocalAlgebra δ Λ)
  (hf : ∀ {Λ Γ} (h : Λ ⊆ Γ) A, f Γ (localInclusion h A) = localInclusion h (f Λ A))

/-- A compatible family of local homomorphisms gives a homomorphism of the algebras of local
observables. -/
noncomputable def liftLocalAlgHom :
    AlgebraicLocalAlgebra γ →⋆ₐ[ℂ] AlgebraicLocalAlgebra δ :=
  algebraicLocalAlgebraLift (fun Λ ↦ (localObservable δ Λ).comp (f Λ))
    fun _ _ h A ↦ by simp [hf h A]
private lemma liftLocalAlgHom_isometry : Isometry (liftLocalAlgHom f hf) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ x.induction _ fun Λ A ↦ by
    change ‖localObservable δ Λ (f Λ A)‖ = ‖localObservable γ Λ A‖
    rw [norm_localObservable, norm_localObservable, localAlgebra_starAlgHom_norm]

/-- A compatible family of local homomorphisms extends to the quasi-local algebras. -/
noncomputable def liftLocalEmbedding : QuasiLocalAlgebra γ →⋆ₐ[ℂ] QuasiLocalAlgebra δ where
  __ := Completion.mapRingHom (liftLocalAlgHom f hf).toRingHom
    (by exact (liftLocalAlgHom_isometry f hf).continuous)
  commutes' c := by
    change Completion.mapRingHom _ _ ((algebraMap ℂ (AlgebraicLocalAlgebra γ) c :
      AlgebraicLocalAlgebra γ) : Completion (AlgebraicLocalAlgebra γ)) = _
    rw [Completion.mapRingHom_coe]
    exact congrArg ((↑) : AlgebraicLocalAlgebra δ → QuasiLocalAlgebra δ)
      ((liftLocalAlgHom f hf).commutes c)
  map_star' x := by
    change Completion.map (liftLocalAlgHom f hf) (star x) =
      star (Completion.map (liftLocalAlgHom f hf) x)
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => simp only [← Completion.coe_star,
        Completion.map_coe (liftLocalAlgHom_isometry f hf).uniformContinuous, map_star]
lemma liftLocalEmbedding_isometry : Isometry (liftLocalEmbedding f hf) := by
  rw [isometry_iff_dist_eq]; intro x y
  change dist (Completion.map (liftLocalAlgHom f hf) x)
    (Completion.map (liftLocalAlgHom f hf) y) = dist x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b => simp only [Completion.map_coe (liftLocalAlgHom_isometry f hf).uniformContinuous,
      Completion.dist_eq, (liftLocalAlgHom_isometry f hf).dist_eq]
private lemma liftLocalEmbedding_quasiLocalObservable (Λ : Finset ℤ) (A : LocalAlgebra γ Λ) :
    liftLocalEmbedding f hf (quasiLocalObservable γ Λ A) = quasiLocalObservable δ Λ (f Λ A) :=
  Completion.map_coe (liftLocalAlgHom_isometry f hf).uniformContinuous _
end LiftLocal
section StackEmbeddings
variable (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A configuration of a stack of two chains as a pair of configurations. -/
def stackConfigEquiv (Λ : Finset ℤ) : Config (α × β) Λ ≃ Config α Λ × Config β Λ :=
  ⟨fun c ↦ (fun i ↦ (c i).1, fun i ↦ (c i).2), fun p i ↦ (p.1 i, p.2 i), fun _ ↦ rfl, fun _ ↦ rfl⟩
noncomputable def stackLocalEquiv (Λ : Finset ℤ) :
    LocalAlgebra (α × β) Λ ≃⋆ₐ[ℂ] Mat (Config α Λ × Config β Λ) :=
  ofMatrixStarAlgEquiv.symm.trans (Matrix.reindexStarAlgEquiv ℂ ℂ (stackConfigEquiv α β Λ))
noncomputable def stackLeftLocalHom (Λ : Finset ℤ) :
    LocalAlgebra α Λ →⋆ₐ[ℂ] LocalAlgebra (α × β) Λ :=
  (stackLocalEquiv α β Λ).symm.toStarAlgHom.comp
    (Matrix.leftKroneckerEmbed.comp ofMatrixStarAlgEquiv.symm.toStarAlgHom)
noncomputable def stackRightLocalHom (Λ : Finset ℤ) :
    LocalAlgebra β Λ →⋆ₐ[ℂ] LocalAlgebra (α × β) Λ :=
  (stackLocalEquiv α β Λ).symm.toStarAlgHom.comp
    (Matrix.rightKroneckerEmbed.comp ofMatrixStarAlgEquiv.symm.toStarAlgHom)
private lemma stackLocalEquiv_localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ)
    (A : LocalAlgebra α Λ) (B : LocalAlgebra β Λ) :
    localInclusion h ((stackLocalEquiv α β Λ).symm
        (ofMatrixStarAlgEquiv.symm A ⊗ₖ ofMatrixStarAlgEquiv.symm B)) =
      (stackLocalEquiv α β Γ).symm (ofMatrixStarAlgEquiv.symm (localInclusion h A) ⊗ₖ
        ofMatrixStarAlgEquiv.symm (localInclusion h B)) := by
  apply CStarMatrix.ext; intro x y
  change ManyBody.subregionPlace (X := fun _ ↦ α × β) h _ x y =
    ManyBody.subregionPlace (X := fun _ ↦ α) h (CStarMatrix.ofMatrix.symm A)
      (fun i ↦ (x i).1) (fun i ↦ (y i).1) *
      ManyBody.subregionPlace (X := fun _ ↦ β) h (CStarMatrix.ofMatrix.symm B)
        (fun i ↦ (x i).2) (fun i ↦ (y i).2)
  simp only [ManyBody.subregionPlace_apply]
  by_cases h1 : ∀ w : Γ, w.val ∉ Λ → (x w).1 = (y w).1
  · by_cases h2 : ∀ w : Γ, w.val ∉ Λ → (x w).2 = (y w).2
    · rw [ite_eq_left h1, ite_eq_left h2,
        ite_eq_left fun w hw ↦ Prod.ext (h1 w hw) (h2 w hw)]; rfl
    · rw [ite_eq_right h2, mul_zero,
        ite_eq_right fun h12 ↦ h2 fun w hw ↦ congrArg Prod.snd (h12 w hw)]
  · rw [ite_eq_right h1, zero_mul,
      ite_eq_right fun h12 ↦ h1 fun w hw ↦ congrArg Prod.fst (h12 w hw)]
lemma stackLeftLocalHom_localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A) :
    stackLeftLocalHom α β Γ (localInclusion h A) =
      localInclusion h (stackLeftLocalHom α β Λ A) := by
  simpa only [stackLeftLocalHom, comp_apply, toStarAlgHom_apply, Matrix.leftKroneckerEmbed_apply,
    map_one] using (stackLocalEquiv_localInclusion α β h A 1).symm
lemma stackRightLocalHom_localInclusion {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (B) :
    stackRightLocalHom α β Γ (localInclusion h B) =
      localInclusion h (stackRightLocalHom α β Λ B) := by
  simpa only [stackRightLocalHom, comp_apply, toStarAlgHom_apply, Matrix.rightKroneckerEmbed_apply,
    map_one] using (stackLocalEquiv_localInclusion α β h 1 B).symm
lemma stackLocal_starAlgHom_ext {R : Type*} [Semiring R] [Algebra ℂ R] [StarRing R]
    (Λ : Finset ℤ) {F G : LocalAlgebra (α × β) Λ →⋆ₐ[ℂ] R}
    (hL : ∀ A, F (stackLeftLocalHom α β Λ A) = G (stackLeftLocalHom α β Λ A))
    (hR : ∀ B, F (stackRightLocalHom α β Λ B) = G (stackRightLocalHom α β Λ B)) : F = G := by
  have h := matrixProd_starAlgHom_ext (F := F.comp (stackLocalEquiv α β Λ).symm.toStarAlgHom)
    (G := G.comp (stackLocalEquiv α β Λ).symm.toStarAlgHom)
    (fun A ↦ by simpa [stackLeftLocalHom] using hL (ofMatrixStarAlgEquiv A))
    (fun B ↦ by simpa [stackRightLocalHom] using hR (ofMatrixStarAlgEquiv B))
  ext X; simpa only [comp_apply, toStarAlgHom_apply, symm_apply_apply] using
    DFunLike.congr_fun h (stackLocalEquiv α β Λ X)
variable [Nonempty α] [Nonempty β]
/-- Canonical embedding \(\mathcal A(\alpha) \to \mathcal A(\alpha \times \beta)\) (GNVW, Thm 6). -/
noncomputable def stackLeftHom : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  liftLocalEmbedding (stackLeftLocalHom α β) (stackLeftLocalHom_localInclusion α β)
/-- Canonical embedding \(\mathcal A(\beta) \to \mathcal A(\alpha \times \beta)\) (GNVW, Thm 6). -/
noncomputable def stackRightHom : QuasiLocalAlgebra β →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  liftLocalEmbedding (stackRightLocalHom α β) (stackRightLocalHom_localInclusion α β)
/-- `stackLeftHom` is injective. -/
theorem stackLeftHom_injective : Function.Injective (stackLeftHom α β) :=
  (liftLocalEmbedding_isometry _ _).injective
/-- `stackRightHom` is injective. -/
theorem stackRightHom_injective : Function.Injective (stackRightHom α β) :=
  (liftLocalEmbedding_isometry _ _).injective
lemma stackLeftHom_obs (Λ A) : stackLeftHom α β (quasiLocalObservable α Λ A) =
    quasiLocalObservable (α × β) Λ (stackLeftLocalHom α β Λ A) :=
  liftLocalEmbedding_quasiLocalObservable _ _ Λ A
lemma stackRightHom_obs (Λ B) : stackRightHom α β (quasiLocalObservable β Λ B) =
    quasiLocalObservable (α × β) Λ (stackRightLocalHom α β Λ B) :=
  liftLocalEmbedding_quasiLocalObservable _ _ Λ B
/-- Observables from the two layers of a stacked chain commute pairwise (GNVW, Thm 6). -/
theorem commute_stackLeftHom_stackRightHom (x : QuasiLocalAlgebra α) (y : QuasiLocalAlgebra β) :
    Commute (stackLeftHom α β x) (stackRightHom α β y) := by
  have hL : Continuous (stackLeftHom α β) := (liftLocalEmbedding_isometry _ _).continuous
  have hR : Continuous (stackRightHom α β) := (liftLocalEmbedding_isometry _ _).continuous
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    obtain ⟨Λ, A, rfl⟩ := exists_supportedIn a; obtain ⟨Γ, B, rfl⟩ := exists_supportedIn b
    change Commute (stackLeftHom α β (quasiLocalObservable α Λ A))
      (stackRightHom α β (quasiLocalObservable β Γ B))
    rw [← quasiLocalObservable_localInclusion (fun _ ↦ α) Finset.subset_union_left A,
      ← quasiLocalObservable_localInclusion (fun _ ↦ β) (Finset.subset_union_right (s₁ := Λ)) B,
      stackLeftHom_obs, stackRightHom_obs, commute_iff_eq, ← map_mul, ← map_mul]
    exact congrArg (quasiLocalObservable (α × β) (Λ ∪ Γ))
      ((EquivLike.injective (stackLocalEquiv α β (Λ ∪ Γ))) <| by
        simp only [map_mul, stackLeftLocalHom, stackRightLocalHom, comp_apply, toStarAlgHom_apply,
          apply_symm_apply]
        rw [Matrix.leftKroneckerEmbed_apply, Matrix.rightKroneckerEmbed_apply,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
lemma range_quasiLocalObservable_prod (Λ : Finset ℤ) :
    (quasiLocalObservable (α × β) Λ).range =
      ((quasiLocalObservable α Λ).range).map (stackLeftHom α β) ⊔
        ((quasiLocalObservable β Λ).range).map (stackRightHom α β) := by
  let φ := (quasiLocalObservable (α × β) Λ).comp (stackLocalEquiv α β Λ).symm.toStarAlgHom
  have hL := map_range_eq_map_range (e := ofMatrixStarAlgEquiv.symm) (φ := φ)
    (f := Matrix.leftKroneckerEmbed (n := Config β Λ)) (g := quasiLocalObservable α Λ)
    (ψ := stackLeftHom α β) fun A ↦ by rw [stackLeftHom_obs]; rfl
  have hR := map_range_eq_map_range (e := ofMatrixStarAlgEquiv.symm) (φ := φ)
    (f := Matrix.rightKroneckerEmbed (m := Config α Λ)) (g := quasiLocalObservable β Λ)
    (ψ := stackRightHom α β) fun B ↦ by rw [stackRightHom_obs]; rfl
  rw [← range_comp_equiv (quasiLocalObservable (α × β) Λ) (stackLocalEquiv α β Λ).symm,
    range_eq_map_top, ← sup_range_kroneckerEmbed_eq_top, StarSubalgebra.map_sup, hL, hR]
end StackEmbeddings
end TensorProduct
end SpinChain
