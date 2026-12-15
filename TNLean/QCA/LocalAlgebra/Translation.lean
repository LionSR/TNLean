/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Image
import TNLean.QCA.LocalAlgebra.LocalAlgebra

/-!
# Finite-region translations for additive spin lattices and spin chains

For an additive abelian lattice `V` (`[AddCommGroup V]`) with homogeneous on-site alphabet `α`,
this file defines the translated finite region `Λ + a`, configuration translation, and finite-region
star-algebra equivalence `SpinSystem.localTranslation`, together with their compatibility with
canonical local inclusions. It then specializes the entire interface to the one-dimensional chain
`V = ℤ` in `namespace SpinChain`.

## Main definitions

* `SpinSystem.translateRegion`, `SpinSystem.configTranslation`, `SpinSystem.localTranslation` —
  finite-region translations on an arbitrary additive lattice `V`.
* `SpinChain.translateRegion`, `SpinChain.Config.translation`, `SpinChain.localTranslation` —
  the `V = ℤ` specializations.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2298.
* Schumacher--Werner, quant-ph/0405174, Definition 1, lines 287--293.
-/

open scoped Pointwise

namespace SpinSystem

section RegionGeometry

variable {V : Type*} [AddCommGroup V]

/-- The translated finite region `Λ + a = {y + a | y ∈ Λ}` on an additive lattice `V`.
Sources: arXiv:1703.09188, Appendix, lines 2292--2298; SW lines 287--293. -/
abbrev translateRegion (a : V) (Λ : Finset V) : Finset V :=
  Λ.map (Equiv.addRight a).toEmbedding

@[simp]
lemma mem_translateRegion (a : V) (Λ : Finset V) (x : V) :
    x ∈ translateRegion a Λ ↔ x - a ∈ Λ := by
  simp only [translateRegion, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨x - a, hx, sub_add_cancel x a⟩⟩

@[simp]
lemma mem_translateRegion_add (a : V) (Λ : Finset V) (x : V) :
    x + a ∈ translateRegion a Λ ↔ x ∈ Λ := by
  simp

@[simp]
lemma translateRegion_zero (Λ : Finset V) : translateRegion (0 : V) Λ = Λ := by
  ext x
  simp only [mem_translateRegion, sub_zero]

lemma translateRegion_add (a b : V) (Λ : Finset V) :
    translateRegion b (translateRegion a Λ) = translateRegion (a + b) Λ := by
  ext x
  simp only [mem_translateRegion, sub_sub, add_comm a b]

lemma translateRegion_mono (a : V) {Λ Γ : Finset V} (h : Λ ⊆ Γ) :
    translateRegion a Λ ⊆ translateRegion a Γ :=
  fun x hx ↦ (mem_translateRegion a Γ x).mpr (h ((mem_translateRegion a Λ x).mp hx))

lemma translateRegion_sdiff [DecidableEq V] (a : V) (Λ Γ : Finset V) :
    translateRegion a (Λ \ Γ) = translateRegion a Λ \ translateRegion a Γ := by
  ext x
  simp only [Finset.mem_sdiff, mem_translateRegion]

lemma translateRegion_add_finset [DecidableEq V] (a : V) (Λ 𝓝 : Finset V) :
    translateRegion a (Λ + 𝓝) = translateRegion a Λ + 𝓝 := by
  ext x
  simp only [mem_translateRegion, Finset.mem_add]
  exact ⟨fun ⟨y, hy, n, hn, hyn⟩ ↦
      ⟨y + a, by simpa using hy, n, hn, by rw [add_right_comm, hyn, sub_add_cancel]⟩,
    by rintro ⟨y, hy, n, hn, rfl⟩; exact ⟨y - a, hy, n, hn, by abel⟩⟩

@[simp]
lemma siteTranslation_apply_val (a : V) (Λ : Finset V) (i : Λ) :
    (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i : V) = i + a :=
  Finset.equivMap_apply_coe (Equiv.addRight a).toEmbedding Λ i

@[simp]
lemma siteTranslation_symm_apply_val (a : V) (Λ : Finset V) (i : translateRegion a Λ) :
    ((Finset.equivMap (Equiv.addRight a).toEmbedding Λ).symm i : V) = i - a := by
  have h := congrArg Subtype.val
    ((Finset.equivMap (Equiv.addRight a).toEmbedding Λ).apply_symm_apply i)
  change ((Finset.equivMap (Equiv.addRight a).toEmbedding Λ).symm i : V) + a = i at h
  exact eq_sub_of_add_eq h

@[simp]
lemma siteTranslation_zero (Λ : Finset V) (i : Λ) :
    (Finset.equivMap (Equiv.addRight (0 : V)).toEmbedding Λ i : V) = i := by
  simp

lemma siteTranslation_add (a b : V) (Λ : Finset V) (i : Λ) :
    (Finset.equivMap (Equiv.addRight b).toEmbedding (translateRegion a Λ)
        (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i) : V) =
      (Finset.equivMap (Equiv.addRight (a + b)).toEmbedding Λ i : V) := by
  change (i : V) + a + b = (i : V) + (a + b)
  exact add_assoc (i : V) a b

/-- Relabelling configurations by the lattice translation `i ↦ i + a`. -/
noncomputable def configTranslation (α : Type*) (a : V) (Λ : Finset V) :
    ManyBody.RegionConfig (fun _ : V ↦ α) Λ ≃
      ManyBody.RegionConfig (fun _ : V ↦ α) (translateRegion a Λ) :=
  (Finset.equivMap (Equiv.addRight a).toEmbedding Λ).arrowCongr (Equiv.refl α)

@[simp]
lemma configTranslation_apply (α : Type*) (a : V) (Λ : Finset V)
    (x : ManyBody.RegionConfig (fun _ : V ↦ α) Λ) (i : translateRegion a Λ) :
    configTranslation α a Λ x i =
      x ((Finset.equivMap (Equiv.addRight a).toEmbedding Λ).symm i) :=
  rfl

@[simp]
lemma configTranslation_symm_apply (α : Type*) (a : V) (Λ : Finset V)
    (x : ManyBody.RegionConfig (fun _ : V ↦ α) (translateRegion a Λ)) (i : Λ) :
    (configTranslation α a Λ).symm x i =
      x (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i) :=
  rfl

@[simp]
lemma configTranslation_apply_siteTranslation (α : Type*) (a : V) (Λ : Finset V)
    (x : ManyBody.RegionConfig (fun _ : V ↦ α) Λ) (i : Λ) :
    configTranslation α a Λ x (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i) = x i := by
  rw [configTranslation_apply, Equiv.symm_apply_apply]

/-- Finite-region translation star-equivalence `LocalAlgebra (fun _ ↦ α) Λ ≃⋆ₐ[ℂ]
LocalAlgebra (fun _ ↦ α) (translateRegion a Λ)`. Sources: arXiv:1703.09188, lines 2292--2298;
SW lines 287--293. -/
noncomputable def localTranslation [DecidableEq V] (α : Type*) [Fintype α] [DecidableEq α]
    (a : V) (Λ : Finset V) :
    LocalAlgebra (fun _ : V ↦ α) Λ ≃⋆ₐ[ℂ] LocalAlgebra (fun _ : V ↦ α) (translateRegion a Λ) :=
  CStarMatrix.reindexₐ ℂ ℂ (configTranslation α a Λ)

@[simp]
lemma localTranslation_apply [DecidableEq V] (α : Type*) [Fintype α] [DecidableEq α]
    (a : V) (Λ : Finset V) (A : LocalAlgebra (fun _ : V ↦ α) Λ)
    (x y : ManyBody.RegionConfig (fun _ : V ↦ α) (translateRegion a Λ)) :
    localTranslation α a Λ A x y =
      A ((configTranslation α a Λ).symm x) ((configTranslation α a Λ).symm y) :=
  rfl

open scoped ComplexOrder in
lemma localTranslation_norm [DecidableEq V] (α : Type*) [Fintype α] [DecidableEq α]
    (a : V) (Λ : Finset V) (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    ‖localTranslation α a Λ A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (localTranslation α a Λ) A

open scoped ComplexOrder in
lemma localTranslation_isometry [DecidableEq V] (α : Type*) [Fintype α] [DecidableEq α]
    (a : V) (Λ : Finset V) :
    Isometry (localTranslation α a Λ) :=
  StarAlgEquiv.isometry (localTranslation α a Λ)

/-- Finite-region translation commutes with canonical local inclusions. -/
lemma localTranslation_localInclusion [DecidableEq V] {α : Type*} [Fintype α] [DecidableEq α]
    (a : V) {Λ Γ : Finset V} (h : Λ ⊆ Γ) (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    localTranslation α a Γ (localInclusion (X := fun _ : V ↦ α) h A) =
      localInclusion (X := fun _ : V ↦ α) (translateRegion_mono a h)
        (localTranslation α a Λ A) := by
  ext x y
  change CStarMatrix.ofMatrix.symm (localInclusion (X := fun _ : V ↦ α) h A)
      ((configTranslation α a Γ).symm x) ((configTranslation α a Γ).symm y) =
    CStarMatrix.ofMatrix.symm
      (localInclusion (X := fun _ : V ↦ α) (translateRegion_mono a h)
        (localTranslation α a Λ A)) x y
  rw [localInclusion_apply, localInclusion_apply]
  let e := Finset.equivMap (Equiv.addRight a).toEmbedding Γ
  refine if_congr ⟨fun hxy w hw ↦ ?_, fun hxy w hw ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) ?_ ?_) rfl
  · have h1 : x (e (e.symm w)) = y (e (e.symm w)) := hxy (e.symm w) fun hm ↦ hw <| by
      have hew : (e.symm w).val + a = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      rw [mem_translateRegion, ← eq_sub_of_add_eq hew]
      exact hm
    rwa [e.apply_symm_apply] at h1
  · exact hxy (e w) fun hm ↦ hw <| by
      rw [mem_translateRegion, Finset.equivMap_apply_coe] at hm
      simpa using hm
  · funext i
    change x _ = x _
    congr 1
  · funext i
    change y _ = y _
    congr 1

end RegionGeometry

end SpinSystem

namespace SpinChain

/-- The translated region \(\Lambda + a\) for a finite lattice region \(\Lambda \subset \mathbb Z\).
Source: arXiv:1703.09188, Appendix, lines 2292--2298. -/
abbrev translateRegion (a : ℤ) (Λ : Finset ℤ) : Finset ℤ :=
  SpinSystem.translateRegion (V := ℤ) a Λ

@[simp]
lemma mem_translateRegion (a : ℤ) (Λ : Finset ℤ) (i : ℤ) :
    i ∈ translateRegion a Λ ↔ i - a ∈ Λ :=
  SpinSystem.mem_translateRegion (V := ℤ) a Λ i

@[simp]
lemma mem_translateRegion_add (a : ℤ) (Λ : Finset ℤ) (i : ℤ) :
    i + a ∈ translateRegion a Λ ↔ i ∈ Λ :=
  SpinSystem.mem_translateRegion_add (V := ℤ) a Λ i

@[simp]
lemma translateRegion_zero (Λ : Finset ℤ) : translateRegion 0 Λ = Λ :=
  SpinSystem.translateRegion_zero (V := ℤ) Λ

lemma translateRegion_add (a b : ℤ) (Λ : Finset ℤ) :
    translateRegion b (translateRegion a Λ) = translateRegion (a + b) Λ :=
  SpinSystem.translateRegion_add (V := ℤ) a b Λ

lemma translateRegion_mono (a : ℤ) {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    translateRegion a Λ ⊆ translateRegion a Γ :=
  SpinSystem.translateRegion_mono (V := ℤ) a h

@[simp]
lemma siteTranslation_apply_val (a : ℤ) (Λ : Finset ℤ) (i : Λ) :
    (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i : ℤ) = i + a :=
  SpinSystem.siteTranslation_apply_val (V := ℤ) a Λ i

@[simp]
lemma siteTranslation_symm_apply_val (a : ℤ) (Λ : Finset ℤ) (i : translateRegion a Λ) :
    ((Finset.equivMap (Equiv.addRight a).toEmbedding Λ).symm i : ℤ) = i - a :=
  SpinSystem.siteTranslation_symm_apply_val (V := ℤ) a Λ i

@[simp]
lemma siteTranslation_zero (Λ : Finset ℤ) (i : Λ) :
    (Finset.equivMap (Equiv.addRight 0).toEmbedding Λ i : ℤ) = i :=
  SpinSystem.siteTranslation_zero (V := ℤ) Λ i

lemma siteTranslation_add (a b : ℤ) (Λ : Finset ℤ) (i : Λ) :
    (Finset.equivMap (Equiv.addRight b).toEmbedding (translateRegion a Λ)
        (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i) : ℤ) =
      (Finset.equivMap (Equiv.addRight (a + b)).toEmbedding Λ i : ℤ) :=
  SpinSystem.siteTranslation_add (V := ℤ) a b Λ i

namespace Config

/-- Relabelling configurations by the lattice translation `i ↦ i + a`.
Source: arXiv:1703.09188, Appendix, lines 2292--2298. -/
noncomputable abbrev translation (α : Type*) (a : ℤ) (Λ : Finset ℤ) :
    Config α Λ ≃ Config α (translateRegion a Λ) :=
  SpinSystem.configTranslation (V := ℤ) α a Λ

@[simp]
lemma translation_apply (α : Type*) (a : ℤ) (Λ : Finset ℤ)
    (x : Config α Λ) (i : translateRegion a Λ) :
    translation α a Λ x i =
      x ((Finset.equivMap (Equiv.addRight a).toEmbedding Λ).symm i) :=
  rfl

@[simp]
lemma translation_symm_apply (α : Type*) (a : ℤ) (Λ : Finset ℤ)
    (x : Config α (translateRegion a Λ)) (i : Λ) :
    (translation α a Λ).symm x i =
      x (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i) :=
  rfl

@[simp]
lemma translation_apply_siteTranslation (α : Type*) (a : ℤ) (Λ : Finset ℤ)
    (x : Config α Λ) (i : Λ) :
    translation α a Λ x (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i) = x i :=
  SpinSystem.configTranslation_apply_siteTranslation (V := ℤ) α a Λ x i

@[simp]
lemma translation_zero (α : Type*) (Λ : Finset ℤ) (x : Config α Λ) (i : Λ) :
    translation α 0 Λ x (Finset.equivMap (Equiv.addRight 0).toEmbedding Λ i) = x i := by
  simp

lemma translation_add (α : Type*) (a b : ℤ) (Λ : Finset ℤ) (x : Config α Λ) (i : Λ) :
    translation α b (translateRegion a Λ) (translation α a Λ x)
        (Finset.equivMap (Equiv.addRight b).toEmbedding (translateRegion a Λ)
          (Finset.equivMap (Equiv.addRight a).toEmbedding Λ i)) =
      translation α (a + b) Λ x
        (Finset.equivMap (Equiv.addRight (a + b)).toEmbedding Λ i) := by
  simp only [translation_apply, Equiv.symm_apply_apply]

end Config

/-- The finite-region translation `LocalAlgebra α Λ ≃⋆ₐ[ℂ] LocalAlgebra α (translateRegion a Λ)`.
Source: arXiv:1703.09188, Appendix, lines 2292--2298. -/
noncomputable abbrev localTranslation (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ)
    (Λ : Finset ℤ) :
    LocalAlgebra α Λ ≃⋆ₐ[ℂ] LocalAlgebra α (translateRegion a Λ) :=
  SpinSystem.localTranslation (V := ℤ) α a Λ

@[simp]
lemma localTranslation_apply (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ) (Λ : Finset ℤ)
    (A : LocalAlgebra α Λ) (x y : Config α (translateRegion a Λ)) :
    localTranslation α a Λ A x y =
      A ((Config.translation α a Λ).symm x) ((Config.translation α a Λ).symm y) :=
  rfl

open scoped ComplexOrder in
lemma localTranslation_norm (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ) (Λ : Finset ℤ)
    (A : LocalAlgebra α Λ) :
    ‖localTranslation α a Λ A‖ = ‖A‖ :=
  SpinSystem.localTranslation_norm (V := ℤ) α a Λ A

open scoped ComplexOrder in
lemma localTranslation_isometry (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ) (Λ : Finset ℤ) :
    Isometry (localTranslation α a Λ) :=
  SpinSystem.localTranslation_isometry (V := ℤ) α a Λ

@[simp]
lemma localTranslation_apply_translation (α : Type*) [Fintype α] [DecidableEq α] (a : ℤ)
    (Λ : Finset ℤ) (A : LocalAlgebra α Λ) (x y : Config α Λ) :
    localTranslation α a Λ A (Config.translation α a Λ x) (Config.translation α a Λ y) = A x y := by
  simp

@[simp]
lemma localTranslation_zero (α : Type*) [Fintype α] [DecidableEq α] (Λ : Finset ℤ)
    (A : LocalAlgebra α Λ) (x y : Config α Λ) :
    localTranslation α 0 Λ A (Config.translation α 0 Λ x) (Config.translation α 0 Λ y) = A x y := by
  simp

lemma localTranslation_add (α : Type*) [Fintype α] [DecidableEq α] (a b : ℤ) (Λ : Finset ℤ)
    (A : LocalAlgebra α Λ) (x y : Config α Λ) :
    localTranslation α b (translateRegion a Λ) (localTranslation α a Λ A)
        (Config.translation α b (translateRegion a Λ) (Config.translation α a Λ x))
        (Config.translation α b (translateRegion a Λ) (Config.translation α a Λ y)) =
      localTranslation α (a + b) Λ A
        (Config.translation α (a + b) Λ x) (Config.translation α (a + b) Λ y) := by
  simp

lemma localTranslation_localInclusion {α : Type*} [Fintype α] [DecidableEq α] (a : ℤ)
    {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) (A : LocalAlgebra α Λ) :
    localTranslation α a Γ (localInclusion h A) =
      localInclusion (translateRegion_mono a h) (localTranslation α a Λ A) :=
  SpinSystem.localTranslation_localInclusion (V := ℤ) a h A

end SpinChain
