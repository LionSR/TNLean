/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Local
public import QICLean.ManyBody.Hamiltonian.Models

/-!
# Extending a placed interaction

The local extension along a family of on-site inclusions commutes
with placement along an injection. In particular a common isometry
preserves translation invariance, for every interaction length that
fits on the ring. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace Matrix

private theorem submatrix_shift {m n : Type*} [DecidableEq m] [DecidableEq n] (p : m ≃ n) (c : ℝ)
      (A : Matrix m m ℂ) :
      ((c : ℂ) • 1 - A).submatrix p.symm p.symm =
        (c : ℂ) • 1 - A.submatrix p.symm p.symm := by
    change (c : ℂ) • (1 : Matrix m m ℂ).submatrix p.symm p.symm - A.submatrix p.symm p.symm = _
    rw [submatrix_one_equiv]

/-- Relabeling both bases commutes with assigning a scalar to the
unused output space. -/
theorem reindex_extendBy {X Y X' Y' : Type*} [Fintype X] [Fintype X']
    [DecidableEq X] [DecidableEq X'] [DecidableEq Y] [DecidableEq Y']
    (f : X ≃ X') (g : Y ≃ Y') (U : Matrix Y X ℂ) (c : ℝ) (H : Matrix X X ℂ) :
    reindex g g (U.extendBy c H) = (reindex g f U).extendBy c (reindex f f H) := by
  simp only [extendBy, reindex_apply, submatrix_shift, conjTranspose_submatrix]
  rw [← submatrix_shift f c H, submatrix_mul_equiv, submatrix_mul_equiv]

end Matrix

namespace ManyBody

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {W : Type*} [Fintype W] [DecidableEq W]
  {ι : Type*} {T : ι → Finset V} {Φ : Interaction X T}

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] [DecidableEq W] in
/-- Read the product map on the image in the coordinates of the window. -/
theorem SiteExtension.regionMap_window (U : (v : V) → Matrix (Y v) (X v) ℂ) (w : W ↪ V) :
    regionMap U (univ.map w) = reindex (windowConfigEquiv w) (windowConfigEquiv w)
      (piKronecker (ι := fun u ↦ Y (w u)) (κ := fun u ↦ X (w u)) fun u ↦ U (w u)) := by
  ext a b
  rw [regionMap, piKronecker_apply, ← (windowEquiv w).prod_comp]
  rfl

variable [∀ v, Nonempty (X v)]

omit [∀ v, Fintype (Y v)] in
/-- The extension of a term on a named window can be computed before
placement, with no dependence on the order chosen for the image. -/
theorem place_extendBy_of_placeAlong (U : (v : V) → Matrix (Y v) (X v) ℂ)
    {D : Finset V} (w : W ↪ V) (hD : D = univ.map w)
    {A : Matrix (RegionConfig X D) (RegionConfig X D) ℂ}
    {K : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ}
    (h : place D A = placeAlong (X := X) w K) (c : ℝ) :
    place D ((regionMap U D).extendBy c A) = placeAlong (X := Y) w
      ((piKronecker (ι := fun u ↦ Y (w u)) (κ := fun u ↦ X (w u)) fun u ↦ U (w u)).extendBy
        c K) := by
  subst D
  rw [placeAlong] at h
  rw [place_injective _ h, regionMap_window, placeAlong]
  congr 1
  exact (reindex_extendBy (windowConfigEquiv (X := X) w) (windowConfigEquiv (X := Y) w)
    (piKronecker (ι := fun u ↦ Y (w u)) (κ := fun u ↦ X (w u)) fun u ↦ U (w u)) c K).symm

namespace Interaction

/-- Extend an individual interaction term given by an injection. -/
theorem extendSites_term_of_placeAlong (U : (v : V) → Matrix (Y v) (X v) ℂ)
    (c : ι → ℝ) {i : ι} (w : W ↪ V) (hT : T i = univ.map w)
    {K : Matrix (Config fun u ↦ X (w u)) (Config fun u ↦ X (w u)) ℂ}
    (h : Φ.term i = placeAlong (X := X) w K) :
    (Φ.extendSites U c).term i = placeAlong (X := Y) w
      ((piKronecker (ι := fun u ↦ Y (w u)) (κ := fun u ↦ X (w u)) fun u ↦ U (w u)).extendBy
        (c i) K) :=
  place_extendBy_of_placeAlong U w hT ((Φ.place_localMatrix i).trans h) (c i)

/-- A common inclusion and penalty on a ring amount to extending the
local matrix before taking all its translates. -/
theorem extendSites_translationInvariant {N k : ℕ} [NeZero N]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    (h : Matrix (Fin k → α) (Fin k → α) ℂ) (hk : k ≤ N) (U : Matrix β α ℂ) (c : ℝ) :
    (translationInvariant N h).extendSites (fun _ ↦ U) (fun _ ↦ c) =
      translationInvariant N ((piKronecker fun _ : Fin k ↦ U).extendBy c h) := by
  ext : 1
  funext i
  rw [translationInvariant_term_of_le _ hk]
  exact extendSites_term_of_placeAlong (Y := fun _ : Fin N ↦ β)
    (Φ := translationInvariant N h) (K := h) (i := i) (fun _ ↦ U) (fun _ ↦ c) (ringWindow hk i)
    (map_ringWindow hk i).symm (translationInvariant_term_of_le h hk i)

end Interaction

end ManyBody
