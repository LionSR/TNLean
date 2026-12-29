/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IsometryFrames
public import TNLean.Algebra.IntertwiningFrames
public import QICLean.ManyBody.Sites.Placement.Basic

/-!
# Product frames for a system of on-site inclusions

A Boolean configuration records whether a site is in the included
space. The sector dimension is the product of the corresponding
local dimensions. The two-sided resolution is unnormalized so that
all spectral counting identities use integer weights.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace ManyBody.SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}

/-- Grouping all frame indices into a configuration. -/
abbrev Labels (X Y : V → Type*) := (v : V) → X v ⊕ (X v × Y v)

/-- Dimension of a sector with active sites given by `b`. -/
def sectorDimension (X Y : V → Type*) [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (b : V → Bool) : ℕ :=
  ∏ v, if b v then Fintype.card (X v) else Fintype.card (Y v) - Fintype.card (X v)

/-- Tensor product of the maps, restricted to a region. -/
def regionMap (U : (v : V) → Matrix (Y v) (X v) ℂ) (D : Finset V) :
    Matrix (RegionConfig Y D) (RegionConfig X D) ℂ :=
  piKronecker (ι := fun i : ↥D ↦ Y i) (κ := fun i ↦ X i) fun i ↦ U i

/-- Each branch is a product of the local rectangular frame maps. -/
def productFrame (U : (v : V) → Matrix (Y v) (X v) ℂ) (b : V → Bool) (a : Labels X Y) :
    Matrix (Config Y) (Config X) ℂ :=
  piKronecker fun v ↦ inclusionFrame (U v) (b v) (a v)

omit [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] in
theorem sectorDimension_all (X Y : V → Type*) [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] :
    sectorDimension X Y (fun _ ↦ true) = Fintype.card (Config X) := by
  simp [sectorDimension, Config, Fintype.card_pi]

omit [Fintype V] [∀ v, DecidableEq (Y v)] [∀ v, Fintype (X v)] in
theorem regionMap_isIsometry (hU : ∀ v, (U v).IsIsometry) (D : Finset V) :
    (regionMap U D).IsIsometry :=
  Matrix.IsIsometry.piKronecker (fun i : ↥D ↦ hU i)

/-- The full product frame resolves the identity on the enlarged system. -/
theorem sum_productFrame_target (hU : ∀ v, (U v).IsIsometry) :
    ∑ b, ∑ a, productFrame U b a * (productFrame U b a)ᴴ =
      (Fintype.card (Config X) : ℂ) • (1 : Matrix (Config Y) (Config Y) ℂ) := by
  let F (v : V) (b : Bool) (a : X v ⊕ (X v × Y v)) :=
    inclusionFrame (U v) b a * (inclusionFrame (U v) b a)ᴴ
  have he (b : V → Bool) :
      ∑ a, productFrame U b a * (productFrame U b a)ᴴ =
        piKronecker fun v ↦ ∑ a, F v (b v) a := by
    simp only [productFrame, conjTranspose_piKronecker, piKronecker_mul]
    exact sum_piKronecker fun v ↦ F v (b v)
  simp only [he]
  rw [sum_piKronecker (fun v b ↦ ∑ a, F v b a)]
  have h (v) : ∑ b, ∑ a, F v b a =
      (Fintype.card (X v) : ℂ) • (1 : Matrix (Y v) (Y v) ℂ) :=
    (hU v).sum_inclusionFrame_target
  simp only [h, piKronecker_pi_smul, piKronecker_one, Config, Fintype.card_pi, Nat.cast_prod]

/-- The source Gram sum in one branch is its dimension times the identity. -/
theorem sum_productFrame_source (hU : ∀ v, (U v).IsIsometry) (b : V → Bool) :
    ∑ a, (productFrame U b a)ᴴ * productFrame U b a =
      (sectorDimension X Y b : ℂ) • (1 : Matrix (Config X) (Config X) ℂ) := by
  simp only [productFrame, conjTranspose_piKronecker, piKronecker_mul]
  rw [sum_piKronecker (fun v a ↦ (inclusionFrame (U v) (b v) a)ᴴ *
    inclusionFrame (U v) (b v) a)]
  simp only [(hU _).sum_inclusionFrame_source, piKronecker_pi_smul, piKronecker_one,
    sectorDimension, Nat.cast_prod]

end ManyBody.SiteExtension
