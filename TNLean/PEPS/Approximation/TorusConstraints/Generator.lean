/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Patch
public import TNLean.PEPS.Approximation.TorusConstraints.Placement

/-!
# One open-patch computation for all circumferences

The constrained matrix is formed entirely inside the patch.
After placement its generator is exactly a sum of translated terms
of the original periodic Hamiltonian.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

open SpectralFilter

/-- All translates fitting in the open patch, with no boundary terms added. -/
noncomputable abbrev localModel (d : ℕ) (h : Density (Point k) q) :=
  Interaction.translates (Window.inside (fits k d)) h

/-- Finite set of retained anchors on a square. -/
def kept (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :=
  Finset.univ.map (anchors hk hn x)

/-- The truncated Hamiltonian uses exactly these original terms. -/
noncomputable def truncated (hk : 0 < k) (hn : side k d ≤ n)
    (h : Density (Point k) q) (x : Site n) :=
  ∑ y ∈ kept hk hn x, (model ((fits k d).trans hn) h).term y

theorem local_hermitian (d : ℕ) (hh : h.IsHermitian) :
    (localModel d h).hamiltonian.IsHermitian :=
  Interaction.isHermitian_hamiltonian
    (Interaction.isHermitian_ofPlaceAlong_term _ (h := fun _ ↦ h) (fun _ ↦ hh))

theorem place_generator (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :
    placeAlong (X := Qudits _ q) (patch hn hn x) (localModel d h).hamiltonian =
      truncated hk hn h x := by
  unfold localModel Interaction.translates truncated kept
  rw [Interaction.hamiltonian_ofPlaceAlong, placeAlong_sum, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [placeAlong_placeAlong, inside_patch hk]
    rfl

theorem truncated_hermitian (hk : 0 < k) (hn : side k d ≤ n) (hh : h.IsHermitian) (x : Site n) :
    (truncated hk hn h x).IsHermitian := by
  rw [← place_generator]
  exact isHermitian_placeAlong _ (local_hermitian _ hh)

theorem place_center (hk : 0 < k) (hn : side k d ≤ n) (x : Site n) :
    placeAlong (X := Qudits _ q) (patch hn hn x) ((localModel d h).term (center k d)) =
      (model ((fits k d).trans hn) h).term x := by
  unfold localModel Interaction.translates
  rw [Interaction.ofPlaceAlong_term, placeAlong_placeAlong, inside_patch hk, anchors_center]
  rfl

/-- The actual local matrix, independent of the ambient side. -/
noncomputable def localTest (d : ℕ) (h : Density (Point k) q) (Δ J e : ℝ) :=
  probe Δ J e (localModel d h).hamiltonian ((localModel d h).term (center k d))

/-- The same positive test on every rectangular torus containing the patch. -/
noncomputable def torusTest (hm : side k d ≤ m) (hn : side k d ≤ n)
    (h : Density (Point k) q) (Δ J e : ℝ) (x : TorusVertex m n) :=
  placeAlong (X := Qudits _ q) (patch hm hn x) (localTest d h Δ J e)

theorem torusTest_eq (hk : 0 < k) (hn : side k d ≤ n) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (x : Site n) : torusTest hn hn h Δ J e x =
      probe Δ J e (truncated hk hn h x) ((model ((fits k d).trans hn) h).term x) := by
  rw [torusTest, localTest, place_probe (X := Qudits _ q) (patch hn hn x) hΔ (local_hermitian d hh),
    place_generator hk, place_center hk]

end TNLean.PEPS.TorusConstraints
