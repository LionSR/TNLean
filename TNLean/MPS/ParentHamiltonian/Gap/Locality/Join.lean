/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.FreeCut

/-!
# Propagation through a tree of decoupled Hamiltonians

Suppose the spectral cut is insensitive to changes of the energy in
each of two disjoint regions. A single Hamiltonian in the perturbation
window, decoupled across both regions and the remaining sites, suffices
to propagate insensitivity to the union. Sites left entirely idle by
that Hamiltonian may be added to the union for free.

At the root this contradicts nontriviality of the cut. The argument
only uses the total operator and allows joint approximations that
are better than a sum of separate norm bounds. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S U : Finset V}
  {A B C H : Matrix (Config X) (Config X) ℂ} {E δ w : ℝ}

/-- Throughout the allowed window a level in the region `D` can be
changed arbitrarily without crossing the cutoff, as long as the
Hamiltonian is decoupled across `D`. -/
def IsFreeCut (H : Matrix (Config X) (Config X) ℂ) (E w : ℝ) (D : Finset V) : Prop :=
  ∀ A B : Matrix (Config X) (Config X) ℂ, A.IsHermitian → B.IsHermitian →
    A ∈ supportedOperators X D → B ∈ supportedOperators X Dᶜ →
    A + B ≤ H → H ≤ A + B + w • 1 → CutInsensitive A B E

namespace IsFreeCut

/-- It suffices to check insensitivity at one decoupled operator. -/
theorem of_witness {hH : H.IsHermitian} (h : hH.SpectralCut E δ) (hw : w < δ)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hmA : A ∈ supportedOperators X D) (hmB : B ∈ supportedOperators X Dᶜ)
    (hl : A + B ≤ H) (hu : H ≤ A + B + w • 1) (hf : CutInsensitive A B E) :
    IsFreeCut H E w D :=
  fun _ _ hc hd hmC hmF hl' hu' ↦ cutInsensitive_transfer h hw ha hb hc hd hmA hmB
    hmC hmF disjoint_compl_right hl hu hl' hu' hf

theorem merge (hD : IsFreeCut H E w D) (hS : IsFreeCut H E w S)
    {hH : H.IsHermitian} (h : hH.SpectralCut E δ) (hw : w < δ)
    (hd : Disjoint D S) (hU : D ∪ S ⊆ U)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian)
    (hmA : A ∈ supportedOperators X D) (hmB : B ∈ supportedOperators X S)
    (hmC : C ∈ supportedOperators X Uᶜ)
    (hl : A + B + C ≤ H) (hu : H ≤ A + B + C + w • 1) :
    IsFreeCut H E w U := by
  have hDU : D ⊆ U := subset_union_left.trans hU
  have hSU : S ⊆ U := subset_union_right.trans hU
  have hDR : Disjoint D Uᶜ := disjoint_compl_right.mono_left hDU
  have hSR : Disjoint S Uᶜ := disjoint_compl_right.mono_left hSU
  have hmBC : B + C ∈ supportedOperators X Dᶜ :=
    add_mem (supportedOperators_mono (subset_compl_iff_disjoint_left.mpr hd) hmB)
      (supportedOperators_mono (compl_subset_compl.mpr hDU) hmC)
  have hmAC : A + C ∈ supportedOperators X Sᶜ :=
    add_mem (supportedOperators_mono (subset_compl_iff_disjoint_left.mpr hd.symm) hmA)
      (supportedOperators_mono (compl_subset_compl.mpr hSU) hmC)
  have he : B + (A + C) = A + B + C := by abel
  have h₁ := hD A (B + C) ha (hb.add hc) hmA hmBC (by rwa [← add_assoc])
    (by rwa [← add_assoc A B C])
  have h₂ := hS B (A + C) hb (ha.add hc) hmB hmAC (by rwa [he]) (by rwa [he])
  exact of_witness h hw (ha.add hb) hc
    (add_mem (supportedOperators_mono hDU hmA) (supportedOperators_mono hSU hmB)) hmC
    hl hu (cutInsensitive_add ha hb hc hmA hmB hmC hd hDR hSR h₁ h₂)

variable [Nonempty (Config X)]

theorem empty {hH : H.IsHermitian} (h : hH.SpectralCut E δ) (hw : w < δ) (hw₀ : 0 ≤ w) :
    IsFreeCut H E w ∅ :=
  of_witness (A := 0) (B := H) h hw isHermitian_zero hH (zero_mem _) (by simp)
    (by simp) (by rw [zero_add]; exact le_add_of_nonneg_right (smul_nonneg hw₀ zero_le_one))
    (cutInsensitive_zero H E)

theorem not_univ {hH : H.IsHermitian} (h : hH.SpectralCut E δ) (hw₀ : 0 ≤ w) :
    ¬ IsFreeCut H E w univ := fun hf ↦
  h.not_cutInsensitive_zero (hf H 0 hH isHermitian_zero (by simp) (zero_mem _) (by simp)
    (by rw [add_zero]; exact le_add_of_nonneg_right (smul_nonneg hw₀ zero_le_one)))

end IsFreeCut

end ManyBody
