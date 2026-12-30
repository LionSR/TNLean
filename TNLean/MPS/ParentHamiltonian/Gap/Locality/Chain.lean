/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Attainment
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Chain
public import QICLean.ManyBody.Sites.Lattice.ChainCut

/-!
# Sharp gap bounds for open nearest-neighbour chains

For unit positive bonds every spectral gap is at most two, for all
multiplicities. A single interior site with its two incident penalties
attains the bound. A ground multiplicity not divisible by the local
dimension forces the smaller bound one. An excited state is required
because a scalar Hamiltonian satisfies every positive gap predicate.

These are project results with the positive normalization used by
Arad–Landau–Vazirani–Vidick, arXiv:1602.08828v2, Assumption (DG).
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {L q : ℕ} {Φ : BondInteraction L q} {E δ : ℝ}

/-- Every half-open interval of chain sites is order-convex. -/
theorem ordConnected_interval (L a b : ℕ) : Set.OrdConnected (interval L a b : Set (Fin L)) := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  exact mem_interval.mpr ⟨(mem_interval.mp hx).1.trans hz.1,
    (show z.val ≤ y.val from hz.2).trans_lt (mem_interval.mp hy).2⟩

namespace BondInteraction

/-- The natural path layout charges at most two bonds at each node. -/
theorem hasTreeLayout_two (L : ℕ) :
    HasTreeLayout (fun i : Fin (L - 1) ↦ interval L i.val (i.val + 2)) (fun _ ↦ 1) 2 univ := by
  refine .of_intervals (fun i ↦ ordConnected_interval _ _ _) (by simp) fun v ↦ ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_filter_mem_bond_le_two univ v

/-- Absolute ceiling for every actual gap, independent of the
number of eigenvalues below it. -/
theorem spectralCut_le_two {hH : Φ.hamiltonian.IsHermitian} (h : hH.SpectralCut E δ)
    {c : Fin (L - 1) → ℂ} (hc : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ 1) :
    δ ≤ 2 :=
  Interaction.spectralCut_le_of_centered_treeLayout h (by norm_num) hc (hasTreeLayout_two L)

/-- Unit positive bonds have ground gap at most two. -/
theorem gap_le_two (h₀ : ∀ i, 0 ≤ Φ.term i) (h₁ : ∀ i, Φ.term i ≤ 1)
    (hg : IsGapped Φ.hamiltonian E δ) (ht : groundSpace Φ.hamiltonian E ≠ ⊤) : δ ≤ 2 :=
  Interaction.gap_le_of_treeLayout hg ht (by norm_num) h₀
    (fun i ↦ by simpa using h₁ i) (hasTreeLayout_two L)

/-- Both the local ceiling and the divisibility obstruction in a
single bound. -/
theorem gap_le_of_ground_multiplicity [NeZero q]
    (h₀ : ∀ i, 0 ≤ Φ.term i) (h₁ : ∀ i, Φ.term i ≤ 1)
    (hg : IsGapped Φ.hamiltonian E δ) (ht : groundSpace Φ.hamiltonian E ≠ ⊤) :
    δ ≤ if q ∣ Module.finrank ℂ (groundSpace Φ.hamiltonian E) then 2 else 1 := by
  split
  · exact gap_le_two h₀ h₁ hg ht
  · rename_i hd
    have hl : 1 ≤ L := by
      by_contra! h
      have hlt := Submodule.finrank_lt ht
      have hpos := Submodule.one_le_finrank_iff.mpr hg.1
      have he : q ^ L = 1 := by rw [show L = 0 by omega, pow_zero]
      simp only [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, he] at hlt
      omega
    by_contra! h
    exact hd (by simpa using pow_dvd_finrank_ground_of_lt_gap h₀ h₁ hg hl (by simpa))

/-- The constant two is optimal for every open chain with at least
three sites and at least two local levels. -/
theorem isGreatest_admitsSpectralGap (hL : 3 ≤ L) (hq : 2 ≤ q) :
    IsGreatest {δ | AdmitsSpectralGap (fun _ : Fin L ↦ Fin q)
      (fun i : Fin (L - 1) ↦ interval L i.val (i.val + 2)) (fun _ ↦ 1) δ} 2 := by
  have : Nontrivial (Fin q) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let v : Fin L := ⟨1, by omega⟩
  let x : Fin (L - 1) := ⟨0, by omega⟩
  let y : Fin (L - 1) := ⟨1, by omega⟩
  refine isGreatest_admitsSpectralGap_of_treeLayout _ (by simp) (hasTreeLayout_two L)
    v (by norm_num) ?_
  have he : (univ.filter fun i : Fin (L - 1) ↦ v ∈ interval L i.val (i.val + 2)) = {x, y} := by
    ext i
    simp [v, x, y, mem_interval, Fin.ext_iff]
    omega
  rw [he, sum_const, card_pair (show x ≠ y by simp [x, y])]
  norm_num

end BondInteraction

end ManyBody
