/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.SquareLatticeEdgeCount
public import TNLean.PEPS.ParentHamiltonian.Normal.GridGrowth
public import TNLean.PEPS.ParentHamiltonian.Region.RegionFullGroundSpace
public import TNLean.PEPS.ParentHamiltonian.Region.RegionPhysicalGroundSpaceTransport

/-!
# Unique ground state of a normal PEPS on an open rectangle

Let every \(H\times K\) rectangle of an open \(N_1\times N_2\) lattice be injective. The parent
interactions on the \((H+1)\times K\) and \(H\times(K+1)\) rectangles then have the PEPS as their
only common ground state (`regionParentGroundSpace_squareLattice_eq_span`). No translation
invariance is assumed. The theorem on the torus is in
`TNLean.PEPS.ParentHamiltonian.Normal.TorusUniqueness`.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095, for the square lattice with open boundary.
-/

@[expose] public section

open ManyBody (Edge SquareLatticeVertex squareLatticeGraph)

namespace TNLean.PEPS

section General

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- If every common ground state of a family of regions satisfies the condition of the whole graph,
the common ground space is spanned by the PEPS. -/
theorem regionParentGroundSpace_eq_span_of_univ {A : Tensor Γ d} {ι : Type*} (R : ι → Finset V)
    (h : ∀ ψ ∈ regionParentGroundSpace A R, SatisfiesRegionCondition A Finset.univ ψ) :
    regionParentGroundSpace A R = Submodule.span ℂ {stateCoeff A} := by
  refine le_antisymm (fun ψ hψ => ?_) ?_
  · rw [← regionParentGroundSpace_eq_span_of_full_region A (fun _ : Unit => Finset.univ)
      ⟨(), rfl⟩]
    exact (mem_regionParentGroundSpace_iff A _ ψ).mpr fun _ => h ψ hψ
  · rw [Submodule.span_singleton_le_iff_mem]
    exact stateCoeff_mem_regionParentGroundSpace A R

/-- A PEPS that is injective as a whole is not the zero vector. -/
theorem stateCoeff_ne_zero_of_injective_univ {A : Tensor Γ d}
    (h : RegionBlockedTensorInjective A Finset.univ) : stateCoeff A ≠ 0 := by
  intro h0
  let μ : RegionBoundaryConfig A Finset.univ :=
    fun e => (not_isRegionBoundaryEdge_univ e.val e.property).elim
  refine h.ne_zero μ (funext fun σ => ?_)
  change regionBlockedWeight A Finset.univ μ σ = 0
  rw [regionBlockedWeight_eq_exterior_mul_openRegionWeight, openRegionWeight_univ, h0, map_zero,
    Pi.zero_apply, mul_zero]

end General

variable {N₁ N₂ H K d : ℕ}

/-- The coordinates of the open square lattice. -/
def squareLatticeChart (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (p : ℕ × ℕ) :
    SquareLatticeVertex N₁ N₂ :=
  (Fin.ofNat N₁ p.1, Fin.ofNat N₂ p.2)

private theorem squareLatticeChart_properties [NeZero N₁] [NeZero N₂] :
    IsGridChart (squareLatticeGraph N₁ N₂) (squareLatticeChart N₁ N₂) N₁ N₂ ∧
      ∀ p ∈ gridBox 0 0 N₁ N₂, ∀ q ∈ gridBox 0 0 N₁ N₂,
        (squareLatticeGraph N₁ N₂).Adj (squareLatticeChart N₁ N₂ p) (squareLatticeChart N₁ N₂ q) →
        p.1 ≤ q.1 + 1 ∧ p.2 ≤ q.2 + 1 := by
  have hval : ∀ p ∈ gridBox 0 0 N₁ N₂, (squareLatticeChart N₁ N₂ p).1.val = p.1 ∧
      (squareLatticeChart N₁ N₂ p).2.val = p.2 := fun p hp => by
    rw [mem_gridBox] at hp
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  refine ⟨⟨fun p hp q hq h => ?_, fun p hp q hq h => ?_⟩, fun p hp q hq h => ?_⟩
  · have h₁ := hval p hp
    have h₂ := hval q hq
    rw [h] at h₁
    exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
  all_goals
    have h₁ := hval p hp
    have h₂ := hval q hq
    rw [ManyBody.squareLatticeGraph_adj, ManyBody.squareLatticeHorizontalNeighbor,
      ManyBody.squareLatticeVerticalNeighbor, Fin.ext_iff, Fin.ext_iff] at h
    omega

/-- Rectangles in coordinates are the contiguous rectangles of the lattice. -/
theorem image_squareLatticeChart_gridBox [NeZero N₁] [NeZero N₂] {x y a b : ℕ}
    (hx : x + a ≤ N₁) (hy : y + b ≤ N₂) :
    (gridBox x y a b).image (squareLatticeChart N₁ N₂) =
      squareLatticeContiguousRectangle x y a b := by
  ext v
  simp only [Finset.mem_image, mem_gridBox, mem_squareLatticeContiguousRectangle]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h₁ : (squareLatticeChart N₁ N₂ p).1.val = p.1 := Nat.mod_eq_of_lt (by omega)
    have h₂ : (squareLatticeChart N₁ N₂ p).2.val = p.2 := Nat.mod_eq_of_lt (by omega)
    omega
  · intro h
    exact ⟨(v.1.val, v.2.val), by omega, Prod.ext (Fin.ext (Nat.mod_eq_of_lt v.1.isLt))
      (Fin.ext (Nat.mod_eq_of_lt v.2.isLt))⟩

/-- **Unique ground state of a normal PEPS on an open rectangle.** Let every \(H\times K\) rectangle
be injective, and let a family of regions contain all \((H+1)\times K\) and all
\(H\times(K+1)\) rectangles. Then the common ground space of the regional parent interactions is
spanned by the PEPS, which is nonzero. The lattice has to admit at least one of these rectangles.

Source: CPGSV21, arXiv:2011.12127, Theorem `thm:4:unique-gs-L0_plus_1`, second part, lines
2087--2095, with open boundary. -/
theorem regionParentGroundSpace_squareLattice_eq_span (A : Tensor (squareLatticeGraph N₁ N₂) d)
    (hpos : ∀ e, 0 < A.bondDim e) (hH : 0 < H) (hK : 0 < K) (hN₁ : H ≤ N₁) (hN₂ : K ≤ N₂)
    (hN : H < N₁ ∨ K < N₂)
    (hinj : ∀ x y, x + H ≤ N₁ → y + K ≤ N₂ →
      RegionBlockedTensorInjective A (squareLatticeContiguousRectangle x y H K))
    {ι : Type*} (R : ι → Finset (SquareLatticeVertex N₁ N₂))
    (h₁ : ∀ x y, x + (H + 1) ≤ N₁ → y + K ≤ N₂ →
      ∃ i, R i = squareLatticeContiguousRectangle x y (H + 1) K)
    (h₂ : ∀ x y, x + H ≤ N₁ → y + (K + 1) ≤ N₂ →
      ∃ i, R i = squareLatticeContiguousRectangle x y H (K + 1)) :
    regionParentGroundSpace A R = Submodule.span ℂ {stateCoeff A} ∧ stateCoeff A ≠ 0 := by
  have : NeZero N₁ := ⟨by omega⟩
  have : NeZero N₂ := ⟨by omega⟩
  have huniv : (Finset.univ : Finset (SquareLatticeVertex N₁ N₂)) =
      (gridBox 0 0 N₁ N₂).image (squareLatticeChart N₁ N₂) := by
    rw [image_squareLatticeChart_gridBox (by omega) (by omega)]
    ext v; simp
  have hinj' : ∀ x y, x + H ≤ N₁ → y + K ≤ N₂ → RegionBlockedTensorInjective A
      ((gridBox x y H K).image (squareLatticeChart N₁ N₂)) := fun x y hx hy => by
    rw [image_squareLatticeChart_gridBox hx hy]
    exact hinj x y hx hy
  constructor
  · refine regionParentGroundSpace_eq_span_of_univ R fun ψ hψ => ?_
    rw [mem_regionParentGroundSpace_iff] at hψ
    rw [huniv]
    obtain ⟨hφ, hsucc⟩ := squareLatticeChart_properties (N₁ := N₁) (N₂ := N₂)
    have hI : ∀ {x y a b}, H ≤ a → K ≤ b → x + a ≤ N₁ → y + b ≤ N₂ → RegionBlockedTensorInjective A
        ((gridBox x y a b).image (squareLatticeChart N₁ N₂)) := fun ha hb hx hy =>
      regionBlockedTensorInjective_image_gridBox hpos hinj' ha hb hH hK hx hy
    have hw₁ : ∀ x y, x + (H + 1) ≤ N₁ → y + K ≤ N₂ → SatisfiesRegionCondition A
        ((gridBox x y (H + 1) K).image (squareLatticeChart N₁ N₂)) ψ := fun x y hx hy => by
      obtain ⟨i, hi⟩ := h₁ x y hx hy
      rw [image_squareLatticeChart_gridBox hx hy, ← hi]
      exact hψ i
    have hw₂ : ∀ x y, x + H ≤ N₁ → y + (K + 1) ≤ N₂ → SatisfiesRegionCondition A
        ((gridBox x y H (K + 1)).image (squareLatticeChart N₁ N₂)) ψ := fun x y hx hy => by
      obtain ⟨i, hi⟩ := h₂ x y hx hy
      rw [image_squareLatticeChart_gridBox hx hy, ← hi]
      exact hψ i
    have hr := fun p hp q hq h => (hsucc p hp q hq h).1
    have hu := fun p hp q hq h => (hsucc p hp q hq h).2
    rcases Nat.eq_or_lt_of_le hN₂ with rfl | hK'
    · exact hφ.grow_right hr hpos (by omega) (fun x a' ha hx => hI ha le_rfl hx (by omega)) hH
        (fun x hx => hw₁ x 0 hx (by omega)) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le hN₁ with rfl | hH'
    · exact hφ.grow_up hu hpos (by omega) (fun y b' hb hy => hI le_rfl hb (by omega) hy) hK
        (fun y hy => hw₂ 0 y (by omega) hy) hK' (by omega)
    refine hφ.grow_up hu hpos (by omega) (fun y b' hb hy => hI hN₁ hb (by omega) hy) hK
      (fun y hy => ?_) hK' (by omega)
    exact hφ.grow_right hr hpos hy (fun x a' ha hx => hI ha (Nat.le_succ K) hx hy) hH
      (fun x hx => hφ.corner hpos hH hK hinj' hw₁ hw₂ hx hy) hH' (by omega)
  · refine stateCoeff_ne_zero_of_injective_univ ?_
    rw [huniv]
    exact regionBlockedTensorInjective_image_gridBox hpos hinj' hN₁ hN₂ hH hK (by omega) (by omega)

end TNLean.PEPS
