/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Examples.CZX.CZXArbitraryRegionDensity
import TNLean.PEPS.ParentHamiltonian.Region.RegionParentInteraction

/-!
# CZX PEPS: cylinders, disjoint factorization, checkerboard separation, and parent completeness

On any `width × height` torus (`width, height ≥ 3`):
1. Plaquette-disjoint factorization `F_{R₁ ∪ R₂} ≅ F_{R₁} ⊗ F_{R₂}`,
   `ρ_{R₁ ∪ R₂}^norm ≅ ρ_{R₁}^norm ⊗ ρ_{R₂}^norm`, and exact entropy additivity.
2. Full-width cylinders `czxCylinder y₀ k` (`0 < k < height`): `|∂_plaq| = 2 * width`,
   `|I_R| = (k - 1) * width`, no `SimpleDualBoundary`, rank `2 ^ (2 * width)`, entropies
   `2 * width * log 2`, decoupled intertwiner `U_R * V_cyl = V_cyl * (O_width(A) ⊗ O_width(A))`
   for all `width ≥ 3`, paired SRE invariance, and two-site blocking for `width = 2 m`.
3. Strict checkerboard separation on `{(0, 0), (1, 1)}` and `2 × 2` plaquette parent-Hamiltonian
   completeness (`regionParentGroundSpace = span {stateCoeff}`).

**Scope restriction (simple torus graph):** `width, height ≥ 3`;
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.
**Local fix (CZX bond orientation / two-site blocking):**
`docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`,
`docs/paper-gaps/rmp_peps_czx_boundary_chain.tex`.
Source: arXiv:1106.4752, §§III–IV (Fig. 4(c)); arXiv:2011.12127, §IV.C.1 and Appendix A.
-/

noncomputable section
open ManyBody (Edge)
open MPOTensor MPOTensor.GroupFamily
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace TNLean.PEPS

private theorem zmod_natCast_eq_iff {n a b : ℕ} [NeZero n] (ha : a < n) (hb : b < n) :
    (a : ZMod n) = (b : ZMod n) ↔ a = b :=
  ⟨fun h ↦ by have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha,
    ZMod.val_natCast_of_lt hb] at this, fun h ↦ by rw [h]⟩
private theorem zmod_two_ne_zero {n : ℕ} [NeZero n] [Fact (2 < n)] : (2 : ZMod n) ≠ 0 := fun h ↦ by
  have hn := Fact.out (p := 2 < n)
  have := (zmod_natCast_eq_iff hn (by omega : 0 < n)).mp (by simpa using h); omega
private theorem fin_add_one_natCast_zmod {n : ℕ} [NeZero n] (i : Fin n) :
    (((i + 1 : Fin n).val : ℕ) : ZMod n) = (i.val : ZMod n) + 1 := by
  change (((i.val + 1 % n) % n : ℕ) : ZMod n) = _
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_one]
private def finsetUnionEquivSum {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) :
    {x // x ∈ s ∪ t} ≃ {x // x ∈ s} ⊕ {x // x ∈ t} where
  toFun x := if hx : x.val ∈ s then Sum.inl ⟨x.val, hx⟩
    else Sum.inr ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩
  invFun | Sum.inl x => ⟨x.val, Finset.mem_union_left t x.property⟩
         | Sum.inr x => ⟨x.val, Finset.mem_union_right s x.property⟩
  left_inv x := by by_cases hx : x.val ∈ s <;> simp [hx]
  right_inv | Sum.inl x => by simp [x.property]
            | Sum.inr x => by simp [Finset.disjoint_right.mp h x.property]

/- Unification of spin configurations over these plaquette sets must not unfold the sets, and
unification of open-region weights must not unfold their defining sums. -/
attribute [local irreducible] czxInteriorPlaquettes czxBoundaryPlaquettes czxTouchedPlaquettes
  openRegionWeight

-- These simplification lemmas search for side conditions at every explicit finite set and at every
-- existential statement below.
attribute [-simp] Finset.insert_eq_of_mem IsEmpty.exists_iff

/-! ### Pure torus geometry and paired-boundary cylinder operators -/
section PureGeometry
variable {width height : ℕ}
private theorem coords_of_mem_czxPlaquetteCorners {p v : TorusVertex width height}
    (hv : v ∈ czxPlaquetteCorners p) :
    (v.1 = p.1 - 1 ∨ v.1 = p.1) ∧ (v.2 = p.2 - 1 ∨ v.2 = p.2) := by
  simp only [czxPlaquetteCorners, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · exact ⟨Or.inr rfl, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · exact ⟨Or.inr rfl, Or.inr rfl⟩
theorem not_isCheckerboardPlaquette_czxPlaquetteCorners (p q : TorusVertex width height) :
    ¬ IsCheckerboardPlaquette (czxPlaquetteCorners p) q := by
  have hm (v : TorusVertex width height) : v ∈ czxPlaquetteCorners p ↔
      (v.1 = p.1 - 1 ∨ v.1 = p.1) ∧ (v.2 = p.2 - 1 ∨ v.2 = p.2) := by
    simp only [czxPlaquetteCorners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; tauto
  rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, _, h4⟩)
  · rw [hm] at h1 h2 h3; exact h2 ⟨h3.1, h1.2⟩
  · rw [hm] at h1 h2 h4; exact h1 ⟨h4.1, h2.2⟩
/-- Explicit two-site checkerboard corner `{(0, 0), (1, 1)}`. -/
def czxCheckerboardCorner : Finset (TorusVertex width height) :=
  {((0 : ZMod width), (0 : ZMod height)), ((1 : ZMod width), (1 : ZMod height))}
/-- The coupled double-chain CZX operator squares to `1` at every positive length (even or odd). -/
theorem mpo_reviewCZXTensor_kronecker_self_sq (N : ℕ) [NeZero N] :
    (MPOTensor.mpo CZXCompression.reviewCZXTensor N ⊗ₖ
        MPOTensor.mpo CZXCompression.reviewCZXTensor N) *
      (MPOTensor.mpo CZXCompression.reviewCZXTensor N ⊗ₖ
        MPOTensor.mpo CZXCompression.reviewCZXTensor N) = 1 := by
  rw [← Matrix.mul_kronecker_mul, CZXCompression.mpo_reviewCZXTensor_mul_self,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
/-- The paired-boundary SRE state `∑_c |c, c⟩` on the two boundaries of a cylinder.
Source: arXiv:1106.4752, Section IV, Fig. 4(c), lines 383–392. -/
def czxCylinderPairedBoundaryState (N : ℕ) : ((Fin N → Fin 2) × (Fin N → Fin 2)) → ℂ :=
  fun p ↦ if p.1 = p.2 then 1 else 0
/-- The decoupled double-chain cylinder boundary operator leaves `∑_c |c, c⟩` invariant. -/
theorem mpo_reviewCZXTensor_kronecker_self_mulVec_pairedState (N : ℕ) [NeZero N] :
    (MPOTensor.mpo CZXCompression.reviewCZXTensor N ⊗ₖ
        MPOTensor.mpo CZXCompression.reviewCZXTensor N) *ᵥ czxCylinderPairedBoundaryState N =
      czxCylinderPairedBoundaryState N := by
  have hinv (s : Fin N → Fin 2) : CZXCompression.spinFlip N (CZXCompression.spinFlip N s) = s :=
    funext fun i ↦ by simp [CZXCompression.spinFlip_apply]
  ext ⟨s₁, s₂⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    CZXCompression.mpo_reviewCZXTensor_apply, czxCylinderPairedBoundaryState]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (CZXCompression.spinFlip N s₁)
      (fun t₁ _ ht₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [show s₁ ≠ CZXCompression.spinFlip N t₁ from fun h ↦ ht₁ (by rw [h, hinv])]) (by simp),
    Finset.sum_eq_single (CZXCompression.spinFlip N s₂) (fun t₂ _ ht₂ ↦ by
      simp [show s₂ ≠ CZXCompression.spinFlip N t₂ from fun h ↦ ht₂ (by rw [h, hinv])]) (by simp)]
  simp only [hinv, ↓reduceIte, (CZXCompression.spinFlip N).injective.eq_iff]
  by_cases hs : s₁ = s₂
  · subst hs; simp only [↓reduceIte, mul_one, ← pow_add, ← two_mul, pow_mul]; norm_num
  · simp [hs]

variable [NeZero width] [NeZero height] {R₁ R₂ : Finset (TorusVertex width height)}
theorem disjoint_of_disjoint_czxTouchedPlaquettes
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) : Disjoint R₁ R₂ :=
  Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hdisj
    ((mem_czxTouchedPlaquettes R₁ v).mpr ⟨v, by simp [czxPlaquetteCorners], hv₁⟩)
    ((mem_czxTouchedPlaquettes R₂ v).mpr ⟨v, by simp [czxPlaquetteCorners], hv₂⟩)
private theorem mem_union_iff_left_of_touched
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂))
    {p v : TorusVertex width height} (hp : p ∈ czxTouchedPlaquettes R₁)
    (hv : v ∈ czxPlaquetteCorners p) : v ∈ R₁ ∪ R₂ ↔ v ∈ R₁ :=
  ⟨fun h ↦ (Finset.mem_union.mp h).resolve_right fun hv₂ ↦ Finset.disjoint_left.mp hdisj hp
    ((mem_czxTouchedPlaquettes R₂ p).mpr ⟨v, hv, hv₂⟩), Finset.mem_union_left R₂⟩
theorem czxInteriorPlaquettes_union_of_disjoint_touched
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    czxInteriorPlaquettes (R₁ ∪ R₂) = czxInteriorPlaquettes R₁ ∪ czxInteriorPlaquettes R₂ := by
  ext p; simp only [mem_czxInteriorPlaquettes, Finset.mem_union]
  refine ⟨fun hsub ↦ ?_, fun h ↦ h.elim (·.trans Finset.subset_union_left)
    (·.trans Finset.subset_union_right)⟩
  rcases Finset.mem_union.mp (hsub (by simp [czxPlaquetteCorners] : p ∈ czxPlaquetteCorners p))
    with hp₁ | hp₂
  · exact Or.inl fun v hv ↦ (mem_union_iff_left_of_touched hdisj
      ((mem_czxTouchedPlaquettes R₁ p).mpr ⟨p, by simp [czxPlaquetteCorners], hp₁⟩) hv).mp (hsub hv)
  · exact Or.inr fun v hv ↦ (mem_union_iff_left_of_touched hdisj.symm
      ((mem_czxTouchedPlaquettes R₂ p).mpr ⟨p, by simp [czxPlaquetteCorners], hp₂⟩) hv).mp
      (Finset.union_comm R₁ R₂ ▸ hsub hv)
theorem czxBoundaryPlaquettes_union_of_disjoint_touched
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    czxBoundaryPlaquettes (R₁ ∪ R₂) = czxBoundaryPlaquettes R₁ ∪ czxBoundaryPlaquettes R₂ := by
  ext p; simp only [mem_czxBoundaryPlaquettes, Finset.mem_union]
  refine ⟨fun ⟨⟨v, hv, hvU⟩, ⟨w, hw, hwR⟩⟩ ↦ hvU.elim
      (fun h1 ↦ Or.inl ⟨⟨v, hv, h1⟩, ⟨w, hw, fun h ↦ hwR (Or.inl h)⟩⟩)
      (fun h2 ↦ Or.inr ⟨⟨v, hv, h2⟩, ⟨w, hw, fun h ↦ hwR (Or.inr h)⟩⟩),
    fun h ↦ h.elim
      (fun ⟨⟨v, hv, h1⟩, ⟨w, hw, hw1⟩⟩ ↦ ⟨⟨v, hv, Or.inl h1⟩, ⟨w, hw, fun h' ↦ hw1
        ((mem_union_iff_left_of_touched hdisj
          ((mem_czxTouchedPlaquettes R₁ p).mpr ⟨v, hv, h1⟩) hw).mp (Finset.mem_union.mpr h'))⟩⟩)
      (fun ⟨⟨v, hv, h2⟩, ⟨w, hw, hw2⟩⟩ ↦ ⟨⟨v, hv, Or.inr h2⟩, ⟨w, hw, fun h' ↦ hw2
        ((mem_union_iff_left_of_touched hdisj.symm
          ((mem_czxTouchedPlaquettes R₂ p).mpr ⟨v, hv, h2⟩) hw).mp
          (Finset.union_comm R₁ R₂ ▸ Finset.mem_union.mpr h'))⟩⟩)⟩
theorem disjoint_czxInteriorPlaquettes_of_disjoint_touched
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    Disjoint (czxInteriorPlaquettes R₁) (czxInteriorPlaquettes R₂) :=
  hdisj.mono (czxTouchedPlaquettes_eq_union R₁ ▸ Finset.subset_union_left)
    (czxTouchedPlaquettes_eq_union R₂ ▸ Finset.subset_union_left)
theorem disjoint_czxBoundaryPlaquettes_of_disjoint_touched
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    Disjoint (czxBoundaryPlaquettes R₁) (czxBoundaryPlaquettes R₂) :=
  hdisj.mono (czxTouchedPlaquettes_eq_union R₁ ▸ Finset.subset_union_right)
    (czxTouchedPlaquettes_eq_union R₂ ▸ Finset.subset_union_right)
/-- Splitting physical configurations on a disjoint union `R₁ ∪ R₂` into pairs. -/
noncomputable def czxDisjointUnionPhysicalEquiv (hR : Disjoint R₁ R₂) :
    RegionPhysicalConfig (d := 16) (R₁ ∪ R₂) ≃
      RegionPhysicalConfig (d := 16) R₁ × RegionPhysicalConfig (d := 16) R₂ :=
  (Equiv.arrowCongr (finsetUnionEquivSum hR) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
/-- Splitting boundary-plaquette spins on a plaquette-disjoint union `R₁ ∪ R₂` into pairs. -/
noncomputable def czxDisjointUnionBoundaryEquiv
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    ({p // p ∈ czxBoundaryPlaquettes (R₁ ∪ R₂)} → Fin 2) ≃
      ({p // p ∈ czxBoundaryPlaquettes R₁} → Fin 2) ×
        ({p // p ∈ czxBoundaryPlaquettes R₂} → Fin 2) :=
  ((Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by
      rw [czxBoundaryPlaquettes_union_of_disjoint_touched hdisj]) (Equiv.refl _)).trans
    (Equiv.arrowCongr (finsetUnionEquivSum
      (disjoint_czxBoundaryPlaquettes_of_disjoint_touched hdisj)) (Equiv.refl _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Full-width horizontal cylinder of `k` consecutive rows starting at `y₀` on the torus.
Source: arXiv:1106.4752, Section IV, Fig. 4(c), lines 357–390. -/
def czxCylinder (y₀ : ZMod height) (k : ℕ) : Finset (TorusVertex width height) :=
  Finset.univ.filter fun v ↦ ∃ j : Fin k, v.2 = y₀ + (j.val : ZMod height)
theorem mem_czxCylinder_iff (y₀ : ZMod height) (k : ℕ) (v : TorusVertex width height) :
    v ∈ czxCylinder (width := width) y₀ k ↔
      ∃ j : Fin k, v.2 = y₀ + (j.val : ZMod height) := by simp [czxCylinder]
theorem not_isCheckerboardPlaquette_czxCylinder (y₀ : ZMod height) (k : ℕ)
    (p : TorusVertex width height) :
    ¬ IsCheckerboardPlaquette (czxCylinder (width := width) y₀ k) p := by
  rintro (⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩)
  · exact h2 (by simpa [mem_czxCylinder_iff] using h1)
  · exact h1 (by simpa [mem_czxCylinder_iff] using h2)
private theorem cyl_bottom_ne_top (y₀ : ZMod height) {k : ℕ} (hk0 : 0 < k) (hk : k < height) :
    y₀ ≠ y₀ + (k : ZMod height) := fun h ↦ by
  have := (zmod_natCast_eq_iff (Nat.zero_lt_of_lt hk) hk).mp
    (by have := congrArg (· - y₀) h; simpa using this); omega
private theorem cyl_row_bottom_iff (y₀ y : ZMod height) {k : ℕ} (hk0 : 0 < k) (hk : k < height) :
    ((∃ j : Fin k, y = y₀ + (j.val : ZMod height)) ∧
      ¬ ∃ j : Fin k, y - 1 = y₀ + (j.val : ZMod height)) ↔ y = y₀ := by
  constructor
  · rintro ⟨⟨j, rfl⟩, hnot⟩; by_cases hj : j.val = 0
    · simp [hj]
    · exfalso; refine hnot ⟨⟨j.val - 1, by omega⟩, ?_⟩
      change y₀ + (j.val : ZMod height) - 1 = y₀ + ((j.val - 1 : ℕ) : ZMod height)
      rw [← show ((j.val - 1 + 1 : ℕ) : ZMod height) = (j.val : ZMod height) from by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)], Nat.cast_add, Nat.cast_one]; ring
  · intro hy; rw [hy]; refine ⟨⟨⟨0, hk0⟩, by simp⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    have := (zmod_natCast_eq_iff (by omega : j.val + 1 < height) (Nat.zero_lt_of_lt hk)).mp
      (by have := congrArg (fun x ↦ x - y₀ + 1) hj; push_cast; linear_combination -this); omega
private theorem cyl_row_top_iff (y₀ y : ZMod height) {k : ℕ} (hk0 : 0 < k) (hk : k < height) :
    ((∃ j : Fin k, y - 1 = y₀ + (j.val : ZMod height)) ∧
      ¬ ∃ j : Fin k, y = y₀ + (j.val : ZMod height)) ↔ y = y₀ + (k : ZMod height) := by
  constructor
  · rintro ⟨⟨j, hj⟩, hnot⟩
    have hy : y = y₀ + ((j.val + 1 : ℕ) : ZMod height) := by
      have := congrArg (· + 1) hj; push_cast; linear_combination this
    by_cases hj' : j.val + 1 < k
    · exact absurd ⟨⟨j.val + 1, hj'⟩, hy⟩ hnot
    · rw [hy, show j.val + 1 = k by omega]
  · intro hy; rw [hy]; refine ⟨⟨⟨k - 1, by omega⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    · change y₀ + (k : ZMod height) - 1 = y₀ + ((k - 1 : ℕ) : ZMod height)
      rw [← show ((k - 1 + 1 : ℕ) : ZMod height) = (k : ZMod height) from by
        rw [Nat.sub_add_cancel hk0], Nat.cast_add, Nat.cast_one]; ring
    · have := (zmod_natCast_eq_iff hk (lt_trans j.isLt hk)).mp
        (by have := congrArg (· - y₀) hj; simpa using this); omega
theorem mem_czxBoundaryPlaquettes_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) (p : TorusVertex width height) :
    p ∈ czxBoundaryPlaquettes (czxCylinder (width := width) y₀ k) ↔
      p.2 = y₀ ∨ p.2 = y₀ + (k : ZMod height) := by
  rw [mem_czxBoundaryPlaquettes, ← cyl_row_bottom_iff y₀ p.2 hk0 hk,
    ← cyl_row_top_iff y₀ p.2 hk0 hk]
  simp only [mem_czxCylinder_iff]
  constructor
  · rintro ⟨⟨u, hu, huR⟩, ⟨v, hv, hvR⟩⟩
    rcases (coords_of_mem_czxPlaquetteCorners hu).2 with h | h <;>
      rcases (coords_of_mem_czxPlaquetteCorners hv).2 with h' | h' <;>
      rw [h] at huR <;> rw [h'] at hvR
    · exact absurd huR hvR
    · exact Or.inr ⟨huR, hvR⟩
    · exact Or.inl ⟨huR, hvR⟩
    · exact absurd huR hvR
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨p, by simp [czxPlaquetteCorners], h1⟩,
        ⟨(p.1, p.2 - 1), by simp [czxPlaquetteCorners], h2⟩⟩
    · exact ⟨⟨(p.1, p.2 - 1), by simp [czxPlaquetteCorners], h1⟩,
        ⟨p, by simp [czxPlaquetteCorners], h2⟩⟩
theorem mem_czxInteriorPlaquettes_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) (p : TorusVertex width height) :
    p ∈ czxInteriorPlaquettes (czxCylinder (width := width) y₀ k) ↔
      ∃ j : Fin (k - 1), p.2 = y₀ + ((j.val + 1 : ℕ) : ZMod height) := by
  rw [mem_czxInteriorPlaquettes]
  simp only [czxPlaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    mem_czxCylinder_iff]
  refine ⟨fun ⟨h1, _, _, ⟨j, hj⟩⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · by_cases hj0 : j.val = 0
    · exact absurd h1 ((cyl_row_bottom_iff y₀ p.2 hk0 hk).mpr (by simpa [hj0] using hj)).2
    · exact ⟨⟨j.val - 1, by omega⟩, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]⟩
  · have hp : p.2 - 1 = y₀ + (j.val : ZMod height) := by rw [hj]; push_cast; ring
    exact ⟨⟨⟨j.val, by omega⟩, hp⟩, ⟨⟨j.val, by omega⟩, hp⟩,
      ⟨⟨j.val + 1, by omega⟩, hj⟩, ⟨⟨j.val + 1, by omega⟩, hj⟩⟩
/-- Disjoint union of the bottom and top length-`width` boundary rings of `czxCylinder y₀ k`. -/
noncomputable def czxCylinderBoundaryPlaquetteEquiv (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    Fin width ⊕ Fin width ≃
      {p // p ∈ czxBoundaryPlaquettes (czxCylinder (width := width) y₀ k)} :=
  Equiv.ofBijective
    (fun | Sum.inl i => ⟨((i.val : ZMod width), y₀),
            (mem_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk _).mpr (Or.inl rfl)⟩
         | Sum.inr i => ⟨((i.val : ZMod width), y₀ + (k : ZMod height)),
            (mem_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk _).mpr (Or.inr rfl)⟩)
    ⟨by rintro (i₁ | i₁) (i₂ | i₂) h <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
        · exact congrArg Sum.inl (Fin.ext ((zmod_natCast_eq_iff i₁.isLt i₂.isLt).mp h.1))
        · exact absurd h.2 (cyl_bottom_ne_top y₀ hk0 hk)
        · exact absurd h.2.symm (cyl_bottom_ne_top y₀ hk0 hk)
        · exact congrArg Sum.inr (Fin.ext ((zmod_natCast_eq_iff i₁.isLt i₂.isLt).mp h.1)),
     by rintro ⟨⟨x, y⟩, hp⟩; let xi : Fin width := ⟨x.val, x.val_lt⟩
        rcases (mem_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk (x, y)).mp hp with hy | hy
        · exact ⟨Sum.inl xi, Subtype.ext (Prod.ext (ZMod.natCast_zmod_val x) hy.symm)⟩
        · exact ⟨Sum.inr xi, Subtype.ext (Prod.ext (ZMod.natCast_zmod_val x) hy.symm)⟩⟩
theorem card_czxBoundaryPlaquettes_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    (czxBoundaryPlaquettes (czxCylinder (width := width) y₀ k)).card = 2 * width := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (czxCylinderBoundaryPlaquetteEquiv y₀ hk0 hk),
    Fintype.card_sum, Fintype.card_fin]; omega
theorem card_czxInteriorPlaquettes_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    (czxInteriorPlaquettes (czxCylinder (width := width) y₀ k)).card = (k - 1) * width := by
  let f : Fin (k - 1) → ZMod height := fun j ↦ y₀ + ((j.val + 1 : ℕ) : ZMod height)
  have hEq : czxInteriorPlaquettes (czxCylinder (width := width) y₀ k) =
      (Finset.univ : Finset (ZMod width)) ×ˢ (Finset.univ.image f) := by
    ext p; simp [mem_czxInteriorPlaquettes_czxCylinder y₀ hk0 hk, f, eq_comm]
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ Fin.ext (by
    have h0 : ((j₁.val + 1 : ℕ) : ZMod height) = ((j₂.val + 1 : ℕ) : ZMod height) := by
      have := congrArg (· - y₀) h; dsimp only [f] at this; simpa using this
    have := (zmod_natCast_eq_iff (by omega : j₁.val + 1 < height)
      (by omega : j₂.val + 1 < height)).mp h0; omega)
  rw [hEq, Finset.card_product, Finset.card_univ, ZMod.card,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, mul_comm]
/-- Splitting boundary-plaquette spins of `czxCylinder y₀ k` into bottom and top rings. -/
noncomputable def czxCylinderBoundarySpinEquiv (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    ({p // p ∈ czxBoundaryPlaquettes (czxCylinder (width := width) y₀ k)} → Fin 2) ≃
      (Fin width → Fin 2) × (Fin width → Fin 2) :=
  (Equiv.arrowCongr (czxCylinderBoundaryPlaquetteEquiv y₀ hk0 hk).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

end PureGeometry

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 2 < height); omega⟩

/-! ### Disconnected-region tensor factorization and entropy additivity -/
section DisjointUnion
variable {R₁ R₂ : Finset (TorusVertex width height)}
/-- **Boundary-map factorization on plaquette-disjoint unions:** `F_{R₁ ∪ R₂} ≅ F_{R₁} ⊗ F_{R₂}`. -/
theorem czxRegionBoundaryMatrix_union_eq_kronecker
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    Matrix.reindex
        (czxDisjointUnionPhysicalEquiv (disjoint_of_disjoint_czxTouchedPlaquettes hdisj))
        (czxDisjointUnionBoundaryEquiv hdisj) (czxRegionBoundaryMatrix (R₁ ∪ R₂)) =
      Matrix.kroneckerMap (· * ·) (czxRegionBoundaryMatrix R₁) (czxRegionBoundaryMatrix R₂) := by
  classical
  have hR := disjoint_of_disjoint_czxTouchedPlaquettes hdisj
  have hI_eq := czxInteriorPlaquettes_union_of_disjoint_touched hdisj
  have hB_eq := czxBoundaryPlaquettes_union_of_disjoint_touched hdisj
  ext ⟨σ₁, σ₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    czxRegionBoundaryMatrix_apply_eq_ite]
  let σ := (czxDisjointUnionPhysicalEquiv hR).symm (σ₁, σ₂)
  let c := (czxDisjointUnionBoundaryEquiv hdisj).symm (c₁, c₂)
  have hσL (v : {v // v ∈ R₁}) : σ ⟨v.val, Finset.mem_union_left _ v.property⟩ = σ₁ v := by
    simp [σ, czxDisjointUnionPhysicalEquiv, finsetUnionEquivSum, v.property]
  have hσR (v : {v // v ∈ R₂}) : σ ⟨v.val, Finset.mem_union_right _ v.property⟩ = σ₂ v := by
    simp [σ, czxDisjointUnionPhysicalEquiv, finsetUnionEquivSum,
      Finset.disjoint_right.mp hR v.property]
  have hEq₁ (qI) : (fun v : {v // v ∈ R₁} ↦ czxRegionPlaquettePhysical (R₁ ∪ R₂) qI c
      ⟨v.val, Finset.mem_union_left _ v.property⟩) =
      czxRegionPlaquettePhysical R₁
        (fun p ↦ qI ⟨p.val, hI_eq ▸ Finset.mem_union_left _ p.property⟩) c₁ :=
    czxRegionPlaquettePhysical_eq_of_eq R₁ _ _ c₁
      (fun p ↦ by simp [czxRegionPlaquetteAssign, hI_eq, p.property]) fun p ↦ by
        have hpB : p.val ∈ czxBoundaryPlaquettes (R₁ ∪ R₂) :=
          hB_eq ▸ Finset.mem_union_left _ p.property
        simp [czxRegionPlaquetteAssign, Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary
          (R₁ ∪ R₂)) hpB, hpB, c, czxDisjointUnionBoundaryEquiv, finsetUnionEquivSum, p.property]
  have hEq₂ (qI) : (fun v : {v // v ∈ R₂} ↦ czxRegionPlaquettePhysical (R₁ ∪ R₂) qI c
      ⟨v.val, Finset.mem_union_right _ v.property⟩) =
      czxRegionPlaquettePhysical R₂
        (fun p ↦ qI ⟨p.val, hI_eq ▸ Finset.mem_union_right _ p.property⟩) c₂ :=
    czxRegionPlaquettePhysical_eq_of_eq R₂ _ _ c₂
      (fun p ↦ by simp [czxRegionPlaquetteAssign, hI_eq, p.property]) fun p ↦ by
        have hpB : p.val ∈ czxBoundaryPlaquettes (R₁ ∪ R₂) :=
          hB_eq ▸ Finset.mem_union_right _ p.property
        simp [czxRegionPlaquetteAssign, Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary
          (R₁ ∪ R₂)) hpB, hpB, c, czxDisjointUnionBoundaryEquiv, finsetUnionEquivSum,
          Finset.disjoint_right.mp (disjoint_czxBoundaryPlaquettes_of_disjoint_touched hdisj)
            p.property]
  have hiff : (∃ qI, σ = czxRegionPlaquettePhysical (R₁ ∪ R₂) qI c) ↔
      (∃ qI₁, σ₁ = czxRegionPlaquettePhysical R₁ qI₁ c₁) ∧
        (∃ qI₂, σ₂ = czxRegionPlaquettePhysical R₂ qI₂ c₂) := by
    refine ⟨fun ⟨qI, hσ⟩ ↦ ⟨⟨_, (funext fun v ↦ (hσL v).symm.trans (congrFun hσ _)).trans
        (hEq₁ qI)⟩, ⟨_, (funext fun v ↦ (hσR v).symm.trans (congrFun hσ _)).trans (hEq₂ qI)⟩⟩,
      fun ⟨⟨qI₁, hσ₁⟩, ⟨qI₂, hσ₂⟩⟩ ↦ ?_⟩
    let qI : {p // p ∈ czxInteriorPlaquettes (R₁ ∪ R₂)} → Fin 2 := fun p ↦
      if h1 : p.val ∈ czxInteriorPlaquettes R₁ then qI₁ ⟨p.val, h1⟩
      else qI₂ ⟨p.val, (Finset.mem_union.mp (hI_eq ▸ p.property)).resolve_left h1⟩
    refine ⟨qI, funext fun v ↦ (Finset.mem_union.mp v.property).elim (fun hv₁ ↦ ?_) (fun hv₂ ↦ ?_)⟩
    · rw [hσL ⟨v.val, hv₁⟩, hσ₁, ← show (fun p : {p // p ∈ czxInteriorPlaquettes R₁} ↦
        qI ⟨p.val, hI_eq ▸ Finset.mem_union_left _ p.property⟩) = qI₁ from
          funext fun p ↦ by simp [qI, p.property]]
      exact (congrFun (hEq₁ qI) ⟨v.val, hv₁⟩).symm
    · rw [hσR ⟨v.val, hv₂⟩, hσ₂, ← show (fun p : {p // p ∈ czxInteriorPlaquettes R₂} ↦
        qI ⟨p.val, hI_eq ▸ Finset.mem_union_right _ p.property⟩) = qI₂ from funext fun p ↦ by
        simp [qI, Finset.disjoint_right.mp
          (disjoint_czxInteriorPlaquettes_of_disjoint_touched hdisj) p.property]]
      exact (congrFun (hEq₂ qI) ⟨v.val, hv₂⟩).symm
  change (if ∃ qI, σ = czxRegionPlaquettePhysical (R₁ ∪ R₂) qI c then 1 else 0) = _
  simp only [hiff]
  by_cases h1 : ∃ qI₁, σ₁ = czxRegionPlaquettePhysical R₁ qI₁ c₁ <;>
    by_cases h2 : ∃ qI₂, σ₂ = czxRegionPlaquettePhysical R₂ qI₂ c₂ <;> simp [h1, h2]

/-- **Reduced-density tensor factorization on plaquette-disjoint unions:**
`ρ_{R₁ ∪ R₂}^norm ≅ ρ_{R₁}^norm ⊗ ρ_{R₂}^norm`. -/
theorem czxNormalizedRegionReducedDensity_union_eq_kronecker
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    Matrix.reindex
        (czxDisjointUnionPhysicalEquiv (disjoint_of_disjoint_czxTouchedPlaquettes hdisj))
        (czxDisjointUnionPhysicalEquiv (disjoint_of_disjoint_czxTouchedPlaquettes hdisj))
        (czxNormalizedRegionReducedDensity (R₁ ∪ R₂)) =
      Matrix.kroneckerMap (· * ·)
        (czxNormalizedRegionReducedDensity R₁) (czxNormalizedRegionReducedDensity R₂) := by
  let eP := czxDisjointUnionPhysicalEquiv (disjoint_of_disjoint_czxTouchedPlaquettes hdisj)
  let eB := czxDisjointUnionBoundaryEquiv hdisj
  have hsmul (a : ℂ) (M : Matrix _ _ ℂ) :
      (a • M).submatrix eP.symm eP.symm = a • M.submatrix eP.symm eP.symm := rfl
  have hH : ((czxRegionBoundaryMatrix R₁) ⊗ₖ (czxRegionBoundaryMatrix R₂))ᴴ =
      (czxRegionBoundaryMatrix R₁)ᴴ ⊗ₖ (czxRegionBoundaryMatrix R₂)ᴴ := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [czxNormalizedRegionReducedDensity_eq_smul_boundaryMatrix (R₁ ∪ R₂),
    czxNormalizedRegionReducedDensity_eq_smul_boundaryMatrix R₁,
    czxNormalizedRegionReducedDensity_eq_smul_boundaryMatrix R₂, Matrix.reindex_apply, hsmul,
    ← Matrix.submatrix_mul_equiv _ _ eP.symm eB.symm eP.symm, ← Matrix.conjTranspose_submatrix,
    ← Matrix.reindex_apply eP eB, czxRegionBoundaryMatrix_union_eq_kronecker hdisj, hH,
    ← Matrix.mul_kronecker_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1; rw [czxInteriorPlaquettes_union_of_disjoint_touched hdisj,
    czxBoundaryPlaquettes_union_of_disjoint_touched hdisj,
    Finset.card_union_of_disjoint (disjoint_czxInteriorPlaquettes_of_disjoint_touched hdisj),
    Finset.card_union_of_disjoint (disjoint_czxBoundaryPlaquettes_of_disjoint_touched hdisj),
    ← mul_inv, ← pow_add]; congr 2; omega
/-- **Exact Rényi-`α` entanglement entropy additivity on plaquette-disjoint unions.** -/
theorem renyiEntropy_czxNormalizedRegionReducedDensity_union
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) {α : ℝ} (hα : 0 ≤ α) :
    renyiEntropy (czxNormalizedRegionReducedDensity (R₁ ∪ R₂))
        (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian α =
      renyiEntropy (czxNormalizedRegionReducedDensity R₁)
          (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian α +
        renyiEntropy (czxNormalizedRegionReducedDensity R₂)
          (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian α := by
  rw [renyiEntropy_czxNormalizedRegionReducedDensity _ hα,
    renyiEntropy_czxNormalizedRegionReducedDensity _ hα,
    renyiEntropy_czxNormalizedRegionReducedDensity _ hα,
    czxBoundaryPlaquettes_union_of_disjoint_touched hdisj,
    Finset.card_union_of_disjoint (disjoint_czxBoundaryPlaquettes_of_disjoint_touched hdisj),
    Nat.cast_add, add_mul]
/-- **Exact von Neumann entanglement entropy additivity on plaquette-disjoint unions.** -/
theorem vonNeumannEntropy_czxNormalizedRegionReducedDensity_union
    (hdisj : Disjoint (czxTouchedPlaquettes R₁) (czxTouchedPlaquettes R₂)) :
    vonNeumannEntropy (czxNormalizedRegionReducedDensity (R₁ ∪ R₂))
        (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian =
      vonNeumannEntropy (czxNormalizedRegionReducedDensity R₁)
          (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian +
        vonNeumannEntropy (czxNormalizedRegionReducedDensity R₂)
          (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian := by
  simpa [renyiEntropy] using renyiEntropy_czxNormalizedRegionReducedDensity_union hdisj zero_le_one
end DisjointUnion

/-! ### Full-width cylinder double-chain anomalous boundary symmetry -/
section Cylinder

/-- **A full-width cylinder admits no `SimpleDualBoundary`** because its boundary splits into two
disjoint closed rings (`y = y₀` and `y = y₀ + k`). -/
theorem isEmpty_simpleDualBoundary_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) (P : ℕ) [NeZero P] :
    IsEmpty (SimpleDualBoundary (czxCylinder (width := width) y₀ k) P) := by
  refine ⟨fun B ↦ ?_⟩
  have hstep (i : Fin P) : (B.plaquette (i + 1)).2 = (B.plaquette i).2 := by
    rw [← B.head_eq i, ← B.tail_eq i]
    obtain ⟨v | v, hv⟩ := torusEdgeEquiv.surjective (B.edgeEquiv i).val
    · exfalso; have he := (B.edgeEquiv i).property; rw [← hv] at he
      change ManyBody.IsRegionBoundaryEdge (czxCylinder y₀ k) (torusRightEdge v) at he
      rw [isRegionBoundaryEdge_torusRightEdge_iff, mem_czxCylinder_iff, mem_czxCylinder_iff] at he
      simp only at he; tauto
    · rw [← hv]; change (czxBoundaryHeadPlaquette _ (torusUpEdge v)).2 =
        (czxBoundaryTailPlaquette _ (torusUpEdge v)).2
      by_cases hmem : v ∈ czxCylinder (width := width) y₀ k <;> simp [hmem]
  have hconst (n : ℕ) : ∀ i : Fin P, (B.plaquette (i + Fin.ofNat P n)).2 = (B.plaquette i).2 := by
    induction n with
    | zero => intro i; simp
    | succ n ih => intro i; rw [show Fin.ofNat P (n + 1) = Fin.ofNat P n + 1 from
        Fin.ext (by change (n + 1) % P = (n % P + 1 % P) % P; rw [Nat.add_mod]),
        ← add_assoc, hstep, ih]
  have hbot : ((0 : ZMod width), y₀) ∈ czxBoundaryPlaquettes (czxCylinder y₀ k) :=
    (mem_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk _).mpr (Or.inl rfl)
  have htop : ((0 : ZMod width), y₀ + (k : ZMod height)) ∈
      czxBoundaryPlaquettes (czxCylinder y₀ k) :=
    (mem_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk _).mpr (Or.inr rfl)
  let e := B.boundaryPlaquetteEquiv.symm; let iB := e ⟨_, hbot⟩; let iT := e ⟨_, htop⟩
  have h1 := hconst (iT - iB).val iB
  rw [show Fin.ofNat P (iT - iB).val = iT - iB from Fin.ext (Nat.mod_eq_of_lt (iT - iB).isLt),
    add_sub_cancel, show (B.plaquette iT).2 = y₀ + (k : ZMod height) from
      congrArg (fun x ↦ x.val.2) (B.boundaryPlaquetteEquiv.apply_symm_apply ⟨_, htop⟩),
    show (B.plaquette iB).2 = y₀ from
      congrArg (fun x ↦ x.val.2) (B.boundaryPlaquetteEquiv.apply_symm_apply ⟨_, hbot⟩)] at h1
  exact cyl_bottom_ne_top y₀ hk0 hk h1.symm
/-- Crossing edges of `czxCylinder y₀ k` split into bottom and top vertical-edge rings. -/
noncomputable def czxCylinderBoundaryEdgeEquiv (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    Fin width ⊕ Fin width ≃
      {e : Edge (torusGraph width height) //
        ManyBody.IsRegionBoundaryEdge (czxCylinder (width := width) y₀ k) e} :=
  Equiv.ofBijective
    (fun | Sum.inl i => ⟨torusUpEdge ((i.val : ZMod width), y₀ - 1), by
            rw [isRegionBoundaryEdge_torusUpEdge_iff, mem_czxCylinder_iff, mem_czxCylinder_iff]
            have h := (cyl_row_bottom_iff y₀ y₀ hk0 hk).mpr rfl
            exact Or.inr ⟨h.2, by simpa using h.1⟩⟩
         | Sum.inr i => ⟨torusUpEdge ((i.val : ZMod width), y₀ + (k : ZMod height) - 1), by
            rw [isRegionBoundaryEdge_torusUpEdge_iff, mem_czxCylinder_iff, mem_czxCylinder_iff]
            have h := (cyl_row_top_iff y₀ (y₀ + (k : ZMod height)) hk0 hk).mpr rfl
            exact Or.inl ⟨h.1, by simpa using h.2⟩⟩)
    ⟨by rintro (i₁ | i₁) (i₂ | i₂) h <;> simp only [Subtype.mk.injEq] at h <;>
          have hv := torusUpEdge_injective h <;> simp only [Prod.mk.injEq] at hv
        · exact congrArg Sum.inl (Fin.ext ((zmod_natCast_eq_iff i₁.isLt i₂.isLt).mp hv.1))
        · exact absurd (by linear_combination hv.2) (cyl_bottom_ne_top y₀ hk0 hk)
        · exact absurd (by linear_combination -hv.2) (cyl_bottom_ne_top y₀ hk0 hk)
        · exact congrArg Sum.inr (Fin.ext ((zmod_natCast_eq_iff i₁.isLt i₂.isLt).mp hv.1)),
     by rintro ⟨e, he⟩; obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
        · exfalso; change ManyBody.IsRegionBoundaryEdge _ (torusRightEdge v) at he
          rw [isRegionBoundaryEdge_torusRightEdge_iff, mem_czxCylinder_iff,
            mem_czxCylinder_iff] at he; simp only at he; tauto
        · change ManyBody.IsRegionBoundaryEdge _ (torusUpEdge v) at he
          rw [isRegionBoundaryEdge_torusUpEdge_iff, mem_czxCylinder_iff,
            mem_czxCylinder_iff] at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hy := (cyl_row_top_iff y₀ (v.2 + 1) hk0 hk).mp ⟨by simpa using h1, h2⟩
            exact ⟨Sum.inr ⟨v.1.val, v.1.val_lt⟩, Subtype.ext (congrArg torusUpEdge
              (Prod.ext (ZMod.natCast_zmod_val v.1) (by linear_combination -hy)))⟩
          · have hy := (cyl_row_bottom_iff y₀ (v.2 + 1) hk0 hk).mp ⟨h2, by simpa using h1⟩
            exact ⟨Sum.inl ⟨v.1.val, v.1.val_lt⟩, Subtype.ext (congrArg torusUpEdge
              (Prod.ext (ZMod.natCast_zmod_val v.1) (by linear_combination -hy)))⟩⟩
/-- Isometric cylinder bulk-boundary map `V_cyl = 2 ^ (-(k - 1) * width / 2) • F_cyl`. -/
noncomputable def czxCylinderBoundaryIsometry (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    Matrix ({v // v ∈ czxCylinder (width := width) y₀ k} → Fin 16)
      ((Fin width → Fin 2) × (Fin width → Fin 2)) ℂ :=
  (czxRegionBoundaryIsometry (czxCylinder y₀ k)).submatrix id
    (czxCylinderBoundarySpinEquiv y₀ hk0 hk).symm
theorem czxCylinderBoundaryIsometry_conjTranspose_mul_self (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    (czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk)ᴴ *
        czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk = 1 := by
  ext c₁ c₂
  simpa [czxCylinderBoundaryIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.one_apply] using congrFun (congrFun
    (czxRegionBoundaryIsometry_conjTranspose_mul_self (czxCylinder (width := width) y₀ k))
    ((czxCylinderBoundarySpinEquiv y₀ hk0 hk).symm c₁))
    ((czxCylinderBoundarySpinEquiv y₀ hk0 hk).symm c₂)
theorem rank_czxNormalizedRegionReducedDensity_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    (czxNormalizedRegionReducedDensity (czxCylinder (width := width) y₀ k)).rank =
      2 ^ (2 * width) := by
  rw [rank_czxNormalizedRegionReducedDensity, card_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk]
theorem renyiEntropy_czxNormalizedRegionReducedDensity_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) {α : ℝ} (hα : 0 ≤ α) :
    renyiEntropy (czxNormalizedRegionReducedDensity (czxCylinder (width := width) y₀ k))
        (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian α =
      (2 * width : ℝ) * Real.log 2 := by
  rw [renyiEntropy_czxNormalizedRegionReducedDensity _ hα,
    card_czxBoundaryPlaquettes_czxCylinder y₀ hk0 hk]; push_cast; rfl
theorem vonNeumannEntropy_czxNormalizedRegionReducedDensity_czxCylinder (y₀ : ZMod height)
    {k : ℕ} (hk0 : 0 < k) (hk : k < height) :
    vonNeumannEntropy (czxNormalizedRegionReducedDensity (czxCylinder (width := width) y₀ k))
        (czxNormalizedRegionReducedDensity_posSemidef _).isHermitian =
      (2 * width : ℝ) * Real.log 2 := by
  simpa [renyiEntropy] using
    renyiEntropy_czxNormalizedRegionReducedDensity_czxCylinder y₀ hk0 hk zero_le_one
/-- Under the bottom/top ring splitting, the effective boundary symmetry of `czxCylinder y₀ k`
equals `O_width(A) ⊗ O_width(A)` for every `width ≥ 3` (even or odd). -/
theorem reindex_czxRegionEffectiveSymmetry_czxCylinder (y₀ : ZMod height) {k : ℕ}
    (hk0 : 0 < k) (hk : k < height) :
    Matrix.reindex (czxCylinderBoundarySpinEquiv (width := width) y₀ hk0 hk)
        (czxCylinderBoundarySpinEquiv y₀ hk0 hk)
        (czxRegionEffectiveSymmetry (czxCylinder y₀ k)) =
      MPOTensor.mpo CZXCompression.reviewCZXTensor width ⊗ₖ
        MPOTensor.mpo CZXCompression.reviewCZXTensor width := by
  rw [show MPOTensor.mpo CZXCompression.reviewCZXTensor width ⊗ₖ
        MPOTensor.mpo CZXCompression.reviewCZXTensor width =
      MPOTensor.mpo CZXCompression.czxTensor width ⊗ₖ
        MPOTensor.mpo CZXCompression.czxTensor width from by
    rw [CZXCompression.mpo_reviewCZXTensor_eq_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, ← pow_add, ← two_mul, pow_mul]; simp]
  let R := czxCylinder (width := width) y₀ k
  let eP := czxCylinderBoundaryPlaquetteEquiv (width := width) y₀ hk0 hk
  let eS := czxCylinderBoundarySpinEquiv (width := width) y₀ hk0 hk
  let eE := czxCylinderBoundaryEdgeEquiv (width := width) y₀ hk0 hk
  ext ⟨sB, sT⟩ ⟨tB, tT⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    czxRegionEffectiveSymmetry, Matrix.monomial_apply, CZXCompression.mpo_czxTensor_apply]
  have hflip : eS.symm (sB, sT) = czxRegionEffectiveSymmetryFlip R (eS.symm (tB, tT)) ↔
      sB = CZXCompression.spinFlip width tB ∧ sT = CZXCompression.spinFlip width tT := by
    rw [← eS.apply_eq_iff_eq, Equiv.apply_symm_apply,
      show eS (czxRegionEffectiveSymmetryFlip R (eS.symm (tB, tT))) =
          (CZXCompression.spinFlip width tB, CZXCompression.spinFlip width tT) from by
        apply Prod.ext <;> funext i <;> simp [eS, czxCylinderBoundarySpinEquiv,
          czxRegionEffectiveSymmetryFlip, CZXCompression.spinFlip_apply], Prod.ext_iff]
  have hedge (e : {e // ManyBody.IsRegionBoundaryEdge R e}) (q₁ q₂ : Fin width ⊕ Fin width)
      (h1 : czxBoundaryTailPlaquette R e.val = (eP q₁).val)
      (h2 : czxBoundaryHeadPlaquette R e.val = (eP q₂).val) :
      czxLegPhase (czxBond (eS.symm (tB, tT) ⟨_, czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes
        R e.property⟩, eS.symm (tB, tT)
          ⟨_, czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R e.property⟩)) =
      (-1 : ℂ) ^ ((Sum.elim tB tT q₁).val * (Sum.elim tB tT q₂).val) := by
    rw [show (⟨_, czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R e.property⟩ :
        {p // p ∈ czxBoundaryPlaquettes R}) = eP q₁ from Subtype.ext h1,
      show (⟨_, czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R e.property⟩ :
        {p // p ∈ czxBoundaryPlaquettes R}) = eP q₂ from Subtype.ext h2, czxLegPhase_czxBond]
    cases q₁ <;> cases q₂ <;> simp [eS, czxCylinderBoundarySpinEquiv, eP]
  have hphase : czxRegionEffectiveSymmetryPhase R (eS.symm (tB, tT)) =
      (-1 : ℂ) ^ CZXCompression.czExponent tB * (-1 : ℂ) ^ CZXCompression.czExponent tT := by
    rw [czxRegionEffectiveSymmetryPhase_eq_prod, ← Equiv.prod_comp eE, Fintype.prod_sum_type]
    congr 1 <;> rw [CZXCompression.czExponent, ← Finset.prod_pow_eq_pow_sum] <;>
      refine Finset.prod_congr rfl fun i _ ↦ ?_
    · have hv : ((i.val : ZMod width), y₀ - 1) ∉ R := by
        rw [mem_czxCylinder_iff]; exact ((cyl_row_bottom_iff y₀ y₀ hk0 hk).mpr rfl).2
      have h := hedge (eE (Sum.inl i)) (Sum.inl (i + 1)) (Sum.inl i)
        (by change czxBoundaryTailPlaquette R (torusUpEdge _) =
            (((i + 1 : Fin width).val : ZMod width), y₀); simp [hv, fin_add_one_natCast_zmod])
        (by
          change czxBoundaryHeadPlaquette R (torusUpEdge _) = ((i.val : ZMod width), y₀)
          simp [hv])
      dsimp only [Sum.elim_inl] at h; rw [Nat.mul_comm] at h; exact h
    · have hv : ((i.val : ZMod width), y₀ + (k : ZMod height) - 1) ∈ R := by
        rw [mem_czxCylinder_iff]; exact ((cyl_row_top_iff y₀ _ hk0 hk).mpr rfl).1
      exact hedge (eE (Sum.inr i)) (Sum.inr i) (Sum.inr (i + 1))
        (by change czxBoundaryTailPlaquette R (torusUpEdge _) =
            ((i.val : ZMod width), y₀ + (k : ZMod height)); simp [hv])
        (by change czxBoundaryHeadPlaquette R (torusUpEdge _) =
            (((i + 1 : Fin width).val : ZMod width), y₀ + (k : ZMod height))
            simp [hv, fin_add_one_natCast_zmod])
  change (if eS.symm (sB, sT) = czxRegionEffectiveSymmetryFlip R (eS.symm (tB, tT)) then
    czxRegionEffectiveSymmetryPhase R (eS.symm (tB, tT)) else 0) = _
  simp only [hflip, hphase]
  by_cases h1 : sB = CZXCompression.spinFlip width tB <;>
    by_cases h2 : sT = CZXCompression.spinFlip width tT <;> simp [h1, h2]
/-- **Double-chain anomalous boundary MPU intertwiner on any full-width cylinder:**
`U_R * V_cyl = V_cyl * (O_width(A) ⊗ O_width(A))` for every `width ≥ 3` (even or odd).
Source: arXiv:1106.4752, Section IV, Fig. 4(c), lines 357–390. -/
theorem regionPhysicalProductMatrix_czxCylinderBoundaryIsometry_review (y₀ : ZMod height)
    {k : ℕ} (hk0 : 0 < k) (hk : k < height) :
    regionPhysicalProductMatrix (czxCylinder (width := width) y₀ k) (fun _ ↦ czxOnSite) *
        czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk =
      czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk *
        (MPOTensor.mpo CZXCompression.reviewCZXTensor width ⊗ₖ
          MPOTensor.mpo CZXCompression.reviewCZXTensor width) := by
  change @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ =
    @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _
  let eS := czxCylinderBoundarySpinEquiv (width := width) y₀ hk0 hk
  rw [← reindex_czxRegionEffectiveSymmetry_czxCylinder y₀ hk0 hk]; ext σ c
  have h := congrFun (congrFun
    (regionPhysicalProductMatrix_czxRegionBoundaryIsometry_intertwines (czxCylinder y₀ k)) σ)
    (eS.symm c)
  simp only [czxCylinderBoundaryIsometry, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, id_eq] at h ⊢
  rw [h, ← Equiv.sum_comp eS.symm]
/-- **Exact isometric boundary projection of `U_R` on a full-width cylinder:**
`V_cylᴴ * U_R * V_cyl = O_width(A) ⊗ O_width(A)`. -/
theorem czxCylinderBoundaryIsometry_conjTranspose_mul_onSite_mul_review (y₀ : ZMod height)
    {k : ℕ} (hk0 : 0 < k) (hk : k < height) :
    (czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk)ᴴ *
        regionPhysicalProductMatrix (czxCylinder (width := width) y₀ k) (fun _ ↦ czxOnSite) *
        czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk =
      MPOTensor.mpo CZXCompression.reviewCZXTensor width ⊗ₖ
        MPOTensor.mpo CZXCompression.reviewCZXTensor width := by
  change @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _) _ = _
  have h1 :=
    regionPhysicalProductMatrix_czxCylinderBoundaryIsometry_review (width := width) y₀ hk0 hk
  change @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ =
    @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ at h1
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    czxCylinderBoundaryIsometry_conjTranspose_mul_self (width := width) y₀ hk0 hk, Matrix.one_mul]
/-- **Two-site-blocked anomalous cylinder factorization:** for even `width = 2 m`, each ring is
the anomalous `czxBoundaryFamily` generator (`czxBoundaryFamily_anomalyClass_ne_zero`). -/
theorem regionPhysicalProductMatrix_czxCylinderBoundaryIsometry_czxBoundaryFamily
    (y₀ : ZMod height) {k m : ℕ} (hk0 : 0 < k) (hk : k < height) (hm : m * 2 = width) :
    regionPhysicalProductMatrix (czxCylinder (width := width) y₀ k) (fun _ ↦ czxOnSite) *
        czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk =
      czxCylinderBoundaryIsometry (width := width) y₀ hk0 hk *
        (Matrix.reindex (czxBoundaryPairing m width hm) (czxBoundaryPairing m width hm)
            (MPOTensor.mpo (czxBoundaryFamily.tensor orderTwoGen) m) ⊗ₖ
          Matrix.reindex (czxBoundaryPairing m width hm) (czxBoundaryPairing m width hm)
            (MPOTensor.mpo (czxBoundaryFamily.tensor orderTwoGen) m)) := by
  rw [← mpo_reviewCZXTensor_eq_reindex m width hm]
  exact regionPhysicalProductMatrix_czxCylinderBoundaryIsometry_review y₀ hk0 hk
end Cylinder

/-! ### Checkerboard separation and `2 × 2` plaquette parent-Hamiltonian completeness -/
omit [NeZero width] [NeZero height] in
theorem isCheckerboardPlaquette_czxCheckerboardCorner :
    IsCheckerboardPlaquette (czxCheckerboardCorner (width := width) (height := height)) (1, 1) :=
  Or.inr ⟨by simp [czxCheckerboardCorner], by simp [czxCheckerboardCorner],
    by simp [czxCheckerboardCorner], by simp [czxCheckerboardCorner]⟩
theorem isEmpty_simpleDualBoundary_czxCheckerboardCorner (P : ℕ) [NeZero P] :
    IsEmpty (SimpleDualBoundary (czxCheckerboardCorner (width := width) (height := height)) P) := by
  refine ⟨fun B ↦ ?_⟩
  have hmem : ((1 : ZMod width), (1 : ZMod height)) ∈
      czxBoundaryPlaquettes (czxCheckerboardCorner (width := width) (height := height)) :=
    (mem_czxBoundaryPlaquettes _ _).mpr
      ⟨⟨(1, 1), by simp [czxPlaquetteCorners], by simp [czxCheckerboardCorner]⟩,
        ⟨(0, 1), by simp [czxPlaquetteCorners], by simp [czxCheckerboardCorner]⟩⟩
  let i := B.boundaryPlaquetteEquiv.symm ⟨(1, 1), hmem⟩
  have hnc := B.not_checkerboard i
  rw [show B.plaquette i = (1, 1) from
    congrArg Subtype.val (B.boundaryPlaquetteEquiv.apply_symm_apply ⟨(1, 1), hmem⟩)] at hnc
  exact (not_or.mpr hnc) isCheckerboardPlaquette_czxCheckerboardCorner
theorem card_czxBoundaryPlaquettes_czxCheckerboardCorner :
    (czxBoundaryPlaquettes (czxCheckerboardCorner (width := width) (height := height))).card =
      7 := by
  have h2W : (2 : ZMod width) ≠ 0 := zmod_two_ne_zero
  have h2H : (2 : ZMod height) ≠ 0 := zmod_two_ne_zero
  have h21W : (2 : ZMod width) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  have h21H : (2 : ZMod height) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  have hs {n : ℕ} : (2 : ZMod n) - 1 = 1 := by ring
  rw [show czxBoundaryPlaquettes (czxCheckerboardCorner (width := width) (height := height)) =
      {(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2)} from by
    ext p; rw [mem_czxBoundaryPlaquettes]
    simp only [czxCheckerboardCorner, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨v, hv, h⟩, _⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rcases h with rfl | rfl <;> rw [mem_czxPlaquetteCorners_iff] at hv <;>
        rcases hv with rfl | rfl | rfl | rfl <;>
        simp [show (1 : ZMod width) + 1 = 2 by ring, show (1 : ZMod height) + 1 = 2 by ring]
    · have hmk (u w : TorusVertex width height) (hu : u ∈ czxPlaquetteCorners p)
          (hw : w ∈ czxPlaquetteCorners p) (huR : u = (0, 0) ∨ u = (1, 1))
          (hwR : ¬ (w = (0, 0) ∨ w = (1, 1))) :
          (∃ v ∈ czxPlaquetteCorners p, v = (0, 0) ∨ v = (1, 1)) ∧
          (∃ v ∈ czxPlaquetteCorners p, ¬ (v = (0, 0) ∨ v = (1, 1))) := ⟨⟨u, hu, huR⟩, ⟨w, hw, hwR⟩⟩
      have hp₀₀ : p ∈ czxPlaquetteCorners p := by simp [czxPlaquetteCorners]
      have hp₁₀ : (p.1 - 1, p.2) ∈ czxPlaquetteCorners p := by simp [czxPlaquetteCorners]
      have hp₀₁ : (p.1, p.2 - 1) ∈ czxPlaquetteCorners p := by simp [czxPlaquetteCorners]
      have hp₁₁ : (p.1 - 1, p.2 - 1) ∈ czxPlaquetteCorners p := by simp [czxPlaquetteCorners]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmk _ _ hp₀₀ hp₁₀ (Or.inl rfl) (by simp)
      · exact hmk _ _ hp₁₀ hp₀₀ (Or.inl (by simp)) (by simp)
      · exact hmk _ _ hp₀₁ hp₀₀ (Or.inl (by simp)) (by simp)
      · exact hmk _ _ hp₀₀ hp₁₀ (Or.inr rfl) (by simp)
      · exact hmk _ _ hp₁₀ hp₀₀ (Or.inr (by simp [hs])) (by simp [h21W])
      · exact hmk _ _ hp₀₁ hp₀₀ (Or.inr (by simp [hs])) (by simp [h21H])
      · exact hmk _ _ hp₁₁ hp₀₀ (Or.inr (by simp [hs])) (by simp [h2W, h21W])]
  simp [Finset.card_insert_of_notMem, h21W, Ne.symm h2W, Ne.symm h2H, Ne.symm h21W, Ne.symm h21H]
/-- **Strict checkerboard separation:** on `czxCheckerboardCorner = {(0, 0), (1, 1)}`, the
reduced-state support `ran ρ^norm = im F_R` (dimension `2 ^ 7`) is strictly smaller than
`(openRegionMap (czxPEPS width height) R).range`. -/
theorem rank_czxNormalizedRegionReducedDensity_lt_finrank_openRegionMap_czxCheckerboardCorner :
    (czxNormalizedRegionReducedDensity
        (czxCheckerboardCorner (width := width) (height := height))).rank <
      Module.finrank ℂ
        (openRegionMap (czxPEPS width height) czxCheckerboardCorner).range := by
  classical
  let R : Finset (TorusVertex width height) := czxCheckerboardCorner
  let v₀ : TorusVertex width height := (0, 0); let v₁ : TorusVertex width height := (1, 1)
  have hv₀ : v₀ ∈ R := by simp [R, czxCheckerboardCorner, v₀]
  have hv₁ : v₁ ∈ R := by simp [R, czxCheckerboardCorner, v₁]
  rw [← Matrix.finrank_range_mulVecLin]
  refine Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (range_czxNormalizedRegionReducedDensity_le_openRegionMap R) fun heq ↦ ?_)
  let s₀ := czxQubits ((0, 0), (0, 0)); let s₁ := czxQubits ((0, 0), (0, 1))
  let σ₀ : RegionPhysicalConfig (d := 16) R := fun v ↦ if v.val = v₀ then s₀ else s₁
  let ζ : Edge (torusGraph width height) → Fin 4 := fun e ↦
    if e = torusDownEdge v₁ then czxBond (1, 0)
    else if e = torusLeftEdge v₁ then czxBond (0, 1) else czxBond (0, 0)
  let μ : RegionBoundaryConfig (czxPEPS width height) R := fun e ↦ ζ e.val
  have hno_int (e : Edge (torusGraph width height)) (he : ManyBody.IsRegionIncidentEdge R e) :
      ManyBody.IsRegionBoundaryEdge R e := by
    have hnb : ¬ (e.val.1 ∈ R ∧ e.val.2 ∈ R) := fun ⟨ha, hb⟩ ↦ by
      have hadj := e.property.2; simp only [R, czxCheckerboardCorner, Finset.mem_insert,
        Finset.mem_singleton] at ha hb
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2
      · exact (ne_of_lt e.property.1) (h1.trans h2.symm)
      · rw [h1, h2] at hadj; rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · rw [h1, h2] at hadj; rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · exact (ne_of_lt e.property.1) (h1.trans h2.symm)
    exact he.elim (fun ha ↦ Or.inl ⟨ha, fun hb ↦ hnb ⟨ha, hb⟩⟩)
      (fun hb ↦ Or.inr ⟨fun ha ↦ hnb ⟨ha, hb⟩, hb⟩)
  let η₀ : RegionIncidentConfig (czxPEPS width height) R :=
    fun e ↦ μ ⟨e.val, hno_int e.val e.property⟩
  have hη₀ : regionIncidentWeight (czxPEPS width height) R η₀ σ₀ ≠ 0 := by
    simp only [regionIncidentWeight]
    rw [show (Finset.univ : Finset {v // v ∈ R}) = {⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩} from by
      ext ⟨v, hv⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff]; simpa [R, czxCheckerboardCorner, v₀, v₁] using hv,
      Finset.prod_pair (by simp [v₀, v₁])]
    have hup (u w : TorusVertex width height) (h : u ≠ w) : torusUpEdge u ≠ torusUpEdge w :=
      fun he ↦ h (torusUpEdge_injective he)
    have hrt (u w : TorusVertex width height) (h : u ≠ w) : torusRightEdge u ≠ torusRightEdge w :=
      fun he ↦ h (torusRightEdge_injective he)
    have hne := @torusRightEdge_ne_torusUpEdge width height
    rw [show (czxPEPS width height).component v₀ _ (σ₀ ⟨v₀, hv₀⟩) = 1 from by
        simp only [σ₀, ↓reduceIte]
        change czxSiteTensor (ζ (torusUpEdge v₀)) (ζ (torusRightEdge v₀))
          (czxBondSwap (ζ (torusDownEdge v₀))) (czxBondSwap (ζ (torusLeftEdge v₀))) s₀ = 1
        simp [ζ, torusDownEdge, torusLeftEdge, v₀, v₁, hup, hrt, hne, (hne _ _).symm,
          czxSiteTensor, s₀, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft],
      show (czxPEPS width height).component v₁ _ (σ₀ ⟨v₁, hv₁⟩) = 1 from by
        simp only [σ₀, show v₁ ≠ v₀ by simp [v₀, v₁], ↓reduceIte]
        change czxSiteTensor (ζ (torusUpEdge v₁)) (ζ (torusRightEdge v₁))
          (czxBondSwap (ζ (torusDownEdge v₁))) (czxBondSwap (ζ (torusLeftEdge v₁))) s₁ = 1
        simp [ζ, torusDownEdge, torusLeftEdge, v₁, hup, hrt, hne, (hne _ _).symm,
          czxSiteTensor, s₁, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft]]; norm_num
  have hWne : openRegionWeight (czxPEPS width height) R μ σ₀ ≠ 0 := by
    rw [openRegionWeight_czxPEPS, ite_eq_left ⟨η₀, rfl, hη₀⟩]; exact one_ne_zero
  obtain ⟨y, hy⟩ : openRegionWeight (czxPEPS width height) R μ ∈
      (Matrix.mulVecLin (czxRegionBoundaryMatrix R)).range :=
    range_czxNormalizedRegionReducedDensity R ▸ heq ▸ openRegionWeight_mem_regionGroundSpace _ _ μ
  obtain ⟨c, hc⟩ : ∃ c, czxRegionBoundaryMatrix R σ₀ c ≠ 0 := by
    by_contra hc; push Not at hc
    exact hWne (by rw [← congrFun hy σ₀]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hc c])
  rw [czxRegionBoundaryMatrix_apply_eq_ite] at hc
  obtain ⟨qI, hσeq⟩ : ∃ qI, σ₀ = czxRegionPlaquettePhysical R qI c := by by_contra h; simp [h] at hc
  have h0 := congrArg czxTopRight (congrFun hσeq ⟨v₀, hv₀⟩)
  have h1 := congrArg czxBottomLeft (congrFun hσeq ⟨v₁, hv₁⟩)
  simp only [σ₀, v₀, v₁, ↓reduceIte, s₀, s₁, czxRegionPlaquettePhysical, czxPlaquettePhysical,
    czxTopRight, czxBottomLeft, Equiv.symm_apply_apply, zero_add,
    show ((1 : ZMod width), (1 : ZMod height)) ≠ (0, 0) by simp] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)
/-! ### `2 × 2` plaquette parent-Hamiltonian ground-space completeness -/
theorem czxInteriorPlaquettes_czxPlaquetteCorners (p : TorusVertex width height) :
    czxInteriorPlaquettes (czxPlaquetteCorners p) = {p} := by
  ext q; simp only [mem_czxInteriorPlaquettes, Finset.mem_singleton]
  refine ⟨fun hsub ↦ ?_, fun h ↦ by subst h; exact Finset.Subset.rfl⟩
  have h1 := hsub (by simp [czxPlaquetteCorners] : q ∈ czxPlaquetteCorners q)
  have h2 := hsub (by simp [czxPlaquetteCorners] : (q.1 - 1, q.2 - 1) ∈ czxPlaquetteCorners q)
  have hc {n : ℕ} [NeZero n] [Fact (2 < n)] {a b : ZMod n}
      (ha : a = b - 1 ∨ a = b) (ha' : a - 1 = b - 1 ∨ a - 1 = b) : a = b :=
    ha.elim (fun h ↦ ha'.elim
      (fun h' ↦ absurd (by linear_combination h - h' : (1 : ZMod n) = 0) one_ne_zero)
      (fun h' ↦ absurd (by linear_combination h - h' : (2 : ZMod n) = 0) zmod_two_ne_zero)) id
  obtain ⟨h11, h12⟩ := coords_of_mem_czxPlaquetteCorners h1
  obtain ⟨h21, h22⟩ := coords_of_mem_czxPlaquetteCorners h2
  exact Prod.ext (hc h11 h21) (hc h12 h22)
/-- **Parent-Hamiltonian ground-space completeness for the 2D CZX PEPS:** the common kernel of all
`2 × 2` plaquette parent interactions on the torus is uniquely spanned by
`stateCoeff (czxPEPS width height)`. Source: arXiv:1106.4752, §III; arXiv:2011.12127, §IV.C.1. -/
theorem regionParentGroundSpace_czxPEPS_plaquettes :
    regionParentGroundSpace (czxPEPS width height) czxPlaquetteCorners =
      Submodule.span ℂ {stateCoeff (czxPEPS width height)} := by
  classical
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (stateCoeff_mem_regionParentGroundSpace (czxPEPS width height) czxPlaquetteCorners))
  intro ψ hψ; simp only [regionParentGroundSpace, Submodule.mem_iInf, Submodule.mem_comap] at hψ
  have hslice (p : TorusVertex width height) (τ) :
      ∃ y, (fun σ ↦ ψ (assembleRegionσ (czxPlaquetteCorners p) σ τ)) =
        czxRegionBoundaryMatrix (czxPlaquetteCorners p) *ᵥ y := by
    have hm : (fun σ ↦ ψ (assembleRegionσ (czxPlaquetteCorners p) σ τ)) ∈
        (openRegionMap (czxPEPS width height) (czxPlaquetteCorners p)).range := hψ p τ
    rw [range_openRegionMap_eq_range_czxRegionBoundaryMatrix_of_noCheckerboard _
      (not_isCheckerboardPlaquette_czxPlaquetteCorners p)] at hm
    exact let ⟨y, hy⟩ := hm; ⟨y, hy.symm⟩
  have hzero (η : TorusVertex width height → Fin 16)
      (hnot : ¬ ∃ q : TorusVertex width height → Fin 2, η = czxPlaquettePhysical q) : ψ η = 0 := by
    by_contra hne
    have hagree (p : TorusVertex width height) :
        czxTopRight (η (p.1 - 1, p.2 - 1)) = czxTopLeft (η (p.1, p.2 - 1)) ∧
        czxTopRight (η (p.1 - 1, p.2 - 1)) = czxBottomRight (η (p.1 - 1, p.2)) ∧
        czxTopRight (η (p.1 - 1, p.2 - 1)) = czxBottomLeft (η p) := by
      let R := czxPlaquetteCorners p; let σ : RegionPhysicalConfig (d := 16) R := fun v ↦ η v.val
      obtain ⟨y, hy⟩ := hslice p (fun v ↦ η v.val)
      obtain ⟨c, hc⟩ : ∃ c, czxRegionBoundaryMatrix R σ c ≠ 0 := by
        by_contra hc; push Not at hc; refine hne ?_
        rw [show η = assembleRegionσ R σ (fun v ↦ η v.val) from funext fun v ↦ by
          by_cases hv : v ∈ R <;> simp [assembleRegionσ, hv, σ], congrFun hy σ]
        exact Finset.sum_eq_zero fun c _ ↦ by
          dsimp only
          rw [show czxRegionBoundaryMatrix (czxPlaquetteCorners p) σ c = 0 from hc c, zero_mul]
      rw [czxRegionBoundaryMatrix_apply_eq_ite] at hc
      obtain ⟨qI, hσeq⟩ : ∃ qI, σ = czxRegionPlaquettePhysical R qI c := by
        by_contra h; simp [h] at hc
      have hget (v) (hv : v ∈ R) : η v = czxPlaquettePhysical (czxRegionPlaquetteAssign R qI c) v :=
        congrFun hσeq ⟨v, hv⟩
      rw [hget _ (by simp [R, czxPlaquetteCorners]), hget _ (by simp [R, czxPlaquetteCorners]),
        hget _ (by simp [R, czxPlaquetteCorners]), hget _ (by simp [R, czxPlaquetteCorners])]
      simp [czxPlaquettePhysical, czxTopRight, czxTopLeft, czxBottomRight, czxBottomLeft]
    refine hnot ⟨fun p ↦ czxBottomLeft (η p), funext fun v ↦ ?_⟩
    have h1 := hagree (v.1 + 1, v.2 + 1); have h2 := hagree (v.1 + 1, v.2)
    have h3 := hagree (v.1, v.2 + 1); simp only [add_sub_cancel_right] at h1 h2 h3
    apply czxQubits.symm.injective
    change ((czxTopLeft (η v), czxTopRight (η v)), (czxBottomRight (η v), czxBottomLeft (η v))) = _
    simp only [czxPlaquettePhysical, Equiv.symm_apply_apply]
    exact Prod.ext (Prod.ext (h3.1.symm.trans h3.2.2) h1.2.2)
      (Prod.ext (h2.2.1.symm.trans h2.2.2) rfl)
  have hflip (q : TorusVertex width height → Fin 2) (p : TorusVertex width height) (b : Fin 2) :
      ψ (czxPlaquettePhysical (Function.update q p b)) = ψ (czxPlaquettePhysical q) := by
    let R := czxPlaquetteCorners p; let q' := Function.update q p b
    let τ : RegionPhysicalConfig (d := 16) (Finset.univ \ R) := fun v ↦ czxPlaquettePhysical q v.val
    let σ : RegionPhysicalConfig (d := 16) R := fun v ↦ czxPlaquettePhysical q v.val
    let σ' : RegionPhysicalConfig (d := 16) R := fun v ↦ czxPlaquettePhysical q' v.val
    obtain ⟨y, hy⟩ := hslice p τ
    let c₀ : {r // r ∈ czxBoundaryPlaquettes R} → Fin 2 := fun r ↦ q r.val
    have hB (r : {r // r ∈ czxBoundaryPlaquettes R}) : q' r.val = c₀ r :=
      Function.update_of_ne (fun h ↦ Finset.disjoint_left.mp (disjoint_czxInterior_czxBoundary R)
        (czxInteriorPlaquettes_czxPlaquetteCorners p ▸ Finset.mem_singleton_self p)
        (h ▸ r.property)) _ _
    have heval (qI : {r // r ∈ czxInteriorPlaquettes R} → Fin 2) :
        (czxRegionBoundaryMatrix R *ᵥ y) (czxRegionPlaquettePhysical R qI c₀) = y c₀ := by
      have hterm (c) (_ : c ∈ Finset.univ) (hc : c ≠ c₀) :
          czxRegionBoundaryMatrix R (czxRegionPlaquettePhysical R qI c₀) c * y c = 0 := by
        rw [czxRegionBoundaryMatrix_apply_eq_ite]; split_ifs with h1
        · exact absurd (czxRegionPlaquettePhysical_injective R h1.choose_spec).2 hc.symm
        · exact zero_mul _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c₀ hterm (by simp),
        czxRegionBoundaryMatrix_apply_eq_ite, ite_eq_left ⟨qI, rfl⟩, one_mul]
    rw [show czxPlaquettePhysical q' = assembleRegionσ R σ' τ from funext fun v ↦ by
        by_cases hv : v ∈ R
        · simp [assembleRegionσ, hv, σ']
        · simp only [assembleRegionσ, hv, ↓reduceDIte, τ, czxPlaquettePhysical]
          have hne (r) (hr : r = v ∨ r = (v.1 + 1, v.2) ∨ r = (v.1, v.2 + 1) ∨
              r = (v.1 + 1, v.2 + 1)) : q' r = q r := Function.update_of_ne
            (fun h ↦ by subst h; exact hv ((mem_czxPlaquetteCorners_iff r v).mpr hr)) _ _
          rw [hne _ (by simp), hne _ (by simp), hne _ (by simp), hne _ (by simp)],
      show czxPlaquettePhysical q = assembleRegionσ R σ τ from funext fun v ↦ by
        by_cases hv : v ∈ R <;> simp [assembleRegionσ, hv, σ, τ], congrFun hy σ', congrFun hy σ]
    change (czxRegionBoundaryMatrix R *ᵥ y) (fun v ↦ czxPlaquettePhysical q' v.val) =
      (czxRegionBoundaryMatrix R *ᵥ y) (fun v ↦ czxPlaquettePhysical q v.val)
    rw [czxRegionPlaquettePhysical_eq_of_eq R q' (fun r ↦ q' r.val) c₀ (fun _ ↦ rfl) hB,
      czxRegionPlaquettePhysical_eq_of_eq R q (fun r ↦ q r.val) c₀ (fun _ ↦ rfl) (fun _ ↦ rfl),
      heval, heval]
  have hconst (q : TorusVertex width height → Fin 2) :
      ψ (czxPlaquettePhysical q) = ψ (czxPlaquettePhysical (fun _ ↦ 0)) := by
    have hind (S : Finset (TorusVertex width height)) : ∀ q, (∀ p ∉ S, q p = 0) →
        ψ (czxPlaquettePhysical q) = ψ (czxPlaquettePhysical (fun _ ↦ 0)) := by
      induction S using Finset.induction_on with
      | empty => intro q hq; rw [show q = _ from funext fun p ↦ hq p (Finset.notMem_empty p)]
      | @insert p S _ ih =>
        intro q hq; rw [← hflip q p 0]
        exact ih (Function.update q p 0) fun r hr ↦ by
          by_cases hrp : r = p
          · subst hrp; simp
          · rw [Function.update_of_ne hrp]; exact hq r (by simp [hrp, hr])
    exact hind Finset.univ q (fun _ h ↦ absurd (Finset.mem_univ _) h)
  refine Submodule.mem_span_singleton.mpr ⟨ψ (czxPlaquettePhysical (fun _ ↦ 0)), funext fun η ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, stateCoeff_czxPEPS_eq_ite]
  by_cases hex : ∃ q : TorusVertex width height → Fin 2, η = czxPlaquettePhysical q
  · obtain ⟨q, rfl⟩ := hex; rw [ite_eq_left ⟨q, rfl⟩, mul_one, hconst q]
  · rw [ite_eq_right hex, mul_zero, hzero η hex]
/-- The `2 × 2` plaquette parent-Hamiltonian ground space of the CZX PEPS is one-dimensional. -/
theorem finrank_regionParentGroundSpace_czxPEPS_plaquettes :
    Module.finrank ℂ (regionParentGroundSpace (czxPEPS width height) czxPlaquetteCorners) = 1 := by
  rw [regionParentGroundSpace_czxPEPS_plaquettes]
  refine finrank_span_singleton fun h0 ↦ one_ne_zero (α := ℂ) ?_
  have h1 := congrFun h0 (czxPlaquettePhysical (fun _ ↦ 0))
  rwa [stateCoeff_czxPEPS_eq_ite, ite_eq_left ⟨fun _ ↦ 0, rfl⟩] at h1
/-- **Unique ground state for every `2 × 2` plaquette parent Hamiltonian of the CZX PEPS.** -/
theorem ker_parentHamiltonian_czxPEPS_plaquettes
    (h : (p : TorusVertex width height) →
      Matrix (RegionPhysicalConfig (d := 16) (czxPlaquetteCorners p))
        (RegionPhysicalConfig (d := 16) (czxPlaquetteCorners p)) ℂ)
    (hh : ∀ p, IsRegionParentInteraction (czxPEPS width height) (czxPlaquetteCorners p) (h p)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin 16)
        czxPlaquetteCorners h).hamiltonian).ker =
      Submodule.span ℂ {stateCoeff (czxPEPS width height)} := by
  rw [ker_hamiltonian_ofPlace (czxPEPS width height) czxPlaquetteCorners h hh,
    regionParentGroundSpace_czxPEPS_plaquettes]
end TNLean.PEPS
