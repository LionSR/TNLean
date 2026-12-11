/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWordSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveMultiBlockSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveWeakHopfRealization

/-!
# Multi-block active weak-Hopf realization without one-site simultaneous spanning

Using the finite-length simultaneous spanning theorem of `MixedActiveMultiBlockSpan`
and the unblocked dual bridge of `PreBialgebraDualWordSpan`, this module removes the
simultaneous one-site spanning hypothesis (`hSpan`) and all slice-span assumptions
from `MixedActiveWeakHopfRealization` for arbitrary block counts `r ≥ 1`:

1. **Sector-matching word support:** `mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_left`
   (and `..._right`) shows that any length-`L` (`L > 0`) word of `mixedEndpointMPO`
   vanishes in every block whenever adjacent sites fail sector matching, while
   `mixedEndpointMPO_unitBlock_blockOp_apply` evaluates the unit block on length-`L`
   words as a rank-1 `2 × 2` sector matrix unit when `u = v` is sector-compatible.
2. **Unblocked multi-block weak-Hopf realization:** `MixedActiveMultiBlockFusionData`
   replaces `hSpan` by compressed endpoint normality (`hNormPol₀`, `hNormPol₁`) and
   pairwise gauge-phase separation (`hDistinct`, derivable from either endpoint alone
   via `ofLeftEndpointDistinct` or `ofRightEndpointDistinct`), constructing an
   **unblocked length-1** `WeakHopfRepresentation` on `Fin ((D₀ + D₁) * (D₀ + D₁))`
   whose operator tensor equals `activeMixedMPO` of `(blockSum O₀, blockSum O₁)`.
3. **Discharged parent-Hamiltonian path:** Feeding this representation into
   `ArbitraryPhysicalMixedWeakHopfParent` establishes equality with
   `arbitraryPhysicalMixedInteraction`, continuity, positive semidefiniteness,
   periodic commutation (total and per-label `a : Fin r`), and the uniform `[0, 1]`
   spectral gap for every `r ≥ 1`.

**Scope restriction (multiplicity-one, scalar Gram, and unit-block integral):**
multiplicity-one actions (`m = 1`), scalar physical Gram matrices, and the
unit-block trace integral remain as in `MixedActiveWeakHopfRealization`; the
one-site simultaneous spanning restriction for `r > 1` is eliminated here.
Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5,
  `REsubmission.tex`, lines 1584--1692; Appendix B, lines 2463--2466.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, lines 317--345.
* Molnár et al., arXiv:2204.05940v1, Section 4, Proposition 5.4, and Section 6.
-/

open scoped Matrix BigOperators ComplexOrder

open ManyBody
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily
  physicalAdjointTensor)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-! ### Sector-matching chain compatibility and unit-block word formula -/

section ChainCompatibility

/-- Left endpoint sector (`false` for endpoint 0, `true` for endpoint 1) of an
active physical letter. -/
def physLeftSide (D₀ D₁ : ℕ) (i : Fin ((D₀ + D₁) * (D₀ + D₁))) : Bool :=
  ((mixedEndpointPhysicalEquiv D₀ D₁).symm i).1.isRight

/-- Right endpoint sector (`false` for endpoint 0, `true` for endpoint 1) of an
active physical letter. -/
def physRightSide (D₀ D₁ : ℕ) (i : Fin ((D₀ + D₁) * (D₀ + D₁))) : Bool :=
  ((mixedEndpointPhysicalEquiv D₀ D₁).symm i).2.isRight

/-- Sector-matching condition along a word of active physical letters: adjacent
sites agree on their shared virtual sector. -/
def IsMixedChainCompatible (D₀ D₁ : ℕ) {L : ℕ}
    (u : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) : Prop :=
  ∀ t : Fin (L - 1),
    physRightSide D₀ D₁ (u ⟨t.val, by omega⟩) = physLeftSide D₀ D₁ (u ⟨t.val + 1, by omega⟩)

instance instDecidableIsMixedChainCompatible (D₀ D₁ : ℕ) {L : ℕ}
    (u : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    Decidable (IsMixedChainCompatible D₀ D₁ u) :=
  Fintype.decidableForallFintype

private theorem mixedEndpointMPO_ne_zero_sides {D₀ D₁ χ₀ χ₁ m : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    {i j : Fin ((D₀ + D₁) * (D₀ + D₁))} {x y : Fin (χ₀ + χ₁)}
    (h : mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ (i, j) x y ≠ 0) :
    (finSumFinEquiv.symm x).isRight = physLeftSide D₀ D₁ i ∧
      (finSumFinEquiv.symm y).isRight = physRightSide D₀ D₁ i ∧
      physLeftSide D₀ D₁ i = physLeftSide D₀ D₁ j ∧
      physRightSide D₀ D₁ i = physRightSide D₀ D₁ j := by
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  simp only [mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    physLeftSide, physRightSide] at h ⊢
  rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;> rcases l with l | l <;>
    rcases x with x | x <;> rcases y with y | y <;>
    simp [mixedEndpointMPOLetter] at h ⊢

private theorem mixedEndpointMPO_blockOp_ne_zero_aux {D₀ D₁ χ₀ χ₁ m : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ) :
    ∀ (n : ℕ) (u v : Fin (n + 1) → Fin ((D₀ + D₁) * (D₀ + D₁))) (x y : Fin (χ₀ + χ₁)),
      (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁).blockOp (n + 1) (u, v) x y ≠ 0 →
      (finSumFinEquiv.symm x).isRight = physLeftSide D₀ D₁ (u 0) ∧
        (finSumFinEquiv.symm x).isRight = physLeftSide D₀ D₁ (v 0) ∧
        IsMixedChainCompatible D₀ D₁ u ∧ IsMixedChainCompatible D₀ D₁ v := by
  intro n; induction n with
  | zero =>
    intro u v x y h
    rw [MPTensor.blockOp_one] at h
    obtain ⟨hx, _, hL, _⟩ := mixedEndpointMPO_ne_zero_sides T₀ T₁ V₀ V₁ W₀ W₁ h
    exact ⟨hx, hx.trans hL, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | succ n ih =>
    intro u v x y h
    rw [MPTensor.blockOp_succ_apply, Matrix.mul_apply] at h
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hx, hzR, hL0, hR0⟩ :=
      mixedEndpointMPO_ne_zero_sides T₀ T₁ V₀ V₁ W₀ W₁ (left_ne_zero_of_mul hz)
    obtain ⟨hzL_u, hzL_v, hcu, hcv⟩ :=
      ih (u ∘ Fin.succ) (v ∘ Fin.succ) z y (right_ne_zero_of_mul hz)
    refine ⟨hx, hx.trans hL0, fun ⟨t, ht⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · cases t with
      | zero => exact hzR.symm.trans hzL_u
      | succ t => exact hcu ⟨t, by omega⟩
    · cases t with
      | zero => exact (hR0.symm.trans hzR.symm).trans hzL_v
      | succ t => exact hcv ⟨t, by omega⟩

/-- Any length-`L` (`L > 0`) word of `mixedEndpointMPO` vanishes whenever the
ket word fails adjacent sector compatibility. -/
theorem mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_left {D₀ D₁ χ₀ χ₁ m L : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hL : 0 < L) {u v : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))}
    (hu : ¬ IsMixedChainCompatible D₀ D₁ u) :
    (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁).blockOp L (u, v) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  ext x y; by_contra hne
  exact hu (mixedEndpointMPO_blockOp_ne_zero_aux T₀ T₁ V₀ V₁ W₀ W₁ n u v x y hne).2.2.1

/-- Any length-`L` (`L > 0`) word of `mixedEndpointMPO` vanishes whenever the
bra word fails adjacent sector compatibility. -/
theorem mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_right {D₀ D₁ χ₀ χ₁ m L : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hL : 0 < L) {u v : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))}
    (hv : ¬ IsMixedChainCompatible D₀ D₁ v) :
    (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁).blockOp L (u, v) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  ext x y; by_contra hne
  exact hv (mixedEndpointMPO_blockOp_ne_zero_aux T₀ T₁ V₀ V₁ W₀ W₁ n u v x y hne).2.2.2

/-- Map a Boolean sector indicator to its `Fin (χ₀ + χ₁)` coordinate on a unit block. -/
def unitSideBond {χ₀ χ₁ : ℕ} (hχ₀ : 0 < χ₀) (hχ₁ : 0 < χ₁) (b : Bool) : Fin (χ₀ + χ₁) :=
  finSumFinEquiv (if b then .inr ⟨0, hχ₁⟩ else .inl ⟨0, hχ₀⟩)

private theorem unitSideBond_injective {χ₀ χ₁ : ℕ} (hχ₀ : 0 < χ₀) (hχ₁ : 0 < χ₁) :
    Function.Injective (unitSideBond hχ₀ hχ₁) := by
  intro a b h
  have h' := finSumFinEquiv.injective h
  cases a <;> cases b <;> simp at h' ⊢

/-- On the unit block (`χ₀ = χ₁ = 1`, identity endpoint MPOs and identity
multiplicity-one action maps), a length-`L` (`L > 0`) word equals the rank-1
matrix unit `E_{leftSide (u 0), rightSide (u (L - 1))}` when `u = v` is
sector-compatible, and vanishes otherwise. -/
theorem mixedEndpointMPO_unitBlock_blockOp_apply {D₀ D₁ χ₀ χ₁ L : ℕ}
    {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₁ : MPOTensor (D₁ * D₁) χ₁}
    {VA₀ : Fin 1 → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {VA₁ : Fin 1 → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {WA₀ : Fin 1 → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {WA₁ : Fin 1 → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    (hχ₀ : χ₀ = 1) (hχ₁ : χ₁ = 1)
    (hT₀ : ∀ i j, T₀ (i, j) = if i = j then 1 else 0)
    (hT₁ : ∀ i j, T₁ (i, j) = if i = j then 1 else 0)
    (hVA₀ : ∀ r k α, VA₀ 0 r (finProdFinEquiv (α, k)) = if r = k then 1 else 0)
    (hWA₀ : ∀ α k r, WA₀ 0 (finProdFinEquiv (α, k)) r = if k = r then 1 else 0)
    (hVA₁ : ∀ r k α, VA₁ 0 r (finProdFinEquiv (α, k)) = if r = k then 1 else 0)
    (hWA₁ : ∀ α k r, WA₁ 0 (finProdFinEquiv (α, k)) r = if k = r then 1 else 0)
    (hL : 0 < L) (u v : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (mixedEndpointMPO T₀ T₁ VA₀ VA₁ WA₀ WA₁).blockOp L (u, v) =
      if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
        Matrix.single
          (unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁) (physLeftSide D₀ D₁ (u ⟨0, hL⟩)))
          (unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁)
            (physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))) 1
      else 0 := by
  have h1 (i j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
      mixedEndpointMPO T₀ T₁ VA₀ VA₁ WA₀ WA₁ (i, j) =
        if i = j then
          Matrix.single
            (unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁) (physLeftSide D₀ D₁ i))
            (unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁) (physRightSide D₀ D₁ i)) 1
        else 0 := by
    obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
    rw [mixedEndpointMPO_unitBlock_apply hχ₀ hχ₁ hT₀ hT₁ hVA₀ hWA₀ hVA₁ hWA₁ r s j]
    split_ifs with hij
    · congr 1
      · rcases r with r | r <;> simp [unitSideBond, unitSectorSide, physLeftSide]
      · rcases s with s | s <;> simp [unitSideBond, unitSectorSide, physRightSide]
    · rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hmain : ∀ (k : ℕ) (u v : Fin (k + 1) → Fin ((D₀ + D₁) * (D₀ + D₁))),
      (mixedEndpointMPO T₀ T₁ VA₀ VA₁ WA₀ WA₁).blockOp (k + 1) (u, v) =
        if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
          Matrix.single
            (unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁) (physLeftSide D₀ D₁ (u 0)))
            (unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁)
              (physRightSide D₀ D₁ (u (Fin.last k)))) 1
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro u v
      rw [MPTensor.blockOp_one, h1 (u 0) (v 0)]
      have hcomp : IsMixedChainCompatible D₀ D₁ u := fun t ↦ t.elim0
      have heq : (u 0 = v 0) ↔ (u = v) :=
        ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ congrFun h 0⟩
      simp only [hcomp, and_true, ← heq]; rfl
    | succ k ih =>
      intro u v
      rw [MPTensor.blockOp_succ_apply, h1 (u 0) (v 0), ih (u ∘ Fin.succ) (v ∘ Fin.succ)]
      have hcompat : IsMixedChainCompatible D₀ D₁ u ↔
          (physRightSide D₀ D₁ (u 0) = physLeftSide D₀ D₁ (u (Fin.succ 0)) ∧
            IsMixedChainCompatible D₀ D₁ (u ∘ Fin.succ)) :=
        ⟨fun h ↦ ⟨by simpa [Fin.succ] using h ⟨0, by omega⟩, fun ⟨t, ht⟩ ↦ h ⟨t + 1, by omega⟩⟩,
         fun ⟨h0, htail⟩ ⟨t, ht⟩ ↦ by
          cases t with
          | zero => simpa [Fin.succ] using h0
          | succ t => exact htail ⟨t, by omega⟩⟩
      have hequv : u = v ↔ (u 0 = v 0 ∧ u ∘ Fin.succ = v ∘ Fin.succ) :=
        ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
         fun ⟨h0, htail⟩ ↦ funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun htail j) i⟩
      by_cases h0 : u 0 = v 0
      · by_cases htail : u ∘ Fin.succ = v ∘ Fin.succ ∧ IsMixedChainCompatible D₀ D₁ (u ∘ Fin.succ)
        · rw [ite_eq_left h0, ite_eq_left htail]
          by_cases hmid : physRightSide D₀ D₁ (u 0) = physLeftSide D₀ D₁ (u (Fin.succ 0))
          · have hfull : u = v ∧ IsMixedChainCompatible D₀ D₁ u :=
              ⟨hequv.2 ⟨h0, htail.1⟩, hcompat.2 ⟨hmid, htail.2⟩⟩
            rw [ite_eq_left hfull]
            have hlast : (u ∘ Fin.succ) (Fin.last k) = u (Fin.last (k + 1)) :=
              congrArg u (Fin.succ_last k)
            rw [Function.comp_apply, hlast, hmid, Matrix.single_mul_single_same, one_mul]
          · have hnot : ¬ (u = v ∧ IsMixedChainCompatible D₀ D₁ u) :=
              fun h ↦ hmid (hcompat.1 h.2).1
            rw [ite_eq_right hnot, Function.comp_apply]
            have hne : unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁)
                (physRightSide D₀ D₁ (u 0)) ≠
                unitSideBond (by omega : 0 < χ₀) (by omega : 0 < χ₁)
                  (physLeftSide D₀ D₁ (u (Fin.succ 0))) :=
              fun he ↦ hmid (unitSideBond_injective _ _ he)
            exact Matrix.single_mul_single_of_ne _ _ _ _ hne _
        · have hnot : ¬ (u = v ∧ IsMixedChainCompatible D₀ D₁ u) :=
            fun h ↦ htail ⟨(hequv.1 h.1).2, (hcompat.1 h.2).2⟩
          rw [ite_eq_left h0, ite_eq_right htail, ite_eq_right hnot, Matrix.mul_zero]
      · have hnot : ¬ (u = v ∧ IsMixedChainCompatible D₀ D₁ u) := fun h ↦ h0 (hequv.1 h.1).1
        rw [ite_eq_right h0, ite_eq_right hnot, Matrix.zero_mul]
  have h0eq : (0 : Fin n.succ) = ⟨0, hL⟩ := Fin.ext (by simp)
  have hleq : Fin.last n = ⟨n.succ - 1, Nat.sub_lt hL Nat.one_pos⟩ := Fin.ext (by simp)
  rw [← h0eq, ← hleq]
  exact hmain n u v

end ChainCompatibility

/-! ### Multi-block active weak-Hopf realization without one-site spanning -/

/-- Bundled multiplicity-one (`m = 1`) endpoint fusion, exact action, equal raw
action L-matrix, scalar physical Gram, periodic adjoint duality, unit-block,
compressed endpoint normality, and pairwise gauge-phase separation data for
constructing an unblocked active-space weak-Hopf realization for arbitrary `r ≥ 1`,
with zero one-site simultaneous spanning or slice-span hypotheses.

Source: arXiv:2203.12563v3, Section 5 (`REsubmission.tex`, lines 1584--1692) and
Appendix B (lines 2463--2466); `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
structure MixedActiveMultiBlockFusionData (r d₀ d₁ D₀ D₁ : ℕ) [NeZero D₀] [NeZero D₁] where
  A₀ : MPSTensor d₀ D₀
  A₁ : MPSTensor d₁ D₁
  hInj₀ : Kraus.IsInjective A₀
  hInj₁ : Kraus.IsInjective A₁
  lam₀ : ℂ
  lam₁ : ℂ
  hlam₀ : lam₀ ≠ 0
  hlam₁ : lam₁ ≠ 0
  hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1
  hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1
  χ₀ : Fin r → ℕ
  χ₁ : Fin r → ℕ
  hDim₀ : ∀ a, 0 < χ₀ a
  hDim₁ : ∀ a, 0 < χ₁ a
  O₀ : ∀ a, MPOTensor d₀ (χ₀ a)
  O₁ : ∀ a, MPOTensor d₁ (χ₁ a)
  hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)
  hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a)
  hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a))
  hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a))
  N : Fin r → Fin r → Fin r → ℕ
  VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ
  WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ
  VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ
  WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ
  VA₀ : ∀ a, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ
  WA₀ : ∀ a, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ
  VA₁ : ∀ a, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ
  WA₁ : ∀ a, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ
  hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2)
  hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2)
  hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
    (fun _ : Fin 1 ↦ A₀) (VA₀ a) (WA₀ a)
  hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
    (fun _ : Fin 1 ↦ A₁) (VA₁ a) (WA₁ a)
  hL : ∀ a b,
    MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
    MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0
  dual : Fin r → Fin r
  hdual : Function.Involutive dual
  hAdj₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual
  hAdj₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual
  unit : Fin r
  hχ₀_unit : χ₀ unit = 1
  hχ₁_unit : χ₁ unit = 1
  hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0
  hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0
  hVA₀_unit : ∀ (r' k : Fin D₀) (α : Fin (χ₀ unit)),
    VA₀ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₀_unit : ∀ (α : Fin (χ₀ unit)) (k r' : Fin D₀),
    WA₀ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hVA₁_unit : ∀ (r' k : Fin D₁) (α : Fin (χ₁ unit)),
    VA₁ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₁_unit : ∀ (α : Fin (χ₁ unit)) (k r' : Fin D₁),
    WA₁ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hDistinct : MPSTensor.BlocksNotGaugePhaseEquiv
    (fun a ↦ mixedEndpointMPO (polarSupportMPO A₀ (O₀ a)) (polarSupportMPO A₁ (O₁ a))
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))

namespace MixedActiveMultiBlockFusionData

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]

/-- Construct `MixedActiveMultiBlockFusionData` assuming pairwise gauge-phase
inequivalence only on the compressed left endpoint operators. -/
def ofEndpointDistinct
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (lam₀ lam₁ : ℂ) (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a)))
    (N : Fin r → Fin r → Fin r → ℕ)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
      (fun _ : Fin 1 ↦ A₀) (VA₀ a) (WA₀ a))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
      (fun _ : Fin 1 ↦ A₁) (VA₁ a) (WA₁ a))
    (hL : ∀ a b,
      MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
      MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0)
    (dual : Fin r → Fin r) (hdual : Function.Involutive dual)
    (hAdj₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual)
    (hAdj₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual)
    (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hVA₀_unit : ∀ (r' k : Fin D₀) (α : Fin (χ₀ unit)),
      VA₀ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ (α : Fin (χ₀ unit)) (k r' : Fin D₀),
      WA₀ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ (r' k : Fin D₁) (α : Fin (χ₁ unit)),
      VA₁ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ (α : Fin (χ₁ unit)) (k r' : Fin D₁),
      WA₁ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hDistinct₀ : MPSTensor.BlocksNotGaugePhaseEquiv (fun a ↦ polarSupportMPO A₀ (O₀ a))) :
    MixedActiveMultiBlockFusionData r d₀ d₁ D₀ D₁ :=
  ⟨A₀, A₁, hInj₀, hInj₁, lam₀, lam₁, hlam₀, hlam₁, hGram₀, hGram₁, χ₀, χ₁, hDim₀, hDim₁,
    O₀, O₁, hNorm₀, hNorm₁, hNormPol₀, hNormPol₁, N, VF₀, WF₀, VF₁, WF₁, VA₀, WA₀, VA₁, WA₁,
    hF₀, hF₁, hA₀, hA₁, hL, dual, hdual, hAdj₀, hAdj₁, unit, hχ₀_unit, hχ₁_unit, hO₀_unit,
    hO₁_unit, hVA₀_unit, hWA₀_unit, hVA₁_unit, hWA₁_unit,
    blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_left
      (fun a ↦ polarSupportMPO A₀ (O₀ a)) (fun a ↦ polarSupportMPO A₁ (O₁ a))
      VA₀ VA₁ WA₀ WA₁ hNormPol₀ hNormPol₁ hDistinct₀⟩

variable (D : MixedActiveMultiBlockFusionData r d₀ d₁ D₀ D₁)

/-- The active mixed operator tensor for label `a : Fin r`. -/
def activeMixedMPO (a : Fin r) : MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (D.χ₀ a + D.χ₁ a) :=
  mixedEndpointMPO (polarSupportMPO D.A₀ (D.O₀ a)) (polarSupportMPO D.A₁ (D.O₁ a))
    (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)

private theorem activeMixedMPO_fusion (a b : Fin r) :
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (D.activeMixedMPO a) (D.activeMixedMPO b))
      (fun q : (c : Fin r) × Fin (D.N a b c) ↦ D.activeMixedMPO q.1)
      (fun q ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b q.1 q.2) (D.VF₁ a b q.1 q.2))
      (fun q ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b q.1 q.2) (D.WF₁ a b q.1 q.2)) :=
  isBiorthogonalDecomposition_mixedEndpointMPO
    (fun c ↦ polarSupportMPO D.A₀ (D.O₀ c)) (fun c ↦ polarSupportMPO D.A₁ (D.O₁ c))
    (polarPosTensor D.A₀) (polarPosTensor D.A₁)
    D.VF₀ D.WF₀ D.VA₀ D.WA₀ D.VF₁ D.WF₁ D.VA₁ D.WA₁
    (fun c c' ↦ (D.hF₀ c c').mulTensor_polarSupportMPO D.hInj₀ (D.hA₀ c'))
    (fun c ↦ isBiorthogonalDecomposition_polarSupportMPO (D.hA₀ c))
    (fun c c' ↦ (D.hF₁ c c').mulTensor_polarSupportMPO D.hInj₁ (D.hA₁ c'))
    (fun c ↦ isBiorthogonalDecomposition_polarSupportMPO (D.hA₁ c))
    (isInjective_polarPosTensor D.hInj₀) (isInjective_polarPosTensor D.hInj₁)
    (NeZero.pos D₀) (NeZero.pos D₁) a b (D.hL a b)

/-- Existence of a positive common simultaneous word-spanning length for `D.activeMixedMPO`. -/
theorem exists_positive_wordTupleSpanTop :
    ∃ L : ℕ, 0 < L ∧ MPSTensor.WordTupleSpanTop D.activeMixedMPO L :=
  exists_positive_wordTupleSpanTop_mixedEndpointMPO
    (fun a ↦ polarSupportMPO D.A₀ (D.O₀ a)) (fun a ↦ polarSupportMPO D.A₁ (D.O₁ a))
    D.VA₀ D.VA₁ D.WA₀ D.WA₁ (NeZero.pos D₀) (NeZero.pos D₁) (fun _ ↦ Nat.one_pos) D.hDim₀
    D.hNormPol₀ D.hNormPol₁ (fun a ↦ (D.hA₀ a).retract) (fun a ↦ (D.hA₁ a).retract)
    (fun a ↦ (D.hA₀ a).orthogonal) (fun a ↦ (D.hA₁ a).orthogonal) D.hDistinct

/-- Chosen positive simultaneous word-spanning length of `D.activeMixedMPO`. -/
def spanLength : ℕ := D.exists_positive_wordTupleSpanTop.choose

theorem spanLength_pos : 0 < D.spanLength := D.exists_positive_wordTupleSpanTop.choose_spec.1

theorem wordTupleSpanTop : MPSTensor.WordTupleSpanTop D.activeMixedMPO D.spanLength :=
  D.exists_positive_wordTupleSpanTop.choose_spec.2

/-- The length-`D.spanLength` blocked complete zipper fusion family of `D.activeMixedMPO`. -/
@[reducible] def blockedFusionFamily :
    CompleteZipperFusionFamily (Fin r) (Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :=
  CompleteZipperFusionFamily.ofWordSpan D.spanLength_pos
    (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
    D.activeMixedMPO_fusion D.wordTupleSpanTop

/-- The boundary counit witness supported on `D.unit` as the `2 × 2` all-ones matrix. -/
def counitWitness : D.blockedFusionFamily.BoundarySpace :=
  fun c ↦ if c = D.unit then Matrix.of (fun _ _ ↦ (1 : ℂ)) else 0

/-- Evaluation of the unit block on a length-`D.spanLength` word. -/
theorem activeMixedMPO_unit_blockOp_apply
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (D.activeMixedMPO D.unit).blockOp D.spanLength (u, v) =
      if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
        Matrix.single
          (unitSideBond (D.hDim₀ D.unit) (D.hDim₁ D.unit)
            (physLeftSide D₀ D₁ (u ⟨0, D.spanLength_pos⟩)))
          (unitSideBond (D.hDim₀ D.unit) (D.hDim₁ D.unit)
            (physRightSide D₀ D₁ (u ⟨D.spanLength - 1, Nat.sub_lt D.spanLength_pos Nat.one_pos⟩)))
          1
      else 0 :=
  mixedEndpointMPO_unitBlock_blockOp_apply D.hχ₀_unit D.hχ₁_unit
    (polarSupportMPO_identity D.hInj₀ D.hO₀_unit)
    (polarSupportMPO_identity D.hInj₁ D.hO₁_unit)
    D.hVA₀_unit D.hWA₀_unit D.hVA₁_unit D.hWA₁_unit D.spanLength_pos u v

/-- Evaluation of the trace pairing with `D.counitWitness` on a length-`D.spanLength` letter. -/
theorem counitWitness_wordLetter
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u v) =
      if u = v ∧ IsMixedChainCompatible D₀ D₁ u then 1 else 0 := by
  rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single D.unit]
  · simp only [counitWitness, ↓reduceIte]
    change ((Matrix.of fun _ _ ↦ (1 : ℂ)) *
        (D.activeMixedMPO D.unit).blockOp D.spanLength (u, v)).trace = _
    rw [D.activeMixedMPO_unit_blockOp_apply]
    split_ifs <;> simp [Matrix.trace_mul_single]
  · intro c _ hcu; simp [counitWitness, hcu]
  · intro hu; exact (hu (Finset.mem_univ D.unit)).elim

/-- Generalized left word-counit contraction on `D.blockedFusionFamily`. -/
theorem counitWitness_word_left
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ w, D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u w) •
        D.blockedFusionFamily.letter w v) =
      D.blockedFusionFamily.letter u v := by
  simp_rw [D.counitWitness_wordLetter]
  rw [Finset.sum_eq_single u]
  · by_cases hu : IsMixedChainCompatible D₀ D₁ u
    · simp [hu]
    · simp only [hu, and_false, ↓reduceIte, zero_smul]
      funext a
      exact (mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_left _ _ _ _ _ _
        D.spanLength_pos hu).symm
  · intro w _ hwu; simp [Ne.symm hwu]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

/-- Generalized right word-counit contraction on `D.blockedFusionFamily`. -/
theorem counitWitness_word_right
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ w, D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter w v) •
        D.blockedFusionFamily.letter u w) =
      D.blockedFusionFamily.letter u v := by
  simp_rw [D.counitWitness_wordLetter]
  rw [Finset.sum_eq_single v]
  · by_cases hv : IsMixedChainCompatible D₀ D₁ v
    · simp [hv]
    · simp only [hv, and_false, ↓reduceIte, zero_smul]
      funext a
      exact (mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_right _ _ _ _ _ _
        D.spanLength_pos hv).symm
  · intro w _ hwv; simp [hwv]
  · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- On unblocked length-1 letters, the counit trace pairing evaluates to `δ_{ik}`. -/
theorem counitWitness_singleLetter (i k : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.blockedFusionFamily.tracePairing D.counitWitness (fun c ↦ D.activeMixedMPO c (i, k)) =
      if i = k then 1 else 0 := by
  obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single D.unit]
  · simp only [counitWitness, ↓reduceIte]
    change ((Matrix.of fun _ _ ↦ (1 : ℂ)) *
        D.activeMixedMPO D.unit (mixedEndpointPhysicalEquiv D₀ D₁ (r', s), k)).trace = _
    rw [activeMixedMPO, mixedEndpointMPO_unitBlock_apply D.hχ₀_unit D.hχ₁_unit
      (polarSupportMPO_identity D.hInj₀ D.hO₀_unit)
      (polarSupportMPO_identity D.hInj₁ D.hO₁_unit)
      D.hVA₀_unit D.hWA₀_unit D.hVA₁_unit D.hWA₁_unit r' s k]
    split_ifs <;> simp [Matrix.trace_mul_single]
  · intro c _ hcu; simp [counitWitness, hcu]
  · intro hu; exact (hu (Finset.mem_univ D.unit)).elim

/-- Word-level row orthonormality of the unit block relative to the word counit. -/
theorem unitBlock_wordRowOrthonormal
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ w, D.blockedFusionFamily.tensor D.unit (u, w) *
        (D.blockedFusionFamily.tensor D.unit (v, w))ᴴ).trace =
      D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u v) := by
  rw [D.counitWitness_wordLetter]
  change (∑ w, (D.activeMixedMPO D.unit).blockOp D.spanLength (u, w) *
      ((D.activeMixedMPO D.unit).blockOp D.spanLength (v, w))ᴴ).trace = _
  by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
  · obtain ⟨rfl, hu⟩ := huv
    simp only [hu, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · rw [D.activeMixedMPO_unit_blockOp_apply]
      simp [hu, Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace]
    · intro w _ hwu; rw [D.activeMixedMPO_unit_blockOp_apply u w]; simp [Ne.symm hwu]
    · intro hm; exact (hm (Finset.mem_univ u)).elim
  · simp only [huv, ↓reduceIte]
    have hzero : (∑ w, (D.activeMixedMPO D.unit).blockOp D.spanLength (u, w) *
        ((D.activeMixedMPO D.unit).blockOp D.spanLength (v, w))ᴴ) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        rw [D.activeMixedMPO_unit_blockOp_apply u w, D.activeMixedMPO_unit_blockOp_apply v w]
        by_cases h1 : u = w ∧ IsMixedChainCompatible D₀ D₁ u
        · have h2 : ¬ (v = w ∧ IsMixedChainCompatible D₀ D₁ v) := by
            rintro ⟨hvw, _⟩; exact huv ⟨h1.1.trans hvw.symm, h1.2⟩
          simp [h1, h2]
        · simp [h1]
    rw [hzero, Matrix.trace_zero]

/-- Constructive dual-endpoint gauge data for each label `a`, derived from periodic
adjoint duality and the scalar physical Gram identities at `m = 1`. -/
def dualGauge (a : Fin r) :
    DualEndpointGaugeData (D.O₀ a) (D.O₀ (D.dual a)) (D.O₁ a) (D.O₁ (D.dual a))
      (D.VA₀ a) (D.VA₀ (D.dual a)) (D.VA₁ a) (D.VA₁ (D.dual a))
      (D.WA₀ a) (D.WA₀ (D.dual a)) (D.WA₁ a) (D.WA₁ (D.dual a)) :=
  let h0' := (D.hAdj₀.exists_boundaryGauge D.hdual D.hNorm₀ D.hDim₀ a).choose_spec.choose_spec
  let h1' := (D.hAdj₁.exists_boundaryGauge D.hdual D.hNorm₁ D.hDim₁ a).choose_spec.choose_spec
  dualEndpointGaugeData_of_scalarGram_multOne (NeZero.pos D₀) (NeZero.pos D₁) rfl rfl
    D.hlam₀ D.hlam₁ D.hGram₀ D.hGram₁ (D.hA₀ a) (D.hA₀ (D.dual a)) (D.hA₁ a) (D.hA₁ (D.dual a))
    h0'.2.1 h0'.1 h1'.2.1 h1'.1 h0'.2.2.1 h1'.2.2.1

/-- The boundary star involution on `D.blockedFusionFamily.WordBoundaryPreBialgebra`,
derived from `D.dualGauge` via `boundaryStarOfWordGauge`. -/
def boundaryStar :
    PreBialgebraBoundaryStar
      (D.blockedFusionFamily.WordBoundaryPreBialgebra
        (D.blockedFusionFamily.tracePairing D.counitWitness)
        D.counitWitness_word_left D.counitWitness_word_right) :=
  CompleteZipperFusionFamily.boundaryStarOfWordGauge D.spanLength_pos
    (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
    D.activeMixedMPO_fusion D.wordTupleSpanTop
    (D.blockedFusionFamily.tracePairing D.counitWitness)
    D.counitWitness_word_left D.counitWitness_word_right D.dual
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).G₀ (D.dualGauge a).G₁ (D.dualGauge a).c)
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).H₀ (D.dualGauge a).H₁ (D.dualGauge a).c⁻¹)
    (fun a ↦ by
      have h := mixedEndpointBondGauge_mul (D.dualGauge a).H₀ (D.dualGauge a).H₁
        (D.dualGauge a).G₀ (D.dualGauge a).G₁ (inv_ne_zero (D.dualGauge a).hc)
        (D.dualGauge a).hHG₀ (D.dualGauge a).hHG₁
      rw [inv_inv] at h; exact h)
    (fun a i k ↦
      physicalAdjointTensor_mixedEndpointMPO_of_gauge (D.dualGauge a).hc
        (fun u v ↦ by
          rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
          exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ (D.dualGauge a).hT₀ u v)
        (fun u v ↦ by
          rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
          exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ (D.dualGauge a).hT₁ u v)
        (D.dualGauge a).hW₀ (D.dualGauge a).hW₁ (D.dualGauge a).hV₀ (D.dualGauge a).hV₁
        (D.dualGauge a).hMN₀₁ (D.dualGauge a).hMN₁₀ i k)

/-- **Unblocked multi-block active-space `WeakHopfRepresentation`.** Constructed
for every `r ≥ 1` with zero one-site simultaneous spanning or slice-span
hypotheses.
Source: arXiv:2203.12563v3, Section 5 and Appendix B; arXiv:2204.05940v1, Section 4. -/
def weakHopfRepresentation :
    MPOTensor.WeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      ((D₀ + D₁) * (D₀ + D₁)) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock D.boundaryStar
    D.activeMixedMPO
    (CompleteZipperFusionFamily.ofWordSpan_comul_singleLetter D.spanLength_pos
      (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
      (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
      D.activeMixedMPO_fusion D.wordTupleSpanTop)
    D.counitWitness_singleLetter
    (mixedBlockSumEquiv D.χ₀ D.χ₁)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    D.unit D.unitBlock_wordRowOrthonormal

/-- The operator tensor of `D.weakHopfRepresentation` equals the unblocked active
`mixedEndpointMPO` of the total block-sum endpoint operators. -/
theorem weakHopfRepresentation_tensor :
    D.weakHopfRepresentation.tensor =
      mixedEndpointMPO (polarSupportMPO D.A₀ (MPOTensor.blockSum D.O₀))
        (polarSupportMPO D.A₁ (MPOTensor.blockSum D.O₁))
        (blockSumActionAnalysis D.VA₀) (blockSumActionAnalysis D.VA₁)
        (blockSumActionSynthesis D.WA₀) (blockSumActionSynthesis D.WA₁) := by
  have hW : D.weakHopfRepresentation.tensor = fun ik ↦
      Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
        (Matrix.blockDiagonal' fun a ↦ D.activeMixedMPO a ik) :=
    D.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock_tensor D.boundaryStar
      D.activeMixedMPO _ D.counitWitness_singleLetter (mixedBlockSumEquiv D.χ₀ D.χ₁)
      _ _ D.unit D.unitBlock_wordRowOrthonormal
  rw [hW, polarSupportMPO_blockSum, polarSupportMPO_blockSum]
  exact reindex_blockDiagonal_mixedEndpointMPO
    (fun a ↦ polarSupportMPO D.A₀ (D.O₀ a)) (fun a ↦ polarSupportMPO D.A₁ (D.O₁ a))
    D.VA₀ D.VA₁ D.WA₀ D.WA₁

private theorem act_blockSum₀ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₀) D.A₀)
      (fun _ : Fin r ↦ D.A₀) (blockSumActionAnalysis D.VA₀) (blockSumActionSynthesis D.WA₀) :=
  isBiorthogonalDecomposition_actTensor_blockSum D.O₀ D.A₀ D.VA₀ D.WA₀ D.hA₀

private theorem act_blockSum₁ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₁) D.A₁)
      (fun _ : Fin r ↦ D.A₁) (blockSumActionAnalysis D.VA₁) (blockSumActionSynthesis D.WA₁) :=
  isBiorthogonalDecomposition_actTensor_blockSum D.O₁ D.A₁ D.VA₁ D.WA₁ D.hA₁

/-- Completed enlarged weak-Hopf parent equals `arbitraryPhysicalMixedInteraction` on `[0, 1]`. -/
theorem completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ =
      arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ :=
  arbitraryPhysicalMixedWeakHopfParent_eq D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Continuity of the multi-block completed enlarged weak-Hopf parent on `[0, 1]`. -/
theorem continuousOn_completedParent :
    ContinuousOn (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation)
      (Set.Icc (0 : ℝ) 1) :=
  continuousOn_arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor

/-- Positive semidefiniteness of the multi-block completed enlarged parent on `[0, 1]`. -/
theorem completedParent_posSemidef {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ).PosSemidef :=
  arbitraryPhysicalMixedWeakHopfParent_posSemidef D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Periodic commutation with the total block-sum common MPO at every `N ≥ 2`, `γ ∈ [0, 1]`. -/
theorem hamiltonian_completedParent_commute_total {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
      (MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumActionAnalysis D.VA₀) (blockSumActionAnalysis D.VA₁)
        (blockSumActionSynthesis D.WA₀) (blockSumActionSynthesis D.WA₁)) N) :=
  hamiltonian_arbitraryPhysicalMixedWeakHopfParent_commute D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor hγ hN

/-- Periodic commutation with every individual label `a : Fin r` common MPO at `N ≥ 2`. -/
theorem hamiltonian_completedParent_commute_label {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
      (MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ a) (D.O₁ a)
        (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [D.completedParent_eq hγ]
  exact hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_scalarGram
    D.A₀ D.A₁ D.O₀ D.O₁ D.VA₀ D.VA₁ D.WA₀ D.WA₁ D.hInj₀ D.hInj₁
    D.hlam₀ D.hlam₁ D.hGram₀ D.hGram₁ (fun _ ↦ rfl) D.hA₀ D.hA₁
    D.hdual D.hAdj₀ D.hAdj₁ D.hNorm₀ D.hNorm₁ D.hDim₀ D.hDim₁ hγ hN a

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) above `0` at all periodic lengths `N ≥ 2`. -/
theorem exists_uniform_completedParent_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
        0 δ :=
  exists_uniform_arbitraryPhysicalMixedWeakHopfParent_gap D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor

end MixedActiveMultiBlockFusionData

end MPSTensor.MPOSymmetry
