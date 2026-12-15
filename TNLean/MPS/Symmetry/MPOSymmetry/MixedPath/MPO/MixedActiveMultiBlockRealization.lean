/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWordSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveMultiBlockSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveWeakHopfRealization

/-!
# Sector-matching chain compatibility for active mixed-endpoint MPOs

Establishes the sector-matching word-support and unit-block matrix-unit formulas for
`mixedEndpointMPO` used by the arbitrary-multiplicity active weak-Hopf realization in
`MixedActiveMultiplicityRealization`:

1. **Sector-matching word support:** `mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_left`
   (and `..._right`) shows that any length-`L` (`L > 0`) word of `mixedEndpointMPO`
   vanishes in every block whenever adjacent sites fail sector matching.
2. **Unit-block word formula:** `mixedEndpointMPO_unitBlock_blockOp_apply` evaluates the unit
   block on length-`L` words as a rank-1 `2 × 2` sector matrix unit when `u = v` is
   sector-compatible.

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

end MPSTensor.MPOSymmetry
