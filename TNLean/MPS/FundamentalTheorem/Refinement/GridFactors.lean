/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.ProbeGrid
import TNLean.MPS.FundamentalTheorem.Refinement.SplitGauge
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Wielandt.KrausRectangularComposition

/-!
# Arbitrary two-step factorizations of a product grid

Every completely positive factorization on the same virtual space
routes each physical qubit to one of the factors. In particular both
factors again have product grids. Commutation, normalization and
invertibility of the transfer map are all unnecessary.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.LayerCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat
local notation "Bits" => (ι → Fin 2)

/-- Any two CP factors of a map with a grid come from an isometry
that distributes the physical qubits intact. -/
theorem exists_split_encoding {α β : Type*} [Fintype α] [Fintype β]
    (P Q : Matˣ) {z : Fin D → ι → ℂ} (hz : CoversGrid z)
    (K : α → Mat) (H : β → Mat)
    (h : Kraus.mapLM K * Kraus.mapLM H = Kraus.mapLM (gridTensor (P : Mat) (Q : Mat) z)) :
    ∃ (A : Finset ι) (W : Matrix (α × β) Bits ℂ), Wᴴ * W = 1 ∧ Splits W A ∧
      ∀ a b, K a * H b = ∑ c, W (a, b) c • gridTensor (P : Mat) (Q : Mat) z c := by
  let B := gridTensor (P : Mat) (Q : Mat) z
  let R (x : α × β) := K x.1 * H x.2
  have he : Kraus.mapLM R = Kraus.mapLM B := (Kraus.mapLM_comp K H).symm.trans h
  have hc : Fintype.card Bits ≤ Fintype.card (α × β) := by
    have hr := congrArg Channel.choiRank he
    rw [Channel.choiRank_mapLM_eq_finrank_span, Channel.choiRank_mapLM_eq_finrank_span,
      finrank_span_eq_card (linearIndependent_gridTensor P Q hz)] at hr
    exact hr.ge.trans (finrank_range_le_card R)
  obtain ⟨W, hW, hw⟩ := kraus_rectangular_freedom' R B
    (fun X ↦ LinearMap.congr_fun he X) hc
  obtain ⟨A, hs⟩ := exists_splits_of_fitsBond P Q hz hW ⟨K, H, fun a b ↦ hw (a, b)⟩
  exact ⟨A, W, hW, hs, fun a b ↦ hw (a, b)⟩

/-- **All completely positive factorizations on the same bond.** A partition
of the qubits and a single invertible matrix on the cut suffice. The latter
acts with opposite inverses on the two tensors. -/
theorem gridTensor_factors_iff (P Q : Matˣ) {z : Fin D → ι → ℂ} (hz : CoversGrid z)
    (F G : End) :
    IsCPMap F ∧ IsCPMap G ∧ F * G = Kraus.mapLM (gridTensor (P : Mat) (Q : Mat) z) ↔
      ∃ (A : Finset ι) (U : Matˣ),
        F = Kraus.mapLM (gridTensor (P : Mat) (U : Mat) fun x (i : A) ↦ z x i.val) ∧
        G = Kraus.mapLM
          (gridTensor (↑U⁻¹ : Mat) (Q : Mat) fun x (i : ↥Aᶜ) ↦ z x i.val) := by
  constructor
  · rintro ⟨⟨m, K, hK⟩, ⟨n, H, hH⟩, he⟩
    have hk : F = Kraus.mapLM K := LinearMap.ext hK
    have hh : G = Kraus.mapLM H := LinearMap.ext hH
    subst F G
    obtain ⟨A, W, hW, hs, hw⟩ := exists_split_encoding P Q hz K H he
    let L := gridTensor (P : Mat) 1 (fun x (i : A) ↦ z x i.val)
    let R := gridTensor 1 (Q : Mat) (fun x (i : ↥Aᶜ) ↦ z x i.val)
    have hl : IsUnit (∑ c, L c) := by rw [sum_gridTensor, Matrix.mul_one]; exact P.isUnit
    have hr : IsUnit (∑ c, R c) := by rw [sum_gridTensor, Matrix.one_mul]; exact Q.isUnit
    obtain ⟨U, hL, hR⟩ := hs.exists_gauge hW (P := K) (Q := H) L R hl hr
      (fun a b ↦ (hw a b).trans (sum_congr rfl fun c _ ↦
        congrArg (W (a, b) c • ·) (gridTensor_split _ _ _ A c)))
    refine ⟨A, U, hL.trans (congrArg Kraus.mapLM (funext fun x ↦ ?_)),
      hR.trans (congrArg Kraus.mapLM (funext fun y ↦ ?_))⟩
    · simp only [L, gridTensor, Matrix.mul_one]
    · simp only [R, gridTensor, Matrix.one_mul, Matrix.mul_assoc]
  · rintro ⟨A, U, rfl, rfl⟩
    refine ⟨Kraus.isCPMap_mapLM _, Kraus.isCPMap_mapLM _, ?_⟩
    rw [Module.End.mul_eq_comp, Kraus.mapLM_comp, ← Kraus.mapLM_equiv (registers A).symm]
    apply congrArg Kraus.mapLM
    funext c
    rw [gridTensor_split _ _ z A]
    simp only [Equiv.symm_symm, gridTensor, Matrix.mul_assoc, Units.mul_inv_cancel_left,
      Matrix.mul_one, Matrix.one_mul]

/-- Closure under factors, keeping track of the number and labels of
the qubits on each side of the cut. -/
theorem HasProductGrid.factors {F G : End} (h : HasProductGrid ι (F * G))
    (hF : IsCPMap F) (hG : IsCPMap G) :
    ∃ A : Finset ι, HasProductGrid (↥A) F ∧ HasProductGrid (↥Aᶜ) G := by
  obtain ⟨P, Q, z, hz, he⟩ := h
  obtain ⟨A, U, hf, hg⟩ := (gridTensor_factors_iff P Q hz F G).mp ⟨hF, hG, he⟩
  exact ⟨A, ⟨P, U, _, hz.restrict A, hf⟩, ⟨U⁻¹, Q, _, hz.restrict Aᶜ, hg⟩⟩

end MPSTensor.LayerCut
