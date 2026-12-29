/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausCPTP
public import QICLean.Channel.KrausMap.KrausRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Choi rank on disjoint input corners

The Choi ranks of two completely positive maps add when the maps act
on complementary input corners. Applying one output filter to either
summand cannot increase its rank. Together these facts let us treat
recurrent and transient inputs separately in the converse of
arXiv:1708.00029, Theorem 4.1, lines 812--818.
-/

@[expose] public section

open Matrix Module Submodule

namespace MPSTensor

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

variable {A B : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- Coordinate isometries onto two complementary corners. -/
theorem exists_orthogonal_embeddings {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} (hd : Fintype.card α + n = D) :
    ∃ (U : Matrix (Fin D) α ℂ) (J : Matrix (Fin D) (Fin n) ℂ),
      Uᴴ * U = 1 ∧ Jᴴ * J = 1 ∧ Jᴴ * U = 0 ∧ U * Uᴴ + J * Jᴴ = 1 := by
  let e : α ⊕ Fin n ≃ Fin D := by
    refine Fintype.equivOfCardEq ?_
    simpa only [Fintype.card_sum, Fintype.card_fin] using hd
  let I : Mat := 1
  let U := Matrix.of fun i (a : α) ↦ I i (e (.inl a))
  let J := Matrix.of fun i (b : Fin n) ↦ I i (e (.inr b))
  have h : Iᴴ * I = 1 := by simp [I]
  refine ⟨U, J, ?_, ?_, ?_, ?_⟩
  · ext a b
    change (Iᴴ * I) (e (.inl a)) (e (.inl b)) = _
    simp [h, Matrix.one_apply]
  · ext a b
    change (Iᴴ * I) (e (.inr a)) (e (.inr b)) = _
    simp [h, Matrix.one_apply]
  · ext a b
    change (Iᴴ * I) (e (.inr a)) (e (.inl b)) = _
    simp [h]
  · have h' : I * Iᴴ = 1 := by simp [I]
    ext i j
    conv_rhs => rw [← h', Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl

/-- Complete the columns of a prescribed isometry by an orthogonal isometry. -/
theorem exists_orthogonal_complement {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} {W : Matrix (Fin D) α ℂ} (hw : Wᴴ * W = 1) (hd : Fintype.card α + n = D) :
    ∃ J : Matrix (Fin D) (Fin n) ℂ, Jᴴ * J = 1 ∧ Jᴴ * W = 0 ∧ W * Wᴴ + J * Jᴴ = 1 := by
  obtain ⟨U, J, hu, hj, ho, hs⟩ := exists_orthogonal_embeddings hd
  obtain ⟨V, hv⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq W U (hw.trans hu.symm)
  have hv₁ : V.valᴴ * V.val = 1 := V.property.1
  have hv₂ : V.val * V.valᴴ = 1 := V.property.2
  refine ⟨V.val * J, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.valᴴ, hv₁, Matrix.one_mul, hj]
  · rw [hv, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.valᴴ, hv₁,
      Matrix.one_mul, ho]
  · rw [hv, conjTranspose_mul, conjTranspose_mul]
    conv_rhs =>
      rw [← hv₂]
      lhs
      rw [← Matrix.mul_one V.val, ← hs]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Applying one rectangular filter to each side of a completely positive
map cannot increase its Choi rank. -/
theorem choiRank_sandwich_le {a b c e : ℕ}
    {F : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
    (hF : IsCPMap F) (L : Matrix (Fin e) (Fin b) ℂ) (J : Matrix (Fin a) (Fin c) ℂ) :
    Channel.choiRank ((singleKrausMap L).comp (F.comp (singleKrausMap J))) ≤
      Channel.choiRank F := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  refine Channel.choiRank_le_of_hasKrausCard ⟨fun i ↦ L * K i * J, fun Y ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply, singleKrausMap_apply,
    hK]
  simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Choi rank is subadditive for sums of completely positive maps. -/
theorem choiRank_add_le (hA : IsCPMap A) (hB : IsCPMap B) :
    Channel.choiRank (A + B) ≤ Channel.choiRank A + Channel.choiRank B := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hA
  obtain ⟨J, hJ⟩ := Channel.hasKrausCard_choiRank_of_cp hB
  refine Channel.choiRank_le_of_hasKrausCard ⟨Fin.append K J, fun Y ↦ ?_⟩
  rw [LinearMap.add_apply, hK Y, hJ Y, Fin.sum_univ_add]
  simp

private theorem disjoint_span_right_mul {ι η : Type*} (K : ι → Mat) (J : η → Mat)
    {R : Mat} (hR : R * R = R) :
    Disjoint (span ℂ (Set.range fun i ↦ K i * R))
      (span ℂ (Set.range fun j ↦ J j * (1 - R))) := by
  rw [Submodule.disjoint_def]
  intro X hx hy
  have hx' : X * R = X := by
    clear hy
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      rw [Matrix.mul_assoc, hR]
    | zero => exact Matrix.zero_mul _
    | add _ _ _ _ ha hb => rw [Matrix.add_mul, ha, hb]
    | smul _ _ _ ha => rw [Matrix.smul_mul, ha]
  have hy' : X * R = 0 := by
    clear hx hx'
    induction hy using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, rfl⟩ := h
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hR, sub_self, Matrix.mul_zero]
    | zero => exact Matrix.zero_mul _
    | add _ _ _ _ ha hb => rw [Matrix.add_mul, ha, hb, add_zero]
    | smul _ _ _ ha => rw [Matrix.smul_mul, ha, smul_zero]
  exact hx'.symm.trans hy'

private theorem choiRank_add_of_disjoint_span {ι η : Type*} [Fintype ι] [Fintype η]
    (K : ι → Mat) (J : η → Mat)
    (hd : Disjoint (span ℂ (Set.range K)) (span ℂ (Set.range J))) :
    Channel.choiRank (Kraus.mapLM K + Kraus.mapLM J) =
      Channel.choiRank (Kraus.mapLM K) + Channel.choiRank (Kraus.mapLM J) := by
  have hr : Set.range (Sum.elim K J) = Set.range K ∪ Set.range J := by
    ext X
    simp only [Set.mem_range, Set.mem_union, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have hsum : Kraus.mapLM K + Kraus.mapLM J = Kraus.mapLM (Sum.elim K J) := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.add_apply, Kraus.mapLM_apply, Kraus.map_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
  rw [hsum, Channel.choiRank_mapLM_eq_finrank_span, hr, span_union,
    Channel.choiRank_mapLM_eq_finrank_span, Channel.choiRank_mapLM_eq_finrank_span,
    ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

/-- The Choi ranks from complementary input corners add exactly. In fact
idempotence of the splitting matrix suffices. -/
theorem choiRank_add_complementary_inputs (hA : IsCPMap A) (hB : IsCPMap B)
    {R : Mat} (hR : R * R = R) :
    Channel.choiRank (A * singleKrausMap R + B * singleKrausMap (1 - R)) =
      Channel.choiRank (A * singleKrausMap R) +
      Channel.choiRank (B * singleKrausMap (1 - R)) := by
  obtain ⟨r, K, hK⟩ := hA
  obtain ⟨s, J, hJ⟩ := hB
  have ha : A * singleKrausMap R = Kraus.mapLM (fun i : Fin r ↦ K i * R) := by
    apply LinearMap.ext
    intro Y
    simp only [mul_apply_eq_comp, singleKrausMap_apply, hK, Kraus.mapLM_apply,
      Kraus.map_apply, conjTranspose_mul, Matrix.mul_assoc]
  have hb : B * singleKrausMap (1 - R) = Kraus.mapLM (fun i : Fin s ↦ J i * (1 - R)) := by
    apply LinearMap.ext
    intro Y
    simp only [mul_apply_eq_comp, singleKrausMap_apply, hJ, Kraus.mapLM_apply,
      Kraus.map_apply, conjTranspose_mul, Matrix.mul_assoc]
  rw [ha, hb]
  exact choiRank_add_of_disjoint_span _ _ (disjoint_span_right_mul K J hR)

end MPSTensor
