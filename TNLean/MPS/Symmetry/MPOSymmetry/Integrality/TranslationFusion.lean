/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Translation
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.WeakIntegrality
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Matrix product operator symmetries whose fusion involves lattice translations

A noninvertible symmetry on a chain may close only up to lattice translations, as for the
Kramers–Wannier duality `D² = T (1 + η)`:

`O_a O_b = ∑_c ∑_j T^{s_{ab}^c(j)} O_c` and `O_a† = T^{r_a} O_{a*}`.

The translation `T` is the simplest quantum cellular automaton with a nontrivial index,
`ρ(T) = 1/d`, so all results for fusion up to quantum cellular automata apply. The homogeneity of
the index says that the shifts are determined by the labels: with `ind_a = ½ log_d (λ_a / ρ_a)`,

`s_{ab}^c(j) + ind_c = ind_a + ind_b`

for all channels.

## Main definitions

* `MPOTensor.IsMPOFusionUpToTranslation`.
* `MPOTensor.shiftIndex`.

## Main results

* `MPOTensor.rankDensity_of_mpo_eq_translation`: `ρ(T^k) = d ^ (-k)`.
* `MPOTensor.IsMPOFusionUpToTranslation.exists_isMPOFusionUpToQCA`.
* `MPOTensor.IsMPOFusionUpToTranslation.shift_add_shiftIndex`.
* `MPOTensor.IsMPOFusionUpToTranslation.shift_eq`.
-/

@[expose] public section

open MPTensor MPSTensor

open scoped Matrix

namespace MPOTensor

/-! ### The rank density of a translation -/

section RankDensity

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem rankDensity_le {D : ℕ} (A : MPOTensor d D) (n : ℕ) :
    rankDensity A ≤ ((openOp A n).rank : ℝ) / (d : ℝ) ^ n :=
  ciInf_le (bddBelow_openRank_div A) n

omit [NeZero d] in
theorem isMPUPos_of_mpo_eq_translation {D : ℕ} {S : MPOTensor d D} {k : ℤ}
    (hS : ∀ L, 0 < L → mpo S L = translation d L k) : IsMPUPos S := fun L hL => by
  rw [hS L hL, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    conjTranspose_translation, translation_neg_mul_self]

/-- The translation by one site has rank density `1 / d`, and its inverse has rank density `d`. -/
theorem rankDensity_translationTensor : rankDensity (translationTensor d) = (d : ℝ)⁻¹ ∧
    rankDensity (physicalAdjointTensor (translationTensor d)) = d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have h1 : rankDensity (translationTensor d) ≤ (d : ℝ)⁻¹ := by
    refine (rankDensity_le _ 1).trans ?_
    have h : openOp (translationTensor d) 1 = Matrix.vecMulVec
        (fun x : Fin d × (Fin 1 → Fin d) => if x.2 0 = x.1 then (1 : ℂ) else 0)
        fun y : Fin d × (Fin 1 → Fin d) => if y.2 0 = y.1 then 1 else 0 := by
      ext ⟨a, σ⟩ ⟨b, τ⟩
      simp [openOp, translationTensor, Matrix.vecMulVec_apply, Matrix.single_apply, ← ite_and,
        eq_comm, and_comm]
    have h2 : ((openOp (translationTensor d) 1).rank : ℝ) ≤ 1 := by
      rw [h]; exact_mod_cast Matrix.rank_vecMulVec_le _ _
    rw [pow_one, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hd.le) h2
  have h2 : rankDensity (physicalAdjointTensor (translationTensor d)) ≤ d := by
    refine (rankDensity_le _ 0).trans ?_
    have := Matrix.rank_le_card_width
      (openOp (physicalAdjointTensor (translationTensor d)) 0)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unique, mul_one] at this
    simpa using this
  have h3 := (isMPUPos_of_mpo_eq_translation (S := translationTensor d) fun L hL =>
    mpo_translationTensor hL).rankDensity_mul_eq_one
  have h4 : (d : ℝ)⁻¹ * d = 1 := inv_mul_cancel₀ hd.ne'
  have h5 : 0 < rankDensity (physicalAdjointTensor (translationTensor d)) :=
    (rankDensity_nonneg _).lt_of_ne fun h0 => by rw [← h0, mul_zero] at h3; exact zero_ne_one h3
  constructor
  · refine h1.antisymm (le_of_mul_le_mul_right (h4.le.trans ?_) hd)
    exact h3.symm.le.trans (mul_le_mul_of_nonneg_left h2 (rankDensity_nonneg _))
  · refine h2.antisymm (le_of_mul_le_mul_left (h4.le.trans ?_) (inv_pos.2 hd))
    exact h3.symm.le.trans (mul_le_mul_of_nonneg_right h1 h5.le)

/-- **The index of a translation.** A tensor whose operators are the translations by `k` sites has
rank density `d ^ (-k)`. -/
theorem rankDensity_of_mpo_eq_translation {D : ℕ} {S : MPOTensor d D} {k : ℤ}
    (hS : ∀ L, 0 < L → mpo S L = translation d L k) : rankDensity S = (d : ℝ) ^ (-k) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  induction k using Int.induction_on generalizing D with
  | zero =>
    rw [neg_zero, zpow_zero, ← rankDensity_idTensor (d := d)]
    exact rankDensity_eq_of_forall_mpo_eq fun L hL => by
      rw [hS L hL, translation_zero, mpo_idTensor]
  | succ k ih =>
    obtain ⟨D', S', hS'⟩ := exists_mpo_eq_translation d k
    rw [rankDensity_eq_of_forall_mpo_eq (B := mulTensor S' (translationTensor d)) fun L hL => by
      rw [hS L hL, mpo_mulTensor, hS' L hL, mpo_translationTensor hL, translation_add],
      rankDensity_mulTensor, ih hS', rankDensity_translationTensor.1, neg_add, zpow_add₀ hd,
      zpow_neg_one]
  | pred k ih =>
    obtain ⟨D', S', hS'⟩ := exists_mpo_eq_translation d (-k)
    rw [rankDensity_eq_of_forall_mpo_eq
      (B := mulTensor S' (physicalAdjointTensor (translationTensor d))) fun L hL => by
        rw [hS L hL, mpo_mulTensor, hS' L hL, mpo_physicalAdjointTensor_eq_conjTranspose,
          mpo_translationTensor hL, conjTranspose_translation, sub_eq_add_neg, translation_add],
      rankDensity_mulTensor, ih hS', rankDensity_translationTensor.2, neg_sub, sub_eq_add_neg,
      zpow_add₀ hd, zpow_one, mul_comm]

end RankDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A matrix product operator symmetry with fusion up to lattice translations.** The operators
`O_a` of finitely many admissible tensors with on-site dimension `d` satisfy
`O_a O_b = ∑_c ∑_{j < N_{ab}^c} T^{s_{ab}^c(j)} O_c` and `O_a† = T^{r_a} O_{a*}` at every positive
length, where `N` is a fusion ring with unit `e`, and `O_e = 1`. -/
structure IsMPOFusionUpToTranslation {d : ℕ} {χ : ι → ℕ} (O : ∀ a, MPOTensor d (χ a))
    (N : ι → ι → ι → ℕ) (e : ι) (dual : ι → ι) (s : ∀ a b c, Fin (N a b c) → ℤ) (r : ι → ℤ) :
    Prop where
  /-- the multiplicities form a fusion ring -/
  isFusionRing : IsFusionRing N e dual
  /-- every tensor is admissible -/
  isAdmissible : ∀ a, (O a).IsAdmissible
  /-- `O_e = 1` -/
  mpo_unit : ∀ L, 0 < L → mpo (O e) L = 1
  /-- fusion up to translations -/
  mpo_mul_mpo : ∀ a b L, 0 < L → mpo (O a) L * mpo (O b) L =
    ∑ c, ∑ j, translation d L (s a b c j) * mpo (O c) L
  /-- adjoints up to translations -/
  conjTranspose_mpo : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = translation d L (r a) * mpo (O (dual a)) L

/-- The number of sites `½ log_d (λ / ρ)` by which an operator tensor translates, where `ρ` and `λ`
are the rank densities of the tensor and of its adjoint. It is `k` for the translation by `k`
sites, and it may be fractional. -/
noncomputable def shiftIndex {d D : ℕ} (A : MPOTensor d D) : ℝ :=
  Real.logb d (rankDensity (physicalAdjointTensor A) / rankDensity A) / 2

namespace IsMPOFusionUpToTranslation

variable {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)} {N : ι → ι → ι → ℕ} {e : ι}
  {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

/-- Fusion up to translations is fusion up to quantum cellular automata. -/
theorem exists_isMPOFusionUpToQCA [NeZero d] (h : IsMPOFusionUpToTranslation O N e dual s r) :
    ∃ (χU : ∀ a b c, Fin (N a b c) → ℕ) (U : ∀ a b c j, MPOTensor d (χU a b c j)) (χV : ι → ℕ)
      (V : ∀ a, MPOTensor d (χV a)), IsMPOFusionUpToQCA O N e dual U V ∧
        ∀ a b c j L, 0 < L → mpo (U a b c j) L = translation d L (s a b c j) := by
  choose D S hS using exists_mpo_eq_translation d
  refine ⟨_, fun a b c j => S (s a b c j), _, fun a => S (r a), ?_, fun a b c j => hS _⟩
  exact
    { isFusionRing := h.isFusionRing
      isAdmissible := h.isAdmissible
      isMPUPos_channel := fun _ _ _ _ => isMPUPos_of_mpo_eq_translation (hS _)
      isMPUPos_adjoint := fun _ => isMPUPos_of_mpo_eq_translation (hS _)
      mpo_unit := h.mpo_unit
      mpo_mul_mpo := fun a b L hL => by simp only [h.mpo_mul_mpo a b L hL, hS _ L hL]
      conjTranspose_mpo := fun a L hL => by rw [h.conjTranspose_mpo a L hL, hS _ L hL] }

/-- **Homogeneity of the shifts.** `s_{ab}^c(j) + ind_c = ind_a + ind_b` for all channels. -/
theorem shift_add_shiftIndex (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {a b c : ι} (j : Fin (N a b c)) :
    s a b c j + shiftIndex (O c) = shiftIndex (O a) + shiftIndex (O b) := by
  have : NeZero d := ⟨by lia⟩
  obtain ⟨χU, U, χV, V, hQ, hU⟩ := h.exists_isMPOFusionUpToQCA
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hρ : ∀ a, 0 < rankDensity (O a) := fun a => (hQ.isRegular a).rankDensity_pos
  have hl : ∀ a, 0 < rankDensity (physicalAdjointTensor (O a)) := fun a =>
    (hQ.isRegular a).physicalAdjointTensor.rankDensity_pos
  have key := hQ.index_mul j
  rw [rankDensity_of_mpo_eq_translation (hU a b c j), rankDensity_of_mpo_eq_translation
    (S := physicalAdjointTensor (U a b c j)) (k := -s a b c j) fun L hL => by
      rw [mpo_physicalAdjointTensor_eq_conjTranspose, hU _ _ _ _ L hL, conjTranspose_translation],
    neg_neg] at key
  have hz : ∀ k : ℤ, (0 : ℝ) < (d : ℝ) ^ k := fun k => zpow_pos hd0 k
  have hlog : ∀ k : ℤ, Real.logb d ((d : ℝ) ^ k) = k := fun k => by
    rw [← Real.rpow_intCast, Real.logb_rpow hd0 hd1.ne']
  have h1 := congrArg (Real.logb d) key
  rw [Real.logb_mul (mul_pos (hz _) (hρ c)).ne' (mul_pos (hl a) (hl b)).ne',
    Real.logb_mul (hz _).ne' (hρ c).ne', Real.logb_mul (hl a).ne' (hl b).ne',
    Real.logb_mul (mul_pos (hz _) (hl c)).ne' (mul_pos (hρ a) (hρ b)).ne',
    Real.logb_mul (hz _).ne' (hl c).ne', Real.logb_mul (hρ a).ne' (hρ b).ne', hlog, hlog] at h1
  push_cast at h1
  simp only [shiftIndex, Real.logb_div (hl _).ne' (hρ _).ne']
  linarith

/-- All channels from `(a, b)` to `c` are translated by the same number of sites. -/
theorem shift_eq (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d) {a b c : ι}
    (j j' : Fin (N a b c)) : s a b c j = s a b c j' := by
  have h1 := h.shift_add_shiftIndex hd j
  have h2 := h.shift_add_shiftIndex hd j'
  exact_mod_cast (add_right_cancel (h1.trans h2.symm) : (s a b c j : ℝ) = s a b c j')

end IsMPOFusionUpToTranslation

end MPOTensor
