/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import QICLean.Kraus.ChoiRankSpan
import QICLean.Kraus.IrreducibleAction
import QICLean.Kraus.WordSpan
import TNLean.MPS.CanonicalForm.NormalBlocks.FaithfulStationaryClosure
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureDecomposition
import TNLean.MPS.FundamentalTheorem.Periodic.IrreducibleFormII
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.QutritRootRank
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import TNLean.MPS.Tensor.DirectSum.BlockAssembly

/-!
# Faithful block-lifting root-rank bounds, multi-block qutrit Theorem 4.1, and reducible `D = 4`

Extends `QutritRootRank` to arbitrary faithful block-decomposed channels for de las
Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. **Faithful complete reducibility (arbitrary `D`):** Averaging a positive-definite fixed point
   of `F ^ p` (`p > 0`) gives one of `F`, yielding a unitary block-diagonalization into
   irreducible trace-preserving blocks.
2. **General block-lifting root-rank theorem (arbitrary `D`):** If `S ⊆ ∏_j M_{d_j}(ℂ)` has
   nonzero irreducible block projections, `0 < d_j ≤ 3`, and at most one block of dimension `3`,
   then `dim S ≤ dim S^2`, `S^2` contains a unit, and `dim S ≤ dim S^p` for all `p > 0` (with a
   unit already in `S` when all `d_j ≤ 2`).
3. **Multi-block `D = 3` Theorem 4.1 equivalence and reducible faithful `D = 4` roots:** Proves
   `choiRank F ≤ choiRank (F ^ p)` for every faithful qutrit channel (or channel with a faithful
   power), the unconditional equivalence `IsPDivisibleChannel ↔ IsPRefinable` for unit-weight
   periodic and irreducible-form-II block sums of total bond dimension `3`, and
   `choiRank F ≤ choiRank (F ^ p)` for all reducible faithful `D = 4` channels.

**Scope restriction (block-dimension bound and remaining singular nonunital frontier):**
Covers all faithful block-decomposed channels with at most one block of dimension three and all
other blocks of dimension at most two, closing all faithful qutrit targets (`D = 3`) and all
reducible faithful `D = 4` roots. Irreducible singular nonunital roots at `D ≥ 4` and multi-block
targets with at least two blocks of dimension three (or a block of dimension `≥ 4`) remain open;
see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open MPTensor
open scoped Matrix BigOperators Pointwise ComplexOrder

/-! ## Section 1: Faithful channel complete reducibility -/

section FaithfulCompleteReducibility

namespace Channel

/-- Averaging a positive-definite fixed point of `F ^ p` (`p > 0`) over `0, …, p - 1` produces a
positive-definite fixed point of `F`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_posDef_fixedPoint_of_pow {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsPositiveMap F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ, σ.PosDef ∧ F σ = σ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hPowPSD : ∀ k : ℕ, ((F ^ k) ρ).PosSemidef := fun k =>
    Nat.rec (by simpa using hρ.posSemidef)
      (fun _ ih => by rw [pow_succ', Module.End.mul_apply]; exact hF _ ih) k
  refine ⟨∑ k ∈ Finset.range (n + 1), (F ^ k) ρ, ?_, ?_⟩
  · rw [Finset.sum_range_succ', pow_zero, Module.End.one_apply, add_comm]
    exact hρ.add_posSemidef <| Finset.sum_induction (fun k => (F ^ (k + 1)) ρ) (·.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun k _ => hPowPSD (k + 1))
  · rw [map_sum]
    simp_rw [show ∀ k, F ((F ^ k) ρ) = (F ^ (k + 1)) ρ from fun _ => by
      rw [pow_succ', Module.End.mul_apply]]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hFix, pow_zero, Module.End.one_apply]

end Channel

namespace MPSTensor

/-- **Faithful channel complete reducibility.** Every left-canonical tensor with a
positive-definite fixed point admits an orthogonal resolution of the identity by isometries `V k`
and a unitary `U` block-diagonalizing every letter into irreducible left-canonical blocks of
positive dimensions summing to `D`. Source context: Wolf Proposition 6.11 and Theorem 6.13;
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_posDef_fixedPoint
    {α : Type*} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap A ρ = ρ) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
      (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
      (U : Matrix (Fin D) (Fin (∑ k, dim k)) ℂ),
      (∀ k, 0 < dim k) ∧ (∑ k, dim k = D) ∧
      (∀ k, Kraus.IsIrreducibleFamily (blocks k)) ∧ (∀ k, IsLeftCanonical (blocks k)) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧ (∑ k, V k * (V k)ᴴ = 1) ∧
      (∀ k l, k ≠ l → (V k)ᴴ * V l = 0) ∧ (∀ k i, A i * V k = V k * blocks k i) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ k, U * blockInclusion dim k = V k) ∧
      (∀ i, A i = U * toTensorFromBlocks (fun _ => 1) blocks i * Uᴴ) := by
  classical
  obtain ⟨r, dim, blocks, V, hpos, hiso, hsum, horth, hint, _, _, hirr, _⟩ :=
    exists_irreducible_blockDecomp_with_isometry_of_hasInvariantProjectorClosure A
      (hasInvariantProjectorClosure_of_leftCanonical_of_posDef_fixedPoint A hA hρ
        (by simpa [Kraus.transferMap_apply] using hFix))
  have hDimEq : ∑ k : Fin r, dim k = D := by
    have htr : ((∑ k : Fin r, dim k : ℕ) : ℂ) = (D : ℂ) := by
      calc ((∑ k : Fin r, dim k : ℕ) : ℂ)
          = ∑ k : Fin r, (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ).trace := by
              push_cast; exact Finset.sum_congr rfl fun k _ => by simp [Matrix.trace_one]
        _ = ∑ k : Fin r, ((V k)ᴴ * V k).trace := by simp_rw [hiso]
        _ = (∑ k : Fin r, V k * (V k)ᴴ).trace := by
              rw [Matrix.trace_sum]
              exact Finset.sum_congr rfl fun k _ => Matrix.trace_mul_comm _ _
        _ = (D : ℂ) := by rw [hsum]; simp [Matrix.trace_one]
    exact_mod_cast htr
  have hTP (k : Fin r) : IsLeftCanonical (blocks k) := by
    change ∑ i : α, (blocks k i)ᴴ * blocks k i = 1
    have hterm (i : α) : (blocks k i)ᴴ * blocks k i = (V k)ᴴ * ((A i)ᴴ * A i) * V k := by
      have h := congrArg (fun M => Mᴴ * M) (hint k i)
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (V k)ᴴ (V k) (blocks k i), hiso k, Matrix.one_mul] at h
      simpa only [Matrix.mul_assoc] using h.symm
    simp_rw [hterm]; rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA, Matrix.mul_one, hiso k]
  obtain ⟨U, hUU, hU'U, hinc, hconj⟩ :=
    exists_unitary_toTensorFromBlocks_of_resolution A blocks V hsum hDimEq hint
  exact ⟨r, dim, blocks, V, U, hpos, hDimEq, hirr, hTP, hiso, hsum, horth, hint,
    hUU, hU'U, hinc, hconj⟩

/-- Faithful complete reducibility from a positive-definite fixed point of
`(Kraus.transferMap A) ^ p`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
    {α : Type*} [Fintype α] {D p : ℕ} (A : MPTensor α (Fin D)) (hA : IsLeftCanonical A)
    (hp : 0 < p) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : ((Kraus.transferMap A) ^ p) ρ = ρ) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
      (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
      (U : Matrix (Fin D) (Fin (∑ k, dim k)) ℂ),
      (∀ k, 0 < dim k) ∧ (∑ k, dim k = D) ∧
      (∀ k, Kraus.IsIrreducibleFamily (blocks k)) ∧ (∀ k, IsLeftCanonical (blocks k)) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧ (∑ k, V k * (V k)ᴴ = 1) ∧
      (∀ k l, k ≠ l → (V k)ᴴ * V l = 0) ∧ (∀ k i, A i * V k = V k * blocks k i) ∧
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ k, U * blockInclusion dim k = V k) ∧
      (∀ i, A i = U * toTensorFromBlocks (fun _ => 1) blocks i * Uᴴ) :=
  let ⟨_, hσ, hσFix⟩ := Channel.exists_posDef_fixedPoint_of_pow
    (Kraus.transferMap_isCPMap A).isPositiveMap hp hρ hFix
  exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_posDef_fixedPoint A hA hσ hσFix

end MPSTensor

end FaithfulCompleteReducibility

/-! ## Section 2: General block-lifting root-rank theorem -/

section BlockLiftingRootRank

namespace Matrix

private theorem finrank_le_pow_of_unit_mem_pow_alg {R : Type*} [Ring R] [Algebra ℂ R]
    [FiniteDimensional ℂ R] {S : Submodule ℂ R} {k m : ℕ} (hm : m ≠ 0) {X : R} (hX : X ∈ S ^ k)
    (hUnit : IsUnit X) :
    Module.finrank ℂ (S ^ m : Submodule ℂ R) ≤
      Module.finrank ℂ (S ^ (k + m) : Submodule ℂ R) :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ X)
    (fun _ _ h => hUnit.mul_right_injective (by simpa only [LinearMap.mulLeft_apply] using h))
    (S ^ m)).finrank_eq.le.trans <| Submodule.finrank_mono <| by
      rintro _ ⟨Y, hY, rfl⟩; rw [Submodule.pow_add S hm]; exact Submodule.mul_mem_mul hX hY

private theorem finrank_le_pow_of_sq_le_and_unit_alg {R : Type*} [Ring R] [Algebra ℂ R]
    [FiniteDimensional ℂ R] {S : Submodule ℂ R}
    (h2 : Module.finrank ℂ S ≤ Module.finrank ℂ (S * S : Submodule ℂ R))
    {G : R} (hG : G ∈ S * S) (hUnit : IsUnit G) {p : ℕ} (hp : 0 < p) :
    Module.finrank ℂ S ≤ Module.finrank ℂ (S ^ p : Submodule ℂ R) := by
  have hSq : S ^ 2 = S * S := by rw [Submodule.pow_succ, Submodule.pow_one]
  have hPow2 (m : ℕ) : (S ^ 2) ^ m = S ^ (2 * m) := Nat.rec (by simp) (fun m ih => by
    rw [Submodule.pow_succ, ih, show 2 * (m + 1) = 2 * m + 2 by omega,
      Submodule.pow_add S (by norm_num)]) m
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h := finrank_le_pow_of_unit_mem_pow_alg (S := S) (k := 2 * m) (m := 2) (by norm_num)
      (hPow2 m ▸ Submodule.pow_mem_pow _ (hSq ▸ hG) m) (hUnit.pow m)
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, hSq] at h; exact h2.trans h
  · have h := finrank_le_pow_of_unit_mem_pow_alg (S := S) (k := 2 * k) (m := 1) one_ne_zero
      (hPow2 k ▸ Submodule.pow_mem_pow _ (hSq ▸ hG) k) (hUnit.pow k)
    rwa [Submodule.pow_one] at h

private theorem map_mul_algHom {R T : Type*} [Ring R] [Algebra ℂ R] [Ring T] [Algebra ℂ T]
    (f : R →ₐ[ℂ] T) (S U : Submodule ℂ R) :
    (S * U).map f.toLinearMap = S.map f.toLinearMap * U.map f.toLinearMap := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr <| Submodule.mul_le.mpr fun a ha b hb =>
    Submodule.mem_comap.mpr <| by
      change f (a * b) ∈ _; rw [map_mul]
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)) ?_
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a * b, Submodule.mul_mem_mul ha hb, map_mul f a b⟩

private theorem map_pow_algHom {R T : Type*} [Ring R] [Algebra ℂ R] [Ring T] [Algebra ℂ T]
    (f : R →ₐ[ℂ] T) (S : Submodule ℂ R) :
    ∀ p : ℕ, (S ^ p).map f.toLinearMap = (S.map f.toLinearMap) ^ p
  | 0 => by
      rw [Submodule.pow_zero, Submodule.pow_zero, Submodule.one_eq_span, Submodule.one_eq_span,
        Submodule.map_span, Set.image_singleton]; simp
  | p + 1 => by
      rw [Submodule.pow_succ, Submodule.pow_succ, map_mul_algHom, map_pow_algHom f S p]

/-- Every nonzero irreducible complex matrix subspace of dimension `1` or `2` contains an
invertible matrix. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_of_irreducible_le_two {n : ℕ} (hn1 : 0 < n) (hn2 : n ≤ 2)
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (hNeBot : S ≠ ⊥)
    (hIrr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ M ∈ S, IsUnit M := by
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · obtain ⟨M, hMS, hMne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeBot
    refine ⟨M, hMS, (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    rw [Matrix.det_fin_one]; intro h0; apply hMne; ext i j; fin_cases i; fin_cases j; exact h0
  · by_contra! hNoUnit
    have hDet (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ S) : M.det = 0 := by
      have h := hNoUnit M hM
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
    have hDep {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 0) {u : Fin 2 → ℂ} (v : Fin 2 → ℂ)
        (hu : M *ᵥ u ≠ 0) : ∃ d : ℂ, M *ᵥ v = d • (M *ᵥ u) := by
      have hcross : (M *ᵥ u) 0 * (M *ᵥ v) 1 - (M *ᵥ u) 1 * (M *ᵥ v) 0 = 0 := by
        rw [Matrix.det_fin_two] at hM
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination (u 0 * v 1 - u 1 * v 0) * hM
      by_cases h0 : (M *ᵥ u) 0 ≠ 0
      · refine ⟨(M *ᵥ v) 0 / (M *ᵥ u) 0, ?_⟩; ext i; fin_cases i
        · change (M *ᵥ v) 0 = (M *ᵥ v) 0 / (M *ᵥ u) 0 * (M *ᵥ u) 0
          rw [div_mul_cancel₀ _ h0]
        · change (M *ᵥ v) 1 = (M *ᵥ v) 0 / (M *ᵥ u) 0 * (M *ᵥ u) 1
          exact mul_left_cancel₀ h0 (by
            rw [← mul_assoc, mul_div_cancel₀ _ h0]; linear_combination hcross)
      · push Not at h0
        have h1 : (M *ᵥ u) 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> assumption)
        refine ⟨(M *ᵥ v) 1 / (M *ᵥ u) 1, ?_⟩; ext i; fin_cases i
        · change (M *ᵥ v) 0 = (M *ᵥ v) 1 / (M *ᵥ u) 1 * (M *ᵥ u) 0
          rw [h0, mul_zero]; rw [h0, zero_mul, zero_sub, neg_eq_zero] at hcross
          exact (mul_eq_zero.mp hcross).resolve_left h1
        · change (M *ᵥ v) 1 = (M *ᵥ v) 1 / (M *ᵥ u) 1 * (M *ᵥ u) 1
          rw [div_mul_cancel₀ _ h1]
    obtain ⟨A, hAS, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeBot
    obtain ⟨w, haw⟩ : ∃ w : Fin 2 → ℂ, A *ᵥ w ≠ 0 := by_contra fun h => hAne <| by
      push Not at h; ext i j
      simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
    obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDet A hAS)
    set a : Fin 2 → ℂ := A *ᵥ w
    have hEither (B : Matrix (Fin 2) (Fin 2) ℂ) (hBS : B ∈ S) :
        B *ᵥ x = 0 ∨ (B *ᵥ x ∈ ℂ ∙ a ∧ B *ᵥ w ∈ ℂ ∙ a) := by
      by_cases hBx : B *ᵥ x = 0
      · exact Or.inl hBx
      · right
        obtain ⟨d, hd⟩ := hDep (hDet B hBS) w hBx
        have hABx : (A + B) *ᵥ x = B *ᵥ x := by rw [Matrix.add_mulVec, hAx, zero_add]
        obtain ⟨t, ht⟩ := hDep (hDet (A + B) (S.add_mem hAS hBS)) w (hABx ▸ hBx)
        rw [hABx, Matrix.add_mulVec, hd] at ht
        have ha : a = (t - d) • (B *ᵥ x) := by rw [sub_smul]; exact eq_sub_of_add_eq ht
        have htd : t - d ≠ 0 := fun h0 => haw (by rw [ha, h0, zero_smul])
        have hBxa : B *ᵥ x = (t - d)⁻¹ • a := by rw [ha, smul_smul, inv_mul_cancel₀ htd, one_smul]
        exact ⟨Submodule.mem_span_singleton.mpr ⟨(t - d)⁻¹, hBxa.symm⟩,
          Submodule.mem_span_singleton.mpr ⟨d * (t - d)⁻¹, by rw [hd, hBxa, smul_smul]⟩⟩
    by_cases hAllK : ∀ B ∈ S, B *ᵥ x = 0
    · have h1 : Module.finrank ℂ (ℂ ∙ x) = 1 := finrank_span_singleton hx0
      rcases hIrr (ℂ ∙ x) (fun B hBS v hv => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [Matrix.mulVec_smul, hAllK B hBS, smul_zero]; exact Submodule.zero_mem _) with h | h <;>
        (rw [h] at h1; simp [finrank_bot, finrank_top] at h1)
    · push Not at hAllK; obtain ⟨B₀, hB₀S, hB₀x⟩ := hAllK
      have hB₀R := (hEither B₀ hB₀S).resolve_left hB₀x
      have hAllR (C : Matrix (Fin 2) (Fin 2) ℂ) (hCS : C ∈ S) :
          C *ᵥ x ∈ ℂ ∙ a ∧ C *ᵥ w ∈ ℂ ∙ a := by
        rcases hEither C hCS with hCx | hCR
        · have hSum := (hEither (B₀ + C) (S.add_mem hB₀S hCS)).resolve_left
            (by rw [Matrix.add_mulVec, hCx, add_zero]; exact hB₀x)
          exact ⟨hCx ▸ Submodule.zero_mem _, by
            rw [show C *ᵥ w = (B₀ + C) *ᵥ w - B₀ *ᵥ w by simp [Matrix.add_mulVec]]
            exact Submodule.sub_mem _ hSum.2 hB₀R.2⟩
        · exact hCR
      have hxwLi : LinearIndependent ℂ ![x, w] := Fintype.linearIndependent_iff.mpr fun c hc => by
        have hsum : c 0 • x + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
        have hca : c 1 • a = 0 := by
          have := congrArg (A *ᵥ ·) hsum
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAx, smul_zero, zero_add,
            Matrix.mulVec_zero] at this
          exact this
        have h1 : c 1 = 0 := (smul_eq_zero.mp hca).resolve_right haw
        have h0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [h1] using hsum)).resolve_right hx0
        intro i; fin_cases i <;> assumption
      have hSpanTop : Submodule.span ℂ {x, w} = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [show ({x, w} : Set (Fin 2 → ℂ)) = Set.range ![x, w] by
          ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
            Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm],
          finrank_span_eq_card hxwLi, Fintype.card_fin, Module.finrank_fin_fun])
      have h1 : Module.finrank ℂ (ℂ ∙ a) = 1 := finrank_span_singleton haw
      rcases hIrr (ℂ ∙ a) (fun C hCS v _ => by
        have hv : v ∈ Submodule.span ℂ {x, w} := hSpanTop ▸ Submodule.mem_top
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by
          rw [Matrix.mulVec_add]; exact Submodule.add_mem _ h₁ h₂) (fun c _ _ h₁ => by
          rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c h₁) hv
        rintro u (rfl | rfl); exacts [(hAllR C hCS).1, (hAllR C hCS).2]) with h | h <;>
        (rw [h] at h1; simp [finrank_bot, finrank_top] at h1)

/-- **Simultaneous block invertibility by univariate polynomial nonvanishing over `ℂ`.**
If `S ⊆ ∏_j M_{d_j}(ℂ)` contains, for each `j ∈ I`, an element invertible in block `j`, then `S`
contains an element simultaneously invertible on all `j ∈ I`. Source context: arXiv:1708.00029,
Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_mem_forall_isUnit_pi {r : ℕ} {dim : Fin r → ℕ}
    (S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ))
    (I : Finset (Fin r)) (hEach : ∀ j ∈ I, ∃ A ∈ S, IsUnit (A j)) :
    ∃ M ∈ S, ∀ j ∈ I, IsUnit (M j) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, S.zero_mem, fun j hj => (Finset.notMem_empty j hj).elim⟩
  | @insert k s _ ih =>
      obtain ⟨A, hAS, hAs⟩ := ih fun j hj => hEach j (Finset.mem_insert_of_mem hj)
      obtain ⟨B, hBS, hBk⟩ := hEach k (Finset.mem_insert_self k s)
      let Q (j : Fin r) : Matrix (Fin (dim j)) (Fin (dim j)) (Polynomial ℂ) := Matrix.of fun a b =>
        Polynomial.C (A j a b) * (1 - Polynomial.X) + Polynomial.C (B j a b) * Polynomial.X
      have hQeval (j : Fin r) (t : ℂ) : (Q j).det.eval t = ((1 - t) • A j + t • B j).det := by
        have hmap := RingHom.map_det (Polynomial.evalRingHom t) (Q j)
        change (Q j).det.eval t = ((Q j).map (Polynomial.evalRingHom t)).det at hmap
        rw [hmap]; congr 1; ext a b
        simp only [Q, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hQne (j : Fin r) (hj : j ∈ insert k s) : (Q j).det ≠ 0 := by
        intro h0; rcases Finset.mem_insert.mp hj with rfl | hjs
        · have h1 := hQeval j 1
          rw [h0, Polynomial.eval_zero, sub_self, zero_smul, zero_add, one_smul] at h1
          exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hBk)) h1.symm
        · have h1 := hQeval j 0
          rw [h0, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero] at h1
          exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hAs j hjs))) h1.symm
      let P : Polynomial ℂ := ∏ j ∈ insert k s, (Q j).det
      have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hQne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
      have hPt : P.eval t ≠ 0 := fun h0 => ht (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hPne).mpr h0))
      refine ⟨(1 - t) • A + t • B, S.add_mem (S.smul_mem _ hAS) (S.smul_mem _ hBS), fun j hj => ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hprod : (∏ i ∈ insert k s, (Q i).det.eval t) ≠ 0 := by
        simpa [P, Polynomial.eval_prod] using hPt
      simp only [Pi.add_apply, Pi.smul_apply, ← hQeval j t]
      exact Finset.prod_ne_zero_iff.mp hprod j hj

/-- **Block-lifting word-span bound for blocks of dimension at most two.**
If `S ⊆ ∏_j M_{d_j}(ℂ)` has nonzero irreducible block projections and every `d_j ∈ {1, 2}`, then
`S` contains a unit and `dim S ≤ dim S^p` for every `p > 0`. Source context: arXiv:1708.00029,
Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_pow_pi_of_irreducible_le_two {r : ℕ} {dim : Fin r → ℕ}
    (hpos : ∀ j, 0 < dim j) (hle2 : ∀ j, dim j ≤ 2)
    (S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ))
    (hNeBot : ∀ j, S.map (Pi.evalAlgHom ℂ _ j).toLinearMap ≠ ⊥)
    (hIrr : ∀ j (W : Submodule ℂ (Fin (dim j) → ℂ)),
      (∀ M ∈ S.map (Pi.evalAlgHom ℂ _ j).toLinearMap, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    (∃ M ∈ S, IsUnit M) ∧ ∀ {p : ℕ}, 0 < p →
      Module.finrank ℂ S ≤ Module.finrank ℂ
        (S ^ p : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) := by
  obtain ⟨M, hMS, hMu⟩ := exists_mem_forall_isUnit_pi S Finset.univ fun j _ => by
    obtain ⟨B, ⟨A, hAS, rfl⟩, hBu⟩ :=
      exists_isUnit_mem_of_irreducible_le_two (hpos j) (hle2 j) _ (hNeBot j) (hIrr j)
    exact ⟨A, hAS, hBu⟩
  have hMunit : IsUnit M := Pi.isUnit_iff.mpr fun j => hMu j (Finset.mem_univ j)
  refine ⟨⟨M, hMS, hMunit⟩, fun {p} hp => ?_⟩
  have h := finrank_le_pow_of_unit_mem_pow_alg (S := S) (k := p - 1) (m := 1) one_ne_zero
    (Submodule.pow_mem_pow S hMS (p - 1)) (hMunit.pow (p - 1))
  rwa [Submodule.pow_one, Nat.sub_add_cancel hp] at h

private theorem exists_isUnit_mem_sq_and_finrank_le_sq_of_dim_eq_three {n : ℕ} (hn : n = 3)
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin n → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank ℂ S ≤ Module.finrank ℂ (S * S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) ∧
      ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)), IsUnit G := by
  subst hn; exact exists_isUnit_mem_sq_and_finrank_le_sq_of_irreducible_fin_three S hIrr

/-- **General block-lifting root-rank theorem (at most one block of dimension three).**
Let `S ⊆ ∏_j M_{d_j}(ℂ)` have nonzero irreducible block projections, with every `0 < d_j ≤ 3` and
at most one block of dimension `3`. Then `dim S ≤ dim (S * S)`, `S * S` contains an invertible
element, and `dim S ≤ dim (S ^ p)` for every `p > 0`. Source context: arXiv:1708.00029,
Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_pow_pi_of_irreducible_at_most_one_three {r : ℕ} {dim : Fin r → ℕ}
    (hpos : ∀ j, 0 < dim j) (hle3 : ∀ j, dim j ≤ 3)
    (hUnique3 : ∀ j k, dim j = 3 → dim k = 3 → j = k)
    (S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ))
    (hNeBot : ∀ j, S.map (Pi.evalAlgHom ℂ _ j).toLinearMap ≠ ⊥)
    (hIrr : ∀ j (W : Submodule ℂ (Fin (dim j) → ℂ)),
      (∀ M ∈ S.map (Pi.evalAlgHom ℂ _ j).toLinearMap, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank ℂ S ≤ Module.finrank ℂ
        (S * S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) ∧
      (∃ G ∈ (S * S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)),
        IsUnit G) ∧
      ∀ {p : ℕ}, 0 < p → Module.finrank ℂ S ≤ Module.finrank ℂ
        (S ^ p : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) := by
  classical
  by_cases hHas3 : ∃ j₀ : Fin r, dim j₀ = 3
  · obtain ⟨j₀, hj₀⟩ := hHas3
    have hOther : ∀ j : Fin r, j ≠ j₀ → dim j ≤ 2 := fun j hj => by
      have := hle3 j; have : dim j ≠ 3 := fun h3 => hj (hUnique3 j j₀ h3 hj₀); omega
    obtain ⟨M, hMS, hMunit⟩ := exists_mem_forall_isUnit_pi S (Finset.univ.erase j₀) fun j hj => by
      obtain ⟨B, ⟨A, hAS, rfl⟩, hBu⟩ := exists_isUnit_mem_of_irreducible_le_two (hpos j)
        (hOther j (Finset.mem_erase.mp hj).1) _ (hNeBot j) (hIrr j)
      exact ⟨A, hAS, hBu⟩
    let π₀ := Pi.evalAlgHom ℂ (fun j : Fin r => Matrix (Fin (dim j)) (Fin (dim j)) ℂ) j₀
    let S₀ := S.map π₀.toLinearMap
    obtain ⟨hDim0, G₀, hG₀, hG₀u⟩ :=
      exists_isUnit_mem_sq_and_finrank_le_sq_of_dim_eq_three hj₀ S₀ (hIrr j₀)
    have hSqMap : (S * S).map π₀.toLinearMap = S₀ * S₀ := map_mul_algHom π₀ S S
    let f₁ := π₀.toLinearMap.comp S.subtype; let f₂ := π₀.toLinearMap.comp (S * S).subtype
    have hr₁ : LinearMap.range f₁ = S₀ := by ext X; simp [f₁, S₀, Submodule.mem_map]
    have hr₂ : LinearMap.range f₂ = S₀ * S₀ := by
      rw [← hSqMap]; ext X; simp [f₂, Submodule.mem_map]
    let μ : LinearMap.ker f₁ →ₗ[ℂ] LinearMap.ker f₂ :=
      { toFun := fun X => ⟨⟨M * X.1.1, Submodule.mul_mem_mul hMS X.1.2⟩, by
          have hX0 : X.1.1 j₀ = 0 := LinearMap.mem_ker.mp X.2
          change (M * X.1.1) j₀ = 0; simp [hX0]⟩
        map_add' := fun X Y => Subtype.ext (Subtype.ext (mul_add M X.1.1 Y.1.1))
        map_smul' := fun c X => Subtype.ext (Subtype.ext (mul_smul_comm c M X.1.1)) }
    have hKerLe : Module.finrank ℂ (LinearMap.ker f₁) ≤ Module.finrank ℂ (LinearMap.ker f₂) :=
      LinearMap.finrank_le_finrank_of_injective (f := μ) fun X Y hEq => by
        have hMX : M * (X.1.1 - Y.1.1) = 0 := by
          rw [mul_sub, sub_eq_zero]; exact congrArg (fun Z : LinearMap.ker f₂ => Z.1.1) hEq
        apply Subtype.ext; apply Subtype.ext; apply sub_eq_zero.mp; funext j
        by_cases hj : j = j₀
        · subst hj; have hX0 : X.1.1 j = 0 := LinearMap.mem_ker.mp X.2
          have hY0 : Y.1.1 j = 0 := LinearMap.mem_ker.mp Y.2; simp [hX0, hY0]
        · exact (hMunit j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).mul_right_injective (by
            simpa only [Pi.mul_apply, Pi.zero_apply, mul_zero] using congrFun hMX j)
    have hSqLe : Module.finrank ℂ S ≤ Module.finrank ℂ
        (S * S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f₁
      have h2 := LinearMap.finrank_range_add_finrank_ker f₂
      rw [hr₁] at h1; rw [hr₂] at h2; omega
    obtain ⟨Y, hYSq, hYj₀⟩ := Submodule.mem_map.mp (hSqMap.symm ▸ hG₀)
    obtain ⟨G, hGSq, hGu⟩ := exists_mem_forall_isUnit_pi (S * S) Finset.univ fun j _ => by
      by_cases hj : j = j₀
      · subst hj; exact ⟨Y, hYSq, by change IsUnit (π₀.toLinearMap Y); rwa [hYj₀]⟩
      · exact ⟨M * M, Submodule.mul_mem_mul hMS hMS,
          (hMunit j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).mul
            (hMunit j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))⟩
    have hGunit : IsUnit G := Pi.isUnit_iff.mpr fun j => hGu j (Finset.mem_univ j)
    exact ⟨hSqLe, ⟨G, hGSq, hGunit⟩, fun {p} hp =>
      finrank_le_pow_of_sq_le_and_unit_alg hSqLe hGSq hGunit hp⟩
  · push Not at hHas3
    obtain ⟨⟨M, hMS, hMu⟩, hPow⟩ := finrank_le_pow_pi_of_irreducible_le_two hpos
      (fun j => by have := hle3 j; have := hHas3 j; omega) S hNeBot hIrr
    have hSq : Module.finrank ℂ S ≤ Module.finrank ℂ
        (S * S : Submodule ℂ (∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) := by
      have h2 := hPow (p := 2) (by norm_num); rwa [Submodule.pow_succ, Submodule.pow_one] at h2
    exact ⟨hSq, ⟨M * M, Submodule.mul_mem_mul hMS hMS, hMu.mul hMu⟩, hPow⟩

end Matrix

private noncomputable def piBlockEmbed {D r : ℕ} {dim : Fin r → ℕ}
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ) (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hsum : ∑ k, V k * (V k)ᴴ = 1) (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0) :
    (∀ k : Fin r, Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun X := ∑ k : Fin r, V k * X k * (V k)ᴴ
  map_one' := by simpa using hsum
  map_mul' X Y := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · simp only [Pi.mul_apply, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V k)ᴴ (V k), hiso k, Matrix.one_mul]
    · intro l _ hlk; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V k)ᴴ (V l), horth k l hlk.symm, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  map_zero' := by simp
  map_add' _ _ := by
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  commutes' _ := by
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← Finset.smul_sum, hsum]

private theorem piBlockEmbed_injective {D r : ℕ} {dim : Fin r → ℕ}
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ) (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hsum : ∑ k, V k * (V k)ᴴ = 1) (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0) :
    Function.Injective (piBlockEmbed V hiso hsum horth) := by
  intro X Y hXY; funext k
  have hcomp (Z : ∀ j : Fin r, Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :
      (V k)ᴴ * piBlockEmbed V hiso hsum horth Z * V k = Z k := by
    simp only [piBlockEmbed, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_eq_single k]
    · simp only [← Matrix.mul_assoc, hiso k, Matrix.one_mul]
      rw [Matrix.mul_assoc, hiso k, Matrix.mul_one]
    · intro l _ hlk; simp only [← Matrix.mul_assoc, horth k l hlk.symm, Matrix.zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simpa only [hcomp] using congrArg (fun M => (V k)ᴴ * M * V k) hXY

private theorem wordSpan_eq_pow_any {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (p : ℕ) :
    Kraus.wordSpan K p = (Kraus.wordSpan K 1) ^ p :=
  Nat.rec (by rw [Submodule.pow_zero, Kraus.wordSpan_zero, Submodule.one_eq_span])
    (fun _ ih => by rw [Kraus.wordSpan_succ, Submodule.pow_succ, ih]) p

namespace Channel

/-- **Channel Choi-rank lift from an irreducible TP block decomposition.**
If a Kraus family `K` admits an orthogonal isometric decomposition into irreducible trace-preserving
blocks with positive dimensions `≤ 3` and at most one block of dimension `3`, then
`choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p)` for every `p > 0`. Source context:
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_blockDecomp_at_most_one_three
    {ι : Type*} [Fintype ι] {D r : ℕ} {dim : Fin r → ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (blocks : (k : Fin r) → MPTensor ι (Fin (dim k)))
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
    (hpos : ∀ k, 0 < dim k) (hle3 : ∀ k, dim k ≤ 3)
    (hUnique3 : ∀ j k, dim j = 3 → dim k = 3 → j = k)
    (hirr : ∀ k, Kraus.IsIrreducibleFamily (blocks k)) (hTP : ∀ k, IsLeftCanonical (blocks k))
    (hiso : ∀ k, (V k)ᴴ * V k = 1) (hsum : ∑ k, V k * (V k)ᴴ = 1)
    (horth : ∀ k l, k ≠ l → (V k)ᴴ * V l = 0)
    (hint : ∀ k i, K i * V k = V k * blocks k i) {p : ℕ} (hp : 0 < p) :
    choiRank (Kraus.mapLM K) ≤ choiRank ((Kraus.mapLM K) ^ p) := by
  let emb := piBlockEmbed V hiso hsum horth
  have hembInj := piBlockEmbed_injective V hiso hsum horth
  let S : Submodule ℂ (∀ k : Fin r, Matrix (Fin (dim k)) (Fin (dim k)) ℂ) :=
    Submodule.span ℂ (Set.range fun i k => blocks k i)
  have hEmbK (i : ι) : emb (fun k => blocks k i) = K i := by
    change ∑ k : Fin r, V k * blocks k i * (V k)ᴴ = K i
    rw [show (∑ k : Fin r, V k * blocks k i * (V k)ᴴ) = ∑ k : Fin r, K i * (V k * (V k)ᴴ) from
      Finset.sum_congr rfl fun k _ => by rw [← hint k i, Matrix.mul_assoc],
      ← Matrix.mul_sum, hsum, Matrix.mul_one]
  have hMapOne : S.map emb.toLinearMap = Kraus.wordSpan K 1 := by
    rw [Kraus.wordSpan_one, Submodule.map_span, ← Set.range_comp]
    congr 1; ext X; simp [Function.comp, hEmbK]
  have hMapPow (n : ℕ) : (S ^ n).map emb.toLinearMap = Kraus.wordSpan K n := by
    rw [wordSpan_eq_pow_any K n, ← hMapOne]; exact Matrix.map_pow_algHom emb S n
  have hProj (k : Fin r) :
      S.map (Pi.evalAlgHom ℂ _ k).toLinearMap = Kraus.wordSpan (blocks k) 1 := by
    rw [Kraus.wordSpan_one, Submodule.map_span, ← Set.range_comp]; rfl
  have hNeBot (k : Fin r) : S.map (Pi.evalAlgHom ℂ _ k).toLinearMap ≠ ⊥ := by
    rw [hProj k]; intro hbot
    have h0 (i : ι) : blocks k i = 0 := (Submodule.mem_bot (R := ℂ)).mp
      (hbot ▸ by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩)
    have htp := hTP k; unfold IsLeftCanonical Kraus.IsTP at htp
    simp only [h0, Matrix.conjTranspose_zero, Matrix.mul_zero, Finset.sum_const_zero] at htp
    have := congrFun (congrFun htp ⟨0, hpos k⟩) ⟨0, hpos k⟩; simp at this
  have hFin := (Matrix.finrank_le_pow_pi_of_irreducible_at_most_one_three hpos hle3 hUnique3 S
    hNeBot fun k W hW => Kraus.isIrreducibleAction_of_isIrreducibleFamily (blocks k) (hirr k) W
      fun i v hv => hW (blocks k i)
        (by rw [hProj k, Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv).2.2 hp
  calc choiRank (Kraus.mapLM K) = Module.finrank ℂ (Kraus.wordSpan K 1) :=
        choiRank_mapLM_eq_finrank_wordSpan_one K
    _ = Module.finrank ℂ S := by
        rw [← hMapOne]
        exact (Submodule.equivMapOfInjective emb.toLinearMap hembInj S).symm.finrank_eq
    _ ≤ Module.finrank ℂ
          (S ^ p : Submodule ℂ (∀ k : Fin r, Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) := hFin
    _ = Module.finrank ℂ (Kraus.wordSpan K p) := by
        rw [← hMapPow p]
        exact (Submodule.equivMapOfInjective emb.toLinearMap hembInj (S ^ p)).finrank_eq
    _ = choiRank ((Kraus.mapLM K) ^ p) := by
        rw [← Kraus.wordSpan_block_one, ← choiRank_mapLM_eq_finrank_wordSpan_one]
        exact congrArg choiRank (Kraus.transferMap_block K p)

end Channel

end BlockLiftingRootRank

/-! ## Section 3: Multi-block qutrit Theorem 4.1 and reducible faithful `D = 4` roots -/

section FaithfulQutritAndQuartic

namespace Channel

private theorem fixedPoint_pow_of_fixedPoint {D : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hFix : F ρ = ρ) : ∀ n : ℕ, (F ^ n) ρ = ρ
  | 0 => by simp
  | n + 1 => by rw [pow_succ', Module.End.mul_apply, fixedPoint_pow_of_fixedPoint hFix n, hFix]

private theorem isIrreducibleFamily_of_single_isometry {ι : Type*} {D n : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hiso : Vᴴ * V = 1) (hco : V * Vᴴ = 1)
    (hint : ∀ i, K i * V = V * B i) (hIrr : Kraus.IsIrreducibleFamily B) :
    Kraus.IsIrreducibleFamily K := by
  intro ⟨P, hP, hP0, hP1, hLower⟩
  let Q : Matrix (Fin n) (Fin n) ℂ := Vᴴ * P * V
  have hQproj : IsOrthogonalProjection Q := ⟨by
    change (Vᴴ * P * V)ᴴ = Vᴴ * P * V
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc], by
    calc (Vᴴ * P * V) * (Vᴴ * P * V) = Vᴴ * P * (V * Vᴴ) * P * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (P * P) * V := by rw [hco, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * V := by rw [hP.2]⟩
  have hVQV : V * Q * Vᴴ = P := by
    calc V * (Vᴴ * P * V) * Vᴴ = (V * Vᴴ) * P * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hco, Matrix.one_mul, Matrix.mul_one]
  refine hIrr ⟨Q, hQproj, fun h0 => hP0 (by rw [← hVQV, h0, Matrix.mul_zero, Matrix.zero_mul]),
    fun h1 => hP1 (by rw [← hVQV, h1, Matrix.mul_one, hco]), fun i => ?_⟩
  have hBi : B i = Vᴴ * K i * V := by
    rw [Matrix.mul_assoc, hint i, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have h1Q : (1 : Matrix (Fin n) (Fin n) ℂ) - Q = Vᴴ * (1 - P) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hiso]
  calc (1 - Q) * B i * Q = Vᴴ * (1 - P) * (V * Vᴴ) * K i * (V * Vᴴ) * P * V := by
        rw [h1Q, hBi]; dsimp only [Q]; simp only [Matrix.mul_assoc]
    _ = Vᴴ * ((1 - P) * K i * P) * V := by
        rw [hco, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hLower i, Matrix.mul_zero, Matrix.zero_mul]

private theorem choiRank_le_pow_of_faithful_pow_aux {D p : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ)
    (hPart : ∀ (r : ℕ) (dim : Fin r → ℕ), (∀ k, 0 < dim k) → (∑ k, dim k = D) →
      (r = 1 → IsIrreducibleMap F) →
      (∀ k, dim k ≤ 3) ∧ (∀ j k, dim j = 3 → dim k = 3 → j = k)) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF.cp
  have hMap : Kraus.transferMap K = F := LinearMap.ext fun X => (hK X).symm
  have hTP : IsLeftCanonical K := kraus_sum_conjTranspose_mul_of_tp K F hK hF.tp
  obtain ⟨r, dim, blocks, V, _, hpos, hsumDim, hirr, hblkTP, hiso, hsum, horth, hint, _, _, _, _⟩ :=
    MPSTensor.exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
      K hTP hp hρ (by rwa [hMap])
  obtain ⟨hle3, hUnique3⟩ := hPart r dim hpos hsumDim fun hr1 => by
    subst hr1
    exact hMap ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (isIrreducibleFamily_of_single_isometry K (blocks 0) (V 0) (hiso 0) (by simpa using hsum)
        (hint 0) (hirr 0))
  rw [← hMap]
  exact choiRank_le_pow_of_irreducible_blockDecomp_at_most_one_three K blocks V hpos hle3 hUnique3
    hirr hblkTP hiso hsum horth hint hp

/-- **Faithful qutrit channel root-rank inequality (from a faithful power).**
Every qutrit channel `F` whose `p`-th power (`p > 0`) fixes a positive-definite matrix satisfies
`choiRank F ≤ choiRank (F ^ p)`, covering partitions `(3)`, `(2, 1)`, and `(1, 1, 1)`. Source:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_fin_three
    {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_aux hF hp hρ hFix fun _ dim _ hsum _ =>
    ⟨fun k => hsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (dim j)) (Finset.mem_univ k),
     fun j k hj hk => by
       by_contra hjk
       have := Finset.add_le_sum (fun l _ => Nat.zero_le (dim l))
         (Finset.mem_univ j) (Finset.mem_univ k) hjk
       omega⟩

/-- **Faithful qutrit channel root-rank inequality.**
Every faithful qutrit channel `F` satisfies `choiRank F ≤ choiRank (F ^ p)` for all `p > 0`.
Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_fin_three
    {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)} (hF : IsChannel F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_fin_three hF hp hρ (fixedPoint_pow_of_fixedPoint hFix p)

/-- **Reducible faithful `D = 4` channel root-rank inequality (from a faithful power).**
Every reducible (`¬ IsIrreducibleMap F`) channel `F` on `M_4(ℂ)` whose `p`-th power (`p > 0`) fixes
a positive-definite matrix satisfies `choiRank F ≤ choiRank (F ^ p)`, covering partitions `(3, 1)`,
`(2, 2)`, `(2, 1, 1)`, and `(1, 1, 1, 1)` and narrowing `D = 4` strictly to irreducible roots.
Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : (F ^ p) ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_aux hF hp hρ hFix fun r dim hpos hsum hOne => by
    have hr2 : 2 ≤ r := by
      by_contra hlt; push Not at hlt
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · simp at hsum
      · exact hRed (hOne rfl)
    refine ⟨fun k => ?_, fun j k hj hk => ?_⟩
    · obtain ⟨j, hjk⟩ : ∃ j : Fin r, j ≠ k := by
        by_cases hk0 : k = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h => by rw [hk0] at h; simpa using congrArg Fin.val h⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hk0⟩
      have := Finset.add_le_sum (fun l _ => Nat.zero_le (dim l))
        (Finset.mem_univ j) (Finset.mem_univ k) hjk
      have := hpos j; omega
    · by_contra hjk
      have := Finset.add_le_sum (fun l _ => Nat.zero_le (dim l))
        (Finset.mem_univ j) (Finset.mem_univ k) hjk
      omega

/-- **Reducible faithful `D = 4` channel root-rank inequality.**
Every reducible faithful channel `F` on `M_4(ℂ)` satisfies `choiRank F ≤ choiRank (F ^ p)` for all
`p > 0`. Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_faithful_not_irreducible_fin_four
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) {p : ℕ} (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : F ρ = ρ) :
    choiRank F ≤ choiRank (F ^ p) :=
  choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four hF hRed hp hρ
    (fixedPoint_pow_of_fixedPoint hFix p)

end Channel

namespace MPSTensor

/-- Every unit-weight direct sum of left-canonical periodic blocks fixes a positive-definite
block-diagonal state (in arbitrary total bond dimension). Source context: arXiv:1708.00029,
Section 2.1 and Theorem 4.1. -/
theorem exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic
    {d r : ℕ} {dim : Fin r → ℕ} (B : (k : Fin r) → MPSTensor d (dim k))
    (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1) (period : Fin r → ℕ)
    (hPer : ∀ k, IsPeriodic (period k) (B k)) :
    ∃ ρ : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ,
      ρ.PosDef ∧ Kraus.transferMap (toTensorFromBlocks μ B) ρ = ρ := by
  classical
  have hEach (k : Fin r) : ∃ ρk : Matrix (Fin (dim k)) (Fin (dim k)) ℂ,
      ρk.PosDef ∧ Kraus.transferMap (B k) ρk = ρk := by
    obtain ⟨U, hFormII, _, _, _⟩ := (hPer k).exists_unitary_isIrreducibleFormIIBlock
    obtain ⟨Λ, hΛpd, _, _, hΛfix⟩ := hFormII.exists_diag_fixedPoint
    let Um : Matrix (Fin (dim k)) (Fin (dim k)) ℂ := U
    have hUUh : Um * Umᴴ = 1 := Unitary.mul_star_self_of_mem U.2
    have hPD : (Um * Λ * Umᴴ).PosDef :=
      hΛpd.mul_mul_conjTranspose_same (B := Um) fun x y hxy => by
        have h := congrArg (· ᵥ* Umᴴ) hxy
        rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUUh, Matrix.vecMul_one,
          Matrix.vecMul_one] at h
    refine ⟨Um * Λ * Umᴴ, hPD, ?_⟩
    have hconj : Kraus.transferMap (fun i => Umᴴ * B k i * Um) Λ =
        Umᴴ * Kraus.transferMap (B k) (Um * Λ * Umᴴ) * Um := transferMap_unitaryConj (B k) U Λ
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Um Umᴴ, hUUh, Matrix.one_mul,
      Matrix.mul_one] using congrArg (fun M => Um * M * Umᴴ) (hconj.symm.trans hΛfix)
  choose ρk hρkPD hρkFix using hEach
  let J (k : Fin r) := blockInclusion dim k
  let ρ : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ := ∑ k, J k * ρk k * (J k)ᴴ
  refine ⟨ρ, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_, ?_⟩
  · change ρᴴ = ρ
    simp only [ρ, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    exact Finset.sum_congr rfl fun k _ => by rw [(hρkPD k).1.eq, Matrix.mul_assoc]
  · have hsumJ : ∑ k : Fin r, J k * (J k)ᴴ = 1 := sum_blockInclusion_mul_conjTranspose dim
    have hstar (k : Fin r) : star ((J k)ᴴ *ᵥ x) = star x ᵥ* J k := by
      ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have hEx : ∃ k₀ : Fin r, (J k₀)ᴴ *ᵥ x ≠ 0 := by
      by_contra! hall; apply hx
      calc x = (∑ k, J k * (J k)ᴴ) *ᵥ x := by rw [hsumJ, Matrix.one_mulVec]
        _ = 0 := by simp [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hall]
    obtain ⟨k₀, hk₀⟩ := hEx
    have hSumDot : star x ⬝ᵥ (ρ *ᵥ x) =
        ∑ k : Fin r, star ((J k)ᴴ *ᵥ x) ⬝ᵥ (ρk k *ᵥ ((J k)ᴴ *ᵥ x)) := by
      simp only [ρ, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hstar k]
    rw [hSumDot]
    exact Finset.sum_pos' (fun k _ => (hρkPD k).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, (hρkPD k₀).dotProduct_mulVec_pos hk₀⟩
  · simp only [ρ, map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Kraus.transferMap_apply]
    have hnorm : star (μ k) * μ k = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ k]; simp
    have hmul (i : Fin d) :
        toTensorFromBlocks μ B i * (J k * ρk k * (J k)ᴴ) * (toTensorFromBlocks μ B i)ᴴ =
          J k * ((star (μ k) * μ k) • (B k i * ρk k * (B k i)ᴴ)) * (J k)ᴴ := by
      have hl : toTensorFromBlocks μ B i * J k = J k * (μ k • B k i) :=
        toTensorFromBlocks_mul_blockInclusion μ B k i
      have hr : (J k)ᴴ * (toTensorFromBlocks μ B i)ᴴ = (μ k • B k i)ᴴ * (J k)ᴴ := by
        simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hl
      calc toTensorFromBlocks μ B i * (J k * ρk k * (J k)ᴴ) * (toTensorFromBlocks μ B i)ᴴ
          = (toTensorFromBlocks μ B i * J k) * ρk k *
              ((J k)ᴴ * (toTensorFromBlocks μ B i)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = J k * ((μ k • B k i) * ρk k * (μ k • B k i)ᴴ) * (J k)ᴴ := by
              rw [hl, hr]; simp only [Matrix.mul_assoc]
        _ = J k * ((star (μ k) * μ k) • (B k i * ρk k * (B k i)ᴴ)) * (J k)ᴴ := by
              simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp_rw [hmul, hnorm, one_smul]; rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    change J k * Kraus.transferMap (B k) (ρk k) * (J k)ᴴ = J k * ρk k * (J k)ᴴ; rw [hρkFix k]

/-- Channel `p`-divisibility implies `p`-refinability for every faithful qutrit tensor (single-
or multi-block). Source: arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_faithful_fin_three
    {d p : ℕ} (B : MPSTensor d 3) (hp : 0 < p)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  obtain ⟨F, hF, hpow⟩ := hDiv
  exact isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_fin_three hF hp hρ (hpow ▸ hFix))

private theorem isPRefinable_of_isPDivisibleChannel_of_faithful_dim_eq_three
    {d D p : ℕ} (hD : D = 3) (B : MPSTensor d D) (hp : 0 < p)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p := by
  subst hD; exact isPRefinable_of_isPDivisibleChannel_of_faithful_fin_three B hp hρ hFix hDiv

/-- **Full unconditional multi-block qutrit (`D = 3`) Theorem 4.1 equivalence (periodic blocks).**
For every unit-weight direct sum `toTensorFromBlocks μ B` of left-canonical periodic blocks with
total bond dimension `3`, channel `p`-divisibility is unconditionally equivalent to
`p`-refinability for all `p > 0`. Source: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_three
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (period : Fin r → ℕ) (hPer : ∀ k, IsPeriodic (period k) (B k))
    (hDim : (∑ k, dim k) = 3) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  refine ⟨fun hDiv => ?_,
    isPDivisibleChannel_of_isPRefinable_toTensorFromBlocks B μ hμ period hPer hp⟩
  obtain ⟨ρ, hρ, hFix⟩ :=
    exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic B μ hμ period hPer
  exact isPRefinable_of_isPDivisibleChannel_of_faithful_dim_eq_three hDim _ hp hρ hFix hDiv

/-- **Full unconditional multi-block qutrit (`D = 3`) Theorem 4.1 equivalence (irreducible form II
blocks).** Every unit-weight direct sum of irreducible-form-II blocks with total bond dimension `3`
satisfies `IsPDivisibleChannel ↔ IsPRefinable` unconditionally for all `p > 0`.
Source: arXiv:1708.00029, Theorem 4.1, lines 715--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_isIrreducibleFormIIBlock_eq_three
    {d r p : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPSTensor d (dim k)) (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1)
    (hFormII : ∀ k, IsIrreducibleFormIIBlock (B k))
    (hDim : (∑ k, dim k) = 3) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap (toTensorFromBlocks μ B)) p ↔
      IsPRefinable (toTensorFromBlocks μ B) p := by
  classical
  choose period hPer using fun k => (hFormII k).exists_isPeriodic
  exact isPDivisibleChannel_iff_isPRefinable_toTensorFromBlocks_of_sum_dim_eq_three B μ hμ
    period hPer hDim hp

/-- Any reducible channel `p`-th root of a faithful `D = 4` tensor yields a `p`-refinement
unconditionally, narrowing the `D = 4` converse strictly to irreducible channel roots. Source:
arXiv:1708.00029, Theorem 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_reducible_channel_root_of_faithful_fin_four
    {d p : ℕ} (B : MPSTensor d 4) (hp : 0 < p)
    {ρ : Matrix (Fin 4) (Fin 4) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.transferMap B ρ = ρ)
    {F : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hF : IsChannel F)
    (hRed : ¬ IsIrreducibleMap F) (hpow : Kraus.transferMap B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF.cp hpow
    (hpow ▸ Channel.choiRank_le_pow_of_faithful_pow_not_irreducible_fin_four hF hRed hp hρ
      (hpow ▸ hFix))

end MPSTensor

end FaithfulQutritAndQuartic
