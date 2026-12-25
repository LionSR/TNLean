/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureDecomposition
import TNLean.MPS.FundamentalTheorem.Periodic.IrreducibleFormII
import TNLean.MPS.Transfer.Irreducible.DiagonalFixedPoint
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer

/-!
# Faithful complete reducibility and small-block invertibility

Foundational decomposition and block-invertibility lemmas shared by `MultiThreeBlockRootRank` and
`QuarticRootRank` for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818:

1. **Faithful complete reducibility (arbitrary `D`):** Averaging a positive-definite fixed point
   of `F ^ p` (`p > 0`) gives one of `F`, yielding a unitary block-diagonalization into
   irreducible trace-preserving blocks.
2. **Small-block invertibility and polynomial lifting (`d_j ≤ 2`):** Every nonzero irreducible
   subspace of `M_1(ℂ)` or `M_2(ℂ)` contains an invertible matrix, and blockwise invertibility
   lifts to simultaneous invertibility across finite index sets over `ℂ`, giving
   `dim S ≤ dim S^p` whenever all `d_j ≤ 2`.
3. **Faithful periodic block sums:** Every unit-weight direct sum of left-canonical periodic blocks
   fixes a positive-definite block-diagonal state.
-/

@[expose] public section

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
      (fun _ ih => by rw [pow_succ', mul_apply_eq_comp]; exact hF _ ih) k
  refine ⟨∑ k ∈ Finset.range (n + 1), (F ^ k) ρ, ?_, ?_⟩
  · rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, add_comm]
    exact hρ.add_posSemidef <| Finset.sum_induction (fun k => (F ^ (k + 1)) ρ) (·.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun k _ => hPowPSD (k + 1))
  · rw [map_sum]
    simp_rw [show ∀ k, F ((F ^ k) ρ) = (F ^ (k + 1)) ρ from fun _ => by
      rw [pow_succ', mul_apply_eq_comp]]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', hFix, pow_zero, one_apply_eq_self]

/-- Any fixed point `F ρ = ρ` of a linear endomorphism `F` is fixed by every power `F ^ n`. -/
theorem fixedPoint_pow_of_fixedPoint {D : ℕ}
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hFix : F ρ = ρ) : ∀ n : ℕ, (F ^ n) ρ = ρ
  | 0 => by simp
  | n + 1 => by rw [pow_succ', mul_apply_eq_comp, fixedPoint_pow_of_fixedPoint hFix n, hFix]

/-- If a Kraus family `K` is unitarily intertwined with an irreducible Kraus family `B` via a
unitary matrix `V`, then `K` is irreducible. -/
theorem isIrreducibleFamily_of_single_isometry {ι : Type*} {D n : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin D) (Fin n) ℂ) (hiso : Vᴴ * V = 1) (hco : V * Vᴴ = 1)
    (hint : ∀ i, K i * V = V * B i) (hIrr : Kraus.IsIrreducibleFamily B) :
    Kraus.IsIrreducibleFamily K := by
  intro ⟨P, hP, hP0, hP1, hLower⟩
  obtain ⟨hPh, hPsq⟩ := hP
  let Q : Matrix (Fin n) (Fin n) ℂ := Vᴴ * P * V
  have hQproj : IsOrthogonalProjection Q := ⟨by
    change (Vᴴ * P * V)ᴴ = Vᴴ * P * V
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPh.eq, Matrix.mul_assoc], by
    calc (Vᴴ * P * V) * (Vᴴ * P * V) = Vᴴ * P * (V * Vᴴ) * P * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * (P * P) * V := by rw [hco, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * V := by rw [hPsq]⟩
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

end Channel

namespace MPSTensor

/-- **Faithful channel complete reducibility.** Every left-canonical tensor with a
positive-definite fixed point admits an orthogonal resolution of the identity by isometries `V k`
and a unitary `U` block-diagonalizing every letter into irreducible left-canonical blocks of
positive dimensions summing to `D`. Source context: Wolf Proposition 6.11 and Theorem 6.13;
arXiv:1708.00029, Theorem 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_posDef_fixedPoint
    {α : Type*} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hFix : Kraus.mapLM A ρ = ρ) :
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
`(Kraus.mapLM A) ^ p`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_pow_posDef_fixedPoint
    {α : Type*} [Fintype α] {D p : ℕ} (A : MPTensor α (Fin D)) (hA : IsLeftCanonical A)
    (hp : 0 < p) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : ((Kraus.mapLM A) ^ p) ρ = ρ) :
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
    (Kraus.isCPMap_mapLM A).isPositiveMap hp hρ hFix
  exists_unitary_irreducible_blockDecomp_of_leftCanonical_of_posDef_fixedPoint A hA hσ hσFix

end MPSTensor

end FaithfulCompleteReducibility

/-! ## Section 2: General block-lifting root-rank theorem -/

section BlockLiftingRootRank

namespace Matrix

/-- Isometries `V k` whose range projections sum to the identity have pairwise orthogonal
ranges. Sandwiching `∑ k, V k * (V k)ᴴ = 1` between `(V l)ᴴ` and `V l` gives
`∑ k, Mₖᴴ * Mₖ = 1` with `Mₖ = (V k)ᴴ * V l` and `M_l = 1`, so the positive terms with
`k ≠ l` have trace zero. -/
theorem conjTranspose_mul_eq_zero_of_isometry_of_sum_eq_one {D r : ℕ} {dim : Fin r → ℕ}
    {V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ} (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hsum : ∑ k, V k * (V k)ᴴ = 1) {k l : Fin r} (hkl : k ≠ l) : (V k)ᴴ * V l = 0 := by
  let M (j : Fin r) := (V j)ᴴ * V l
  have hsq : ∑ j, (M j)ᴴ * M j = 1 := by
    calc ∑ j, (M j)ᴴ * M j = (V l)ᴴ * (∑ j, V j * (V j)ᴴ) * V l := by
          simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hsum, Matrix.mul_one, hiso]
  have hrest : ∑ j ∈ Finset.univ.erase l, ((M j)ᴴ * M j).trace = 0 := by
    have h := congrArg Matrix.trace hsq
    rw [Matrix.trace_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      show M l = 1 from hiso l, Matrix.conjTranspose_one, Matrix.one_mul] at h
    exact add_eq_left.mp h
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    (Matrix.posSemidef_conjTranspose_mul_self (M j)).trace_nonneg)).mp hrest k
    (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hk

private theorem finrank_le_pow_of_unit_mem_pow_alg {R : Type*} [Ring R] [Algebra ℂ R]
    [FiniteDimensional ℂ R] {S : Submodule ℂ R} {k m : ℕ} (hm : m ≠ 0) {X : R} (hX : X ∈ S ^ k)
    (hUnit : IsUnit X) :
    Module.finrank ℂ (S ^ m : Submodule ℂ R) ≤
      Module.finrank ℂ (S ^ (k + m) : Submodule ℂ R) :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ X)
    (fun _ _ h => hUnit.mul_right_injective (by simpa only [LinearMap.mulLeft_apply] using h))
    (S ^ m)).finrank_eq.le.trans <| Submodule.finrank_mono <| by
      rintro _ ⟨Y, hY, rfl⟩; rw [Submodule.pow_add S hm]; exact Submodule.mul_mem_mul hX hY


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


end Matrix

end BlockLiftingRootRank

/-! ## Section 3: Positive-definite fixed points of periodic block sums -/

namespace MPSTensor

/-- Every left-canonical periodic tensor fixes a positive-definite matrix.
Source context: arXiv:1708.00029, Section 2.1 and Theorem 4.1. -/
theorem exists_posDef_fixedPoint_of_isPeriodic {d D m : ℕ} (B : MPSTensor d D)
    (hPer : IsPeriodic m B) :
    ∃ ρ : Matrix (Fin D) (Fin D) ℂ, ρ.PosDef ∧ Kraus.mapLM B ρ = ρ := by
  obtain ⟨U, hFormII, _, _, _⟩ := hPer.exists_unitary_isIrreducibleFormIIBlock
  obtain ⟨Λ, hΛpd, _, _, hΛfix⟩ := hFormII.exists_diag_fixedPoint
  let Um : Matrix (Fin D) (Fin D) ℂ := U
  have hUUh : Um * Umᴴ = 1 := Unitary.mul_star_self_of_mem U.property
  have hPD : (Um * Λ * Umᴴ).PosDef :=
    hΛpd.mul_mul_conjTranspose_same (B := Um) fun x y hxy => by
      have h := congrArg (· ᵥ* Umᴴ) hxy
      rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUUh, Matrix.vecMul_one,
        Matrix.vecMul_one] at h
  refine ⟨Um * Λ * Umᴴ, hPD, ?_⟩
  have hconj : Kraus.mapLM (fun i => Umᴴ * B i * Um) Λ =
      Umᴴ * Kraus.mapLM B (Um * Λ * Umᴴ) * Um := transferMap_unitaryConj B U Λ
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Um Umᴴ, hUUh, Matrix.one_mul,
    Matrix.mul_one] using congrArg (fun M => Um * M * Umᴴ) (hconj.symm.trans hΛfix)

/-- Every unit-weight direct sum of left-canonical periodic blocks fixes a positive-definite
block-diagonal state (in arbitrary total bond dimension). Source context: arXiv:1708.00029,
Section 2.1 and Theorem 4.1. -/
theorem exists_posDef_fixedPoint_toTensorFromBlocks_of_isPeriodic
    {d r : ℕ} {dim : Fin r → ℕ} (B : (k : Fin r) → MPSTensor d (dim k))
    (μ : Fin r → ℂ) (hμ : ∀ k, ‖μ k‖ = 1) (period : Fin r → ℕ)
    (hPer : ∀ k, IsPeriodic (period k) (B k)) :
    ∃ ρ : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ,
      ρ.PosDef ∧ Kraus.mapLM (toTensorFromBlocks μ B) ρ = ρ := by
  classical
  choose ρk hρkPD hρkFix using fun k => exists_posDef_fixedPoint_of_isPeriodic (B k) (hPer k)
  let J (k : Fin r) := blockInclusion dim k
  let ρ : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ := ∑ k, J k * ρk k * (J k)ᴴ
  refine ⟨ρ, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_, ?_⟩
  · change ρᴴ = ρ
    simp only [ρ, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    exact Finset.sum_congr rfl fun k _ => by rw [(hρkPD k).isHermitian.eq, Matrix.mul_assoc]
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
    change J k * Kraus.mapLM (B k) (ρk k) * (J k)ᴴ = J k * ρk k * (J k)ᴴ; rw [hρkFix k]


end MPSTensor
