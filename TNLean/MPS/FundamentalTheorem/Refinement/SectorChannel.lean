/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorProjection
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.PSDConeAutomorphism.SparsePositiveCoupling
import TNLean.MPS.FundamentalTheorem.Refinement.SectorEnsemble

/-!
# A linear-cost channel for sector dynamics

For each directed edge, couple the input noisy distribution to the uniform
distribution on the output ensemble. A sparse probability coupling uses
at most \(m+n-1\) entries for noisy dimensions \(m,n\). Each occupied entry
gives one Kraus operator.

Every output has exactly the prescribed diagonal on the noisy register.
If the input already has that diagonal and no correlations with this
register after measurement, the output has the prescribed density matrix.
Thus two steps suffice, even if several edges share their source or target.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace MPSTensor.SectorTransport

private theorem weighted_sum {r n : ℕ} {f : Fin r → Fin n} {q : Fin r → ℝ} {a : Fin n → ℝ}
    (h : ∀ i, (∑ k, if f k = i then q k else 0) = a i)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (X : Fin n → M) :
    ∑ k, (q k : ℂ) • X (f k) = ∑ i, (a i : ℂ) • X i := by
  simp only [← h, Complex.ofReal_sum, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_eq_single (f k)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem exists_sparse_preparation {m n : ℕ} (hm : 0 < m) {w : Fin n → ℝ}
    (hw : ∀ b, 0 < w b) (hw₁ : ∑ b, w b = 1) :
    ∃ (r : ℕ) (a : Fin r → Fin m) (b : Fin r → Fin n) (q : Fin r → ℝ),
      r ≤ m + n - 1 ∧ (∀ k, 0 ≤ q k) ∧
      (∀ j, (∑ k, if b k = j then q k else 0) = 1) ∧
      ∀ j, (∑ k, if a k = j then q k * w (b k) else 0) = (m : ℝ)⁻¹ := by
  have := NeZero.of_pos hm
  obtain ⟨r, a, b, t, hr, ht, ha, hb⟩ := SparseCoupling.exists_probability_coupling
    (fun _ : Fin m ↦ (m : ℝ)⁻¹) w (fun _ ↦ by positivity) (fun j ↦ (hw j).le)
    (by simp [hm.ne']) hw₁
  simp only [Fintype.card_fin] at hr
  refine ⟨r, a, b, fun k ↦ t k / w (b k), by omega, fun k ↦ div_nonneg (ht k) (hw _).le,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · calc
      _ = ∑ k, (if b k = j then t k else 0) / w j := by
        refine sum_congr rfl fun k _ ↦ ?_
        split <;> simp_all only [zero_div]
      _ = 1 := by rw [← Finset.sum_div, hb, div_self (hw j).ne']
  · simpa only [div_mul_cancel₀ _ (hw _).ne'] using ha j

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} {m d : κ → ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}

private theorem exists_edge (hW : W.IsIsometry) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (i l : κ) (A : Matrix (Fin (d i)) (Fin (d l)) ℂ) :
    ∃ (r : ℕ) (K : Fin r → Matrix (Fin D) (Fin D) ℂ),
      r ≤ m i + m l - 1 ∧
      (∀ Y, sectorProj W * Kraus.mapLM K Y = Kraus.mapLM K Y) ∧
      (∀ Y Z, read W Y = read W Z → Kraus.mapLM K Y = Kraus.mapLM K Z) ∧
      (∀ Y j, j ≠ i → ∀ a, read W (Kraus.mapLM K Y) j a = 0) ∧
      (∀ Y a, read W (Kraus.mapLM K Y) i a =
        (w i a : ℂ) • (A * noiseless W Y l * Aᴴ)) ∧
      ∀ X, Kraus.mapLM K (embed W w X) =
        ∑ a, slice W i a * ((w i a : ℂ) • (A * X l * Aᴴ)) * (slice W i a)ᴴ := by
  obtain ⟨V, hs, hd, ho, havg⟩ := exists_equal_diagonal_ensemble hW i (hm i) (hw i)
  obtain ⟨r, a, b, q, hr, hq, hcol, hrow⟩ := exists_sparse_preparation (hm i) (hw l) (hw₁ _)
  let K (k) := (Real.sqrt (q k) : ℂ) • (V (a k) * A * (slice W l (b k))ᴴ)
  have he Y : Kraus.mapLM K Y =
      ∑ k, (q k : ℂ) •
        (V (a k) * (A * read W Y l (b k) * Aᴴ) * (V (a k))ᴴ) := by
    rw [Kraus.mapLM_apply, Kraus.map_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [K, read, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hq k), conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have read_sum (f : Fin r → Matrix (Fin D) (Fin D) ℂ) (j x) :
      read W (∑ k, (q k : ℂ) • f k) j x = ∑ k, (q k : ℂ) • read W (f k) j x := by
    simp only [read, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨r, K, hr, fun Y ↦ ?_, fun Y Z hYZ ↦ ?_, fun Y j hj x ↦ ?_, fun Y x ↦ ?_, fun X ↦ ?_⟩
  · simp only [he, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, hs]
  · rw [he, he, hYZ]
  · simp only [he, read_sum, ho _ _ j hj, smul_zero, sum_const_zero]
  · rw [he, read_sum]
    simp only [hd]
    rw [weighted_sum (a := fun _ ↦ 1) hcol (fun y ↦
      (w i x : ℂ) • (A * read W Y l y * Aᴴ))]
    simp only [Complex.ofReal_one, one_smul, noiseless, Matrix.mul_sum, Matrix.sum_mul,
      Finset.smul_sum]
  · rw [he, ← havg]
    simp only [embed, read_assemble hW, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Complex.ofReal_mul]
    rw [weighted_sum (a := fun _ ↦ (m i : ℝ)⁻¹) hrow (fun y ↦
      V y * (A * X l * Aᴴ) * (V y)ᴴ)]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Finset.smul_sum]

variable {ε : κ → Type} [∀ i, Fintype (ε i)]

/-- Implement a family of logical transitions with a linear number of
Kraus operators per edge. The sparse and dense preparations have equal
diagonal blocks on every input and agree on all embedded states. -/
theorem exists_transitions (hW : W.IsIsometry) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (s : ∀ i, ε i → κ) (A : ∀ i k, Matrix (Fin (d i)) (Fin (d (s i k))) ℂ) :
    ∃ T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsCPMap T ∧ Channel.choiRank T ≤ ∑ i, ∑ k, (m i + m (s i k) - 1) ∧
      (∀ Y, sectorProj W * T Y = T Y) ∧
      (∀ Y Z, read W Y = read W Z → T Y = T Z) ∧
      (∀ Y, read W (T Y) = read W (embed W w fun i ↦
        ∑ k, A i k * noiseless W Y (s i k) * (A i k)ᴴ)) ∧
      ∀ X, T (embed W w X) = embed W w fun i ↦ ∑ k, A i k * X (s i k) * (A i k)ᴴ := by
  choose r K hr hs he ho hd ha using
    fun i (k : ε i) ↦ exists_edge hW hm hw hw₁ i (s i k) (A i k)
  let J (x : (i : κ) × (k : ε i) × Fin (r i k)) := K x.1 x.2.1 x.2.2
  have hsum (Y) : Kraus.mapLM J Y = ∑ i, ∑ k, Kraus.mapLM (K i k) Y := by
    simp only [Kraus.mapLM_apply, Kraus.map_apply, Fintype.sum_sigma, J]
  refine ⟨Kraus.mapLM J, Kraus.isCPMap_mapLM _, ?_, fun Y ↦ ?_, fun Y Z hYZ ↦ ?_,
    fun Y ↦ ?_, fun X ↦ ?_⟩
  · rw [Channel.choiRank_mapLM_eq_finrank_span]
    refine (finrank_range_le_card (R := ℂ) J).trans ?_
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ hr i k
  · simp only [hsum, Matrix.mul_sum, hs]
  · simp only [hsum, fun i k ↦ he i k Y Z hYZ]
  · funext i a
    have hread : read W (Kraus.mapLM J Y) i a =
        ∑ j, ∑ k, read W (Kraus.mapLM (K j k) Y) i a := by
      simp only [hsum, read, Matrix.mul_sum, Matrix.sum_mul]
    rw [hread, sum_eq_single i]
    · simp only [hd, embed, read_assemble hW, Finset.smul_sum]
    · exact fun j _ hj ↦ sum_eq_zero fun k _ ↦ ho j k Y i (Ne.symm hj) a
    · simp
  · rw [hsum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ha, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [sum_comm]

/-- Implement one step of the noiseless dynamics. Every output has the
required noisy diagonal. An input with the prescribed noisy state produces
the full state for the next step. The linear Kraus bound applies to the
whole transition, with no dependence on the dimensions of the noiseless factors. -/
theorem exists_transition (hW : W.IsIsometry) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (π : κ → κ) (U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ) :
    ∃ T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsCPMap T ∧ Channel.choiRank T ≤ ∑ i, (m i + m (π i) - 1) ∧
      (∀ Y, sectorProj W * T Y = T Y) ∧
      (∀ Y Z, read W Y = read W Z → T Y = T Z) ∧
      (∀ Y, read W (T Y) =
        read W (embed W w fun i ↦ U i * noiseless W Y (π i) * (U i)ᴴ)) ∧
      ∀ X, T (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ := by
  simpa using exists_transitions (ε := fun _ ↦ Unit) hW hm hw hw₁
    (fun i _ ↦ π i) (fun i _ ↦ U i)

end MPSTensor.SectorTransport
