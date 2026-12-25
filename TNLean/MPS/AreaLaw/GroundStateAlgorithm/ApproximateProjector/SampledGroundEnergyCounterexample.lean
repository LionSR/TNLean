/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.ErrorReduction
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledProjector
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledCutDecomposition
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import QICLean.Algebra.OperatorSchmidt.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.CompProd
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Ground-energy counterexample and ground-line extensions for the sampled projector

Formalizes all remaining results of `docs/paper-gaps/lvv13_sampling_ground_energy.tex` for the
sampled approximate projector of Landau, Vazirani and Vidick (arXiv:1307.5143v1, `algo53.tex`,
Corollary `c:agsp`, lines 626–649; published Methods correction `Landau2015Published`):

1. **Commuting `(2 r + 1)`-qubit counterexample (`r ≥ 1`).** Diagonal nearest-neighbour terms
   `H_{2 j} = (1 / 8) N_{2 j} + (3 / 4) N_{2 j + 1}` and
   `H_{2 j + 1} = (1 / 2) (1 - N_{2 j + 1}) + (1 / 8) N_{2 j + 2}` with `0 ≤ H_i ≤ (7 / 8) I ≤ I`,
   minimum eigenvalue `0`, unique ground state `Γ = |0 ⋯ 0⟩`, energy `E₀ = r / 2`, exact gap
   `Δ = 1 / 8`, word eigenvalue `Z(w) = C^m 2^{-B(w)}`, `E[√Z] = α_p^m` with `α_p² ≤ 95 / 96`,
   non-concentration `P(‖K - A‖ ≤ 1 / (2 r + 1)) ≤ √(2 ℓ) (95 / 96)^{m / 2}` for any `A` with
   `⟨Γ, A Γ⟩ = 1`, and convergence to `0` for polynomial `ℓ` and linear `m`.
2. **Ground-line extensions of `exists_sampledProjector`.** Explicit `C^{2 m} ≤ L² Q^{2 E₀ / Δ}`,
   explicit positive sample count retaining that factor, all-cut operator Schmidt rank bound
   `ℓ q^{2 u}` when every letter count is `< u`, single-family simultaneous approximation of
   `powerProjector` and every ground-line projection `|Ω⟩⟨Ω|`, and cut-factor selection quantified
   before every normalized vector `Ω` in `groundSpace`.
-/

@[expose] public section

open ManyBody (IsGapped groundSpace interval mem_interval)
open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace TNLean.MPS.AreaLaw

/-! ### Diagonal bounds, square-root subadditivity, and ground-line preliminaries -/

private theorem diagonal_le_smul_one_iff {α : Type*} [DecidableEq α] (f : α → ℝ) (c : ℝ) :
    Matrix.diagonal (fun x ↦ (f x : ℂ)) ≤ ((c : ℝ) : ℂ) • (1 : Matrix α α ℂ) ↔ ∀ x, f x ≤ c := by
  have hsub : ((c : ℝ) : ℂ) • (1 : Matrix α α ℂ) - Matrix.diagonal (fun x ↦ (f x : ℂ)) =
      Matrix.diagonal (fun x ↦ ((c - f x : ℝ) : ℂ)) := by ext x y; by_cases h : x = y <;> simp only
          [Complex.coe_smul, h, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
          Complex.real_smul, mul_one, diagonal_apply_eq, Complex.ofReal_sub, ne_eq,
          not_false_eq_true, one_apply_ne, smul_zero, diagonal_apply_ne, sub_self]
  rw [Matrix.le_iff, hsub, Matrix.posSemidef_diagonal_iff]; simp [Complex.le_def, sub_nonneg]

private theorem sqrt_finset_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hstep : Real.sqrt (f a + ∑ i ∈ s, f i) ≤ Real.sqrt (f a) + Real.sqrt (∑ i ∈ s, f i) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hs0, Real.sqrt_nonneg (f a),
          Real.sqrt_nonneg (∑ i ∈ s, f i)]⟩
    exact hstep.trans (by gcongr; exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finrank_groundSpace_eq_one_exists_unit_span {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {E₀ : ℝ} (hdim : Module.finrank ℂ (groundSpace H E₀) = 1) :
    ∃ Γ : EuclideanSpace ℂ n, ‖Γ‖ = 1 ∧ groundSpace H E₀ = Submodule.span ℂ {Γ} := by
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hdim.symm ▸ one_pos)
  have hv := (finrank_eq_one_iff_of_ne_zero' v hv0).mp hdim
  have hvn : 0 < ‖(v : EuclideanSpace ℂ n)‖ := norm_pos_iff.mpr (by simpa using hv0)
  let Γ : EuclideanSpace ℂ n := ((‖(v : EuclideanSpace ℂ n)‖⁻¹ : ℝ) : ℂ) • (v : EuclideanSpace ℂ n)
  refine ⟨Γ, by simp [Γ, norm_smul, inv_mul_cancel₀ hvn.ne'], le_antisymm (fun w hw ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((groundSpace H E₀).smul_mem _ v.property)))⟩
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  refine Submodule.mem_span_singleton.mpr ⟨c * (‖(v : EuclideanSpace ℂ n)‖ : ℂ), ?_⟩
  dsimp only [Γ]; rw [smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hvn.ne',
    Complex.ofReal_one, mul_one]; exact congrArg Subtype.val hc

private theorem vecMulVec_eq_of_mem_span_unit {n : Type*} [Fintype n]
    {Γ Ω : EuclideanSpace ℂ n} (hΓ : ‖Γ‖ = 1) (hΩ : ‖Ω‖ = 1) (hmem : Ω ∈ Submodule.span ℂ {Γ}) :
    vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) =
      vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hc : ‖c‖ = 1 := by simpa [norm_smul, hΓ] using hΩ
  have hsc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  simp only [WithLp.ofLp_smul, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, hsc, one_smul]

private theorem integral_wordMeasure_prod {m L : ℕ} [NeZero L] (f : Fin L → ℝ) :
    ∫ w, (∏ k : Fin m, f (w k)) ∂wordMeasure m L = ((L : ℝ)⁻¹ * ∑ i : Fin L, f i) ^ m := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_wordMeasure_singleton, smul_eq_mul, ← Finset.mul_sum]
  rw [← Fintype.sum_pow f m, ← inv_pow, ← mul_pow]

/-! ### The commuting `(2 r + 1)`-qubit counterexample -/

/-- Single-qubit number operator `N_s = |1⟩⟨1|_s` (`lvv13_sampling_ground_energy.tex`, §2). -/
def siteNumberOp (L : ℕ) (s : Fin L) : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ :=
  Matrix.diagonal fun σ ↦ ((σ s).val : ℂ)

/-- Diagonal bond energy on `Fin (2 * r)` (`eq:lvv_sampling_chain`). -/
noncomputable def counterexampleBondEnergy (r : ℕ) (i : Fin (2 * r))
    (σ : Fin (2 * r + 1) → Fin 2) : ℝ :=
  if Even i.val then (1 / 8 : ℝ) * ((σ ⟨i.val, by omega⟩).val : ℝ) +
      (3 / 4 : ℝ) * ((σ ⟨i.val + 1, by omega⟩).val : ℝ)
  else (1 / 2 : ℝ) * (1 - ((σ ⟨i.val, by omega⟩).val : ℝ)) +
      (1 / 8 : ℝ) * ((σ ⟨i.val + 1, by omega⟩).val : ℝ)

/-- Commuting `(2 * r + 1)`-qubit bond interaction with zero local minima, ground energy `r / 2`,
and exact gap `1 / 8` (`lvv13_sampling_ground_energy.tex`, §2, `eq:lvv_sampling_chain`). -/
noncomputable def counterexampleInteraction (r : ℕ) : ManyBody.BondInteraction (2 * r + 1) 2 where
  term i := Matrix.diagonal fun σ ↦ (counterexampleBondEnergy r i σ : ℂ)
  mem i := ManyBody.diagonal_mem_supportedOperators fun _ _ h ↦ by
    simp only [counterexampleBondEnergy, h ⟨i.val, by omega⟩ (by simp [mem_interval]),
      h ⟨i.val + 1, by omega⟩ (by simp [mem_interval])]

/-- Computational basis state `|0 ⋯ 0⟩` on `2 * r + 1` qubits (`§2`). -/
noncomputable def counterexampleGroundVector (r : ℕ) :
    EuclideanSpace ℂ (Fin (2 * r + 1) → Fin 2) :=
  EuclideanSpace.single (0 : Fin (2 * r + 1) → Fin 2) 1

/-- Count `B(w)` of odd bond letters in a word `w` (`§3`). -/
def counterexampleOddCount {r m : ℕ} (w : Fin m → Fin (2 * r + 1)) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ Odd (w k).val).card

/-- Fraction `p = r / (2 * r + 1)` of odd bond letters (`§3`). -/
noncomputable def counterexampleOddRate (r : ℕ) : ℝ := (r : ℝ) / ((2 * r + 1 : ℕ) : ℝ)

/-- Ground-state eigenvalue `Z(w) = C^m 2^{-B(w)}` of `C^m P_w` (`eq:lvv_sampling_word_law`). -/
noncomputable def counterexampleWordEigenvalue (r : ℕ) {m : ℕ} (w : Fin m → Fin (2 * r + 1)) : ℝ :=
  powerNormalization (2 * r + 1) ((r : ℝ) / 2) ^ m * ((2 : ℝ) ^ counterexampleOddCount w)⁻¹

/-- Fractional-moment decay factor `α_p = (1 - p + p / √2) / √(1 - p / 2)`
(`eq:lvv_sampling_fractional_moment`). -/
noncomputable def counterexampleDecayFactor (p : ℝ) : ℝ :=
  (1 - p + p / Real.sqrt 2) / Real.sqrt (1 - p / 2)

/-- Even bond term `H_{2 j} = (1 / 8) N_{2 j} + (3 / 4) N_{2 j + 1}` (`eq:lvv_sampling_chain`). -/
theorem counterexampleInteraction_term_even (r : ℕ) (j : Fin r) :
    (counterexampleInteraction r).term ⟨2 * j.val, by omega⟩ =
      (1 / 8 : ℂ) • siteNumberOp (2 * r + 1) ⟨2 * j.val, by omega⟩ +
        (3 / 4 : ℂ) • siteNumberOp (2 * r + 1) ⟨2 * j.val + 1, by omega⟩ := by
  ext σ τ; by_cases h : σ = τ
  · subst h; simp only [Nat.add_one_sub_one, counterexampleInteraction, counterexampleBondEnergy,
      one_div, even_two, Even.mul_right, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_div,
      diagonal_apply_eq, siteNumberOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [counterexampleInteraction, siteNumberOp, h]

/-- Odd bond term `H_{2 j + 1} = (1 / 2) (1 - N_{2 j + 1}) + (1 / 8) N_{2 j + 2}`. -/
theorem counterexampleInteraction_term_odd (r : ℕ) (j : Fin r) :
    (counterexampleInteraction r).term ⟨2 * j.val + 1, by omega⟩ =
      (1 / 2 : ℂ) • (1 - siteNumberOp (2 * r + 1) ⟨2 * j.val + 1, by omega⟩) +
        (1 / 8 : ℂ) • siteNumberOp (2 * r + 1) ⟨2 * j.val + 2, by omega⟩ := by
  ext σ τ; have hodd : ¬ Even (2 * j.val + 1) := Nat.not_even_iff_odd.mpr ⟨j.val, rfl⟩
  by_cases h : σ = τ
  · subst h; simp only [Nat.add_one_sub_one, counterexampleInteraction, counterexampleBondEnergy,
      one_div, hodd, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast,
      diagonal_apply_eq, siteNumberOp, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      one_apply_eq, smul_eq_mul]
  · simp [counterexampleInteraction, siteNumberOp, h]

private theorem counterexampleBondEnergy_bounds (r : ℕ) (i : Fin (2 * r))
    (σ : Fin (2 * r + 1) → Fin 2) :
    0 ≤ counterexampleBondEnergy r i σ ∧ counterexampleBondEnergy r i σ ≤ 7 / 8 := by
  have hb : ∀ x : Fin 2, (0 : ℝ) ≤ (x.val : ℝ) ∧ (x.val : ℝ) ≤ 1 := fun x ↦
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show x.val ≤ 1 by omega)⟩
  have h0 := hb (σ ⟨i.val, by omega⟩); have h1 := hb (σ ⟨i.val + 1, by omega⟩)
  unfold counterexampleBondEnergy; split_ifs <;> constructor <;> linarith

/-- Every bond term is positive semidefinite (`lvv13_sampling_ground_energy.tex`, §2). -/
theorem counterexampleInteraction_term_posSemidef (r : ℕ) (i : Fin (2 * r)) :
    ((counterexampleInteraction r).term i).PosSemidef := by
  rw [counterexampleInteraction, Matrix.posSemidef_diagonal_iff]
  exact fun σ ↦ Complex.le_def.mpr ⟨(counterexampleBondEnergy_bounds r i σ).1, by simp⟩

/-- Every bond term satisfies `H_i ≤ (7 / 8) I` (`lvv13_sampling_ground_energy.tex`, §2). -/
theorem counterexampleInteraction_term_le_seven_eighths (r : ℕ) (i : Fin (2 * r)) :
    (counterexampleInteraction r).term i ≤ ((7 / 8 : ℝ) : ℂ) • 1 :=
  (diagonal_le_smul_one_iff _ _).mpr fun σ ↦ (counterexampleBondEnergy_bounds r i σ).2

/-- Every bond term satisfies `H_i ≤ I` (`lvv13_sampling_ground_energy.tex`, §2). -/
theorem counterexampleInteraction_term_le_one (r : ℕ) (i : Fin (2 * r)) :
    (counterexampleInteraction r).term i ≤ 1 := by
  simpa [counterexampleInteraction] using
    (diagonal_le_smul_one_iff (counterexampleBondEnergy r i) 1).mpr fun σ ↦
      (counterexampleBondEnergy_bounds r i σ).2.trans (by norm_num)

/-- All bond terms commute pairwise (`lvv13_sampling_ground_energy.tex`, §2). -/
theorem counterexampleInteraction_term_commute (r : ℕ) (i j : Fin (2 * r)) :
    Commute ((counterexampleInteraction r).term i) ((counterexampleInteraction r).term j) := by
  simp only [Commute, SemiconjBy, counterexampleInteraction, Matrix.diagonal_mul_diagonal]
  congr 1; funext σ; ring

/-- Every bond term has minimum eigenvalue `0` (`lvv13_sampling_ground_energy.tex`, §2). -/
theorem minEigenvalue_counterexampleInteraction_term (r : ℕ) (i : Fin (2 * r)) :
    minEigenvalue (counterexampleInteraction_term_posSemidef r i).isHermitian = 0 := by
  have hpsd := counterexampleInteraction_term_posSemidef r i; have hH := hpsd.isHermitian
  refine le_antisymm ?_ (by obtain ⟨k, hk⟩ := minEigenvalue_achieved hH; rw [← hk]
                            exact hpsd.eigenvalues_nonneg k)
  let σ₀ : Fin (2 * r + 1) → Fin 2 :=
    if Even i.val then 0 else Function.update 0 ⟨i.val, by omega⟩ 1
  have hval : counterexampleBondEnergy r i σ₀ = 0 := by
    unfold counterexampleBondEnergy; by_cases he : Even i.val
    · simp [he, σ₀]
    · simp [he, σ₀, show (⟨i.val + 1, by omega⟩ : Fin (2 * r + 1)) ≠ ⟨i.val, by omega⟩ from
        fun h ↦ by have := congrArg Fin.val h; simp at this]
  obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp
    ((ManyBody.hasEigenvalue_toEuclideanLin_diagonal_iff _ 0).mpr ⟨σ₀, by simp [hval]⟩)
  exact (minEigenvalue_le hH k).trans_eq (by exact_mod_cast hk.symm)

private noncomputable def counterexampleTotalEnergy (r : ℕ) (σ : Fin (2 * r + 1) → Fin 2) : ℝ :=
  (r : ℝ) / 2 + (1 / 8 : ℝ) * (((σ 0).val : ℝ) + ((σ (Fin.last (2 * r))).val : ℝ)) +
    (1 / 4 : ℝ) * ∑ s : Fin (2 * r + 1) with 0 < s.val ∧ s.val < 2 * r, ((σ s).val : ℝ)

private theorem sum_bond_range (b : ℕ → ℝ) : ∀ r : ℕ, 1 ≤ r →
    ∑ k ∈ Finset.range (2 * r),
        (if Even k then (1 / 8 : ℝ) * b k + (3 / 4 : ℝ) * b (k + 1)
         else (1 / 2 : ℝ) * (1 - b k) + (1 / 8 : ℝ) * b (k + 1)) =
      (r : ℝ) / 2 + (1 / 8 : ℝ) * (b 0 + b (2 * r)) +
        (1 / 4 : ℝ) * ∑ s ∈ Finset.Ico 1 (2 * r), b s
  | 0, hr => by omega
  | 1, _ => by rw [show Finset.Ico 1 2 = {1} by decide]; simp [Finset.sum_range_succ]; ring
  | r + 2, _ => by
    have hev : Even (2 * (r + 1)) := ⟨r + 1, by omega⟩
    have hodd : ¬ Even (2 * (r + 1) + 1) := Nat.not_even_iff_odd.mpr ⟨r + 1, rfl⟩
    rw [show 2 * (r + 2) = 2 * (r + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_bond_range b (r + 1) (by omega),
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      ite_eq_left hev, ite_eq_right hodd]
    push_cast; ring

private theorem counterexampleInteraction_hamiltonian_eq_diagonal (r : ℕ) (hr : 1 ≤ r) :
    (counterexampleInteraction r).hamiltonian =
      Matrix.diagonal fun σ ↦ (counterexampleTotalEnergy r σ : ℂ) := by
  ext σ τ; simp only [ManyBody.LocalInteraction.hamiltonian, counterexampleInteraction,
    Matrix.sum_apply]
  by_cases h : σ = τ
  · subst h; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_sum]; congr 1
    let b : ℕ → ℝ := fun k ↦ if hk : k < 2 * r + 1 then ((σ ⟨k, hk⟩).val : ℝ) else 0
    change (∑ i : Fin (2 * r), counterexampleBondEnergy r i σ) = _
    rw [show ∑ i : Fin (2 * r), counterexampleBondEnergy r i σ = ∑ k ∈ Finset.range (2 * r),
        (if Even k then (1 / 8 : ℝ) * b k + (3 / 4 : ℝ) * b (k + 1)
         else (1 / 2 : ℝ) * (1 - b k) + (1 / 8 : ℝ) * b (k + 1)) by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [counterexampleBondEnergy, b, show i.val < 2 * r + 1 by omega,
          show i.val + 1 < 2 * r + 1 by omega, dite_true], sum_bond_range b r hr]
    have hIco : ∑ s ∈ Finset.Ico 1 (2 * r), b s =
        ∑ s : Fin (2 * r + 1) with 0 < s.val ∧ s.val < 2 * r, ((σ s).val : ℝ) :=
      Finset.sum_bij' (fun k hk ↦ ⟨k, by have := (Finset.mem_Ico.mp hk).2; omega⟩) (fun s _ ↦ s.val)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Ico.mp hk; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩)
        (fun s hs ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2.1,
          (Finset.mem_filter.mp hs).2.2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ Fin.ext rfl) fun k hk ↦ by
          simp only [b, show k < 2 * r + 1 by have := (Finset.mem_Ico.mp hk).2; omega, dite_true]
    rw [hIco, show b 0 = ((σ 0).val : ℝ) by simp [b],
      show b (2 * r) = ((σ (Fin.last (2 * r))).val : ℝ) by simp [b]; rfl]; rfl
  · simp only [Nat.add_one_sub_one, ne_eq, h, not_false_eq_true, diagonal_apply_ne,
      Finset.sum_const_zero]

/-- Exact total Hamiltonian:
`H = (r / 2) I + (1 / 8) (N_0 + N_{2 r}) + (1 / 4) ∑_{0 < s < 2 r} N_s`
(`eq:lvv_sampling_hamiltonian`). -/
theorem counterexampleInteraction_hamiltonian (r : ℕ) (hr : 1 ≤ r) :
    (counterexampleInteraction r).hamiltonian =
      (((r : ℝ) / 2 : ℝ) : ℂ) • 1 +
        (1 / 8 : ℂ) • (siteNumberOp (2 * r + 1) 0 +
          siteNumberOp (2 * r + 1) (Fin.last (2 * r))) +
        (1 / 4 : ℂ) • ∑ s : Fin (2 * r + 1) with 0 < s.val ∧ s.val < 2 * r,
          siteNumberOp (2 * r + 1) s := by
  rw [counterexampleInteraction_hamiltonian_eq_diagonal r hr]
  ext σ τ; by_cases h : σ = τ
  · subst h; simp only [counterexampleTotalEnergy, one_div, Fin.val_pos_iff, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_sum, diagonal_apply_eq, siteNumberOp, diagonal_add,
      Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.sum_apply]
  · simp [siteNumberOp, Matrix.sum_apply, h]

/-- The ground state `|0 ⋯ 0⟩` is a unit vector. -/
theorem norm_counterexampleGroundVector (r : ℕ) : ‖counterexampleGroundVector r‖ = 1 := by
  simp [counterexampleGroundVector]

private theorem counterexampleTotalEnergy_ge_of_ne_zero (r : ℕ) {σ : Fin (2 * r + 1) → Fin 2}
    (hσ : σ ≠ 0) : (r : ℝ) / 2 + 1 / 8 ≤ counterexampleTotalEnergy r σ := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hσ; simp only [Pi.zero_apply] at hs
  have hs1 : ((σ s).val : ℝ) = 1 := by exact_mod_cast (show (σ s).val = 1 by omega)
  have hnn : ∀ t : Fin (2 * r + 1), 0 ≤ ((σ t).val : ℝ) := fun _ ↦ Nat.cast_nonneg _
  have hsum : 0 ≤ ∑ t : Fin (2 * r + 1) with 0 < t.val ∧ t.val < 2 * r, ((σ t).val : ℝ) :=
    Finset.sum_nonneg fun t _ ↦ hnn t
  unfold counterexampleTotalEnergy; by_cases h0 : s = 0
  · subst h0; linarith [hnn (Fin.last (2 * r))]
  · by_cases hlast : s = Fin.last (2 * r)
    · subst hlast; linarith [hnn 0]
    · have hmem : s ∈ Finset.univ.filter fun t : Fin (2 * r + 1) ↦ 0 < t.val ∧ t.val < 2 * r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h),
          lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) fun h ↦ hlast (Fin.ext h)⟩
      linarith only [Finset.single_le_sum (fun t _ ↦ hnn t) hmem, hnn 0, hnn (Fin.last (2 * r)),
        hs1, hnn, hmem]

/-- Ground space at energy `r / 2` is the line spanned by `|0 ⋯ 0⟩` (`§2`). -/
theorem groundSpace_counterexampleInteraction (r : ℕ) (hr : 1 ≤ r) :
    groundSpace (counterexampleInteraction r).hamiltonian ((r : ℝ) / 2) =
      Submodule.span ℂ {counterexampleGroundVector r} := by
  ext v
  rw [counterexampleInteraction_hamiltonian_eq_diagonal r hr,
    ManyBody.mem_groundSpace_diagonal_iff, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
  · ext σ; by_cases hσ : σ = 0
    · subst hσ; simp [counterexampleGroundVector]
    · have hne : (counterexampleTotalEnergy r σ : ℂ) ≠ (((r : ℝ) / 2 : ℝ) : ℂ) := by
        have := counterexampleTotalEnergy_ge_of_ne_zero r hσ
        exact_mod_cast (show counterexampleTotalEnergy r σ ≠ (r : ℝ) / 2 by linarith)
      simp [counterexampleGroundVector, hσ, hv σ hne]
  · rintro ⟨c, rfl⟩ σ hσ
    have hne : σ ≠ 0 := fun h ↦ hσ (by subst h; simp [counterexampleTotalEnergy])
    simp [counterexampleGroundVector, hne]

/-- Counterexample Hamiltonian is gapped at `E₀ = r / 2` with gap `Δ = 1 / 8` (`§2`). -/
theorem isGapped_counterexampleInteraction (r : ℕ) (hr : 1 ≤ r) :
    IsGapped (counterexampleInteraction r).hamiltonian ((r : ℝ) / 2) (1 / 8) := by
  rw [counterexampleInteraction_hamiltonian_eq_diagonal r hr, ManyBody.isGapped_diagonal_iff]
  refine ⟨⟨0, by simp [counterexampleTotalEnergy]⟩, fun σ ↦ ?_⟩
  by_cases hσ : σ = 0
  · left; subst hσ; simp [counterexampleTotalEnergy]
  · right; exact counterexampleTotalEnergy_ge_of_ne_zero r hσ

/-- Flipping qubit `0` attains the exact first excited energy `r / 2 + 1 / 8` (`§2`). -/
theorem hasEigenvalue_counterexampleInteraction_firstExcited (r : ℕ) (hr : 1 ≤ r) :
    Module.End.HasEigenvalue (toEuclideanLin (counterexampleInteraction r).hamiltonian)
      (((r : ℝ) / 2 + 1 / 8 : ℝ) : ℂ) := by
  let σ₁ : Fin (2 * r + 1) → Fin 2 := Function.update 0 0 1
  have hlast : Fin.last (2 * r) ≠ (0 : Fin (2 * r + 1)) := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hval : counterexampleTotalEnergy r σ₁ = (r : ℝ) / 2 + 1 / 8 := by
    have hsum : ∑ s : Fin (2 * r + 1) with 0 < s.val ∧ s.val < 2 * r, ((σ₁ s).val : ℝ) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hne : s ≠ 0 := fun h ↦ by have := (Finset.mem_filter.mp hs).2.1; subst h; simp at this
        simp [σ₁, hne]
    unfold counterexampleTotalEnergy; rw [hsum]; simp [σ₁, hlast]
  rw [counterexampleInteraction_hamiltonian_eq_diagonal r hr,
    ManyBody.hasEigenvalue_toEuclideanLin_diagonal_iff]
  exact ⟨σ₁, by exact_mod_cast hval⟩

/-- Exactness of the gap: no `Δ > 1 / 8` is a valid spectral gap (`§2`). -/
theorem not_isGapped_counterexampleInteraction_of_lt (r : ℕ) (hr : 1 ≤ r) {Δ : ℝ}
    (hΔ : 1 / 8 < Δ) : ¬ IsGapped (counterexampleInteraction r).hamiltonian ((r : ℝ) / 2) Δ := by
  intro hgap; rcases hgap.2 _ (hasEigenvalue_counterexampleInteraction_firstExcited r hr) with h | h
  · linarith [show (r : ℝ) / 2 + 1 / 8 = (r : ℝ) / 2 by exact_mod_cast h]
  · linarith [Complex.real_le_real.mp h]

/-! ### Ground-state eigenvalue, fractional moment, and sampling failure -/

/-- Normalization constant `C = (1 - p / 2)⁻¹` for `p = r / (2 * r + 1)` (`§3`). -/
theorem powerNormalization_counterexample (r : ℕ) :
    powerNormalization (2 * r + 1) ((r : ℝ) / 2) = (1 - counterexampleOddRate r / 2)⁻¹ := by
  simp only [powerNormalization, counterexampleOddRate, div_right_comm]

private theorem bondComplement_counterexample_apply_ground (r : ℕ) (i : Fin (2 * r + 1)) :
    toEuclideanLin (bondComplement (counterexampleInteraction r) i)
        (counterexampleGroundVector r) =
      (if Odd i.val then (1 / 2 : ℂ) else 1) • counterexampleGroundVector r := by
  have hdiag : bondComplement (counterexampleInteraction r) i = Matrix.diagonal fun σ ↦
      if hi : i.val < 2 * r then 1 - (counterexampleBondEnergy r ⟨i.val, hi⟩ σ : ℂ) else 1 := by
    ext σ τ; by_cases hi : i.val < 2 * r <;> by_cases h : σ = τ <;>
      simp [bondComplement, paddedBond, counterexampleInteraction, hi, h]
  apply WithLp.ofLp_injective 2; ext σ; rw [hdiag]
  by_cases hσ : σ = 0
  · subst hσ; by_cases hi : i.val < 2 * r
    · by_cases he : Even i.val
      · simp [toLpLin_apply, counterexampleGroundVector, hi, counterexampleBondEnergy, he,
          Nat.not_odd_iff_even.mpr he]
      · simp only [toLpLin_apply, counterexampleGroundVector, hi, dite_true,
          counterexampleBondEnergy, he, ite_false, Nat.not_even_iff_odd.mp he, ite_true,
          WithLp.ofLp_toLp, Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, Fin.val_zero, Nat.cast_zero, sub_zero, mul_one, mul_zero, add_zero]
        norm_num
    · have hnot : ¬ Odd i.val := by
        rw [show i.val = 2 * r by omega]; exact Nat.not_odd_iff_even.mpr ⟨r, by omega⟩
      simp [counterexampleGroundVector, hi, hnot]
  · split_ifs <;> simp [toLpLin_apply, counterexampleGroundVector, hσ]

/-- Ground-state eigenvalue `Z(w) = C^m 2^{-B(w)}` of `C^m P_w` (`§3`). -/
theorem toEuclideanLin_scaledBondComplementWord_counterexampleGroundVector (r m : ℕ)
    (w : Fin m → Fin (2 * r + 1)) :
    toEuclideanLin (scaledBondComplementWord (counterexampleInteraction r) ((r : ℝ) / 2) w)
        (counterexampleGroundVector r) =
      (counterexampleWordEigenvalue r w : ℂ) • counterexampleGroundVector r := by
  have hlist : ∀ l : List (Fin (2 * r + 1)),
      toEuclideanLin ((l.map (bondComplement (counterexampleInteraction r))).prod)
        (counterexampleGroundVector r) =
        (l.map fun i ↦ if Odd i.val then (1 / 2 : ℂ) else 1).prod •
          counterexampleGroundVector r := fun l ↦ by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, toLpLin_mul_same, LinearMap.comp_apply, ih,
        map_smul, bondComplement_counterexample_apply_ground, smul_smul, mul_comm]
  have hword : toEuclideanLin (bondComplementWord (counterexampleInteraction r) w)
      (counterexampleGroundVector r) =
      ((((2 : ℝ) ^ counterexampleOddCount w)⁻¹ : ℝ) : ℂ) • counterexampleGroundVector r := by
    rw [show bondComplementWord (counterexampleInteraction r) w =
      ((List.ofFn w).map (bondComplement (counterexampleInteraction r))).prod by
        rw [bondComplementWord, List.map_ofFn]; rfl, hlist, List.map_ofFn, List.prod_ofFn]
    congr 1; change (∏ k : Fin m, if Odd (w k).val then (1 / 2 : ℂ) else 1) = _
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, counterexampleOddCount]
    push_cast; rw [one_div, inv_pow]
  rw [scaledBondComplementWord, ← Complex.coe_smul, map_smul, LinearMap.smul_apply, hword,
    smul_smul, counterexampleWordEigenvalue]; push_cast; rfl

private theorem sum_ite_odd_fin (r : ℕ) (a b : ℝ) :
    ∑ i : Fin (2 * r + 1), (if Odd i.val then a else b) = (r : ℝ) * a + ((r + 1 : ℕ) : ℝ) * b := by
  have hodd : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ Odd i.val).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.val / 2, by obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun i hi j hj hij ↦ ?_) fun j _ ↦
        ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.val, rfl⟩⟩,
          Fin.ext (by dsimp; omega)⟩
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2; obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hj).2
    have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val hij
    exact Fin.ext (by omega)
  rw [Finset.card_univ, Fintype.card_fin] at hodd
  have hnot : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ ¬ Odd i.val).card = r + 1 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * r + 1)))) (p := fun i : Fin (2 * r + 1) ↦ Odd i.val)
    rw [hodd, Finset.card_univ, Fintype.card_fin] at hadd; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hodd, hnot, nsmul_eq_mul, nsmul_eq_mul]

private theorem counterexampleOddRate_bounds (r : ℕ) :
    0 ≤ counterexampleOddRate r ∧ counterexampleOddRate r < 1 / 2 ∧
      (1 ≤ r → (1 / 3 : ℝ) ≤ counterexampleOddRate r) := by
  unfold counterexampleOddRate; have hden : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
  exact ⟨by positivity, (div_lt_div_iff₀ hden (by norm_num)).mpr (by push_cast; linarith),
    fun hr ↦ (div_le_div_iff₀ (by norm_num) hden).mpr (by
      push_cast; linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr])⟩

private theorem counterexampleWordEigenvalue_eq_prod (r m : ℕ) (w : Fin m → Fin (2 * r + 1)) :
    counterexampleWordEigenvalue r w = ∏ k : Fin m,
      (powerNormalization (2 * r + 1) ((r : ℝ) / 2) *
        if Odd (w k).val then (1 / 2 : ℝ) else 1) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, one_div, inv_pow]; rfl

/-- Uniform-word mean `E[Z] = 1` (`eq:lvv_sampling_word_law`). -/
theorem integral_counterexampleWordEigenvalue (r m : ℕ) :
    ∫ w, counterexampleWordEigenvalue r w ∂wordMeasure m (2 * r + 1) = 1 := by
  simp_rw [counterexampleWordEigenvalue_eq_prod]
  rw [integral_wordMeasure_prod (f := fun i : Fin (2 * r + 1) ↦
      powerNormalization (2 * r + 1) ((r : ℝ) / 2) * if Odd i.val then (1 / 2 : ℝ) else 1),
    ← Finset.mul_sum, sum_ite_odd_fin, powerNormalization_counterexample]
  have h1p : 1 - counterexampleOddRate r / 2 = ((3 : ℝ) * r + 2) / (2 * (2 * r + 1)) := by
    unfold counterexampleOddRate; push_cast; have : (2 : ℝ) * r + 1 ≠ 0 := by positivity
    field_simp; ring
  have hbase : (((2 * r + 1 : ℕ) : ℝ))⁻¹ * ((1 - counterexampleOddRate r / 2)⁻¹ *
      ((r : ℝ) * (1 / 2) + ((r + 1 : ℕ) : ℝ) * 1)) = 1 := by
    rw [h1p]; push_cast
    have : (2 : ℝ) * r + 1 ≠ 0 := by positivity
    have : (3 : ℝ) * r + 2 ≠ 0 := by positivity
    field_simp; ring
  rw [hbase, one_pow]

/-- Square-root moment `E[√Z] = α_p^m` (`eq:lvv_sampling_fractional_moment`). -/
theorem integral_sqrt_counterexampleWordEigenvalue (r m : ℕ) :
    ∫ w, Real.sqrt (counterexampleWordEigenvalue r w) ∂wordMeasure m (2 * r + 1) =
      counterexampleDecayFactor (counterexampleOddRate r) ^ m := by
  have h1p : 0 < 1 - counterexampleOddRate r / 2 := by
    linarith [(counterexampleOddRate_bounds r).2.1]
  have hC : 0 ≤ powerNormalization (2 * r + 1) ((r : ℝ) / 2) := by
    rw [powerNormalization_counterexample]; exact inv_nonneg.mpr h1p.le
  let f : Fin (2 * r + 1) → ℝ := fun i ↦
    Real.sqrt (powerNormalization (2 * r + 1) ((r : ℝ) / 2)) *
      if Odd i.val then (Real.sqrt 2)⁻¹ else 1
  have hsqrt : ∀ w : Fin m → Fin (2 * r + 1),
      Real.sqrt (counterexampleWordEigenvalue r w) = ∏ k : Fin m, f (w k) := fun w ↦
    (Real.sqrt_eq_iff_eq_sq (by rw [counterexampleWordEigenvalue_eq_prod]
                                exact Finset.prod_nonneg fun k _ ↦ by split_ifs <;> positivity)
      (Finset.prod_nonneg fun k _ ↦ by dsimp only [f]; split_ifs <;> positivity)).mpr (by
        rw [counterexampleWordEigenvalue_eq_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun k _ ↦ by
          dsimp only [f]; rw [mul_pow, Real.sq_sqrt hC]; split_ifs <;> simp [inv_pow, one_div])
  simp_rw [hsqrt]; rw [integral_wordMeasure_prod f]; congr 1; dsimp only [f]
  rw [← Finset.mul_sum, sum_ite_odd_fin, powerNormalization_counterexample, Real.sqrt_inv,
    counterexampleDecayFactor]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrtp : Real.sqrt (1 - counterexampleOddRate r / 2) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  unfold counterexampleOddRate at hsqrtp ⊢; push_cast at hsqrtp ⊢
  have : (2 : ℝ) * r + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Identity `α_p² = 1 - p (1 - p) (1 - 1 / √2)² / (1 - p / 2)` (`eq:lvv_sampling_moment_decay`). -/
theorem counterexampleDecayFactor_sq_eq (p : ℝ) (hp : p < 2) :
    counterexampleDecayFactor p ^ 2 =
      1 - p * (1 - p) * (1 - 1 / Real.sqrt 2) ^ 2 / (1 - p / 2) := by
  have h1p : 0 < 1 - p / 2 := by linarith
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold counterexampleDecayFactor; rw [div_pow, Real.sq_sqrt h1p.le]; field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Uniform decay bound `α_p² ≤ 95 / 96` for `r ≥ 1` (`eq:lvv_sampling_moment_decay`). -/
theorem counterexampleDecayFactor_sq_le (r : ℕ) (hr : 1 ≤ r) :
    counterexampleDecayFactor (counterexampleOddRate r) ^ 2 ≤ 95 / 96 := by
  obtain ⟨_, hp_hi, hp_lo⟩ := counterexampleOddRate_bounds r
  have hp_lo := hp_lo hr; rw [counterexampleDecayFactor_sq_eq _ (by linarith)]
  have hsqrt : (4 : ℝ) / 3 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
    have := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
      (show (1 : ℝ) ≤ 3 / 4 * Real.sqrt 2 by linarith)
    linarith
  have hnum : (1 / 96 : ℝ) ≤
      counterexampleOddRate r * (1 - counterexampleOddRate r) * (1 - 1 / Real.sqrt 2) ^ 2 := by
    have : (1 / 6 : ℝ) ≤ counterexampleOddRate r * (1 - counterexampleOddRate r) := by
      nlinarith only [hp_hi, hp_lo]
    nlinarith only [this, show (1 / 16 : ℝ) ≤ (1 - 1 / Real.sqrt 2) ^ 2 by nlinarith]
  have hfrac : (1 / 96 : ℝ) ≤
      counterexampleOddRate r * (1 - counterexampleOddRate r) * (1 - 1 / Real.sqrt 2) ^ 2 /
        (1 - counterexampleOddRate r / 2) := (le_div_iff₀ (by linarith only [hp_hi, hp_lo])).mpr (by
            linarith only [hp_hi, hp_lo, hnum])
  linarith only [hfrac]

/-- Non-concentration of `sampledProjector` on the counterexample: whenever `⟨Γ, A Γ⟩ = 1`,
`P(‖K - A‖ ≤ 1 / (2 r + 1)) ≤ √(2 ℓ) (95 / 96)^{m / 2}` (`eq:lvv_sampling_failure`). -/
theorem measureReal_norm_sampledProjector_sub_le_counterexample (r ℓ m : ℕ) (hr : 1 ≤ r) [NeZero ℓ]
    (A : Matrix (Fin (2 * r + 1) → Fin 2) (Fin (2 * r + 1) → Fin 2) ℂ)
    (hA : ⟪counterexampleGroundVector r,
      toEuclideanLin A (counterexampleGroundVector r)⟫_ℂ = 1) :
    (sampleMeasure ℓ m (2 * r + 1)).real
        {ω | ‖sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω - A‖ ≤
          1 / ((2 * r + 1 : ℕ) : ℝ)} ≤
      Real.sqrt (2 * (ℓ : ℝ)) * (95 / 96 : ℝ) ^ ((m : ℝ) / 2) := by
  let Z : (Fin m → Fin (2 * r + 1)) → ℝ := counterexampleWordEigenvalue r
  let Y : (Fin ℓ → Fin m → Fin (2 * r + 1)) → ℝ := fun ω ↦ (ℓ : ℝ)⁻¹ * ∑ t : Fin ℓ, Z (ω t)
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.pos_of_neZero ℓ)
  have hZ0 : ∀ w, 0 ≤ Z w := fun w ↦ mul_nonneg (pow_nonneg (by
    rw [powerNormalization_counterexample]
    exact inv_nonneg.mpr (by linarith [(counterexampleOddRate_bounds r).2.1])) m) (by positivity)
  have hKΓ : ∀ ω, toEuclideanLin (sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω)
      (counterexampleGroundVector r) = (Y ω : ℂ) • counterexampleGroundVector r := fun ω ↦ by
    rw [sampledProjector_eq_average, ← Complex.coe_smul, map_smul, LinearMap.smul_apply,
      map_sum, LinearMap.sum_apply]
    simp_rw [toEuclideanLin_scaledBondComplementWord_counterexampleGroundVector]
    rw [← Finset.sum_smul, smul_smul]; dsimp only [Y]; push_cast; rfl
  have hsub : {ω : Fin ℓ → Fin m → Fin (2 * r + 1) |
      ‖sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω - A‖ ≤
        1 / ((2 * r + 1 : ℕ) : ℝ)} ⊆ {ω | (Real.sqrt 2)⁻¹ ≤ Real.sqrt (Y ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    set M := sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω - A
    have hdiff : |Y ω - 1| ≤ ‖M‖ := by
      have hinner : ⟪counterexampleGroundVector r,
          toEuclideanLin M (counterexampleGroundVector r)⟫_ℂ = (Y ω : ℂ) - 1 := by
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, hKΓ, inner_smul_right,
          inner_self_eq_norm_sq_to_K, norm_counterexampleGroundVector, hA]; simp
      rw [show |Y ω - 1| = ‖(Y ω : ℂ) - 1‖ by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
        ← hinner]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (Matrix.norm_toEuclideanLin_apply_le M _) (norm_nonneg _)).trans_eq
        (by rw [norm_counterexampleGroundVector]; ring))
    have hhalf : 1 / ((2 * r + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ 2 * r + 1 by omega))
    rw [show (Real.sqrt 2)⁻¹ = Real.sqrt (1 / 2) by rw [one_div, Real.sqrt_inv]]
    exact Real.sqrt_le_sqrt (by linarith only [(abs_le.mp (hdiff.trans hω)).1, hω, hdiff, hhalf])
  have hint_le : ∫ ω, Real.sqrt (Y ω) ∂sampleMeasure ℓ m (2 * r + 1) ≤
      Real.sqrt (ℓ : ℝ) * counterexampleDecayFactor (counterexampleOddRate r) ^ m := by
    refine (integral_mono (g := fun ω ↦ (Real.sqrt (ℓ : ℝ))⁻¹ * ∑ t : Fin ℓ, Real.sqrt (Z (ω t)))
      Integrable.of_finite Integrable.of_finite fun ω ↦ by
        dsimp only [Y]; rw [Real.sqrt_mul (inv_nonneg.mpr hℓpos.le), Real.sqrt_inv]
        exact mul_le_mul_of_nonneg_left (sqrt_finset_sum_le_sum_sqrt Finset.univ
          (fun t ↦ Z (ω t)) fun t _ ↦ hZ0 _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, sampleMeasure,
      Finset.sum_congr rfl fun t _ ↦ (integral_comp_eval
        (μ := fun _ : Fin ℓ ↦ wordMeasure m (2 * r + 1)) (i := t) (f := fun w ↦ Real.sqrt (Z w))
        (measurable_of_countable _).aestronglyMeasurable).trans
        (integral_sqrt_counterexampleWordEigenvalue r m)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1; have hsq : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓpos).ne'
    field_simp; exact (Real.sq_sqrt hℓpos.le).symm
  have hα0 : 0 ≤ counterexampleDecayFactor (counterexampleOddRate r) := by
    obtain ⟨hp0, hph, _⟩ := counterexampleOddRate_bounds r
    exact div_nonneg
        (by linarith only [div_nonneg hp0 (Real.sqrt_nonneg 2), hp0, hph]) (Real.sqrt_nonneg _)
  have hα_pow : counterexampleDecayFactor (counterexampleOddRate r) ^ m ≤
      (95 / 96 : ℝ) ^ ((m : ℝ) / 2) :=
    (pow_le_pow_left₀ hα0 ((Real.le_sqrt hα0 (by norm_num)).mpr
      (counterexampleDecayFactor_sq_le r hr)) m).trans_eq
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmarkov := mul_le_mul_of_nonneg_left
    (mul_meas_ge_le_integral_of_nonneg (μ := sampleMeasure ℓ m (2 * r + 1))
      (f := fun ω ↦ Real.sqrt (Y ω)) (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      Integrable.of_finite (Real.sqrt 2)⁻¹) hsqrt2.le
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt2.ne', one_mul] at hmarkov
  refine ((measureReal_mono hsub).trans (hmarkov.trans ?_)).trans
    (mul_le_mul_of_nonneg_left hα_pow (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (by norm_num), mul_assoc]; exact mul_le_mul_of_nonneg_left hint_le hsqrt2.le

/-- Failure bound against `powerProjector` (`eq:lvv_sampling_failure`). -/
theorem measureReal_norm_sampledProjector_sub_powerProjector_le_counterexample
    (r ℓ m : ℕ) (hr : 1 ≤ r) [NeZero ℓ] :
    (sampleMeasure ℓ m (2 * r + 1)).real
        {ω | ‖sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω -
          powerProjector (counterexampleInteraction r).hamiltonian (2 * r + 1)
            ((r : ℝ) / 2) m‖ ≤ 1 / ((2 * r + 1 : ℕ) : ℝ)} ≤
      Real.sqrt (2 * (ℓ : ℝ)) * (95 / 96 : ℝ) ^ ((m : ℝ) / 2) :=
  measureReal_norm_sampledProjector_sub_le_counterexample r ℓ m hr _ (by
    rw [powerProjector_apply_ground (by omega) (counterexampleInteraction r)
      (counterexampleInteraction_term_posSemidef r) (counterexampleInteraction_term_le_one r)
      (norm_counterexampleGroundVector r) (isGapped_counterexampleInteraction r hr)
      (groundSpace_counterexampleInteraction r hr) (by norm_num) m,
      inner_self_eq_norm_sq_to_K, norm_counterexampleGroundVector]; norm_num)

/-- Failure bound against `|Γ⟩⟨Γ|` (`eq:lvv_sampling_failure`). -/
theorem measureReal_norm_sampledProjector_sub_groundProjection_le_counterexample
    (r ℓ m : ℕ) (hr : 1 ≤ r) [NeZero ℓ] :
    (sampleMeasure ℓ m (2 * r + 1)).real
        {ω | ‖sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω -
          vecMulVec (WithLp.ofLp (counterexampleGroundVector r))
            (star (WithLp.ofLp (counterexampleGroundVector r)))‖ ≤
          1 / ((2 * r + 1 : ℕ) : ℝ)} ≤
      Real.sqrt (2 * (ℓ : ℝ)) * (95 / 96 : ℝ) ^ ((m : ℝ) / 2) :=
  measureReal_norm_sampledProjector_sub_le_counterexample r ℓ m hr _ (by
    rw [toEuclideanLin_vecMulVec_star_self_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_counterexampleGroundVector]; norm_num)

/-- For every fixed polynomial `ℓ(r) ≤ C (2 r + 1)^d` and linear `m(r) ≥ c (2 r + 1)` (`c > 0`),
the uniform-sampler success probability tends to `0` (`§3`). -/
theorem tendsto_measureReal_norm_sampledProjector_sub_counterexample_zero
    {C c : ℝ} (hc : 0 < c) (d : ℕ) (ℓ m : ℕ → ℕ)
    (hℓpos : ∀ r, 1 ≤ r → 0 < ℓ r)
    (hℓpoly : ∀ r, 1 ≤ r → (ℓ r : ℝ) ≤ C * ((2 * r + 1 : ℕ) : ℝ) ^ d)
    (hmlin : ∀ r, 1 ≤ r → c * ((2 * r + 1 : ℕ) : ℝ) ≤ (m r : ℝ))
    (A : ∀ r, Matrix (Fin (2 * r + 1) → Fin 2) (Fin (2 * r + 1) → Fin 2) ℂ)
    (hA : ∀ r, ⟪counterexampleGroundVector r,
      toEuclideanLin (A r) (counterexampleGroundVector r)⟫_ℂ = 1) :
    Filter.Tendsto (fun r ↦
      (sampleMeasure (ℓ r) (m r) (2 * r + 1)).real
        {ω | ‖sampledProjector (counterexampleInteraction r) ((r : ℝ) / 2) ω - A r‖ ≤
          1 / ((2 * r + 1 : ℕ) : ℝ)})
      Filter.atTop (nhds 0) := by
  set a : ℝ := (c / 2) * (-Real.log (95 / 96))
  have ha : 0 < a := mul_pos (half_pos hc) (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)))
  set K : ℝ := Real.sqrt (2 * max C 0) / a ^ d
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds (x := K).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
        (Filter.Tendsto.const_mul_atTop ha <| tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun r ↦ show r ≤ 2 * r + 1 by omega) Filter.tendsto_id))))
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  have : NeZero (ℓ r) := ⟨(hℓpos r hr).ne'⟩
  have hpow1 : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ d :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * r + 1 by omega))
  have hsqrt_le : Real.sqrt (2 * (ℓ r : ℝ)) ≤
      Real.sqrt (2 * max C 0) * ((2 * r + 1 : ℕ) : ℝ) ^ d :=
    (Real.sqrt_le_sqrt (show 2 * (ℓ r : ℝ) ≤
      (2 * max C 0) * (((2 * r + 1 : ℕ) : ℝ) ^ d) ^ 2 by
        have := (hℓpoly r hr).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
        nlinarith only [le_max_right C 0, hpow1, this])).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
  have hexp_le : (95 / 96 : ℝ) ^ ((m r : ℝ) / 2) ≤ Real.exp (-(a * ((2 * r + 1 : ℕ) : ℝ))) :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show c * ((2 * r + 1 : ℕ) : ℝ) / 2 ≤ (m r : ℝ) / 2 by
          linarith only [hmlin r hr, hmlin, hr])).trans_eq
      (by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [a]; ring)
  refine (measureReal_norm_sampledProjector_sub_le_counterexample r (ℓ r) (m r) hr (A r)
    (hA r)).trans ((mul_le_mul hsqrt_le hexp_le (by positivity) (by positivity)).trans_eq ?_)
  have had : a ^ d ≠ 0 := (pow_pos ha d).ne'; rw [mul_pow]; dsimp only [K]; field_simp

/-! ### Ground-line extensions of the sampled projector -/

/-- Squared normalization `C^{2 m} ≤ L² Q^{2 E₀ / Δ}` at `m = ⌈((L - E₀) / Δ) log Q⌉`
(`eq:lvv_sampling_energy_dependence`). -/
theorem powerNormalization_pow_two_mul_ceil_le {L : ℕ} [NeZero L] {E₀ Δ Q : ℝ}
    (hE₀ : 0 ≤ E₀) (hE₀L : E₀ + 1 ≤ L) (hΔ : 0 < Δ) (hQ : 1 ≤ Q) :
    powerNormalization L E₀ ^ (2 * ⌈((L - E₀) / Δ) * Real.log Q⌉₊) ≤
      (L : ℝ) ^ 2 * Q ^ (2 * E₀ / Δ) := by
  have hQpos : 0 < Q := by linarith
  have hbase := powerNormalization_pow_ceil_le (L := L) hE₀ hE₀L hΔ
    (one_div_pos.mpr hQpos) (div_le_one_of_le₀ hQ hQpos.le)
  rw [one_div_one_div] at hbase; rw [Nat.mul_comm, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans
    (one_le_powerNormalization hE₀ (by linarith))) _) hbase 2).trans_eq
    (by rw [mul_pow, ← Real.rpow_natCast (Q ^ (E₀ / Δ)) 2, ← Real.rpow_mul hQpos.le]
        congr 2; push_cast; ring)

/-- Explicit positive sample count retaining `L² Q^{2 E₀ / Δ}` (`§§4, 7`). -/
noncomputable def sampledProjectorEnergyWordCount (q L : ℕ) (E₀ Δ Q : ℝ) : ℕ :=
  ⌈10 * ((L : ℝ) ^ 2 * Q ^ (2 * E₀ / Δ)) * Q ^ 2 *
    Real.log (8 * (q : ℝ) ^ L * (L : ℝ) ^ 3)⌉₊ + 1

instance (q L : ℕ) (E₀ Δ Q : ℝ) : NeZero (sampledProjectorEnergyWordCount q L E₀ Δ Q) :=
  ⟨Nat.succ_ne_zero _⟩

/-- Operator Schmidt rank bound `ℓ q^{2 u}` across every cut when every letter count is `< u`
(`lvv13_sampling_ground_energy.tex`, §7). -/
theorem operatorSchmidtRank_cutOperator_sampledProjector_le {L q ℓ m u : ℕ}
    (hq : 1 ≤ q) (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ)
    (I : Fin ℓ → Fin m → Fin L) (hI : ∀ t j, letterCount (I t) j < u) (k : ℕ) :
    Matrix.operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 k) (sampledProjector Φ E₀ I)) ≤ ℓ * q ^ (2 * u) := by
  have hcut : ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k)
      (sampledProjector Φ E₀ I) = (((powerNormalization L E₀ ^ m * (ℓ : ℝ)⁻¹ : ℝ) : ℂ)) •
        ∑ t : Fin ℓ, ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k)
          (bondComplementWord Φ (I t)) := by
    ext x y; simp only [ManyBody.cutOperator, sampledProjector, reindex_apply, submatrix_apply,
        Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Finset.mul_sum, Complex.ofReal_pow, Complex.ofReal_mul, smul_eq_mul,
        mul_assoc]
  rw [hcut]
  exact (Matrix.operatorSchmidtRank_smul_le _ _).trans
    ((Matrix.operatorSchmidtRank_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun t _ ↦
      operatorSchmidtRank_cutOperator_bondComplementWord_le_all hq Φ (I t)
        (fun j ↦ (hI t j).le) k).trans_eq (by simp)))

/-- **Single-family simultaneous approximation on the unique ground line** (`§7`). -/
theorem exists_sampledProjector_joint_groundLine {L q : ℕ} [NeZero L] (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, (Φ.term i).PosSemidef) (h1 : ∀ i, Φ.term i ≤ 1)
    {E₀ Δ : ℝ} (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hdim : Module.finrank ℂ (groundSpace Φ.hamiltonian E₀) = 1)
    (hΔ : 0 < Δ) {Q : ℝ} (hQ : 1 ≤ Q) :
    let m := ⌈((L - E₀) / Δ) * Real.log Q⌉₊
    let ℓ := sampledProjectorEnergyWordCount q L E₀ Δ Q
    let u := sampledProjectorLetterBound L ℓ m + 1
    0 < ℓ ∧
    ∃ I : Fin ℓ → Fin m → Fin L,
      ‖sampledProjector Φ E₀ I - powerProjector Φ.hamiltonian L E₀ m‖ < 1 / Q ∧
      (∀ t j, letterCount (I t) j < u) ∧
      (∀ k : ℕ, Matrix.operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval L 0 k) (sampledProjector Φ E₀ I)) ≤ ℓ * q ^ (2 * u)) ∧
      ∀ Ω ∈ groundSpace Φ.hamiltonian E₀, ‖Ω‖ = 1 →
        ‖powerProjector Φ.hamiltonian L E₀ m -
            vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤ 1 / Q ∧
        ‖sampledProjector Φ E₀ I -
            vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ < 2 / Q := by
  intro m ℓ u
  obtain ⟨Γ, hΓ, hspan⟩ := finrank_groundSpace_eq_one_exists_unit_span hdim
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΓ hspan
  have hQpos : 0 < Q := by linarith only [hQ]
  have hη : 0 < 1 / Q := one_div_pos.mpr hQpos
  have hCm1 : 1 ≤ powerNormalization L E₀ ^ m :=
    one_le_pow₀ (one_le_powerNormalization hE₀ (by linarith only [hE₀L]))
  have hCsq : (powerNormalization L E₀ ^ m) ^ 2 ≤ (L : ℝ) ^ 2 * Q ^ (2 * E₀ / Δ) := by
    simpa [← pow_mul, Nat.mul_comm] using powerNormalization_pow_two_mul_ceil_le hE₀ hE₀L hΔ hQ
  have hR_le : 2 * (powerNormalization L E₀ ^ m + 1) ^ 2 +
      2 * (powerNormalization L E₀ ^ m + 1) * (1 / Q) / 3 ≤
      10 * ((L : ℝ) ^ 2 * Q ^ (2 * E₀ / Δ)) := by
    have h2 := mul_le_of_le_one_right (show 0 ≤ powerNormalization L E₀ ^ m + 1 by
        linarith only [hCm1])
      (div_le_one_of_le₀ hQ hQpos.le)
    linarith [show powerNormalization L E₀ ^ m ≤ (powerNormalization L E₀ ^ m) ^ 2 by
        nlinarith only [hCm1]]
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (Nat.pos_of_neZero L) : (1 : ℝ) ≤ L)
  have hℓ_bound : (2 * (powerNormalization L E₀ ^ m + 1) ^ 2 +
      2 * (powerNormalization L E₀ ^ m + 1) * (1 / Q) / 3) / (1 / Q) ^ 2 *
        Real.log (8 * (q : ℝ) ^ L * (L : ℝ) ^ 3) ≤ ℓ := by
    have hlog0 : 0 ≤ Real.log (8 * (q : ℝ) ^ L * (L : ℝ) ^ 3) := Real.log_nonneg (by
      nlinarith only [one_le_pow₀ (show (1 : ℝ) ≤ q by exact_mod_cast hq) (n := L), hq, hL3])
    rw [show (1 / Q) ^ 2 = (Q ^ 2)⁻¹ by rw [_root_.one_div_pow, one_div], div_inv_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_le (sq_nonneg Q)) hlog0
    exact hmul.trans ((Nat.le_ceil _).trans (by simp [ℓ, sampledProjectorEnergyWordCount]))
  have hpos : 0 < (sampleMeasure ℓ m L).real
      {I | ‖sampledProjector Φ E₀ I - powerProjector Φ.hamiltonian L E₀ m‖ < 1 / Q ∧
        ∀ k j, letterCount (I k) j ≤ sampledProjectorLetterBound L ℓ m} :=
    lt_of_lt_of_le (by rw [sub_pos, div_lt_one (by positivity)]; linarith only [hL3])
      (one_sub_le_measureReal_sampledProjector Φ h0 h1 hΓ hgap hspan hΔ m hη
        (ℓ := ℓ) (κ := sampledProjectorLetterBound L ℓ m) hℓ_bound (Nat.le_ceil _))
  obtain ⟨I, hKA, hcount_le⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  have hcount : ∀ t j, letterCount (I t) j < u := fun t j ↦ Nat.lt_succ_of_le (hcount_le t j)
  have hpowΓ : ‖powerProjector Φ.hamiltonian L E₀ m -
      vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤ 1 / Q :=
    norm_powerProjector_sub_le (Nat.pos_of_neZero L) Φ h0 h1 hΓ hgap hspan hΔ hη m
      (by rw [one_div_one_div]; exact Nat.le_ceil _)
  refine ⟨Nat.pos_of_neZero ℓ, I, hKA, hcount,
    fun k ↦ operatorSchmidtRank_cutOperator_sampledProjector_le hq Φ E₀ I hcount k,
    fun Ω hΩmem hΩnorm ↦ ?_⟩
  rw [vecMulVec_eq_of_mem_span_unit hΓ hΩnorm (hspan ▸ hΩmem)]
  exact ⟨hpowΓ,
    (norm_sub_le_norm_sub_add_norm_sub _ (powerProjector Φ.hamiltonian L E₀ m) _).trans_lt
      ((add_lt_add_of_lt_of_le hKA hpowΓ).trans_eq (by ring))⟩

/-- **Ground-line cut-factor selection for sampled error reduction** (`§7`): word family and cut
factors are selected before every unit vector `Ω ∈ groundSpace` and every half-viable family. -/
theorem exists_sampled_errorReduction_groundLine {L q : ℕ} [NeZero L] (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, (Φ.term i).PosSemidef) (h1 : ∀ i, Φ.term i ≤ 1)
    {E₀ Δ : ℝ} (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hdim : Module.finrank ℂ (groundSpace Φ.hamiltonian E₀) = 1)
    (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let Q := 8 / δ
    let m := ⌈((L - E₀) / Δ) * Real.log Q⌉₊
    let ℓ := sampledProjectorEnergyWordCount q L E₀ Δ Q
    let u := sampledProjectorLetterBound L ℓ m + 1
    let D := q ^ (2 * u)
    0 < ℓ ∧
    ∃ I : Fin ℓ → Fin m → Fin L,
      ‖sampledProjector Φ E₀ I - powerProjector Φ.hamiltonian L E₀ m‖ < δ / 8 ∧
      (∀ t j, letterCount (I t) j < u) ∧
      (∀ k : ℕ, Matrix.operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval L 0 k) (sampledProjector Φ E₀ I)) ≤ ℓ * D) ∧
      ∀ i : ℕ, i ≤ L → ∃ (N : ℕ) (A : Fin N → LeftBlockMatrix L q i)
        (B : Fin N → RightBlockMatrix L q i),
        N ≤ ℓ * D ∧ ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i)
          (sampledProjector Φ E₀ I) = ∑ j, A j ⊗ₖ B j ∧
        (∀ j k, 0 < k → k < i → Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
            ((A j).submatrix leftConfigOfFin leftConfigOfFin)) ≤ D) ∧
        ∀ Ω ∈ groundSpace Φ.hamiltonian E₀, ‖Ω‖ = 1 →
          ‖sampledProjector Φ E₀ I -
              vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ < δ / 4 ∧
          ∀ (s b : ℕ) (S : Finset (LeftBlockVector L q i)), IsViableMPS Ω s b (1 / 2) S →
            IsViableMPS Ω (ℓ * D * s) (D * max 1 b) δ
              (errorReductionSet Finset.univ A S) := by
  intro Q m ℓ u D
  have hQ : 1 ≤ Q := by dsimp only [Q]; rw [one_le_div hδ]; linarith only [hδ1]
  obtain ⟨hℓpos, I, hKA, hcount, hosr, hline⟩ :=
    exists_sampledProjector_joint_groundLine hq Φ h0 h1 hgap hdim hΔ hQ
  refine ⟨hℓpos, I, (show 1 / Q = δ / 8 by dsimp only [Q]; field_simp) ▸ hKA, hcount, hosr,
    fun i hi ↦ ?_⟩
  obtain ⟨N, A, B, hN, hdec, hleft⟩ := exists_sampledProjector_cutDecomposition hi Φ E₀ I
    (fun t k ↦ operatorSchmidtRank_cutOperator_bondComplementWord_le_all hq Φ (I t)
      (fun j ↦ (hcount t j).le) k)
  refine ⟨N, A, B, hN, hdec, hleft, fun Ω hΩmem hΩnorm ↦ ?_⟩
  have hKΩ : ‖sampledProjector Φ E₀ I -
      vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ < δ / 4 :=
    (show 2 / Q = δ / 4 by dsimp only [Q]; field_simp; ring) ▸ (hline Ω hΩmem hΩnorm).2
  refine ⟨hKΩ, fun s b S hS ↦ ?_⟩
  have hout : IsViableMPS Ω (N * s) (D * max 1 b) δ (errorReductionSet Finset.univ A S) := by
    simpa only [Finset.card_univ, Fintype.card_fin, show 4 * (δ / 4) = δ by ring] using
      IsViableMPS.errorReduction_of_norm_sub_groundProjection_le (J := Finset.univ) hi hS hΩnorm
        hdec (fun j _ k hk0 hki ↦ hleft j k hk0 hki) hKΩ.le (by linarith only [hδ1])
  exact ⟨hout.1.trans (Nat.mul_le_mul_right s hN), hout.2⟩

end TNLean.MPS.AreaLaw
