/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.CovarianceArea
public import TNLean.PEPS.AreaLaw.Ferromagnet.Interaction

/-!
# From the Ising two-point estimate to a strict edge law

The comparison with a zero-field reference and its exponential two-point
estimate are external inputs. See the accompanying note for their precise
scope. No assumption about a uniform spectral gap is made here.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory Real
open scoped MatrixOrder ComplexOrder

noncomputable section

namespace ManyBody.Ferromagnet

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Connected longitudinal Pauli correlation, with the two spin values `-1,1`. -/
def pauliCov (p : (V → Fin 2) → ℝ) (i j : V) : ℝ :=
  (∑ x, p x * SpinModel.isingSpin (x i) * SpinModel.isingSpin (x j)) -
    (∑ x, p x * SpinModel.isingSpin (x i)) * (∑ x, p x * SpinModel.isingSpin (x j))

private theorem spin_bit (x : Fin 2) :
    SpinModel.isingSpin x = 2 * (if 1 ≤ x then (1 : ℝ) else 0) - 1 := by
  change 2 * (x.val : ℝ) - 1 = _
  fin_cases x <;> norm_num

theorem pauliCov_eq {p : (V → Fin 2) → ℝ} (hp : ∑ x, p x = 1) (i j : V) :
    pauliCov p i j = 4 * thresholdCov (X := fun _ ↦ Fin 2) p i j 1 1 := by
  let b := fun i (x : V → Fin 2) ↦ if 1 ≤ x i then (1 : ℝ) else 0
  have he (k : V) : (∑ x, p x * SpinModel.isingSpin (x k)) = 2 * ∑ x, p x * b k x - 1 := by
    rw [mul_sum]
    calc
      _ = ∑ x, (2 * (p x * b k x) - p x) := sum_congr rfl fun x _ ↦ by
        rw [spin_bit]; unfold b; ring
      _ = _ := by rw [sum_sub_distrib, hp]
  have he' : (∑ x, p x * SpinModel.isingSpin (x i) * SpinModel.isingSpin (x j)) =
      4 * ∑ x, p x * b i x * b j x - 2 * ∑ x, p x * b i x - 2 * ∑ x, p x * b j x + 1 := by
    simp only [mul_sum]
    calc
      _ = ∑ x, (4 * (p x * b i x * b j x) - 2 * (p x * b i x) - 2 * (p x * b j x) + p x) :=
        sum_congr rfl fun x _ ↦ by rw [spin_bit, spin_bit]; unfold b; ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hp]
  have hb (k : V) (x : V → Fin 2) :
      siteThreshold (fun _ : V ↦ Fin 2) ⟨k, 1⟩ x = true ↔ 1 ≤ x k := by
    change decide (1 ≤ x k) = true ↔ _
    exact decide_eq_true_iff
  rw [pauliCov, he, he, he']
  have hcov : thresholdCov (X := fun _ ↦ Fin 2) p i j 1 1 =
      (∑ x, p x * b i x * b j x) - (∑ x, p x * b i x) * ∑ x, p x * b j x := by
    simp only [thresholdCov, bitCov, bitMass, hb, b, mul_ite, mul_one, mul_zero]
    congr 1
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  rw [hcov]
  ring

private theorem binary_bound {p : (V → Fin 2) → ℝ} (hp : ∑ x, p x = 1)
    {i j : V} {f : ℝ} (hf : 0 ≤ f) (h : pauliCov p i j ≤ f) (a b : Fin 2) :
    thresholdCov (X := fun _ ↦ Fin 2) p i j a b ≤ f / 4 := by
  have h0 (k : V) (x : V → Fin 2) :
      siteThreshold (fun _ : V ↦ Fin 2) ⟨k, 0⟩ x = true := by
    change decide (0 ≤ x k) = true
    exact decide_eq_true (Fin.zero_le (x k))
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simpa [thresholdCov, bitCov, bitMass, h0, hp] using
      div_nonneg hf (by norm_num : (0 : ℝ) ≤ 4)
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simpa [thresholdCov, bitCov, bitMass, h0, hp] using
      div_nonneg hf (by norm_num : (0 : ℝ) ≤ 4)
  rw [pauliCov_eq hp] at h
  linarith

/-- The zero lower bound in the spectral API needs only minimality.
No positive spectral gap is required. -/
theorem minimum_gap_zero {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {H : Matrix Ω Ω ℂ} (hH : H.IsHermitian) {E : ℝ} (hE : IsLeast (spectrum ℝ H) E)
    {ψ : EuclideanSpace ℂ Ω} (hψ : ‖ψ‖ = 1)
    (hl : groundSpace H E = Submodule.span ℂ {ψ}) : IsGapped H E 0 := by
  rw [isGapped_iff_eigenvalues hH]
  constructor
  · intro he
    have hm : ψ ∈ groundSpace H E := hl.symm ▸ Submodule.subset_span (Set.mem_singleton ψ)
    rw [he, Submodule.mem_bot] at hm
    simp [hm] at hψ
  · intro k
    right
    rw [add_zero]
    apply hE.2
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨k, rfl⟩

private theorem entropy_coherent {X : V → Type} [∀ i, LinearOrder (X i)] [∀ i, Fintype (X i)]
    {H : Matrix (Config X) (Config X) ℂ} (hH : H.IsHermitian) (ht : IsTransverseFerromagnet H)
    {E : ℝ} (hE : IsLeast (spectrum ℝ H) E)
    {ψ : EuclideanSpace ℂ (Config X)} (hψ : ‖ψ‖ = 1)
    (hl : groundSpace H E = Submodule.span ℂ {ψ}) (A : Finset V) :
    IsMTP2 (born ψ) ∧ regionEntropy ψ A = regionEntropy (coherent (born ψ)) A := by
  have hmin := minimum_gap_zero hH hE hψ hl
  refine ⟨ht.born_mtp2 hH hmin le_rfl hψ hl, ?_⟩
  apply vonNeumannEntropy_congr
  exact congrArg (fun R ↦ regionMatrix R A) (ht.outer_eq hH hmin le_rfl hψ hl)

/-- **Free-box Ising comparison principle.** Apply to `SpinModel.ising`
with `ref` the zero-field reference two-point function. The two input
inequalities are the comparison and decay steps of the analytic argument.
The constant depends only on the reference decay and the dimension. -/
theorem ising_comparison_area (d : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b : Fin d → ℤ)
      {I : Type} [Fintype I] (M : SpinModel (fun _ : integerBox a b ↦ 2) I)
      {E : ℝ} {ψ : EuclideanSpace ℂ (↥(integerBox a b) → Fin 2)},
      ‖ψ‖ = 1 → IsLeast (spectrum ℝ M.interaction.hamiltonian) E →
      groundSpace M.interaction.hamiltonian E = Submodule.span ℂ {ψ} →
      ∀ ref : integerBox a b → integerBox a b → ℝ,
      (∀ i j, i ≠ j → pauliCov (born ψ) i j ≤ ref i j) →
      (∀ i j, i ≠ j → ref i j ≤ C * exp (-(c * l1Dist i.val j.val))) →
      ∀ A, regionEntropy ψ A / log 2 ≤ K * (edgeBoundary (integerBoxGraph a b) A).card := by
  let f := fun z : Fin d → ℤ ↦ C / 4 * exp (-(c * steps z))
  have hf : ∀ z, 0 ≤ f z := fun _ ↦ by unfold f; positivity
  refine ⟨firstMoment f, tsum_nonneg fun z ↦
    mul_nonneg (Nat.cast_nonneg _) (pairCost_nonneg (hf z)), ?_⟩
  intro a b I _ M E ψ hψ hE hl ref hcomp hdecay A
  obtain ⟨hp, he⟩ := entropy_coherent (LocalInteraction.isHermitian_hamiltonian M.hermitian)
    M.isTransverseFerromagnet hE hψ hl A
  rw [he]
  have hbound := moment_area (boxTranslations a b) (fun i j ↦ j.val - i.val)
    boxShift_move hp (born_sum hψ) A 1 (fun _ ↦ by simp) f hf
    (summable_exp_cost d (by positivity) hc)
  simp only [Nat.cast_one, one_pow, one_mul] at hbound
  apply hbound
  intro i hi j hj x y
  have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
  have h := (hcomp i j hne).trans (hdecay i j hne)
  rw [l1Dist_comm] at h
  refine (binary_bound (born_sum hψ) (by positivity) h x y).trans_eq ?_
  change C * exp (-(c * steps (j.val - i.val))) / 4 = _
  unfold f
  ring

end ManyBody.Ferromagnet
