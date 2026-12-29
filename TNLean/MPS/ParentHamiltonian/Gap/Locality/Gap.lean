/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Influence
public import TNLean.MPS.ParentHamiltonian.Gap.Locality.SpectralCut
public import QICLean.ManyBody.Dynamics.Interaction
public import TNLean.MPS.ParentHamiltonian.Gap.Centering

/-!
# A degeneracy-independent upper bound on every spectral gap

For each term let `w` be twice its distance from any chosen scalar.
Some site sees incident weight at least the spectral gap, when a term
of size `k` is counted with weight `√(2k) w`. A positive contraction
can be given width one. There is no dependence on the multiplicity,
the local dimensions or the total number of sites. A weighted version
allows an inhomogeneous test profile. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {H U : Matrix m m ℂ}

theorem norm_commutator_unitary_le (hU : U ∈ unitary (Matrix m m ℂ)) (H : Matrix m m ℂ)
    (c : ℂ) : ‖H * U - U * H‖ ≤ 2 * ‖H - c • 1‖ := by
  have he : H * U - U * H = (H - c • 1) * U - U * (H - c • 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right]
  rw [he, two_mul]
  exact (norm_sub_le _ _).trans (by rw [CStarRing.norm_mul_mem_unitary _ hU,
    CStarRing.norm_mem_unitary_mul _ hU])

end Matrix

namespace ManyBody.Interaction

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {ι : Type*} [Fintype ι]
  {T : ι → Finset V} {Φ : Interaction X T}
  {P U : Matrix (Config X) (Config X) ℂ} {w : ι → ℝ} {a δ : ℝ}

/-- Only terms touching the site can contribute to the double
commutator. The Hilbert–Schmidt estimate uses the influence of the
actual support of each such term. -/
theorem hsNorm_double_commutator_le (P : Matrix (Config X) (Config X) ℂ)
    {v : V} (hm : U ∈ supportedOperators X {v})
    (hU : U ∈ unitary (Matrix (Config X) (Config X) ℂ))
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i) :
    let A := Φ.hamiltonian * U - U * Φ.hamiltonian
    hsNorm (P * A - A * P) ≤ 2 * ∑ i with v ∈ T i, w i * influence P (T i) := by
  let B (i : ι) := Φ.term i * U - U * Φ.term i
  have he : Φ.hamiltonian * U - U * Φ.hamiltonian = ∑ i with v ∈ T i, B i := by
    unfold LocalInteraction.hamiltonian
    rw [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split
    · rfl
    · rename_i h
      exact sub_eq_zero.mpr (commute_of_mem_supportedOperators_of_disjoint (Φ.mem i) hm
        (disjoint_singleton_right.mpr h)).eq
  dsimp only
  rw [he, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, Finset.mul_sum]
  refine (hsNorm_sum_le _ _).trans <| sum_le_sum fun i hi ↦ ?_
  have hmi := supportedOperators_mono (singleton_subset_iff.mpr (mem_filter.mp hi).2) hm
  have hB : B i ∈ supportedOperators X (T i) :=
    sub_mem (mul_mem (Φ.mem i) hmi) (mul_mem hmi (Φ.mem i))
  have hn : ‖B i‖ ≤ w i := (norm_commutator_unitary_le hU (Φ.term i) (c i)).trans (hw i)
  refine (hsNorm_commutator_le_influence P hB).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (influence_nonneg _ _))
    (by norm_num)

/-- The site influences of the lower spectral projection obey a
system of inequalities determined by the interaction hypergraph. -/
theorem exists_influence_of_spectralCut {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 < δ)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i) :
    ∃ P : Matrix (Config X) (Config X) ℂ, (∃ v, 0 < influence P {v}) ∧
      ∀ v, δ * influence P {v} ≤ Real.sqrt 2 *
        ∑ i with v ∈ T i, w i * influence P (T i) := by
  obtain ⟨P, ⟨B, hB⟩, hP⟩ := h.exists_commutator_bound hδ.le
  refine ⟨P, ?_, fun v ↦ ?_⟩
  · by_contra! hne
    exact hB (commute_of_forall_influence_eq_zero
      (fun v ↦ (hne v).antisymm (influence_nonneg P {v})) B)
  let R := ∑ i with v ∈ T i, w i * influence P (T i)
  have hR : 0 ≤ R := sum_nonneg fun i _ ↦ mul_nonneg
    (le_trans (by positivity) (hw i)) (influence_nonneg _ _)
  have ht : 2 * influence P {v} ^ 2 ≤ (2 * R / δ) ^ 2 := by
    apply two_mul_hsNorm_sq_sub_regionExpectation_le
    intro A hm hu
    rw [compl_compl] at hm
    have hle := (hP A).trans (hsNorm_double_commutator_le P hm hu hw)
    exact pow_le_pow_left₀ (hsNorm_nonneg _) ((le_div_iff₀' hδ).mpr hle) 2
  have hl : Real.sqrt 2 * influence P {v} ≤ 2 * R / δ := by
    apply (sq_le_sq₀ (mul_nonneg (by positivity) (influence_nonneg _ _)) (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hf := mul_le_mul_of_nonneg_left ((le_div_iff₀' hδ).mp hl) (Real.sqrt_nonneg 2)
  change δ * influence P {v} ≤ Real.sqrt 2 * R
  nlinarith [congrArg (· * (δ * influence P {v})) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]


/-- A weighted bound for every gap. The positive test profile is
arbitrary and can be chosen to account for nonuniform site degrees. -/
theorem exists_gap_mul_profile_le {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 < δ)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i)
    {f : V → ℝ} (hf : ∀ v, 0 < f v) :
    ∃ v, δ * f v ≤ Real.sqrt 2 *
      ∑ i with v ∈ T i, w i * Real.sqrt (∑ j ∈ T i, f j ^ 2) := by
  obtain ⟨P, ⟨u, hu⟩, hP⟩ := exists_influence_of_spectralCut h hδ hw
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun j ↦ influence P {j} / f j) ⟨u, mem_univ _⟩
  let M := influence P {v} / f v
  have hp : 0 < M := (div_pos hu (hf u)).trans_le (hv u (mem_univ _))
  have hM (D : Finset V) : influence P D ≤ Real.sqrt (∑ j ∈ D, f j ^ 2) * M := by
    apply (sq_le_sq₀ (influence_nonneg _ _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine (influence_sq_le_sum P D).trans (sum_le_sum fun j _ ↦ ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (influence_nonneg _ _) ((div_le_iff₀' (hf j)).mp (hv j (mem_univ _))) _
  refine ⟨v, (mul_le_mul_iff_left₀ hp).mp ?_⟩
  rw [mul_assoc, show f v * M = influence P {v} by exact mul_div_cancel₀ _ (hf v).ne',
    mul_assoc, Finset.sum_mul]
  refine (hP v).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_)
    (Real.sqrt_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM (T i)) ((by positivity : 0 ≤ 2 *
    ‖Φ.term i - c i • 1‖).trans (hw i))

/-- A gap in the spectrum is bounded at some site by the sum of the
incident widths times the square root of twice the support size. -/
theorem exists_gap_le_sum_sqrt_card {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 < δ)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ w i) :
    ∃ v, δ ≤ ∑ i with v ∈ T i, Real.sqrt (2 * (T i).card) * w i := by
  obtain ⟨v, hv⟩ := exists_gap_mul_profile_le h hδ hw (f := fun _ ↦ 1) fun _ ↦ one_pos
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum] at hv
  refine ⟨v, hv.trans_eq (sum_congr rfl fun i _ ↦ ?_)⟩
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- For interactions with positive contractive terms and at least
two distinct energies, the gap depends only on the interaction
hypergraph. In particular, bounded arity and degree give a uniform
upper bound for *arbitrary* ground degeneracy. -/
theorem exists_gap_le_of_nonneg_of_le_one
    (h₀ : ∀ i, 0 ≤ Φ.term i) (h₁ : ∀ i, Φ.term i ≤ 1)
    (hg : IsGapped Φ.hamiltonian a δ) (ht : groundSpace Φ.hamiltonian a ≠ ⊤) (hδ : 0 < δ) :
    ∃ v, δ ≤ ∑ i with v ∈ T i, Real.sqrt (2 * (T i).card) := by
  have hH := isHermitian_hamiltonian (Φ := Φ)
    (fun i ↦ (IsSelfAdjoint.of_nonneg (h₀ i)).isHermitian)
  have hw (i) : 2 * ‖Φ.term i - ((1 / 2 : ℝ) : ℂ) • 1‖ ≤ 1 := by
    simpa only [Complex.coe_smul, zero_add, sub_zero] using
      norm_sub_midpoint_le (H := Φ.term i) (zero_le_one' ℝ)
        (by simpa using h₀ i) (by simpa using h₁ i)
  simpa only [mul_one] using exists_gap_le_sum_sqrt_card (hg.spectralCut hH hδ ht) hδ
    (c := fun _ ↦ ((1 / 2 : ℝ) : ℂ)) (w := fun _ ↦ 1) hw

end ManyBody.Interaction
