/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlock
public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.MPS.Transfer.Scaling
import QICLean.Channel.Irreducible.SpectralRadius
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.FundamentalTheorem.Arbitrary.BlockPermutation
import TNLean.MPS.FundamentalTheorem.Arbitrary.GaugeConversions
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
import TNLean.Tactic.MatrixReciprocalSmul
import Mathlib.Analysis.Complex.Polynomial.Basic
import TNLean.Algebra.TracePowers
import QICLean.Analysis.Order.ComplexPhasePositivity
import QICLean.Kraus.Transfer

/-!
# Proportional states and periodic classes of factors

Let `A`, `B` be arbitrary tensors with reductions onto admissible families `(C s)_{s ∈ S}` and
`(C' t)_{t ∈ T}`.

* A finite family of admissible blocks is written, up to gauge and nonzero scalars, over pairwise
  non-repeated periodic blocks.
* If `C s` is gauge related to a multiple of `C' t`, the two have the same period, and if both are
  normalized to transfer-operator spectral radius one the scalar has modulus one.
* If `V_N(A) = λ ^ N V_N(B)` for every large `N`, the factors of `A` and of `λ • B` correspond along
  a bijection, up to gauge.

The theorem on classes of factors for states proportional with arbitrary constants is
`MPSTensor.forall_exists_isGaugeRelated_smul_of_eventuallyNonzeroProportionalMPV₂`, in
`TNLean.MPS.FundamentalTheorem.Arbitrary.WeightedStates`.

## Main results

* `MPSTensor.sameMPV₂Pos_of_forall_le_length_trace_evalWord_eq`: eventual equality of word traces
  implies all-positive-length state equality.
* `MPSTensor.exists_periodic_class_decomposition`.
* `MPSTensor.norm_eq_one_of_isGaugeRelated_smul`: the scalar has modulus one.
* `MPSTensor.IsSpectrallyPeriodic.period_eq_of_isGaugeRelated_smul`: matched factors have the same
  period.
* `MPSTensor.exists_equiv_isGaugeRelated_smul_of_eventually_mpv_eq_pow_mul`.

## Implementation notes

The modulus and the period use that a gauge relation conjugates the transfer maps and that the
transfer spectral radius scales by `‖c‖ ^ 2`. The last result is the eventual-equality theorem
applied to `A` and `λ • B`, followed by the existence of reductions and the uniqueness of the
factors.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, arXiv:1708.00029, `thm:bd`, and
  Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, Theorem 2.10: the normalized,
  non-repeated special case.
-/

@[expose] public section

open MPTensor

open scoped Matrix Matrix.Norms.Operator

namespace MPSTensor

variable {d : ℕ}

/-- The word `w` repeated `k` times. -/
private theorem evalWord_flatten_replicate {D : ℕ} (A : MPSTensor d D) (w : List (Fin d))
    (k : ℕ) : Kraus.evalWord A (List.replicate k w).flatten = Kraus.evalWord A w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, Kraus.evalWord_append, ih, pow_succ']

/-- **Eventual equality of traces.** Equality of the traces of all words of length at least `N₀`
implies equality of the states at every positive length. -/
theorem sameMPV₂Pos_of_forall_le_length_trace_evalWord_eq {DA DB : ℕ} {A : MPSTensor d DA}
    {B : MPSTensor d DB} (N₀ : ℕ)
    (h : ∀ w : List (Fin d), N₀ ≤ w.length →
      Matrix.trace (Kraus.evalWord A w) = Matrix.trace (Kraus.evalWord B w)) :
    SameMPV₂Pos A B := by
  intro N hN σ
  simp only [mpv_eq, coeff_eq]
  refine Matrix.trace_eq_of_forall_le_trace_pow_eq _ _ N₀ fun k hk => ?_
  rw [← evalWord_flatten_replicate, ← evalWord_flatten_replicate]
  refine h _ ?_
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_ofFn,
    smul_eq_mul]
  nlinarith

/-- **Class decomposition.** A finite family of admissible blocks is written, up to gauge and a
nonzero scalar for each block, over a pairwise non-repeated family of periodic blocks; blocks
written over the same periodic block are gauge related up to a nonzero scalar. -/
theorem exists_periodic_class_decomposition {U : Type*} [Finite U] {DU : U → ℕ}
    (CU : ∀ u, MPSTensor d (DU u)) (hadm : ∀ u, IsAdmissible (CU u)) :
    ∃ (g : ℕ) (dim : Fin g → ℕ) (R : ∀ j, MPSTensor d (dim j)) (per : Fin g → ℕ)
      (cls : U → Fin g) (lam : U → ℂ),
      (∀ j, IsPeriodic (per j) (R j)) ∧
      (∀ i j, i ≠ j → ¬ HetRepeatedBlocks (R i) (R j)) ∧
      (∀ u, lam u ≠ 0) ∧
      (∀ u N (σ : Fin N → Fin d), mpv (CU u) σ = lam u ^ N * mpv (R (cls u)) σ) ∧
      (∀ u v, cls u = cls v → ∃ c : ℂ, c ≠ 0 ∧ IsGaugeRelated (CU u) (c • CU v)) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  let rel : U → U → Prop := fun u v => ∃ c : ℂ, c ≠ 0 ∧ IsGaugeRelated (CU u) (c • CU v)
  have hrefl : ∀ u, rel u u := fun u =>
    ⟨1, one_ne_zero, by rw [one_smul]; exact IsGaugeRelated.refl _⟩
  have hsymm : ∀ {u v}, rel u v → rel v u := by
    rintro u v ⟨c, hc, h⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h1 := h.smul c⁻¹
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    exact h1.symm
  have htrans : ∀ {u v w}, rel u v → rel v w → rel u w := by
    rintro u v w ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have h1 := h'.smul c
    rw [smul_smul] at h1
    exact h.trans h1
  let st : Setoid U := ⟨rel, ⟨hrefl, hsymm, htrans⟩⟩
  let eQ : Quotient st ≃ Fin (Fintype.card (Quotient st)) := Fintype.equivFin _
  let rep : Fin (Fintype.card (Quotient st)) → U := fun j => (eQ.symm j).out
  have hfam : ∀ j, ∃ (B : MPSTensor d (DU (rep j))) (ζ : ℂ) (m : ℕ), ζ ≠ 0 ∧
      GaugeEquiv (fun i => ζ • CU (rep j) i) B ∧
      (∀ (N : ℕ) (σ : Fin N → Fin d), mpv B σ = ζ ^ N * mpv (CU (rep j)) σ) ∧
      IsPeriodic m B := by
    intro j
    have hNZ : NeZero (DU (rep j)) := by
      refine ⟨fun h0 => ?_⟩
      obtain ⟨i, hi⟩ := (hadm (rep j)).2
      exact hi (Matrix.ext fun a _ => absurd a.isLt (by omega))
    exact exists_leftCanonical_periodic_scale_of_irreducible
      (Kraus.isIrreducibleFamily_of_isIrreducibleAction _ (hadm (rep j)).1) (hadm (rep j)).2
  choose R ζ per hζ hgauge hmpvR hper using hfam
  let cls : U → Fin (Fintype.card (Quotient st)) := fun u => eQ (Quotient.mk st u)
  have hrel_rep : ∀ u, rel u (rep (cls u)) := fun u => by
    have h1 : rep (cls u) = (Quotient.mk st u).out := by
      simp only [rep, cls, Equiv.symm_apply_apply]
    rw [h1]
    exact hsymm (Quotient.exact (Quotient.out_eq (Quotient.mk st u)))
  choose c hc hcrel using hrel_rep
  refine ⟨_, fun j => DU (rep j), R, per, cls, fun u => c u / ζ (cls u), hper, ?_,
    fun u => div_ne_zero (hc u) (hζ _), ?_, ?_⟩
  · intro i j hij hrep
    obtain ⟨ξ, hξ, hRR⟩ := hetRepeatedBlocks_iff_exists_isGaugeRelated_smul.1 hrep
    have hξ := Complex.ne_zero_of_norm_eq_one hξ
    have hi : IsGaugeRelated (ζ i • CU (rep i)) (R i) :=
      isGaugeRelated_iff_gaugeEquiv.mpr (hgauge i)
    have hj : IsGaugeRelated (R j) (ζ j • CU (rep j)) :=
      (isGaugeRelated_iff_gaugeEquiv.mpr (hgauge j)).symm
    have h1 := (hi.trans (hRR.trans (hj.smul ξ))).smul (ζ i)⁻¹
    simp only [smul_smul, inv_mul_cancel₀ (hζ i), one_smul] at h1
    have hr : rel (rep i) (rep j) := ⟨_, by simp [hξ, hζ], h1⟩
    have hq : Quotient.mk st (rep i) = Quotient.mk st (rep j) := Quotient.sound hr
    simp only [rep, Quotient.out_eq] at hq
    exact hij (eQ.symm.injective hq)
  · intro u N σ
    rw [hmpvR]
    simp only [mpv_eq, coeff_eq]
    rw [(hcrel u).trace_evalWord_eq, trace_evalWord_smul, List.length_ofFn, div_pow]
    have := hζ (cls u)
    field_simp
  · intro u v huv
    have hu : rel u (rep (cls u)) := ⟨c u, hc u, hcrel u⟩
    have hv : rel v (rep (cls v)) := ⟨c v, hc v, hcrel v⟩
    rw [← huv] at hv
    exact htrans hu (hsymm hv)

/-- Summing a family of blocks written over periodic blocks, fiber by fiber. -/
theorem sum_fiber_pow_mul_mpv_eq_sum {V : Type*} [Fintype V] {g : ℕ} {dim : Fin g → ℕ}
    (R : ∀ j, MPSTensor d (dim j)) {DV : V → ℕ} (CV : ∀ v, MPSTensor d (DV v))
    (cls : V → Fin g) (lam : V → ℂ)
    (hmpv : ∀ v N (σ : Fin N → Fin d), mpv (CV v) σ = lam v ^ N * mpv (R (cls v)) σ)
    {N : ℕ} (σ : Fin N → Fin d) :
    ∑ j, (∑ v ∈ Finset.univ.filter (fun v => cls v = j), lam v ^ N) * mpv (R j) σ =
      ∑ v, mpv (CV v) σ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ cls (fun v => mpv (CV v) σ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hmpv, (Finset.mem_filter.mp hv).2]

/-- The states of a tensor at a positive length are the sums of the states of the blocks of a
reduction, summed over the subtype of the block set. -/
theorem mpv_eq_sum_coe_sort_of_multiBlockCompression {ι : Type*} [DecidableEq ι]
    {DB : ℕ} {D : ι → ℕ} {S : Finset ι} {C : ∀ s, MPSTensor d (D s)} {B : MPSTensor d DB}
    (P : MultiBlockCompression B S C) {N : ℕ} (hN : 0 < N) (σ : Fin N → Fin d) :
    mpv B σ = ∑ s : {s // s ∈ S}, mpv (C s.val) σ := by
  have hne : List.ofFn σ ≠ [] := by
    intro h0
    have h1 := congrArg List.length h0
    rw [List.length_ofFn, List.length_nil] at h1
    omega
  simp only [mpv_eq, coeff_eq]
  rw [P.trace_evalWord_eq_sum _ hne]
  exact (Finset.sum_coe_sort S (fun s => Matrix.trace (Kraus.evalWord (C s) (List.ofFn σ)))).symm

/-- **Modulus of the scalar.** If the transfer maps of `C` and `C'` have spectral radius one and `C`
is gauge related to `c • C'`, then `‖c‖ = 1`. -/
theorem norm_eq_one_of_isGaugeRelated_smul {D₁ D₂ : ℕ} {C : MPSTensor d D₁}
    {C' : MPSTensor d D₂} {c : ℂ}
    (hC : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D₁) (Fin D₁) ℂ))
        (Kraus.mapLM (ι := Fin d) (n := Fin D₁) C)) = 1)
    (hC' : spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D₂) (Fin D₂) ℂ))
        (Kraus.mapLM (ι := Fin d) (n := Fin D₂) C')) = 1)
    (h : IsGaugeRelated C (c • C')) : ‖c‖ = 1 := by
  obtain rfl : D₁ = D₂ := h.dim_eq
  have : NeZero D₁ := ⟨matrix_dim_ne_zero_of_spectralRadius_eq_one _ hC'⟩
  obtain ⟨M, hM, hmap⟩ := (isGaugeRelated_iff_gaugeEquiv.1 h).transferMap_eq_similarityMap
  have hr := spectralRadius_similarityMap_eq M hM (Kraus.mapLM C)
  rw [← hmap, hC, show c • C' = fun i => c • C' i from rfl, spectralRadius_transferMap_smul, hC',
    mul_one] at hr
  have hr' : ‖c‖₊ ^ 2 = 1 := by exact_mod_cast hr
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).mp (congrArg NNReal.toReal hr')

/-- **Periods of matched factors.** If `C` is gauge related to `c • C'`, then any normalizations `a
• C` and `a' • C'` that are spectrally periodic have the same period: the period is an invariant of
the class of a factor. -/
theorem IsSpectrallyPeriodic.period_eq_of_isGaugeRelated_smul {D₁ D₂ m m' : ℕ}
    {C : MPSTensor d D₁} {C' : MPSTensor d D₂} {a a' c : ℂ}
    (hC : IsSpectrallyPeriodic m (a • C)) (hC' : IsSpectrallyPeriodic m' (a' • C'))
    (h : IsGaugeRelated C (c • C')) : m = m' := by
  have : NeZero D₂ := ⟨hC'.bondDim_ne_zero⟩
  have ha' : a' ≠ 0 := by
    rintro rfl
    have h1 := hC'.spectral_radius_one
    rw [show (0 : ℂ) • C' = fun i => (0 : ℂ) • C' i from rfl, spectralRadius_transferMap_smul] at h1
    simp at h1
  have hg : IsGaugeRelated (a • C) ((a * c / a') • (a' • C')) := by
    have h1 := h.smul a
    rwa [smul_smul, (div_mul_cancel₀ (a * c) ha').symm, mul_smul] at h1
  exact hC.period_eq_of_hetRepeatedBlocks hC' (hetRepeatedBlocks_iff_exists_isGaugeRelated_smul.2
    ⟨_, norm_eq_one_of_isGaugeRelated_smul hC.spectral_radius_one hC'.spectral_radius_one hg, hg⟩)

/-- **Factors for states proportional by a power.** If `V_N(A) = λ ^ N V_N(B)` for every large `N`,
with `λ ≠ 0`, the factors of `A` correspond to those of `B` along a bijection, each gauge related to
`λ` times its partner. -/
theorem exists_equiv_isGaugeRelated_smul_of_eventually_mpv_eq_pow_mul {DA DB : ℕ}
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {D : ι → ℕ} {D' : κ → ℕ} {S : Finset ι}
    {T : Finset κ} {C : ∀ s, MPSTensor d (D s)} {C' : ∀ t, MPSTensor d (D' t)}
    {A : MPSTensor d DA} {B : MPSTensor d DB}
    (hP : Nonempty (MultiBlockCompression A S C)) (hQ : Nonempty (MultiBlockCompression B T C'))
    (hadm : ∀ s ∈ S, IsAdmissible (C s))
    (hadm' : ∀ t ∈ T, IsAdmissible (C' t))
    {lam : ℂ} (hlam : lam ≠ 0)
    (h : ∀ᶠ N in Filter.atTop, ∀ σ : Fin N → Fin d, mpv A σ = lam ^ N * mpv B σ) :
    ∃ τ : {s // s ∈ S} ≃ {t // t ∈ T}, ∀ s, IsGaugeRelated (C s.val) (lam • C' (τ s).val) := by
  classical
  obtain ⟨P⟩ := hP
  obtain ⟨Q⟩ := hQ
  have hadml : ∀ t ∈ T, IsAdmissible (lam • C' t) := fun t ht => (hadm' t ht).smul hlam
  obtain ⟨Q'⟩ := (nonempty_multiBlockCompression_iff hadml (B := lam • B)).2 fun w hw => by
    rw [trace_evalWord_smul, Q.trace_evalWord_eq_sum w hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (trace_evalWord_smul lam (C' t) w).symm
  have hsame : SameMPV₂Pos A (lam • B) := by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h
    refine sameMPV₂Pos_of_forall_le_length_trace_evalWord_eq N₁ fun w hw => ?_
    have h1 := hN₁ w.length hw w.get
    simp only [mpv_eq, coeff_eq, List.ofFn_get] at h1
    rw [h1, trace_evalWord_smul]
  obtain ⟨-, τ, hτ⟩ :=
    P.z_sub_z_eq_and_exists_equiv_isGaugeRelated_of_sameMPV₂Pos Q' hadm hadml hsame
  exact ⟨τ, hτ⟩

end MPSTensor
