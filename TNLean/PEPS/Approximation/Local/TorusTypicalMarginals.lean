/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.TorusGroundMarginals
public import QICLean.Analysis.Norm.SchattenNorm
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.TraceNorm.RectangularTraceNormContinuity
import QICLean.Channel.Choi.TraceNormNet

/-!
# A full-sequence local limit at almost every translated field

Fix an arbitrary finite-range background interaction and a test pattern. Apply a single
Hermitian field on that pattern, repeated at every translate and unchanged with volume.
For Lebesgue almost every field, the spatially averaged marginal of *every* finite-volume
ground vector is within `C / √n` of the same density matrix. On tori with a unique ground
line the bound holds at each anchor.

The coordinates `z` for the field are unrestricted complex entries, sent to `z + zᴴ`.
The result concerns a full set of fields for a fixed background. It does not guarantee
the rate for a prescribed interaction at zero field.
-/

@[expose] public section

open MeasureTheory Matrix ManyBody Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

namespace TNLean.PEPS.TorusEnergy

variable {W : Type*} [Fintype W] [DecidableEq W] {q r n : ℕ}

/-- Add a Hermitian matrix on the test offsets to the background local term.
The same local matrix will be translated on every torus. -/
noncomputable def withField (p : W ↪ Fin r × Fin r)
    (h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ)
    (z : (W → Fin q) → (W → Fin q) → ℂ) :
    Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ :=
  h + placeAlong (X := fun _ ↦ Fin q) p (of z + (of z)ᴴ)

variable {h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}

omit [DecidableEq W] in
theorem isHermitian_withField (p : W ↪ Fin r × Fin r) (hh : h.IsHermitian)
    (z : (W → Fin q) → (W → Fin q) → ℂ) : (withField p h z).IsHermitian := by
  refine hh.add (isHermitian_placeAlong _ ?_)
  rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

omit [DecidableEq W] in
private theorem continuous_withField (p : W ↪ Fin r × Fin r)
    (h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ) :
    Continuous (withField p h) := by
  classical
  have hc : Continuous (fun z : (W → Fin q) → (W → Fin q) → ℂ ↦ of z) :=
    continuous_matrix fun i j ↦ by simp only [of_apply]; fun_prop
  have hl : LipschitzWith 1 (placeAlong (X := fun _ ↦ Fin q) p) := by
    apply LipschitzWith.mk_one
    intro A B
    rw [dist_eq_norm, dist_eq_norm, ← placeAlong_sub]
    exact norm_placeAlong_le _ _
  exact continuous_const.add (hl.continuous.comp (hc.add hc.matrix_conjTranspose))

omit [DecidableEq W] in
private theorem withField_add (p : W ↪ Fin r × Fin r)
    (h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ)
    (M : Matrix (W → Fin q) (W → Fin q) ℂ)
    (z : (W → Fin q) → (W → Fin q) → ℂ) (t : ℝ) :
    withField p h (z + t • of.symm M) =
      withField p h z + t • placeAlong (X := fun _ ↦ Fin q) p (M + Mᴴ) := by
  have he : of (z + t • of.symm M) = of z + (t : ℂ) • M := by
    rw [Complex.coe_smul]
    rfl
  unfold withField
  rw [he, conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    add_add_add_comm, ← smul_add, placeAlong_add, placeAlong_smul, Complex.coe_smul, add_assoc]

variable [NeZero q]

/-- The averaged marginal of some normalized ground vector at the given side.
The interaction, test offsets and physical dimension are fixed across sides. -/
def IsGroundMean (p : W ↪ Fin r × Fin r) (hh : h.IsHermitian) (n : ℕ)
    (ρ : Matrix (W → Fin q) (W → Fin q) ℂ) : Prop :=
  ∃ (hn : 0 < n) (hr : r ≤ n),
    letI : NeZero n := ⟨hn.ne'⟩
    ∃ Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q), ‖Ω‖ = 1 ∧
      Ω ∈ groundSpace (hamiltonian hr h) (minEigenvalue (isHermitian_hamiltonian hr hh)) ∧
      ρ = meanState p hr Ω

variable {p : W ↪ Fin r × Fin r} {hh : h.IsHermitian}
  {ρ : Matrix (W → Fin q) (W → Fin q) ℂ}

theorem IsGroundMean.density (hρ : IsGroundMean p hh n ρ) :
    ρ.PosSemidef ∧ ρ.trace = 1 := by
  obtain ⟨hn, hr, Ω, hΩ, -, rfl⟩ := hρ
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨meanState_posSemidef p hr Ω, trace_meanState p hr hΩ⟩

omit [DecidableEq W] in
theorem exists_groundMean (p : W ↪ Fin r × Fin r) (hh : h.IsHermitian)
    (hn : 0 < n) (hr : r ≤ n) : ∃ ρ, IsGroundMean p hh n ρ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Ω, hΩ, hmin⟩ := exists_minimizer hr hh
  exact ⟨_, hn, hr, Ω, hΩ, hmin, rfl⟩

private theorem ae_entry_probe (p : W ↪ Fin r × Fin r) (hr : 0 < r)
    (hh : h.IsHermitian) (M : Matrix (W → Fin q) (W → Fin q) ℂ) :
    ∀ᵐ z, ∃ C : ℕ, ∀ (n m : ℕ) (ρ σ : Matrix (W → Fin q) (W → Fin q) ℂ),
      n ≤ m → IsGroundMean p (isHermitian_withField p hh z) n ρ →
      IsGroundMean p (isHermitian_withField p hh z) m σ →
      n * |((ρ - σ) * (M + Mᴴ)).trace.re| ^ 2 ≤ (C : ℝ) := by
  filter_upwards [ae_observable_discrepancy volume p hr (isHermitian_withField p hh)
    (continuous_withField p h) (of.symm M) (M + Mᴴ) (withField_add p h M)] with z hz
  obtain ⟨C, hC⟩ := hz
  refine ⟨C, ?_⟩
  rintro n m ρ σ hnm ⟨hn, hrn, Ω, hΩ, hmin, rfl⟩ ⟨hm, hrm, Ψ, hΨ, hmin', rfl⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  rw [sub_mul, trace_sub, Complex.sub_re]
  exact hC n m hrn hnm Ω Ψ hΩ hΨ hmin hmin'

private theorem probe_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i j : ι) (c : ℂ) :
    (A * (single j i c + (single j i c)ᴴ)).trace.re = 2 * (c * A i j).re := by
  rw [mul_add, trace_add, trace_mul_comm, trace_mul_comm A, conjTranspose_single,
    trace_single_mul, trace_single_mul, smul_eq_mul, smul_eq_mul, ← hA.apply j i,
    ← star_mul', Complex.add_re, Complex.star_def, Complex.conj_re, two_mul]

private theorem entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i j : ι)
    {b d : ℕ} (hn : 0 < n)
    (hb : n * |(A * (single j i 1 + (single j i 1)ᴴ)).trace.re| ^ 2 ≤ (b : ℝ))
    (hd : n * |(A * (single j i Complex.I + (single j i Complex.I)ᴴ)).trace.re| ^ 2 ≤
      (d : ℝ)) :
    ‖A i j‖ ≤ Real.sqrt (b + (d : ℝ)) / Real.sqrt n := by
  rw [probe_trace hA, one_mul, sq_abs] at hb
  rw [probe_trace hA, Complex.I_mul_re, sq_abs] at hd
  rw [← Real.sqrt_div (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), Complex.sq_norm, Complex.normSq_apply]
  linarith only [hb, hd, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) d]

/-- Almost every field controls the trace norm for all pairs of sides and all ground
vectors, even when different vectors are chosen at the two sides. -/
theorem ae_traceNorm_groundMean_sub (p : W ↪ Fin r × Fin r) (hr : 0 < r) (hh : h.IsHermitian) :
    ∀ᵐ z, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (ρ σ : Matrix (W → Fin q) (W → Fin q) ℂ),
      n ≤ m → IsGroundMean p (isHermitian_withField p hh z) n ρ →
      IsGroundMean p (isHermitian_withField p hh z) m σ →
      traceNorm (ρ - σ) ≤ C / Real.sqrt n := by
  have hprobes := fun c : ℂ ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    ae_entry_probe p hr hh (single j i c)
  filter_upwards [hprobes 1, hprobes Complex.I] with z h₁ h₂
  choose b hb using h₁
  choose d hd using h₂
  refine ⟨∑ i, ∑ j, Real.sqrt (b i j + (d i j : ℝ)), by positivity, ?_⟩
  intro n m ρ σ hnm hρ hσ
  have hA := hρ.density.1.isHermitian.sub hσ.density.1.isHermitian
  simp only [Finset.sum_div]
  refine (traceNorm_le_sum_norm_apply _).trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_)
  exact entry_bound hA i j hρ.choose (hb i j n m ρ σ hnm hρ hσ) (hd i j n m ρ σ hnm hρ hσ)

/-- Compactness provides a candidate limit. The two-volume bound then compares *every*
ground mean with it, with the same constant and with no subsequence left in the statement. -/
theorem exists_limit_of_groundMean_rate (p : W ↪ Fin r × Fin r) (hr : 0 < r)
    (hh : h.IsHermitian) {C : ℝ}
    (hC : ∀ (n m : ℕ) (ρ σ : Matrix (W → Fin q) (W → Fin q) ℂ), n ≤ m →
      IsGroundMean p hh n ρ → IsGroundMean p hh m σ → traceNorm (ρ - σ) ≤ C / Real.sqrt n) :
    ∃ σ : Matrix (W → Fin q) (W → Fin q) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      ∀ n ρ, IsGroundMean p hh n ρ → traceNorm (ρ - σ) ≤ C / Real.sqrt n := by
  choose τ hτ using fun k : ℕ ↦ exists_groundMean p hh (n := r + k) (by omega) (by omega)
  have : ProperSpace (Matrix (W → Fin q) (W → Fin q) ℂ) := FiniteDimensional.proper_rclike ℂ _
  have hb (k : ℕ) : τ k ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := (hτ k).density.1.l2_opNorm_le_trace_re
    rwa [(hτ k).density.2, Complex.one_re] at h
  obtain ⟨σ, -, f, hf, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hclosed : IsClosed {A : Matrix (W → Fin q) (W → Fin q) ℂ |
      A.PosSemidef ∧ A.trace = 1} :=
    isClosed_setOfPred_posSemidef.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  have hd := hclosed.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ (hτ (f k)).density)
  refine ⟨σ, hd.1, hd.2, ?_⟩
  intro n ρ hρ
  refine le_of_tendsto ((continuous_traceNorm.tendsto _).comp
    ((tendsto_const_nhds (x := ρ)).sub hlim)) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  have hfk : k ≤ f k := hf.id_le k
  exact hC n (r + f k) ρ _ (by omega) hρ (hτ (f k))

/-- One limiting density matrix works for all sufficiently large tori at almost every
fixed field, uniformly over the whole finite-volume ground space. -/
theorem ae_groundMean_rate (p : W ↪ Fin r × Fin r) (hr : 0 < r) (hh : h.IsHermitian) :
    ∀ᵐ z, ∃ (σ : Matrix (W → Fin q) (W → Fin q) ℂ) (C : ℝ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ 0 ≤ C ∧
      ∀ n ρ, IsGroundMean p (isHermitian_withField p hh z) n ρ →
        traceNorm (ρ - σ) ≤ C / Real.sqrt n := by
  filter_upwards [ae_traceNorm_groundMean_sub p hr hh] with z hz
  obtain ⟨C, hC, hb⟩ := hz
  obtain ⟨σ, hσ, ht, hu⟩ := exists_limit_of_groundMean_rate p hr (isHermitian_withField p hh z) hb
  exact ⟨σ, C, hσ, ht, hC, hu⟩

/-- Full trace-norm local rate at almost every fixed translated field. On each torus
where the ground line is unique the estimate holds at every anchor, with one common
limit and constant. No assumption about gaps at surrounding fields is needed. -/
theorem ae_unique_patchState_rate (p : W ↪ Fin r × Fin r) (hr : 0 < r) (hh : h.IsHermitian) :
    ∀ᵐ z, ∃ (σ : Matrix (W → Fin q) (W → Fin q) ℂ) (C : ℝ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (hn : r ≤ n) (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)),
        ‖Ω‖ = 1 →
        groundSpace (hamiltonian hn (withField p h z))
          (minEigenvalue (isHermitian_hamiltonian hn (isHermitian_withField p hh z))) = ℂ ∙ Ω →
        ∀ v, traceNorm (patchState p hn v Ω - σ) ≤ C / Real.sqrt n := by
  filter_upwards [ae_groundMean_rate p hr hh] with z hz
  obtain ⟨σ, C, hσ, ht, hC, hb⟩ := hz
  refine ⟨σ, C, hσ, ht, hC, ?_⟩
  intro n _ hn Ω hΩ hline v
  refine hb n _ ⟨NeZero.pos n, hn, Ω, hΩ, ?_, (meanState_eq_patchState p hn hΩ hline v).symm⟩
  rw [hline]
  exact Submodule.mem_span_singleton_self _

end TNLean.PEPS.TorusEnergy
