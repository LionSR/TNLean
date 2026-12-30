/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.ParentHamiltonian.Interaction.PeriodicConstraintPropagation
public import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import TNLean.MPS.CanonicalForm.TranslationInvariant
import TNLean.MPS.CanonicalForm.Periodic.ActiveBlocks
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.VaryingBond.PeriodicBondPadding
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Tensor.Words.Basic
import TNLean.MPS.Tensor.Words.LetterSpan
public import TNLean.MPS.Operator.DensityOperator.PeriodicFiniteRepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# A quadratic bond-dimension dichotomy for arbitrary ring lengths

For a positive local interaction of range `L` with a one-dimensional kernel
on every permitted ring, a single nonzero ground representation of dimension
`D` and length `N ≥ L + wordSpanBound D` gives a fixed normal tensor of dimension `D₀ ≤ D`.
This tensor generates every ground line from `max L (blockInjectivityBound D₀)`
onwards. For bond one the complementary arc can be empty.

The argument uses the rank contributed by the cyclic sectors to rule out
periods greater than one. It sharpens the eventual dichotomy of SPWC10.

**Scope restriction (eventual uniform branch):** the fixed tensor generates
all sufficiently large ground spaces. The finite-prefix representation step
for a literal all-volume uniform-dimension formulation is separate. See
`docs/paper-gaps/spwc10_ground_state_dichotomy_quantifiers.tex`.

Source: SPWC10, arXiv:0909.5347, Theorem 5 and proof, lines 850–880 of
`Papers/0909.5347/main.tex`.

## The finite-prefix step for uniform periodic MPS bond bounds

An eventual fixed tensor gives one common bond bound for every exactly
cyclic-invariant ground vector, including all short positive volumes.
The short representations use the sum of the actual cut ranks. Padding
to the maximum of the resulting dimension bounds gives a single bond
dimension, while the tensors may depend on the volume.

The exact condition for a nonzero ground vector to have a periodic trace
representation is that its cyclic momentum is zero. Uniqueness gives an
invariant ground line, which does not by itself state this condition.

**Scope restriction (zero-momentum finite prefix):** the uniform ground
family is proved precisely when every permitted short positive volume has
a nonzero zero-momentum ground vector. This condition is characterized,
not derived from the source's unique frustration-free ground-space
hypothesis. See
`docs/paper-gaps/spwc10_ground_state_dichotomy_quantifiers.tex`.

Source: SPWC10, arXiv:0909.5347, Theorem 5 and proof, lines 850--880.
-/

@[expose] public section

section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {d L : ℕ}

/-- A single sufficiently long ring with a one-dimensional kernel forces a
period-one representative of the state on that ring. The coefficient is nonzero,
the bond dimension does not increase, and the local inclusion holds independently
of any assumption about other volumes. -/
theorem exists_period_one_local_kernel_of_length_bound
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (hh : h.PosSemidef)
    {D N : ℕ} [NeZero N] (hUnique : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant N h).hamiltonian)) = 1)
    (A : MPSTensor d D) (hBound : L + periodicWordSpanBound D ≤ N)
    (hA : mpvState A N ≠ 0)
    (hzero : Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant N h).hamiltonian (mpvState A N) = 0) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ D₀ ≤ D ∧ ∃ B : MPSTensor d D₀,
      IsPeriodic 1 B ∧ ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
        LinearMap.ker (Matrix.toEuclideanLin h) ∧
      ∃ c : ℂ, c ≠ 0 ∧ mpvState A N = c • mpvState B N := by
  obtain ⟨r, dim, m, B, c, hper, hdvd, hc, hsep, hsum, heq⟩ :=
    exists_active_periodic_blocks A (NeZero.pos N)
  have hstate := mpvState_eq_sum_of_decomp A B c (fun σ ↦ (heq σ).symm)
  have hlen := periodicTupleSpanBound_le_of_isPeriodic hper hsum
  have hker := map_groundSpace_le_ker_of_periodic_sum B c hper hdvd hsep hc h hh
    (N := N) (by omega) (by rwa [← hstate])
  have hcount := sum_period_le_finrank_ker_of_local_inclusions B hper hdvd hsep h hker
    (N := N) (by omega) (by omega)
  rw [hUnique] at hcount
  have hr : r ≤ 1 := by
    calc
      r = ∑ _ : Fin r, 1 := by simp
      _ ≤ ∑ j, m j := Finset.sum_le_sum fun j _ ↦ (hper j).period_pos
      _ ≤ 1 := hcount
  have hrpos : 0 < r := by
    by_contra! h
    obtain rfl : r = 0 := by omega
    exact hA (by simpa using hstate)
  obtain rfl : r = 1 := by omega
  rw [Fin.sum_univ_one] at hstate hsum hcount
  have hm : m 0 = 1 := le_antisymm hcount (hper 0).period_pos
  have hper0 := hper 0
  rw [hm] at hper0
  exact ⟨_, Nat.pos_of_ne_zero (hper 0).bondDim_ne_zero, hsum, B 0,
    hper0, hker 0, c 0, hc 0, hstate⟩

/-- A normal representative satisfying the local constraints generates the unique
ground line from the larger of the interaction range and the positive blocking length
onwards. -/
theorem normal_ground_family_of_local_kernel
    (h : Matrix (Cfg d L) (Cfg d L) ℂ)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1)
    {D : ℕ} [NeZero D] (B : MPSTensor d D) (hB : Kraus.IsNormal B)
    (hker : ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin h)) :
    ∀ M [NeZero M], max L (blockInjectivityBound D) ≤ M → mpvState B M ≠ 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState B M := by
  intro M _ hM
  obtain ⟨hLM, hqM⟩ := max_le_iff.mp hM
  have hne := mpvState_ne_zero_of_isNBlkInjective (isNBlkInjective_blockInjectivityBound B hB)
    (blockInjectivityBound_pos D) hqM
  have hz :=
    toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_of_map_groundSpace_le_ker
      B h hker hLM
  exact ⟨hne, eq_span_singleton_of_mem_of_finrank_eq_one (hUnique M hLM) hz hne⟩

/-- A normal tensor that solves one ring of length at least
`L + wordSpanBound D` generates the ground lines on all rings of length at least
`max L (blockInjectivityBound D)`. The original tensor itself works. For bond one
the complement can be empty. -/
theorem normal_ground_family_of_length_bound
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (hh : h.PosSemidef)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1)
    {D N : ℕ} [NeZero D] [NeZero N] (A : MPSTensor d D) (hn : Kraus.IsNormal A)
    (hBound : L + wordSpanBound D ≤ N)
    (hzero : Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant N h).hamiltonian (mpvState A N) = 0) :
    ∀ M [NeZero M], max L (blockInjectivityBound D) ≤ M → mpvState A M ≠ 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState A M := by
  have hInj : Kraus.IsNBlkInjective A (N - L) :=
    hn.isNBlkInjective_of_wordSpanBound_le (by omega)
  exact normal_ground_family_of_local_kernel h hUnique A hn
    (map_groundSpace_le_ker_of_isNBlkInjective A h hh (by omega) hInj hzero)

/-- At any length with no divisor in `[2,D]`, only normal blocks are needed.
A complement of the positive blocking length already suffices. In particular this
applies to every prime `N > D`. Project sharpening of SPWC10, lines 858--880. -/
theorem exists_normal_local_kernel_of_no_small_divisor
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (hh : h.PosSemidef)
    {D N : ℕ} [NeZero N] (A : MPSTensor d D) (hN : 2 ≤ N)
    (hdiv : ∀ m : ℕ, 2 ≤ m → m ≤ D → ¬m ∣ N)
    (hBound : L + blockInjectivityBound D ≤ N) (hA : mpvState A N ≠ 0)
    (hzero : Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant N h).hamiltonian (mpvState A N) = 0) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ D₀ ≤ D ∧ ∃ B : MPSTensor d D₀,
      Kraus.IsNormal B ∧ ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
        LinearMap.ker (Matrix.toEuclideanLin h) := by
  obtain ⟨r, dim, B, c, hdim, hdimD, -, hsum, -, -, -, hinj, hsep, hc, heq⟩ :=
    exists_normal_blocks_of_no_small_divisor A hN hdiv
  have hstate := mpvState_eq_sum_of_decomp A B c heq
  have hn (j) : Kraus.IsNormal (B j) := ⟨_, blockInjectivityBound_pos D, hinj j⟩
  have hspan : WordTupleSpanTop B (N - L) :=
    wordTupleSpanTop_of_isNormal_of_sum_le B hn hdim hsep hsum (by omega)
  have hker := map_groundSpace_le_ker_of_toEuclideanLin_hamiltonian_translationInvariant_eq_zero
    B c hc h hh (by omega) hspan (by rwa [← hstate])
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (hA (by simpa using hstate)).elim
  · let j := (⟨0, hr⟩ : Fin r)
    exact ⟨dim j, hdim j, hdimD j, B j, hn j, hker j⟩

/-- One nonzero letter already suffices to normalize a bond-one tensor. -/
theorem isNormal_of_mpvState_ne_zero_of_bond_le_one {D N : ℕ} [NeZero N]
    {A : MPSTensor d D} (hd : D ≤ 1) (hA : mpvState A N ≠ 0) :
    0 < D ∧ Kraus.IsNormal A := by
  have hne : ∃ σ : Cfg d N, MPTensor.mpv A σ ≠ 0 := by
    by_contra! hz
    exact hA (PiLp.ext fun σ ↦ hz σ)
  obtain ⟨a, ha⟩ := exists_apply_ne_zero_of_mpv_ne_zero A (NeZero.pos N) hne
  have hpos : 0 < D := by
    by_contra! hz
    have he : D = 0 := by omega
    subst D
    exact ha (by ext i; exact Fin.elim0 i)
  have he : D = 1 := by omega
  subst D
  refine ⟨hpos, isNormal_of_bondOne a ?_⟩
  intro h
  exact ha (by ext i j; simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using h)

/-- One ground representation at any sufficiently large length yields a
fixed normal tensor, local kernel inclusion and explicit onset. The initial
length need not be prime. Project strengthening of SPWC10, Theorem 5,
lines 858--880. -/
theorem exists_normal_eventual_ground_data_of_length_bound
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (hh : h.PosSemidef)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1)
    {D N : ℕ} [NeZero N] (A : MPSTensor d D)
    (hBound : L + wordSpanBound D ≤ N)
    (hA : mpvState A N ≠ 0)
    (hzero : Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant N h).hamiltonian (mpvState A N) = 0) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ D₀ ≤ D ∧ ∃ B : MPSTensor d D₀,
      Kraus.IsNormal B ∧ ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
        LinearMap.ker (Matrix.toEuclideanLin h) ∧
      ∀ M [NeZero M], max L (blockInjectivityBound D₀) ≤ M → mpvState B M ≠ 0 ∧
        LinearMap.ker (Matrix.toEuclideanLin
          (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState B M := by
  by_cases hd : D ≤ 1
  · obtain ⟨hpos, hn⟩ := isNormal_of_mpvState_ne_zero_of_bond_le_one hd hA
    have : NeZero D := ⟨hpos.ne'⟩
    have hker := map_groundSpace_le_ker_of_isNBlkInjective A h hh (N := N) (by omega)
      (hn.isNBlkInjective_of_wordSpanBound_le (by omega)) hzero
    exact ⟨D, hpos, le_rfl, A, hn, hker, normal_ground_family_of_local_kernel h hUnique A hn hker⟩
  rw [wordSpanBound, ite_eq_right hd] at hBound
  obtain ⟨D₀, hpos, hdim, B, hper, hker, -⟩ :=
    exists_period_one_local_kernel_of_length_bound h hh (hUnique N (by omega))
      A hBound hA hzero
  have : NeZero D₀ := ⟨hpos.ne'⟩
  have hn := hper.isNormal_of_period_one
  exact ⟨D₀, hpos, hdim, B, hn, hker, normal_ground_family_of_local_kernel h hUnique B hn hker⟩

/-- **All-length ground-state dichotomy.** Either a fixed normal tensor generates
the ground line at every length from an explicit quadratic threshold, or every
nonzero periodic ground representation satisfies `N < L + wordSpanBound D`.
Project strengthening
of the eventual part of SPWC10, Theorem 5, lines 850--880. -/
theorem eventually_fixed_mps_or_quadratic_length_bound
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (hh : h.PosSemidef)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1) :
    (∃ (D₀ : ℕ) (B : MPSTensor d D₀), Kraus.IsNormal B ∧
      ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
        LinearMap.ker (Matrix.toEuclideanLin h) ∧
      ∀ M [NeZero M], max L (blockInjectivityBound D₀) ≤ M → mpvState B M ≠ 0 ∧
        LinearMap.ker (Matrix.toEuclideanLin
          (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState B M) ∨
    (∀ (N : ℕ) [NeZero N] (D : ℕ) (A : MPSTensor d D), mpvState A N ≠ 0 →
      Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
          (mpvState A N) = 0 →
        N < L + wordSpanBound D) := by
  apply or_iff_not_imp_left.mpr
  intro hFixed N _ D A hA hzero
  by_contra! hB
  obtain ⟨D₀, -, -, B, hdata⟩ :=
    exists_normal_eventual_ground_data_of_length_bound h hh hUnique A hB hA hzero
  exact hFixed ⟨D₀, B, hdata⟩

end MPSTensor

end

section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {d L : ℕ}

/-- A common size for the eventual tensor and all the shorter cyclic vectors.
The largest exceptional length is at most `M₀ - 1`. -/
def finitePrefixBond (d D M₀ : ℕ) : ℕ :=
  max (max 1 D) (cyclicBondBound d (M₀ - 1))

/-- At positive physical dimension the finite prefix costs at most a constant
times the square root of the configuration-space dimension at its final site count. -/
theorem finitePrefixBond_le {D M₀ : ℕ} (hd : 0 < d) :
    finitePrefixBond d D M₀ ≤ max (max 1 D) (4 * d ^ ((M₀ - 1) / 2)) :=
  max_le_max_left _ (cyclicBondBound_le_four_mul_pow_half hd _)

/-- An eventual spanning tensor gives one common dimension at which every
cyclically invariant zero-energy vector can be represented *exactly*. No
uniqueness or nonvanishing assumption on the short rings is needed.
Project sharpening of the finite-prefix step for SPWC10, Theorem 5. -/
theorem exists_fixed_bond_mpvState_of_cyclic_ground_vector
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) {D : ℕ} (B : MPSTensor d D) (M₀ : ℕ)
    (hB : ∀ M [NeZero M], M₀ ≤ M →
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian) ≤ ℂ ∙ mpvState B M)
    {M : ℕ} [NeZero M] (ψ : MPVSpace (Fin d) M)
    (hzero : Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant M h).hamiltonian ψ = 0)
    (hTI : ∀ (s : Fin M) (σ : Fin M → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ) :
    ∃ C : MPSTensor d (finitePrefixBond d D M₀), mpvState C M = ψ := by
  have hM := NeZero.pos M
  by_cases hlong : M₀ ≤ M
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hB M hlong (LinearMap.mem_ker.mpr hzero))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hM
    let C : MPSTensor d D := fun i ↦ z • B i
    have hDK : D ≤ finitePrefixBond d D M₀ := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨padBond C _, (mpvState_padBond C hDK hM).trans ?_⟩
    rw [← hc]
    refine PiLp.ext fun σ ↦ ?_
    change MPTensor.mpv (fun i ↦ z • B i) σ = c * MPTensor.mpv B σ
    rw [mpv_smul, hz]
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, PiLp.ext fun σ ↦ Fin.elim0 (σ ⟨0, hM⟩)⟩
    obtain ⟨C, hC⟩ := exists_mpvState_eq_of_cyclic_invariant hM ψ hTI
    have hle : cyclicBondBound d M ≤ finitePrefixBond d D M₀ :=
      (cyclicBondBound_mono hd (show M ≤ M₀ - 1 by omega)).trans (le_max_right _ _)
    exact ⟨padBond C _, (mpvState_padBond C hle hM).trans hC⟩

/-- The literal all-positive-volume common-bond family is equivalent to
zero cyclic momentum at the finitely many permitted volumes preceding
the eventual fixed tensor. This makes the remaining source quantifier
explicit without assuming short periodic representations.
Source: SPWC10, Theorem 5, lines 850--880, finite-prefix boundary. -/
theorem uniform_bond_family_iff_short_cyclic_ground
    (h : Matrix (Cfg d L) (Cfg d L) ℂ)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1)
    {D : ℕ} (B : MPSTensor d D) (M₀ : ℕ)
    (hB : ∀ M [NeZero M], M₀ ≤ M → mpvState B M ≠ 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState B M) :
    (∃ K : ℕ, 0 < K ∧ ∀ M [NeZero M], L ≤ M →
      ∃ C : MPSTensor d K, mpvState C M ≠ 0 ∧
        LinearMap.ker (Matrix.toEuclideanLin
          (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState C M) ↔
    (∀ M [NeZero M], L ≤ M → M < M₀ →
      ∃ ψ : MPVSpace (Fin d) M, ψ ≠ 0 ∧ Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian ψ = 0 ∧
        ∀ (s : Fin M) (σ : Fin M → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ) := by
  classical
  constructor
  · rintro ⟨K, _, hK⟩ M _ hLM _
    obtain ⟨C, hC, hker⟩ := hK M hLM
    refine ⟨mpvState C M, hC, ?_, mpvState_cyclic_invariant C⟩
    change mpvState C M ∈ LinearMap.ker (Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant M h).hamiltonian)
    rw [hker]
    exact Submodule.mem_span_singleton_self _
  · intro hshort
    refine ⟨finitePrefixBond d D M₀, lt_max_of_lt_left (lt_max_of_lt_left one_pos), ?_⟩
    intro M _ hLM
    by_cases hlong : M₀ ≤ M
    · have hDK : D ≤ finitePrefixBond d D M₀ := (le_max_right _ _).trans (le_max_left _ _)
      refine ⟨padBond B _, ?_⟩
      rw [mpvState_padBond B hDK (NeZero.pos M)]
      exact hB M hlong
    obtain ⟨ψ, hψ, hzero, hTI⟩ := hshort M hLM (Nat.lt_of_not_ge hlong)
    obtain ⟨C, hC⟩ := exists_fixed_bond_mpvState_of_cyclic_ground_vector h B M₀
      (fun M _ hM ↦ (hB M hM).2.le) ψ hzero hTI
    refine ⟨C, hC.trans_ne hψ, ?_⟩
    rw [hC]
    exact eq_span_singleton_of_mem_of_finrank_eq_one (hUnique M hLM) hzero hψ

end MPSTensor

end
