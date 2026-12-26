/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
public import TNLean.MPS.Transfer.Irreducible.Periodic
import QICLean.Analysis.Topology.MatrixRankClosed
import TNLean.MPS.CanonicalForm.Periodic.Overlap.SelfOverlapNonrep
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Periodic overlap dichotomy: main statement

This module contains the statement of the source proposition
`equal-or-orthogonal-generalized` and its eventual linear-independence corollary.

## Main declarations

* `periodicOverlapDichotomy`
* `periodicFamily_eventuallyLinearlyIndependent_of_cross_overlap_tendsto_zero`
* `MPSTensor.periodicBasis_nonzero_subfamily_eventuallyLinearlyIndependent`: independence of the
  non-zero members of a basis of periodic vectors.

## References

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, proposition `equal-or-orthogonal-generalized`
  and Appendix A.
-/

@[expose] public section

open MPTensor

section Dichotomy

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
open Filter Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-! ## Main dichotomy from `equal-or-orthogonal-generalized` -/

/-- **Periodic overlap dichotomy.** For two irreducible blocks of spectral radius one, either the
overlap of their matrix product vectors tends to zero, or the bond dimensions agree and the blocks
are related by a similarity and a phase. The second case forces equal periods,
`IsSpectrallyPeriodic.period_eq_of_hetRepeatedBlocks`.

Source: arXiv:1708.00029, Proposition equal-or-orthogonal-generalized, lines 589--609; appendix
proof, lines 903--1118.

**Local fix (proof route):** the source compares the cyclic sectors of the two
blocked tensors. Here only irreducibility and the trace-preserving normalization are
used: the overlap decays unless the bond dimensions agree and the tensors are
gauge-phase equivalent, and then the phase has modulus one. See
`docs/paper-gaps/dccsp17_periodic_overlap_route_alignment.tex`. -/
theorem periodicOverlapDichotomy {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {m_a m_b : ℕ} (hA : IsSpectrallyPeriodic m_a A) (hB : IsSpectrallyPeriodic m_b B) :
    Tendsto (fun N ↦ mpvOverlap A B N) atTop (nhds 0) ∨
      ∃ hdim : D₁ = D₂,
        UnitGaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  obtain ⟨σ, -, -, hGA, hA'⟩ := hA.exists_isPeriodic_tpGauge
  obtain ⟨τ, -, -, hGB, hB'⟩ := hB.exists_isPeriodic_tpGauge
  have hov : mpvOverlap A B = mpvOverlap (Kraus.tpGauge A σ) (Kraus.tpGauge B τ) := by
    ext N
    simp only [mpvOverlap, GaugeEquiv.sameMPV hGA N, GaugeEquiv.sameMPV hGB N]
  rw [hov]
  by_cases hD : D₁ = D₂
  · subst hD
    by_cases h : GaugePhaseEquiv (Kraus.tpGauge A σ) (Kraus.tpGauge B τ)
    · obtain ⟨X, ζ, hζ, hX⟩ := h
      exact .inr ⟨rfl, (hGA.toUnitGaugePhaseEquiv.trans (.of_norm_eq_one X
        (gaugePhase_scalar_norm_eq_one_of_leftCanonical_irreducible
          hA'.leftCanonical hB'.leftCanonical hB'.irreducible hζ hX) hX)).trans
        hGB.symm.toUnitGaugePhaseEquiv⟩
    · exact .inl (mpvOverlap_tendsto_zero_of_irreducible_TP _ _ hA'.irreducible hB'.irreducible
        hA'.leftCanonical hB'.leftCanonical h)
  · exact .inl (mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP _ _ hA'.irreducible
      hB'.irreducible hA'.leftCanonical hB'.leftCanonical hD)

/-- A finite periodic family is eventually linearly independent along a common
period when every cross overlap tends to zero.

This is the Gram-matrix argument used in the independence consequence of
arXiv:1708.00029, lines 604--608: the self-overlaps tend to the positive
periods, while the cross overlaps tend to zero. -/
theorem periodicFamily_eventuallyLinearlyIndependent_of_cross_overlap_tendsto_zero
    {ι : Type*} [Finite ι]
    {dim : ι → ℕ}
    (A : (k : ι) → MPTensor α (Fin (dim k)))
    (period : ι → ℕ)
    (hPer : ∀ k, IsSpectrallyPeriodic (period k) (A k))
    (p : ℕ) [NeZero p]
    (hDiv : ∀ k, period k ∣ p)
    (hCross : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (A i) (A j) N) atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      LinearIndependent ℂ (fun k => mpvState (A k) (p * N)) := by
  -- Lem1t-style Gram argument (arXiv:1708.00029 lines 511--519, 604--608): the
  -- states `mpvState (A k) (p·N)` have Gram matrix converging to the
  -- nondegenerate diagonal `diag(period k)` — the diagonal from
  -- `tendsto_mpvOverlap_self`, the off-diagonal from `hCross` — so they are
  -- eventually linearly independent by
  -- `eventually_linearIndependent_of_gram_tendsto_nondegenerate`.
  classical
  let : Fintype ι := Fintype.ofFinite ι
  set V := lp (fun N : ℕ => MPVSpace α N) 2 with hV
  set v : ι → ℕ → V :=
    fun k N => lp.single 2 (p * N) (mpvState (α := α) (A k) (p * N)) with hv
  set L : Matrix ι ι ℂ := Matrix.diagonal (fun k => (period k : ℂ)) with hLdef
  have hLdet : L.det ≠ 0 := by
    rw [hLdef, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun k _ => by exact_mod_cast (hPer k).period_pos.ne'
  have hGram : ∀ i j, Tendsto (fun N => ⟪v i N, v j N⟫_ℂ) atTop (nhds (L i j)) := by
    intro i j
    have hreduce : (fun N => ⟪v i N, v j N⟫_ℂ)
        = fun N => star (mpvOverlap (α := α) (A i) (A j) (p * N)) := by
      funext N
      simp only [hv]
      rw [lp.inner_single_left, lp.single_apply_self, mpvOverlap_eq_star_mpvInner, star_star]
      rfl
    rw [hreduce]
    by_cases hij : i = j
    · subst hij
      have hLii : L i i = (period i : ℂ) := by simp [hLdef]
      rw [hLii]
      obtain ⟨c, hc⟩ := hDiv i
      have hcpos : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h
        · rw [h0, Nat.mul_zero] at hc; exact absurd hc (NeZero.ne p)
        · exact h
      have hmap : Tendsto (fun N : ℕ => c * N) atTop atTop :=
        tendsto_atTop_mono (fun n => le_mul_of_one_le_left (Nat.zero_le n) hcpos) tendsto_id
      have hcomp : Tendsto (fun N => mpvOverlap (α := α) (A i) (A i) (p * N)) atTop
          (nhds (period i : ℂ)) :=
        ((hPer i).tendsto_mpvOverlap_self.comp hmap).congr fun N => by
          simp only [Function.comp]; rw [hc, mul_assoc]
      simpa using hcomp.star
    · have hLij : L i j = 0 := by simp [hLdef, Matrix.diagonal_apply_ne _ hij]
      rw [hLij]
      have hmap : Tendsto (fun N : ℕ => p * N) atTop atTop :=
        tendsto_atTop_mono (fun n => le_mul_of_one_le_left (Nat.zero_le n)
          (NeZero.pos p)) tendsto_id
      simpa using ((hCross i j hij).comp hmap).star
  have hLI : ∀ᶠ N in atTop, LinearIndependent ℂ (fun k : ι => v k N) :=
    eventually_linearIndependent_of_gram_tendsto_nondegenerate (v := v) L hLdet hGram
  rw [Filter.eventually_atTop] at hLI
  obtain ⟨N₀, hN₀⟩ := hLI
  refine ⟨N₀, fun N hN => ?_⟩
  let fN : MPVSpace α (p * N) →ₗ[ℂ] V :=
    lp.lsingle (𝕜 := ℂ) (E := fun N : ℕ => MPVSpace α N) 2 (p * N)
  have hN' : LinearIndependent ℂ (fun k : ι => fN (mpvState (α := α) (A k) (p * N))) := by
    convert hN₀ N hN using 1
    ext k L i
    rfl
  exact LinearIndependent.of_comp fN hN'

end MPSTensor

end Dichotomy

section NonzeroSubfamily

/-!
## Independence of the non-zero members of a basis of periodic vectors

The consequence of the periodic overlap dichotomy recorded in
arXiv:1708.00029, lines 604--608 asserts that beyond some chain length the
*non-zero* members of the family of matrix-product vectors generated by a basis
of periodic tensors are linearly independent. A member is non-zero exactly at
those chain lengths that its period divides, so the assertion is about the
subfamily indexed by the blocks whose period divides the length, and it holds at
every sufficiently large length rather than only at common multiples of all the
periods.

### Main declarations

* `MPSTensor.periodicBasis_nonzero_subfamily_eventuallyLinearlyIndependent`

### References

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, proposition `equal-or-orthogonal-generalized`,
  lines 604--608, and its use in theorem `thm:bdequal`, lines 677--679.
-/

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- **Independence of the non-zero members of a basis of periodic vectors.**

For a pairwise non-repeated family of periodic tensors there is a chain length
beyond which, at every single length `N`, the matrix-product vectors of those
members whose period divides `N` are linearly independent.

This is the form of the independence consequence of proposition
`equal-or-orthogonal-generalized` that the proof of theorem `thm:bdequal` uses:
there the coefficient comparison is made at each large `N` separately, and only
the members with `m_j ∣ N` survive, the remaining ones generating the zero
vector.

The proof runs the common-multiple statement
`periodicFamily_eventuallyLinearlyIndependent_of_cross_overlap_tendsto_zero`
once for each of the finitely many subfamilies, at the least common multiple of
the periods occurring in that subfamily, and then takes the largest of the
finitely many thresholds obtained, scaled by the least common multiple of all
the periods. At a length `N` past that threshold the subfamily of members whose
period divides `N` has its own least common multiple dividing `N`, and the
quotient is past that subfamily's own threshold.

Source: arXiv:1708.00029, proposition `equal-or-orthogonal-generalized`,
lines 604--608; used at lines 677--679. -/
theorem periodicBasis_nonzero_subfamily_eventuallyLinearlyIndependent
    {ι : Type*} [Finite ι] {dim : ι → ℕ}
    (A : (j : ι) → MPTensor α (Fin (dim j)))
    (period : ι → ℕ)
    (hPer : ∀ j, IsSpectrallyPeriodic (period j) (A j))
    (hNonrep : ∀ i j, i ≠ j →
      ∀ (hdim : dim i = dim j),
        ¬ UnitGaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) (A i)) (A j)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      LinearIndependent ℂ
        (fun j : {j : ι // period j ∣ N} => mpvState (α := α) (A ↑j) N) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  -- Every period is positive, so every least common multiple of periods is.
  have hlcmPos : ∀ S : Finset (ι), 0 < S.lcm period := by
    intro S
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨x, _, hx⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (hPer x).period_pos.ne' hx
  -- One threshold per subfamily, from the common-multiple statement.
  have key : ∀ S : Finset (ι), ∃ M : ℕ, ∀ n ≥ M,
      LinearIndependent ℂ
        (fun k : {j : ι // j ∈ S} =>
          mpvState (α := α) (A ↑k) (S.lcm period * n)) := by
    intro S
    have : NeZero (S.lcm period) := ⟨(hlcmPos S).ne'⟩
    refine periodicFamily_eventuallyLinearlyIndependent_of_cross_overlap_tendsto_zero
      (fun k : {j : ι // j ∈ S} => A ↑k) (fun k => period ↑k)
      (fun k => hPer ↑k) (S.lcm period) (fun k => Finset.dvd_lcm k.property) ?_
    intro i j hij
    have hij' : (i : ι) ≠ (j : ι) := fun h => hij (Subtype.ext h)
    rcases periodicOverlapDichotomy (hPer ↑i) (hPer ↑j) with
      hdecay | ⟨hdim, hrep⟩
    · exact hdecay
    · exact absurd hrep (hNonrep ↑i ↑j hij' hdim)
  choose M hM using key
  have hLPos : 0 < (Finset.univ : Finset (ι)).lcm period := hlcmPos _
  refine ⟨(Finset.univ : Finset (Finset (ι))).sup
    (fun S => (Finset.univ : Finset (ι)).lcm period * M S), fun N hN => ?_⟩
  set S : Finset (ι) := {j | period j ∣ N} with hSdef
  have hmem : ∀ x : ι, x ∈ S ↔ period x ∣ N := by
    intro x; simp [hSdef]
  obtain ⟨n, hn⟩ : S.lcm period ∣ N := Finset.lcm_dvd fun b hb => (hmem b).mp hb
  have hple : S.lcm period ≤ (Finset.univ : Finset (ι)).lcm period :=
    Nat.le_of_dvd hLPos (Finset.lcm_mono (Finset.subset_univ S))
  have hMS : M S ≤ n := by
    have h1 : (Finset.univ : Finset (ι)).lcm period * M S ≤ N :=
      le_trans (Finset.le_sup (f := fun S : Finset (ι) =>
        (Finset.univ : Finset (ι)).lcm period * M S) (Finset.mem_univ S)) hN
    rw [hn] at h1
    exact Nat.le_of_mul_le_mul_left
      (le_trans h1 (Nat.mul_le_mul_right n hple)) hLPos
  have hLI := hM S n hMS
  rw [← hn] at hLI
  exact hLI.comp (Equiv.subtypeEquivRight fun x => (hmem x).symm)
    (Equiv.subtypeEquivRight fun x => (hmem x).symm).injective

end MPSTensor

end NonzeroSubfamily

section Spanning

/-!
## Spanning by the nonzero vectors of a sector decomposition

The multiplicity expansion expresses the state of a sector decomposition as
a linear combination of its basis-block states. Removing zero vectors does
not change this conclusion. This proves the spanning clause of
arXiv:1708.00029, Proposition 3.3, lines 604--608, at every chain length.
No periodicity or normalization assumption is needed for this clause.
-/

open scoped BigOperators

namespace MPSTensor

variable {α : Type*}

/-- The state of an assembled tensor belongs to the span of its nonzero
basis-block states at every length.

Source: arXiv:1708.00029, Proposition 3.3, lines 604--608. The coefficients are
the sums of the length-th powers of the multiplicity entries. -/
theorem SectorDecomposition.mpvState_mem_span_nonzero [Finite α] (P : SectorDecomposition α)
    (N : ℕ) :
    mpvState P.toTensor N ∈ Submodule.span ℂ
      (Set.range (fun j : {j : Fin P.basisCount // mpvState (P.basis j) N ≠ 0} =>
        mpvState (P.basis j) N)) := by
  have : Fintype α := Fintype.ofFinite α
  rw [P.mpvState_toTensor_eq_sum_coeff]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h : mpvState (P.basis j) N = 0
  · simp [h]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, h⟩, rfl⟩)

end MPSTensor

end Spanning
