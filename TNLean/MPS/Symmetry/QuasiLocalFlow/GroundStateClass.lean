/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.ApproximateEdgeFamily
public import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateFactor

/-!
# Factor systems of gapped symmetric ground states on long rings

On a sequence of rings and arcs whose lengths tend to infinity, the edge operators of the ground
states of a gapped symmetric interaction have a factor system `ω : G × G → U(1)` in the limit along
an ultrafilter, where the errors vanish. It is unique up to a coboundary, and does not change along
a continuous path of gapped symmetric interactions. The ground states need not be matrix product
states, and the path need not be differentiable or of finite length.

The radii `r` of the neighbourhoods of the ends of the arcs grow more slowly than the lengths of the
arcs, and faster than every power of the logarithm of the length of the ring, so that the errors
`N^m e^{-c r^α}` of one ring tend to zero.

## Main definitions

* `MPSTensor.IsArcSequence`: such a sequence of rings, arcs and radii.

## Main results

* `MPSTensor.isArcSequence_sqrt`: an example.
* `MPSTensor.IsArcSequence.isClusteringFamily`: the correlations between the ends vanish.
* `MPSTensor.IsArcSequence.exists_isApproxEdgeFamily`: the edge operators in the limit.
* `MPSTensor.IsArcSequence.exists_factor_eq_of_continuousOn`: the coboundary relation along a
  continuous path.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Sections II.C and II.F.
* Ogata, arXiv:1810.01045, for the class of a gapped ground state of the infinite chain and its
  invariance.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator Topology
open MPTensor Matrix ManyBody Set Filter

namespace MPSTensor

variable {d : ℕ} {ι : Type*} {N : ι → ℕ}

/-- **Long arcs on long rings.** The rings are even, the balls of radius `r n` about the two ends of
the arc `[a n, b n]` are disjoint, and along the filter `l` the arc and its complement are longer
than every multiple of `r n`, while `r n` grows faster than every power of `log N n`. -/
structure IsArcSequence (l : Filter ι) (a b : ∀ n, Fin (N n)) (r : ι → ℕ) : Prop where
  even : ∀ n, Even (N n)
  le_left : ∀ n, (a n).val + 1 + 2 * r n ≤ (b n).val
  le_right : ∀ n, (b n).val + 1 + 2 * r n ≤ (a n).val + N n
  wide : ∀ K : ℕ, ∀ᶠ n in l, (a n).val + K * (r n + 1) ≤ (b n).val ∧
    (b n).val + K * (r n + 1) ≤ (a n).val + N n ∧ (b n).val + r n < N n
  growth : ∀ (m : ℕ) (c α : ℝ), 0 < c → 0 < α →
    Tendsto (fun n ↦ ((N n : ℝ) + 1) ^ m * Real.exp (-(c * (r n : ℝ) ^ α))) l (𝓝 0)

/-- A sequence of numbers of modulus one has a limit of modulus one along an ultrafilter. -/
private theorem exists_tendsto_of_norm_eq_one {𝒰 : Ultrafilter ι} {f : ι → ℂ}
    (hf : ∀ᶠ n in (𝒰 : Filter ι), ‖f n‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Tendsto f 𝒰 (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.mpr (show ∀ᶠ n in (𝒰 : Filter ι), f n ∈ Metric.sphere (0 : ℂ) 1 from
      hf.mono fun n hn ↦ by simpa using hn))
  exact ⟨z, by simpa using hz, h⟩

/-- Edge operators with vanishing errors, whose factor systems converge, are approximate edge
operators for the limit of the factor systems. -/
private theorem exists_isApproxEdgeFamily_of_tendsto {G : Type*} [Group G] {l : Filter ι}
    {a b : ∀ n, Fin (N n)} {r : ι → ℕ} {ψ : ∀ n, MPVSpace (Fin d) (N n)} (hψ : ∀ n, ‖ψ n‖ = 1)
    {u : G →* unitaryGroup (Fin d) ℂ} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) {w : ι → G → G → ℂ}
    (h : ∀ᶠ n in l, IsEdgeFactor u (ψ n) (a n) (b n) (r n) (ε n) (w n)) {ω : G → G → ℂ}
    (hω : ∀ g k, Tendsto (fun n ↦ w n g k) l (𝓝 (ω g k))) :
    ∃ L R, IsApproxEdgeFamily l ψ (fun n ↦ ballAlgebra d (a n) (r n))
      (fun n ↦ ballAlgebra d (b n) (r n)) (fun g n ↦ arcSymmetry u (a n) (b n) g) ω L R := by
  have key : ∀ n, ∃ L R : G → MPVSpace (Fin d) (N n) →L[ℂ] MPVSpace (Fin d) (N n),
      (∀ g, L g ∈ ballAlgebra d (a n) (r n)) ∧ (∀ g, R g ∈ ballAlgebra d (b n) (r n)) ∧
      (∀ g, ‖L g‖ ≤ 1) ∧ (∀ g, ‖R g‖ ≤ 1) ∧
      (IsEdgeFactor u (ψ n) (a n) (b n) (r n) (ε n) (w n) →
        IsEdgeFamily (ψ n) (ballAlgebra d (a n) (r n)) (ballAlgebra d (b n) (r n))
          (arcSymmetry u (a n) (b n)) (w n) (ε n) (ε n) L R) := by
    intro n
    by_cases hn : IsEdgeFactor u (ψ n) (a n) (b n) (r n) (ε n) (w n)
    · obtain ⟨L, R, hLR⟩ := hn
      exact ⟨L, R, hLR.left_mem, hLR.right_mem, hLR.norm_left_le, hLR.norm_right_le, fun _ ↦ hLR⟩
    · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ zero_mem _, fun _ ↦ zero_mem _,
        fun _ ↦ norm_zero.trans_le zero_le_one, fun _ ↦ norm_zero.trans_le zero_le_one,
        fun h ↦ absurd h hn⟩
  choose L R hL hR nL nR hLR using key
  refine ⟨fun g n ↦ L n g, fun g n ↦ R n g, fun g n ↦ hL n g, fun g n ↦ hR n g,
    fun g ↦ ⟨1, fun n ↦ nL n g⟩, fun g ↦ ⟨1, fun n ↦ nR n g⟩, fun g ↦ ?_, fun g k ↦ ?_⟩
  · refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hε
    filter_upwards [h] with n hn using (hLR n hn).apply_le g
  · have h1 : Tendsto (fun n ↦ ε n + ‖w n g k - ω g k‖) l (𝓝 0) := by
      simpa using hε.add ((hω g k).sub_const (ω g k)).norm
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h1
    filter_upwards [h] with n hn
    have h2 : ‖w n g k • L n (g * k) (ψ n) - ω g k • L n (g * k) (ψ n)‖ ≤ ‖w n g k - ω g k‖ := by
      rw [← sub_smul, norm_smul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      exact ((L n (g * k)).le_of_opNorm_le (nL n _) _).trans (by rw [hψ, one_mul])
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ((hLR n hn).mul_le g k) h2)

/-- **An arc sequence.** The ring has `4 (i + 1)` sites, the arc is one half of it, and the radius
is the integer part of the square root of `i`, where `i = n + s`. The shift `s` makes all rings of
the sequence as long as desired. -/
theorem isArcSequence_sqrt (s : ℕ) :
    IsArcSequence atTop (N := fun n ↦ 4 * (n + s + 1)) (fun n ↦ ⟨0, by omega⟩)
      (fun n ↦ ⟨2 * (n + s + 1), by omega⟩) (fun n ↦ Nat.sqrt (n + s)) := by
  have hq (i : ℕ) : Nat.sqrt i * Nat.sqrt i ≤ i := Nat.sqrt_le i
  have hq' (i : ℕ) : Nat.sqrt i ≤ i := Nat.sqrt_le_self i
  have htend : Tendsto (fun n ↦ Nat.sqrt (n + s)) atTop atTop := by
    refine tendsto_atTop.mpr fun K ↦ ?_
    filter_upwards [eventually_ge_atTop (K * K)] with n hn
    exact Nat.le_sqrt.mpr (by omega)
  refine ⟨fun n ↦ ⟨2 * (n + s + 1), by ring⟩, fun n ↦ ?_, fun n ↦ ?_, fun K ↦ ?_,
    fun m c α hc hα ↦ ?_⟩
  · have := hq' (n + s); dsimp only; omega
  · have := hq' (n + s); dsimp only; omega
  · filter_upwards [htend.eventually_ge_atTop K] with n hn
    have h1 := hq (n + s)
    have h2 := hq' (n + s)
    have h3 : K * (Nat.sqrt (n + s) + 1) ≤ Nat.sqrt (n + s) * (Nat.sqrt (n + s) + 1) :=
      Nat.mul_le_mul_right _ hn
    rw [mul_add_one (Nat.sqrt (n + s))] at h3
    omega
  · have h1 : Tendsto (fun q : ℕ ↦ (20 : ℝ) ^ m * (((q : ℝ) ^ α) ^ (2 * m / α) *
        Real.exp (-c * (q : ℝ) ^ α))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * m / α) c hc).comp
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)).const_mul ((20 : ℝ) ^ m)
      simpa using this
    refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ (h1.comp htend)
    filter_upwards [htend.eventually_ge_atTop 1] with n hn
    set q := Nat.sqrt (n + s)
    have h2 : ((q : ℝ) ^ α) ^ (2 * m / α) = ((q : ℝ) ^ 2) ^ m := by
      rw [← Real.rpow_mul (Nat.cast_nonneg q), mul_div_cancel₀ _ hα.ne', ← pow_mul,
        ← Real.rpow_natCast]
      push_cast
      rfl
    have h3 : ((4 * (n + s + 1) : ℕ) : ℝ) + 1 ≤ 20 * (q : ℝ) ^ 2 := by
      have h4 : n + s < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (n + s)
      have h5 : 4 * (n + s + 1) + 1 ≤ 20 * q ^ 2 := by nlinarith
      exact_mod_cast h5
    calc _ ≤ (20 * (q : ℝ) ^ 2) ^ m * Real.exp (-(c * (q : ℝ) ^ α)) := by gcongr
      _ = _ := by rw [Function.comp_apply, h2, mul_pow, neg_mul, mul_assoc]

theorem IsArcSequence.mono {l l' : Filter ι} {a b : ∀ n, Fin (N n)} {r : ι → ℕ} (hl : l' ≤ l)
    (h : IsArcSequence l a b r) : IsArcSequence l' a b r :=
  ⟨h.even, h.le_left, h.le_right, fun K ↦ (h.wide K).filter_mono hl,
    fun m c α hc hα ↦ (h.growth m c α hc hα).mono_left hl⟩

namespace IsArcSequence

variable [∀ n, NeZero (N n)] {J δ : ℝ} {a b : ∀ n, Fin (N n)} {r : ι → ℕ}

omit [∀ n, NeZero (N n)] in
/-- The error of the ground states of a gapped interaction tends to zero. -/
private theorem tendsto_error {l : Filter ι} (h : IsArcSequence l a b r) (C : ℝ) {c : ℝ}
    (hc : 0 < c) : Tendsto (fun n ↦ C * ((N n : ℝ) + 1) * Real.exp (-(c * r n))) l (𝓝 0) := by
  have := (h.growth 1 c 1 hc one_pos).const_mul C
  simpa only [pow_one, Real.rpow_one, mul_zero, mul_assoc] using this

/-- **The correlations of gapped ground states between the ends of the arcs vanish.** -/
theorem isClusteringFamily {l : Filter ι} (h : IsArcSequence l a b r) (hδ : 0 < δ)
    {k : MPOTensor.ChainOperator d 2} {ψ : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d)}
    (hψ1 : ∀ n, ‖ψ n‖ = 1) (hψ : ∀ᶠ n in l, IsGappedRingState J δ k (ψ n)) :
    IsClusteringFamily l ψ (fun n ↦ ballAlgebra d (a n) (r n))
      (fun n ↦ ballAlgebra d (b n) (r n)) := by
  classical
  obtain ⟨C, c, hC, hc, hcor⟩ := exists_hasCorrelations_ballAlgebra d (J := J) hδ
  set good : ι → Prop := fun n ↦ IsGappedRingState J δ k (ψ n) ∧
    (a n).val + 8 * (r n + 1) ≤ (b n).val ∧ (b n).val + 8 * (r n + 1) ≤ (a n).val + N n
  have hgood : ∀ᶠ n in l, good n := by
    filter_upwards [hψ, h.wide 8] with n h1 h2 using ⟨h1, h2.1, h2.2.1⟩
  refine ⟨hψ1, fun n P hP Q hQ ↦ commute_of_mem_ballAlgebra (h.le_left n) (h.le_right n) hP hQ,
    fun n ↦ if good n then C * ((N n : ℝ) + 1) * Real.exp (-(c * r n)) else 2, ?_, fun n ↦ ?_,
    fun n P hP Q hQ ↦ ?_⟩
  · refine (h.tendsto_error C hc).congr' ?_
    filter_upwards [hgood] with n hn
    rw [ite_eq_left hn]
  · dsimp only
    split_ifs <;> positivity
  · dsimp only
    split_ifs with hn
    · exact (hcor hn.1 _ _ _ hn.2.1 hn.2.2).le P (ballAlgebra_mono _ (by omega) hP) Q
        (ballAlgebra_mono _ (by omega) hQ)
    · have h1 (T : MPVSpace (Fin d) (N n) →L[ℂ] MPVSpace (Fin d) (N n)) :
          ‖⟪ψ n, T (ψ n)⟫_ℂ‖ ≤ ‖T‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hψ1, one_mul]
        exact (T.le_opNorm _).trans (by rw [hψ1, mul_one])
      calc _ ≤ ‖⟪ψ n, (P * Q) (ψ n)⟫_ℂ‖ + ‖⟪ψ n, P (ψ n)⟫_ℂ * ⟪ψ n, Q (ψ n)⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ ‖P‖ * ‖Q‖ + ‖P‖ * ‖Q‖ := by
            rw [norm_mul]
            exact add_le_add ((h1 _).trans (norm_mul_le _ _))
              (mul_le_mul (h1 P) (h1 Q) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖P‖ * ‖Q‖ := by ring

variable {G : Type*} [Group G] {u : G →* unitaryGroup (Fin d) ℂ}

/-- The factor systems of the ground states on the single rings of the sequence. -/
private theorem exists_isEdgeFactor_sequence [NeZero d] {l : Filter ι} (h : IsArcSequence l a b r)
    (hJ : 0 ≤ J) (hδ : 0 < δ) {k : MPOTensor.ChainOperator d 2}
    {ψ : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d)}
    (hψ : ∀ᶠ n in l, IsGappedRingState J δ k (ψ n)) (hu : IsSymmetricInteraction u k) :
    ∃ (C c : ℝ) (w : ι → G → G → ℂ), 0 < C ∧ 0 < c ∧
      ∀ᶠ n in l, IsEdgeFactor u (ψ n) (a n) (b n) (r n)
        (C * ((N n : ℝ) + 1) * Real.exp (-(c * r n))) (w n) := by
  obtain ⟨C, c, K, hC, hc, -, hedge⟩ := exists_isEdgeFactor d hJ hδ
  have key : ∀ n, ∃ w : G → G → ℂ, IsGappedRingState J δ k (ψ n) →
      (a n).val + K * (r n + 1) ≤ (b n).val → (b n).val + K * (r n + 1) ≤ (a n).val + N n →
      (b n).val + r n < N n → IsEdgeFactor u (ψ n) (a n) (b n) (r n)
        (C * ((N n : ℝ) + 1) * Real.exp (-(c * r n))) w := by
    intro n
    by_cases hn : IsGappedRingState J δ k (ψ n) ∧ (a n).val + K * (r n + 1) ≤ (b n).val ∧
      (b n).val + K * (r n + 1) ≤ (a n).val + N n ∧ (b n).val + r n < N n
    · have hN2 : 2 ≤ N n := by have := h.le_left n; have := (b n).isLt; omega
      obtain ⟨w, hw⟩ := hedge (h.even n) hN2 hn.1 hu _ _ _ hn.2.1 hn.2.2.1 hn.2.2.2
      exact ⟨w, fun _ _ _ _ ↦ hw⟩
    · exact ⟨1, fun h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ hn⟩
  choose w hw using key
  refine ⟨C, c, w, hC, hc, ?_⟩
  filter_upwards [hψ, h.wide K] with n h1 h2 using hw n h1 h2.1 h2.2.1 h2.2.2

/-- **The edge operators of gapped symmetric ground states on long rings.** Along an ultrafilter
the products of the symmetry over the arcs act on the ground states of a gapped symmetric
interaction by operators near the ends of the arcs, which multiply with a factor system of modulus
one. -/
theorem exists_isApproxEdgeFamily [NeZero d] {𝒰 : Ultrafilter ι}
    (h : IsArcSequence (𝒰 : Filter ι) a b r) (hδ : 0 < δ) {k : MPOTensor.ChainOperator d 2}
    {ψ : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d)} (hψ1 : ∀ n, ‖ψ n‖ = 1)
    (hψ : ∀ᶠ n in (𝒰 : Filter ι), IsGappedRingState J δ k (ψ n))
    (hu : IsSymmetricInteraction u k) :
    ∃ (ω : G → G → ℂ), (∀ g g', ‖ω g g'‖ = 1) ∧ ∃ L R, IsApproxEdgeFamily (𝒰 : Filter ι) ψ
      (fun n ↦ ballAlgebra d (a n) (r n)) (fun n ↦ ballAlgebra d (b n) (r n))
      (fun g n ↦ arcSymmetry u (a n) (b n) g) ω L R := by
  obtain ⟨n₀, hn₀⟩ := hψ.exists
  obtain ⟨C, c, w, -, hc, hw⟩ :=
    h.exists_isEdgeFactor_sequence ((norm_nonneg _).trans hn₀.norm_le) hδ hψ hu
  choose ω hω1 hω using fun g g' ↦ exists_tendsto_of_norm_eq_one (𝒰 := 𝒰) (f := fun n ↦ w n g g')
    (hw.mono fun n hn ↦ by obtain ⟨L, R, hLR⟩ := hn; exact hLR.norm_factor g g')
  exact ⟨ω, hω1, exists_isApproxEdgeFamily_of_tendsto hψ1 (h.tendsto_error C hc) hw hω⟩

/-- **The factor system of gapped ground states is constant along a continuous path, up to a
coboundary.** Let `k s`, `0 ≤ s ≤ 1`, be a continuous path of two-site interactions whose
Hamiltonians commute with the on-site symmetry `u` and have a gap at least `δ` on the rings of an
arc sequence. If `ω` and `ω'` are factor systems of approximate edge operators of the unique ground
states at the two ends of the path, then `c g c g' ω g g' = ω' g g' c (g g')` for some nonzero
scalars `c g`. -/
theorem exists_factor_eq_of_continuousOn [NeZero d] {𝒰 : Ultrafilter ι}
    (h : IsArcSequence (𝒰 : Filter ι) a b r) (hδ : 0 < δ) {k : ℝ → MPOTensor.ChainOperator d 2}
    (hk : ContinuousOn k (Icc 0 1)) (hherm : ∀ s ∈ Icc (0 : ℝ) 1, (k s).IsHermitian)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ‖k s‖ ≤ J)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricInteraction u (k s))
    (hgap : ∀ᶠ n in (𝒰 : Filter ι), ∀ s ∈ Icc (0 : ℝ) 1, ∃ E,
      IsGapped (Interaction.translationInvariant (N n) (k s)).hamiltonian E δ)
    {ψ ψ' : ∀ n, EuclideanSpace ℂ (Fin (N n) → Fin d)} (hψ1 : ∀ n, ‖ψ n‖ = 1)
    (hψ1' : ∀ n, ‖ψ' n‖ = 1) (hψ : ∀ᶠ n in (𝒰 : Filter ι), IsGappedRingState J δ (k 0) (ψ n))
    (hψ' : ∀ᶠ n in (𝒰 : Filter ι), IsGappedRingState J δ (k 1) (ψ' n)) {ω ω' : G → G → ℂ}
    {L R L' R' : G → ∀ n, MPVSpace (Fin d) (N n) →L[ℂ] MPVSpace (Fin d) (N n)}
    (hω : IsApproxEdgeFamily (𝒰 : Filter ι) ψ (fun n ↦ ballAlgebra d (a n) (r n))
      (fun n ↦ ballAlgebra d (b n) (r n)) (fun g n ↦ arcSymmetry u (a n) (b n) g) ω L R)
    (hω' : IsApproxEdgeFamily (𝒰 : Filter ι) ψ' (fun n ↦ ballAlgebra d (a n) (r n))
      (fun n ↦ ballAlgebra d (b n) (r n)) (fun g n ↦ arcSymmetry u (a n) (b n) g) ω' L' R') :
    ∃ c : G → ℂ, (∀ g, c g ≠ 0) ∧ ∀ g g', c g * c g' * ω g g' = ω' g g' * c (g * g') := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ 0 h0)
  -- the factor systems on the single rings
  obtain ⟨C₁, c₁, w, hC₁, hc₁, hw⟩ := h.exists_isEdgeFactor_sequence hJ0 hδ hψ (hu 0 h0)
  obtain ⟨C₂, c₂, w', hC₂, hc₂, hw'⟩ := h.exists_isEdgeFactor_sequence hJ0 hδ hψ' (hu 1 h1)
  obtain ⟨C, c, α, m, K, hC, hc, hα, -, hpath⟩ := exists_factorClose_of_continuousOn d hJ0 hδ
  set ε : ι → ℝ := fun n ↦ C₁ * ((N n : ℝ) + 1) * Real.exp (-(c₁ * r n)) +
    C₂ * ((N n : ℝ) + 1) * Real.exp (-(c₂ * r n)) with hε
  set B : ι → ℝ := fun n ↦
    C * ((N n : ℝ) + 1) ^ m * √(ε n + Real.exp (-(c * (r n : ℝ) ^ α))) with hB
  have hclose : ∀ᶠ n in (𝒰 : Filter ι), FactorClose (B n) (w n) (w' n) := by
    filter_upwards [hw, hw', hgap, hψ, hψ', h.wide K] with n h2 h3 h4 h5 h6 h7
    have hN2 : 2 ≤ N n := by have := h.le_left n; have := (b n).isLt; omega
    refine (hpath (h.even n) hN2 hk hherm hJ h4 h5).2 h6 hu (a n) (b n) (r n) h7.1 h7.2.1 h7.2.2
      ?_ ?_
    · exact h2.mono le_rfl (le_add_of_nonneg_right (by positivity))
    · exact h3.mono le_rfl (le_add_of_nonneg_left (by positivity))
  have hBt : Tendsto B 𝒰 (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ C ^ 2 * (C₁ * (((N n : ℝ) + 1) ^ (2 * m + 1) *
        Real.exp (-(c₁ * (r n : ℝ) ^ (1 : ℝ)))) + C₂ * (((N n : ℝ) + 1) ^ (2 * m + 1) *
        Real.exp (-(c₂ * (r n : ℝ) ^ (1 : ℝ)))) + ((N n : ℝ) + 1) ^ (2 * m) *
        Real.exp (-(c * (r n : ℝ) ^ α)))) 𝒰 (𝓝 0) := by
      have := ((((h.growth (2 * m + 1) c₁ 1 hc₁ one_pos).const_mul C₁).add
        ((h.growth (2 * m + 1) c₂ 1 hc₂ one_pos).const_mul C₂)).add
          (h.growth (2 * m) c α hc hα)).const_mul (C ^ 2)
      simpa using this
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    refine h3.congr fun n ↦ ?_
    have h4 : 0 ≤ C * ((N n : ℝ) + 1) ^ m := by positivity
    simp only [Function.comp_apply, hB, hε, Real.rpow_one]
    rw [← Real.sqrt_sq h4, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  -- the limits along the ultrafilter
  choose ω₀ hω₀1 hω₀ using fun g g' ↦ exists_tendsto_of_norm_eq_one (𝒰 := 𝒰)
    (f := fun n ↦ w n g g')
    (hw.mono fun n hn ↦ by obtain ⟨L, R, hLR⟩ := hn; exact hLR.norm_factor g g')
  choose ω₁ hω₁1 hω₁ using fun g g' ↦ exists_tendsto_of_norm_eq_one (𝒰 := 𝒰)
    (f := fun n ↦ w' n g g')
    (hw'.mono fun n hn ↦ by obtain ⟨L, R, hLR⟩ := hn; exact hLR.norm_factor g g')
  have hc' : ∀ n, ∃ x : G → ℂ, FactorClose (B n) (w n) (w' n) →
      (∀ g, ‖x g‖ = 1) ∧ ∀ g g', ‖x g * x g' * w n g g' - w' n g g' * x (g * g')‖ ≤ B n := by
    intro n
    by_cases hn : FactorClose (B n) (w n) (w' n)
    · obtain ⟨x, hx⟩ := hn
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨1, fun h ↦ absurd h hn⟩
  choose x hx using hc'
  choose y hy1 hy using fun g ↦ exists_tendsto_of_norm_eq_one (𝒰 := 𝒰) (f := fun n ↦ x n g)
    (hclose.mono fun n hn ↦ (hx n hn).1 g)
  have hrel : ∀ g g', y g * y g' * ω₀ g g' = ω₁ g g' * y (g * g') := by
    intro g g'
    have h2 : Tendsto (fun n ↦ x n g * x n g' * w n g g' - w' n g g' * x n (g * g')) 𝒰 (𝓝 0) :=
      squeeze_zero_norm' (hclose.mono fun n hn ↦ (hx n hn).2 g g') hBt
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((((hy g).mul (hy g')).mul (hω₀ g g')).sub ((hω₁ g g').mul (hy (g * g')))) h2)
  -- comparison with the given edge operators at the two ends
  have hunit : ∀ g n, arcSymmetry u (a n) (b n) g ∈
      unitary (MPVSpace (Fin d) (N n) →L[ℂ] MPVSpace (Fin d) (N n)) :=
    fun g n ↦ arcSymmetry_mem_unitary u (a n) (b n) g
  have hconj : ∀ g n, ∀ P ∈ ballAlgebra d (a n) (r n), arcSymmetry u (a n) (b n) g * P *
      star (arcSymmetry u (a n) (b n) g) ∈ ballAlgebra d (a n) (r n) :=
    fun g n P hP ↦ arcSymmetry_conj_mem_ballAlgebra u (a n) (b n) (a n) (r n) g hP
  obtain ⟨L₀, R₀, hLR₀⟩ :=
    exists_isApproxEdgeFamily_of_tendsto hψ1 (h.tendsto_error C₁ hc₁) hw hω₀
  obtain ⟨L₁, R₁, hLR₁⟩ :=
    exists_isApproxEdgeFamily_of_tendsto hψ1' (h.tendsto_error C₂ hc₂) hw' hω₁
  obtain ⟨p, hp, hpω⟩ := hω.exists_factor_eq (h.isClusteringFamily hδ hψ1 hψ) hunit hconj hLR₀
  obtain ⟨q, hq, hqω⟩ := hLR₁.exists_factor_eq (h.isClusteringFamily hδ hψ1' hψ') hunit hconj hω'
  refine ⟨fun g ↦ p g * y g * q g, fun g ↦ mul_ne_zero (mul_ne_zero (hp g)
    (norm_ne_zero_iff.mp (by rw [hy1]; exact one_ne_zero))) (hq g), fun g g' ↦ ?_⟩
  linear_combination (y g * y g' * q g * q g') * hpω g g' + (p (g * g') * q g * q g') * hrel g g' +
    (p (g * g') * y (g * g')) * hqω g g'

end IsArcSequence

end MPSTensor
