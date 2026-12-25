/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateMarginals
public import TNLean.MPS.Symmetry.QuasiLocalFlow.QuasiLocalInvariance
import QICLean.ManyBody.Dynamics.BallDecomposition
import QICLean.ManyBody.Hamiltonian.SpectralFlow.CutFlow
import QICLean.ManyBody.Hamiltonian.SpectralFlow.GroundProjection
import QICLean.ManyBody.Hamiltonian.Stability.UniqueGroundState
import QICLean.ManyBody.Hamiltonian.SymmetricRepresentative
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.TranslationInvariantTerm
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeFamily

/-!
# The flow between the ground states of two nearby interactions on a ring

Let `ψ` be the unique ground state of a gapped nearest-neighbour Hamiltonian on the ring of `N`
sites with the two-site term `h`, and let `h'` be a two-site term with `4 N ‖h' - h‖ ≤ δ` whose
Hamiltonian on the ring also has a gap at least `δ`. On the segment from `h` to `h'` the ground
state is unique, with a gap at least `δ / 2`, and the spectral flow of the segment carries `ψ` to
the ground state of `h'`. If the Hamiltonians commute with an on-site symmetry, the flow factorizes
at the ends of an arc into symmetric factors. The errors do not depend on the length of the ring.

## Main definitions

* `MPSTensor.IsSymmetricInteraction`: the Hamiltonians on all rings commute with the symmetry.

## Main results

* `MPSTensor.exists_isSymmetricCutFactorization_of_norm_sub_le`: the flow of a short segment.

## References

* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, for the spectral flow.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody Set

namespace MPSTensor

variable {d : ℕ}

/-- The Hamiltonian of the two-site term `h` on every ring of at least two sites commutes with the
on-site symmetry `u`. The single terms need not commute with it. Source: arXiv:1010.3732,
`sec:def-sym-phases`, lines 439–453. -/
def IsSymmetricInteraction {G : Type*} [Group G] (u : G →* unitaryGroup (Fin d) ℂ)
    (h : MPOTensor.ChainOperator d 2) : Prop :=
  ∀ (g : G) (n : ℕ) [NeZero n], 2 ≤ n →
    Commute (Interaction.translationInvariant n h).hamiltonian
      (piKronecker fun _ : Fin n ↦ (u g : Matrix (Fin d) (Fin d) ℂ))

/-- A unitary that carries the projection onto one ground line to the projection onto another
carries one normalized state to the other, up to a phase. -/
private theorem exists_phase_of_projection_conj {n : Type*} [Fintype n] [DecidableEq n]
    {P₀ P₁ U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (h : P₁ = U * P₀ * Uᴴ)
    {ψ φ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hP₀ : P₀ *ᵥ WithLp.ofLp ψ = WithLp.ofLp ψ)
    (hP₁ : ∀ v : n → ℂ, P₁ *ᵥ v = v → WithLp.toLp 2 v ∈ Submodule.span ℂ {φ}) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ toEuclideanLin U ψ = θ • φ := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have h1 : P₁ *ᵥ (U *ᵥ WithLp.ofLp ψ) = U *ᵥ WithLp.ofLp ψ := by
    rw [h, mulVec_mulVec, mul_assoc (U * P₀), hUU, mul_one, ← mulVec_mulVec, hP₀]
  obtain ⟨θ, hθ⟩ := Submodule.mem_span_singleton.mp (hP₁ _ h1)
  have h2 : toEuclideanLin U ψ = θ • φ := hθ.symm
  refine ⟨θ, ?_, h2⟩
  have h3 : ‖toEuclideanLin U ψ‖ = 1 := by
    rw [← hψ]
    exact Unitary.norm_map ⟨toEuclideanCLM (n := n) (𝕜 := ℂ) U,
      Unitary.map_mem (toEuclideanCLM (n := n) (𝕜 := ℂ)) hU⟩ ψ
  rw [h2, norm_smul, hφ, mul_one] at h3
  exact h3

/-- The Hamiltonian on a ring is a continuous linear function of the two-site term, with norm at
most `N`. -/
private theorem exists_continuousLinearMap_hamiltonian (N : ℕ) [NeZero N] :
    ∃ L : MPOTensor.ChainOperator d 2 →L[ℝ] Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ,
      ∀ h, L h = (Interaction.translationInvariant N h).hamiltonian ∧ ‖L h‖ ≤ N * ‖h‖ := by
  choose L hL using exists_continuousLinearMap_translationInvariant_term (α := Fin d) (N := N) 2
  refine ⟨∑ i, L i, fun h ↦ ?_⟩
  have h1 : (∑ i, L i) h = (Interaction.translationInvariant N h).hamiltonian := by
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hL i h
  refine ⟨h1, ?_⟩
  rw [sum_apply]
  calc _ ≤ ∑ i, ‖L i h‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖h‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [hL]; exact Interaction.norm_translationInvariant_term_le _ i
    _ = _ := by simp

/-- **The ground states on a short segment of interactions.** -/
private theorem exists_isGapped_segment {N : ℕ} [NeZero N] {J δ : ℝ} (hδ : 0 < δ)
    {h h' : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)}
    (hψ : IsGappedRingState J δ h ψ) (hherm : h'.IsHermitian) (hnear : 4 * N * ‖h' - h‖ ≤ δ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (E : ℝ) (φ : EuclideanSpace ℂ (Fin N → Fin d)), ‖φ‖ = 1 ∧
      IsGapped (Interaction.translationInvariant N (h + s • (h' - h))).hamiltonian E (δ / 2) ∧
      ManyBody.groundSpace (Interaction.translationInvariant N (h + s • (h' - h))).hamiltonian E =
        Submodule.span ℂ {φ} := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_hamiltonian (d := d) N
  obtain ⟨E, hE, hline⟩ := hψ.gapped
  have hherm' : ∀ {k : MPOTensor.ChainOperator d 2}, k.IsHermitian → (L k).IsHermitian :=
    fun hk ↦ by
      rw [(hL _).1]
      exact Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term hk)
  have hk : (s • (h' - h)).IsHermitian := (hherm.sub hψ.isHermitian).smul (IsSelfAdjoint.all s)
  have hnorm : ‖L (s • (h' - h))‖ ≤ δ / 4 := by
    refine (hL _).2.trans ?_
    have h1 : ‖s • (h' - h)‖ ≤ ‖h' - h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have h2 : (N : ℝ) * ‖s • (h' - h)‖ ≤ N * ‖h' - h‖ := by gcongr
    linarith
  obtain ⟨E', φ, hφ, hE', hline'⟩ := hE.exists_isGapped_add
    (by rw [← (hL _).1]; exact hherm' hψ.isHermitian) (hherm' hk) hψ.norm_eq_one hline hnorm
    (by linarith)
  rw [← (hL h).1, ← map_add, (hL _).1] at hE' hline'
  exact ⟨E', φ, hφ, hE'.mono (by linarith), hline'⟩

/-- **The flow between two nearby gapped interactions.** Let `ψ` be the unique ground state of the
two-site term `h` on the ring of `N` sites, with a gap at least `δ`, and let the Hamiltonian of `h'`
on this ring have a gap at least `δ`, where `4 N ‖h' - h‖ ≤ δ`. Then the ground state `ψ'` of `h'`
on the ring is unique. If `u` is an on-site symmetry of both, then for every arc `[a, b]` and radius
`l` with at least `2 l` sites between the ends on both sides, `ψ'` is up to a phase within
`(2 l + 1) C e^{-c l^α}` of the image of `ψ` under a unitary that factorizes at the ends of the arc
with this error. The constants depend only on `δ` and on a bound for the norms of `h` and `h'`. -/
theorem exists_isSymmetricCutFactorization_of_norm_sub_le (d : ℕ) {J δ : ℝ} (hδ : 0 < δ) :
    ∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ ∀ {N : ℕ} [NeZero N]
      {h h' : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → h'.IsHermitian → ‖h'‖ ≤ J →
      (∃ E, IsGapped (Interaction.translationInvariant N h').hamiltonian E δ) →
      4 * N * ‖h' - h‖ ≤ δ →
      ∃ ψ' : EuclideanSpace ℂ (Fin N → Fin d), IsGappedRingState J δ h' ψ' ∧
        ∀ {G : Type*} [Group G] {u : G →* unitaryGroup (Fin d) ℂ}, IsSymmetricInteraction u h →
          IsSymmetricInteraction u h' → ∀ (a b : Fin N) (l : ℕ), a.val + 1 + 2 * l ≤ b.val →
          b.val + 1 + 2 * l ≤ a.val + N →
          ∃ (U U' K₁ K₂ : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (θ : ℂ), ‖θ‖ = 1 ∧
            IsSymmetricCutFactorization (fun g ↦ (u g : Matrix (Fin d) (Fin d) ℂ)) a b l (2 * l)
              ((2 * l + 1) * (C * Real.exp (-(c * (l : ℝ) ^ α)))) U U' K₁ K₂ ∧
            ‖toEuclideanLin (U * U' * (K₁ * K₂)) ψ - θ • ψ'‖ ≤
              (2 * l + 1) * (C * Real.exp (-(c * (l : ℝ) ^ α))) := by
  -- a linear choice of symmetric local operators with the same Hamiltonians
  obtain ⟨S, hS⟩ := Interaction.exists_symmetric_representative 2 (Fin d)
  set T := (LinearMap.toContinuousLinearMap S).restrictScalars ℝ
  have hTS (k : MPOTensor.ChainOperator d 2) : T k = S k := rfl
  obtain ⟨C, c, α, hC, hc, hα, hα1, hflow⟩ :=
    exists_cut_spectralFlow_cycleGraph.{0, 0} (half_pos hδ) 2 2 (2 * (‖T‖ * J))
      (2 * (‖T‖ * (2 * J)))
  refine ⟨C, c, α, hC, hc, hα, hα1, ?_⟩
  intro N _ h h' ψ hψ hherm hJ' ⟨E₁, hE₁⟩ hnear
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans hJ'
  set k : ℝ → MPOTensor.ChainOperator d 2 := fun s ↦ h + s • (h' - h) with hkdef
  have hk0 : k 0 = h := by simp [k]
  have hk1 : k 1 = h' := by simp [k]
  have hkherm (s : ℝ) : (k s).IsHermitian :=
    hψ.isHermitian.add ((hherm.sub hψ.isHermitian).smul (IsSelfAdjoint.all s))
  have hkJ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖k s‖ ≤ J := by
    have h1 : k s = (1 - s) • h + s • h' := by
      simp only [k, smul_sub, sub_smul, one_smul]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    have h2 := mul_le_mul_of_nonneg_left hψ.norm_le (sub_nonneg.mpr hs.2)
    have h3 := mul_le_mul_of_nonneg_left hJ' hs.1
    linarith
  choose! E φ hφ1 hE hline using fun s hs ↦ exists_isGapped_segment hδ hψ hherm hnear (s := s) hs
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the ground states at the two ends
  have henergy {x : MPOTensor.ChainOperator d 2} (hx : x.IsHermitian) {F F' : ℝ}
      (hF : IsGapped (Interaction.translationInvariant N x).hamiltonian F (δ / 2))
      (hF' : IsGapped (Interaction.translationInvariant N x).hamiltonian F' (δ / 2)) :
      F = F' := by
    have hx' := Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (N := N) hx)
    have := abs_sub_le_of_isGapped hx' hx' (by positivity) hF hF'
    rw [sub_self, norm_zero] at this
    linarith [abs_nonpos_iff.mp this]
  have hline1 : ManyBody.groundSpace (Interaction.translationInvariant N h').hamiltonian (E 1) =
      Submodule.span ℂ {φ 1} := by
    have := hline 1 h1
    simpa only [one_smul, add_sub_cancel] using this
  have hline0 : ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian (E 0) =
      Submodule.span ℂ {ψ} := by
    obtain ⟨E₀, hE₀, hl⟩ := hψ.gapped
    have h2 := hE 0 h0
    simp only [zero_smul, add_zero] at h2
    rw [henergy hψ.isHermitian h2 (hE₀.mono (by linarith)), hl]
  have hψ' : IsGappedRingState J δ h' (φ 1) := by
    refine ⟨hherm, hJ', hφ1 1 h1, E₁, hE₁, ?_⟩
    have h2 := hE 1 h1
    simp only [one_smul, add_sub_cancel] at h2
    rw [← henergy hherm h2 (hE₁.mono (by linarith)), hline1]
  refine ⟨φ 1, hψ', ?_⟩
  intro G _ u hu hu' a b l hab hba
  set Φ := fun s ↦ Interaction.translationInvariant N (T (k s))
  set Φ' := fun _ : ℝ ↦ Interaction.translationInvariant N (T (h' - h))
  have hHam (s : ℝ) : (Φ s).hamiltonian =
      (Interaction.translationInvariant N (k s)).hamiltonian := (hS _).1 N
  have hHerm (s : ℝ) (i) : ((Φ s).term i).IsHermitian :=
    Interaction.isHermitian_translationInvariant_term ((hS _).2.1 (hkherm s)) i
  have hHermH (s : ℝ) : (Φ s).hamiltonian.IsHermitian :=
    Interaction.isHermitian_hamiltonian (hHerm s)
  have hE' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsGapped (Φ s).hamiltonian (E s) (δ / 2) := by
    rw [hHam]; exact hE s hs
  have hTk (s : ℝ) : HasDerivAt (fun s ↦ T (k s)) (T (h' - h)) s := by
    have h2 : HasDerivAt k (h' - h) s := by
      have h3 := ((hasDerivAt_id s).smul_const (h' - h)).const_add h
      rwa [one_smul] at h3
    exact T.hasFDerivAt.comp_hasDerivAt s h2
  have hterm (i : Fin N) (s : ℝ) : HasDerivAt (fun s ↦ (Φ s).term i) ((Φ' s).term i) s := by
    obtain ⟨L, hL⟩ := exists_continuousLinearMap_translationInvariant_term (α := Fin d) 2 i
    refine ((L.hasFDerivAt.comp_hasDerivAt s (hTk s)).congr_of_eventuallyEq
      (.of_forall fun r ↦ (hL (T (k r))).symm)).congr_deriv (hL _)
  have hdiff : ‖h' - h‖ ≤ 2 * J := (norm_sub_le _ _).trans (by linarith [hψ.norm_le])
  obtain ⟨U, hU0, hU, -, hcut⟩ := hflow (N := N) (X := fun _ ↦ Fin d) Φ Φ'
    (fun _ ↦ ‖T‖ * (2 * J)) (fun s ↦ kernelProjection ((Φ s).hamiltonian - (E s : ℂ) • 1))
    (fun s hs ↦ ⟨isUniformlyLocal_translationInvariant one_le_two _ (by
        push_cast
        gcongr
        exact T.le_opNorm_of_le (hkJ s hs)), hHerm s,
      fun i ↦ (Interaction.norm_translationInvariant_term_le _ i).trans (T.le_opNorm_of_le hdiff),
      fun i ↦ (hterm i s).hasDerivWithinAt, isSpectralPatch_groundProjection (hHermH s) (hE' s hs)⟩)
    (fun x ↦ by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_mem_image_range_le 2 x) (by positivity))
    (fun i ↦ continuousOn_const)
    (continuousOn_groundProjection (half_pos hδ) (fun s _ ↦ hHermH s)
      (continuousOn_finsetSum _ fun i _ s _ ↦ (hterm i s).continuousAt.continuousWithinAt) hE')
  obtain ⟨UI, UC, K₁, K₂, hfac, hsymm⟩ := hcut (Finset.Icc a b) a b l (Or.inl rfl) hab hba
  obtain ⟨⟨hUIu, hUCu, hK₁u, hK₂u⟩, ⟨hUIs, hUCs, hK₁s, hK₂s⟩, herr, hconj⟩ := hfac 1 h1
  obtain ⟨θ, hθ, hUθ⟩ := exists_phase_of_projection_conj (hU 1 h1).1 (hU 1 h1).2.1
    hψ.norm_eq_one (hφ1 1 h1)
    ((groundProjection_mulVec_eq_self_iff (hHermH 0)).mpr (by
      rw [hHam, hk0, hline0]
      exact Submodule.mem_span_singleton_self _))
    (fun v hv ↦ by
      have h2 := (groundProjection_mulVec_eq_self_iff (hHermH 1)).mp hv
      rwa [hHam, hk1, hline1] at h2)
  -- the errors
  set e := C * Real.exp (-(c * (l : ℝ) ^ α))
  have he : 0 ≤ e := by positivity
  have hl0 := l.cast_nonneg (α := ℝ)
  have hquasi (x : Fin N) : ∀ O ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) x l),
      ∃ O' ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) x (2 * l)),
        ‖UI 1 * UC 1 * O * (UI 1 * UC 1)ᴴ - O'‖ ≤ (2 * l + 1) * e * ‖O‖ := by
    intro O hO
    refine ⟨_, supportedOperators_mono (X := fun _ : Fin N ↦ Fin d) ?_
      (regionExpectation_mem_supportedOperators _ _), (hconj _ O hO l).trans ?_⟩
    · rw [two_mul]
      exact graphNeighborhood_graphBall_subset _ _ _ _
    · have h2 : ((graphBall (SimpleGraph.cycleGraph N) x l).card : ℝ) ≤ 2 * l + 1 := by
        have : (graphBall (SimpleGraph.cycleGraph N) x l).card ≤ 2 * l + 1 := by
          rw [graphBall_cycleGraph_eq_image]
          exact Finset.card_image_le.trans (Finset.card_range _).le
        exact_mod_cast this
      rw [mul_assoc, mul_comm _ ‖O‖]
      gcongr
  -- the symmetry of the terms
  have hsymmH (s : ℝ) (g : G) (n : ℕ) [NeZero n] :
      Commute (Interaction.translationInvariant n (k s)).hamiltonian
        (piKronecker fun _ : Fin n ↦ (u g : Matrix (Fin d) (Fin d) ℂ)) := by
    by_cases hn : 2 ≤ n
    · obtain ⟨L, hL⟩ := exists_continuousLinearMap_hamiltonian (d := d) n
      have h2 := hu g n hn
      have h3 := hu' g n hn
      rw [← (hL _).1] at h2 h3 ⊢
      rw [map_add, map_smul, map_sub]
      exact h2.add_left ((h3.sub_left h2).smul_left s)
    · rw [Interaction.hamiltonian_translationInvariant_of_not_le _ hn]
      exact Commute.zero_left _
  have hcomm (g : G) := hsymm (fun _ ↦ (u g : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (u g).property)
    (fun s _ i ↦ Interaction.piKronecker_mul_translationInvariant_term
      ((hS _).2.2 _ (u g).property fun n _ ↦ hsymmH s g n).symm.eq i) 1 h1
  refine ⟨UI 1, UC 1, K₁ 1, K₂ 1, θ, hθ,
    ⟨hUIs, hUCs, hK₁s, hK₂s, hUIu, hUCu, hK₁u, hK₂u, fun g ↦ (hcomm g).1.symm,
      fun g ↦ (hcomm g).2.1.symm, hquasi a, hquasi b⟩, ?_⟩
  rw [← hUθ, ← LinearMap.sub_apply, ← map_sub]
  refine ((toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) _).le_opNorm _).trans ?_
  rw [hψ.norm_eq_one, mul_one, norm_toEuclideanCLM, norm_sub_rev]
  exact herr.trans (le_mul_of_one_le_left he (by linarith))

end MPSTensor
