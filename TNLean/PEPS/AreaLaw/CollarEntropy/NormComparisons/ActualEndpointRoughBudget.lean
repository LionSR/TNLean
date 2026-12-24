/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualTerminalPartitions
public import QICLean.Analysis.Real.LogRankRounding
public import QICLean.Representation.Bell.ReplicaPrevector
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedEnergyCoordinates
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixComparison
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector
import TNLean.PEPS.AreaLaw.Scanner.Rounds.FillTransportEndpoints
import TNLean.PEPS.AreaLaw.Scanner.Statuses.SideSeparation
import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusCutBounds
import TNLean.PEPS.AreaLaw.Scanner.Statuses.ReceivingRegions
import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedReplicaPrevectorProperties
import QICLean.ManyBody.Replica.Bell.PrevectorRoughUpper
import TNLean.PEPS.AreaLaw.Scanner.Histories.SplitIntervals
import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixCardinality
import QICLean.ManyBody.Replica.CompressedSite.CompressedTypicalLabelMass

/-!
# The actual endpoint log-norm budget for one physical sequence

The initial root has its accepted logarithmic floor estimate. The final fill
root is exactly the endpoint of the last charge, so the rough upper estimate
bounds it using the same supplied physical state, target set and label sequence.
Their difference gives the endpoint budget of actual charge selection, including
a remainder tending to zero. No endpoint norm bound is assumed.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, lines 332–381; `08-scanner.tex`, lines 457–490,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.CollarScan.actualTerminal_positiveDepth_geometry`:
  shared positive-depth terminal geometry for the rough and sharp upper bounds.
* `TNLean.PEPS.AreaLaw.Scan.CollarScan.eventually_actualScan_suppliedPrevector_rough_upper`: a
  uniform rough upper bound along the actual scanner.
-/

@[expose] public section

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology symmDiff

open ManyBody (ambientDilation ambientDilation_zero planeDomainGraph ambientDepth
  ambientDepth_le_iff_mem_ambientDilation)

namespace TNLean.PEPS.AreaLaw.Scan

/-- The rough Bell remainder together with the initial root's logarithmic
normalization cost. The coefficient can also retain accumulated logarithmic
transport errors. Source: `08-scanner.tex`, lines 457–490. -/
def roughEndpointRemainder (d : ℕ) (c : ℝ) (K : ℕ) (C : ℝ) (k : ℕ) : ℝ :=
  Real.bellOverlapRemainder d c K k + C * Real.log ((k : ℝ) + 2) / (k : ℝ)

/-- Every fixed physical endpoint remainder tends to zero in the replica count.
Source: `08-scanner.tex`, lines 457–490. -/
theorem tendsto_roughEndpointRemainder (d : ℕ) (c : ℝ) (K : ℕ) (C : ℝ) :
    Tendsto (roughEndpointRemainder d c K C) atTop (𝓝 0) := by
  have hshift : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2) / (k : ℝ))
      atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hshift
    simpa only [Function.comp_def, pow_one, _root_.one_mul, add_neg_cancel_right] using hh
  change Tendsto (fun k : ℕ ↦ Real.bellOverlapRemainder d c K k +
    C * Real.log ((k : ℝ) + 2) / (k : ℝ)) atTop (𝓝 0)
  simpa only [mul_div_assoc, mul_zero, add_zero] using
    (Real.tendsto_bellOverlapRemainder d c K).add (hlog.const_mul C)

namespace CollarScan

open ActualTerminals

open Classical in
/-- The actual terminal regions have non-positive target depth, disjoint
positive-depth near and middle parts, band nesting, and the same receiving
decomposition. No physical vector or replica parameter enters.
Source: OpenAI area-law manuscript, `08-scanner.tex`, lines 83--154 and
400--474, revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem actualTerminal_positiveDepth_geometry
    {I : Type} [Fintype I] [LinearOrder I]
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    let σ := terminalPartition S (S.n * S.m)
    let U := fun j g ↦ positiveNear S.depth (σ j g)
    let Y := fun j g ↦ middle (σ j g)
    (∀ x ∈ X, S.depth x ≤ 0) ∧
    (∀ j g, U j g ∪ Y j g = positiveNearMiddle S.depth (σ j g)) ∧
    (∀ j j' g g', g < g' → U j g ∪ Y j g ⊆ U j' g') ∧
    (∀ j g, Disjoint (U j g) (Y j g)) ∧
    (∀ j g, Disjoint X (U j g ∪ Y j g)) ∧
    (∀ j g,
      receiving (σ j g) false = X ∪ positiveNear S.depth (σ j g) ∧
      receiving (σ j g) false ∪ middle (σ j g) =
        X ∪ positiveNearMiddle S.depth (σ j g) ∧
      receiving (σ j g) true = (X ∪ positiveNearMiddle S.depth (σ j g))ᶜ) := by
  classical
  intro X σ U Y
  have hdepthX : ∀ x ∈ X, S.depth x ≤ 0 := fun x hx ↦ by
    simpa only [hdepth, Nat.cast_zero] using
      (ambientDepth_le_iff_mem_ambientDilation T hT x.val 0).mpr
        ((ambientDilation_zero T).symm ▸ (Finset.mem_filter.mp hx).right)
  have hmiddle : ∀ j g x, σ j g x = none → 0 < S.depth x := fun
    | Sum.inl ⟨_, h⟩, g, x, hx =>
      lt_of_lt_of_le (by decide : (0 : ℤ) < 1)
        (Finset.mem_Icc.mp (S.state_depth_bounds h g hL x hx)).left
    | Sum.inr ⟨_, h⟩, g, x, hx =>
      lt_of_lt_of_le (by decide : (0 : ℤ) < 1)
        (Finset.mem_Icc.mp (S.oldChargeState_depth_bounds h g hL x hx)).left
  have hUYeq : ∀ j g, U j g ∪ Y j g = positiveNearMiddle S.depth (σ j g) :=
    fun j g ↦ by
      simp only [U, Y, positiveNear, positiveNearMiddle, Finset.filter_union,
        (Finset.filter_eq_self (s := middle (σ j g))
          (p := fun x ↦ 0 < S.depth x)).mpr
          (fun x hx ↦ hmiddle j g x (Finset.mem_filter.mp hx).right)]
  obtain ⟨_, hnest₀, _⟩ := terminalPartition_geometry S (S.n * S.m)
  have hnest : ∀ j j' g g', g < g' → U j g ∪ Y j g ⊆ U j' g' :=
    fun j j' g g' hgg' ↦
      (hUYeq j g).symm ▸
        Finset.filter_subset_filter (p := fun x ↦ 0 < S.depth x) (hnest₀ j j' g g' hgg')
  have hUY : ∀ j g, Disjoint (U j g) (Y j g) := fun j g ↦ by
    simpa only [U, Y,
      middle_eq_positiveNearMiddle_sdiff_positiveNear S.depth (σ j g) (hmiddle j g)] using
      (disjoint_sdiff_self_right : Disjoint (positiveNear S.depth (σ j g))
        (positiveNearMiddle S.depth (σ j g) \ positiveNear S.depth (σ j g)))
  have hXY : ∀ j g, Disjoint X (U j g ∪ Y j g) :=
    fun j g ↦ Finset.disjoint_left.mpr fun x hx hxy ↦
      (not_lt_of_ge (hdepthX x hx))
        (Finset.mem_filter.mp
          (show x ∈ positiveNearMiddle S.depth (σ j g) from (hUYeq j g) ▸ hxy)).right
  have hregions : ∀ j g,
      receiving (σ j g) false = X ∪ positiveNear S.depth (σ j g) ∧
      receiving (σ j g) false ∪ middle (σ j g) =
        X ∪ positiveNearMiddle S.depth (σ j g) ∧
      receiving (σ j g) true = (X ∪ positiveNearMiddle S.depth (σ j g))ᶜ := fun
    | Sum.inl ⟨_, h⟩, g => state_receiving_regions hT S hdepth h g
    | Sum.inr ⟨_, h⟩, g => oldChargeState_receiving_regions hT S hdepth h g
  exact ⟨hdepthX, hUYeq, hnest, hUY, hXY, hregions⟩

open Classical in
/-- The rough upper estimate for every actual fill and charge interpolation
through the fixed fill horizon. The same selected labels and physical
prevector occur at every time. The constant and replica threshold precede
the scan time and interpolation parameter. The per-band weight is any
positive a, the metric parameter is a/2, and the total weight is aK.
Source: area-law manuscript, `07-comparators.tex`, `comparator:rough-upper`,
lines 332–381; `08-scanner.tex`, lines 457–474 and 755–769,
revision adc7f124. -/
theorem eventually_actualScan_suppliedPrevector_rough_upper
    {q : ℕ} [NeZero q] {I : Type} [Fintype I] [LinearOrder I]
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M)
    (a : ℝ) (ha : 0 < a)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1)
    (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q)
      (S.A.filter fun x ↦ x.val ∈ T)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Bsh : ℝ)
    (hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt
        (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun _ : ↥Λ ↦ Fin q
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.cutEquiv β X) Ωt
    let z := Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
    0 < z →
    let d := E.card
    let n := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (n v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.snd, x.fst)
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin E.card) ↦ ∏ i, ψ (x.fst i, x.snd i)))‖ ^ 2) →
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (Real.bellOverlapRemainder d c S.K) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, s + 1 ≤ S.n * S.m → ∀ p : ℝ,
        let Nfill := Matrix.Transport.filteredNormSq
          ((S.actualFillData hm hM s).rootPath n (a / 2) k p) (pre k)
        let Ncharge := Matrix.Transport.filteredNormSq
          ((S.actualChargeData hm hM s).rootPath n (a / 2) k p) (pre k)
        let B := 2 * Real.log (d : ℝ) - Real.log z +
          (a * (S.K : ℝ)) * (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ))) +
            Real.bellOverlapRemainder d c S.K k
        (0 < Nfill ∧ -Real.log Nfill / (k : ℝ) ≤ B) ∧
        (0 < Ncharge ∧ -Real.log Ncharge / (k : ℝ) ≤ B) := by
  classical
  intro X β ΩX z hz d n pre ψ hmass
  obtain ⟨hdepthX, hUYeq, hnest, hUY, hXY, hregions⟩ :=
    actualTerminal_positiveDepth_geometry hT S hdepth L hL
  let regions := List.ofFn fun j : Fin (L + 1) ↦
    positiveDepthPrefix S.A S.depth (j.val : ℤ)
  have hnested : regions.Pairwise (fun D D' ↦ D ⊆ D' ∨ D' ⊆ D) :=
    List.pairwise_ofFn.mpr (fun {i j} hij ↦ Or.inl
      (positiveDepthPrefix_mono S.A S.depth (by exact_mod_cast (Nat.le_of_lt hij))))
  have hzQ :
      0 < (ManyBody.regionState_posSemidef X Ωt).isHermitian.spectralRestrictionMass E :=
    hz
  have hu :=
    ManyBody.eventually_suppliedReplicaPrevector_rough_upper
      (S := terminalFamily S.K S.m S.M (S.n * S.m)) β Ωt X E hΩt hzQ
  specialize hu regions
  have hdisjoint : ∀ D ∈ regions, Disjoint X D :=
    List.forall_mem_ofFn_iff.mpr fun j ↦ Finset.disjoint_left.mpr fun x hx hx' ↦
      (not_lt_of_ge (hdepthX x hx)) (Finset.mem_filter.mp hx').right.left
  specialize hu hnested hdisjoint ell (t := a / 2) (div_pos ha zero_lt_two)
  obtain ⟨c, hc, hu⟩ := hu (hmass.mono fun k hk ↦ by
    simpa only [Nat.cast_pow, one_div,
      TensorPower.norm_sq_labelProj_compressedTypicalSite_prod β X k Ωt E (ell k)] using! hk)
  have hd : 0 < d := Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hE ↦ by
      simp [hE, Matrix.IsHermitian.spectralRestrictionMass] at hzQ)
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let σ := terminalPartition S (S.n * S.m)
  let U := fun j g ↦ positiveNear S.depth (σ j g)
  let Y := fun j g ↦ middle (σ j g)
  have hlogCard (B : Finset ↥Λ) (hB : B.card ≤ 3 * S.n * S.D) :
      1 + Real.log (Fintype.card (ManyBody.RegionConfig β B)) ≤
        1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ) := by
    simpa only [β, ManyBody.RegionConfig, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul, Nat.cast_ofNat] using
      add_le_add (le_refl (1 : ℝ))
        (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hB : (B.card : ℝ) ≤ ((3 * S.n * S.D : ℕ) : ℝ))
          (Real.log_natCast_nonneg q))
  have hpref : ∀ j g, ∃ Dnear ∈ regions, ∃ Dfar ∈ regions,
      Dnear ⊆ positiveNear S.depth (σ j g) ∧
      positiveNearMiddle S.depth (σ j g) ⊆ Dfar ∧
      (positiveNear S.depth (σ j g) ∆ Dnear).card ≤ 3 * S.n * S.D ∧
      (positiveNearMiddle S.depth (σ j g) ∆ Dfar).card ≤ 3 * S.n * S.D := fun
    | Sum.inl ⟨r, h⟩, g => by
      obtain ⟨hnear, hfar, _, _, hnearCard, hfarCard⟩ :=
        S.state_prefix_approximation_planeDomainGraph hT hgraph hdepth h g hn
          (Nat.le_of_lt_succ r.isLt) hr hDpos hD hL hrows
      have hmem := S.front_positiveDepthPrefix_mem_fixed_family hn hL g (h.fst g) r.val
        (Nat.le_of_lt_succ r.isLt)
      exact ⟨_, (List.mem_ofFn' _ _).mpr hmem.left, _, (List.mem_ofFn' _ _).mpr hmem.right,
        hnear, hfar, hnearCard, hfarCard⟩
    | Sum.inr ⟨r, h⟩, g => by
      obtain ⟨hnear, hfar, _, _, hnearCard, hfarCard⟩ :=
        S.oldChargeState_prefix_approximation_planeDomainGraph hT hgraph hdepth h g hn
          (Nat.succ_le_of_lt r.isLt) hr hDpos hD hL hrows
      have hmem := S.front_positiveDepthPrefix_mem_fixed_family hn hL g (h.fst g) (r.val + 1)
        (Nat.succ_le_of_lt r.isLt)
      exact ⟨_, (List.mem_ofFn' _ _).mpr hmem.left, _, (List.mem_ofFn' _ _).mpr hmem.right,
        hnear, hfar, hnearCard, hfarCard⟩
  have hmatch : ∀ j g (Q : Finset ↥Λ),
      Q = U j g ∨ Q = U j g ∪ Y j g →
      ∃ D ∈ regions, (D ⊆ Q ∨ Q ⊆ D) ∧
        1 + Real.log (Fintype.card (ManyBody.RegionConfig β (D ∆ Q))) ≤
          1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ) := fun j g Q hQ => by
    obtain ⟨Dnear, hDnear, Dfar, hDfar, hnear, hfar, hnearCard, hfarCard⟩ := hpref j g
    rcases hQ with rfl | rfl
    · exact ⟨Dnear, hDnear, Or.inl hnear,
        hlogCard _ (by simpa only [U, symmDiff_comm] using hnearCard)⟩
    · exact ⟨Dfar, hDfar, Or.inr (by simpa only [hUYeq, U, Y, σ] using hfar),
        hlogCard _ (by simpa only [hUYeq, symmDiff_comm, U, Y, σ] using hfarCard)⟩
  have hsh' : ∀ D ∈ regions, ManyBody.regionEntropy Ωt D ≤ Bsh :=
    List.forall_mem_ofFn_iff.mpr hsh
  have hcoef : 8 * (1 / 4 : ℝ) * (a / 2) * (S.K : ℝ) = a * (S.K : ℝ) := by ring
  refine ⟨c, hc, Real.tendsto_bellOverlapRemainder d c S.K, ?_⟩
  filter_upwards [hu] with k hk
  intro s hs p Nfill Ncharge B
  obtain ⟨N, ZO, hZO, _, hZOZO, ⟨hfNorm, _, _⟩, ⟨hcNorm, _, _⟩⟩ :=
    actualScan_root_compressed_bandProduct (q := q) (d := d) S hm hM (S.n * S.m) a ha k (pre k)
      (symProj_mulVec_augmentedReplicaPrevector q d k Ωt (ell k))
      (fun j g ↦ X ∪ U j g) (fun j g ↦ (X ∪ (U j g ∪ Y j g))ᶜ) (fun j g ↦ Y j g \ X)
      (fun j g ↦ (hregions j g).left)
      (fun j g ↦ (hregions j g).right.right.trans (by rw [hUYeq]))
      (fun j g ↦ (Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_union_right.mp (hXY j g)).right.symm).symm)
      ⟨s, Nat.lt_of_succ_le hs⟩ p
  have hpre : pre k ∘ augmentedReplicaConfigurationEquiv (V := ↥Λ) q d k =
      replicaPrevector Ωt d k (ell k) ∘ globalReplicaCopiesEquiv β (Fin d) (Fin d) k :=
    augmentedReplicaPrevector_comp_equiv (V := ↥Λ) q d k Ωt (ell k)
  have htree (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) :=
    hk N ZO hZO hZOZO S.K U Y hUY hnest hXY tree Bsh
      (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ)) hsh' hmatch (1 / 4) (by norm_num)
  have hB : 2 * Real.log (d : ℝ) - Real.log z +
      8 * (1 / 4 : ℝ) * (a / 2) * (S.K : ℝ) *
        (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ))) +
      Real.bellOverlapRemainder d c S.K k = B := by rw [hcoef]
  dsimp only [Nfill, Ncharge]
  rw [hfNorm, hcNorm]
  dsimp only
  rw [hpre]
  obtain ⟨hfpos, hfle⟩ := htree _
  obtain ⟨hcpos, hcle⟩ := htree _
  exact ⟨⟨hfpos, hfle.trans_eq hB⟩, ⟨hcpos, hcle.trans_eq hB⟩⟩

open Classical in
/-- The normalized initial-to-final log-norm loss is bounded by the physical
rough-comparison budget for the same supplied sequence. The endpoint at the
final fill is identified with the last charge at parameter one, rather than
extending a theorem beyond its stated scan horizon. The selected constants and
replica threshold precede every later use of the selection estimate.
Source: `08-scanner.tex`, lines 457–490. -/
theorem eventually_actualScan_suppliedPrevector_endpoint_budget
    {q : ℕ} [NeZero q] {I : Type} [Fintype I] [LinearOrder I]
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M)
    (a : ℝ) (ha : 0 < a)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ j : ℕ, 1 ≤ j → j ≤ L →
      (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1)
    (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q)
      (S.A.filter fun x ↦ x.val ∈ T)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Bsh : ℝ)
    (hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt
        (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun _ : ↥Λ ↦ Fin q
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.cutEquiv β X) Ωt
    let z := Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
    0 < z →
    let d := E.card
    let n := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (n v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.snd, x.fst)
    (∀ k : ℕ, 0 < k →
      ‖WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)‖ ≤ 1) →
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin E.card) ↦ ∏ i, ψ (x.fst i, x.snd i)))‖ ^ 2) →
    ∃ c Ci : ℝ, 0 ≤ c ∧ 0 ≤ Ci ∧
      Tendsto (roughEndpointRemainder d c S.K Ci) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop,
        let Ninitial := Transport.filteredNormSq
          ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) (pre k)
        let Nfinal := Transport.filteredNormSq
          ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) (pre k)
        0 < Nfinal ∧ (Real.log Ninitial - Real.log Nfinal) / (k : ℝ) ≤
          2 * Real.log (d : ℝ) - Real.log z + a * (S.K : ℝ) *
            (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ))) +
              roughEndpointRemainder d c S.K Ci k := by
  classical
  intro X β ΩX z hz d n pre ψ hpre hmass
  have hzQ :
      0 < (ManyBody.regionState_posSemidef X Ωt).isHermitian.spectralRestrictionMass E :=
    hz
  have hd : 0 < d := Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hE ↦ by
      simp [hE, Matrix.IsHermitian.spectralRestrictionMass] at hzQ)
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨c, hc, _, hupper⟩ :=
    eventually_actualScan_suppliedPrevector_rough_upper hT S hgraph hdepth hm hM a ha
      hn hr hDpos hD L hL hrows Ωt hΩt E ell Bsh hsh hz hmass
  obtain ⟨Ci, hCi, hinitial⟩ :=
    S.exists_actualFillData_initial_log_filteredNormSq_bound hm hM n ha
  refine ⟨c, Ci, hc, hCi, tendsto_roughEndpointRemainder d c S.K Ci, ?_⟩
  filter_upwards [hupper, eventually_gt_atTop 0] with k hupperK hk
  intro Ninitial Nfinal
  have hlast : S.n * S.m - 1 + 1 = S.n * S.m := by
    have hnm := Nat.mul_pos hn hm
    omega
  have hendpoint :
      (S.actualChargeData hm hM (S.n * S.m - 1)).rootPath n (a / 2) k 1 =
        (S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0 := by
    exact (S.charge_rootPath_one_eq_actualFillData_zero hm hM (S.n * S.m - 1) n
      (half_pos ha).le k).trans
        (congrArg (fun s : ℕ ↦ (S.actualFillData hm hM s).rootPath n (a / 2) k 0) hlast)
  obtain ⟨hN, hfinal⟩ := (hupperK (S.n * S.m - 1) (by omega) 1).right
  rw [hendpoint] at hN hfinal
  have hprenorm : ‖WithLp.toLp 2 (pre k)‖ ≤ 1 :=
    (norm_augmentedReplicaPrevector_eq_global q d k Ωt (ell k)).trans_le (hpre k hk)
  have hinitialK := hinitial k (pre k) hprenorm
  have hinitialDiv := div_le_div_of_nonneg_right hinitialK (Nat.cast_nonneg k)
  refine ⟨hN, ?_⟩
  calc
    (Real.log Ninitial - Real.log Nfinal) / (k : ℝ) =
        Real.log Ninitial / (k : ℝ) + -Real.log Nfinal / (k : ℝ) := by ring
    _ ≤ Ci * Real.log ((k : ℝ) + 2) / (k : ℝ) +
        (2 * Real.log (d : ℝ) - Real.log z + a * (S.K : ℝ) *
          (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ))) +
            Real.bellOverlapRemainder d c S.K k) := add_le_add hinitialDiv hfinal
    _ = _ := by simp only [roughEndpointRemainder]; ring

end CollarScan
end TNLean.PEPS.AreaLaw.Scan

end
