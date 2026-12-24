/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualTerminalPartitions
public import TNLean.PEPS.AreaLaw.Collar.Scales.Budgets
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixComparison
public import QICLean.Analysis.TraceNorm.TraceDistance
import TNLean.PEPS.AreaLaw.Scanner.Statuses.TargetTypicalWindow
import TNLean.PEPS.AreaLaw.Scanner.Statuses.ReceivingRegions
import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusContainment
import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixCardinality
import TNLean.PEPS.AreaLaw.Scanner.Statuses.SideSeparation
import QICLean.ManyBody.Entropy.Template.TemplateEntropy
import TNLean.PEPS.AreaLaw.Scanner.Histories.SplitIntervals
import QICLean.ManyBody.Entropy.RegionEntropyInequalities

/-!
# Source positive-prefix input controls the actual sharp entropy losses

The accepted quantitative continuity theorem transfers the original source
prefix input to the same supplied truncated vector. The actual terminal
geometry then bounds the literal finite maximum and every unchanged tree
average. The size threshold precedes both vectors, the scanner, and the
source entropy coefficient and exponent. No witness is selected here.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 353--357, 399--404, and 868--877, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.CollarScan.terminalPartition_preEntropy_bounds`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.terminalPartition_preEntropy_max_average_bounds`: uniform
  bounds on the actual sharp pre-comparison entropy.
-/

@[expose] public section

section ActualTerminalCollarGeometry

noncomputable section

open ManyBody (ambientDilation_zero ambientDepth ambientDepth_le_iff_mem_ambientDilation)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals

open Classical in
/-- Every literal terminal has the disjoint collar partition and contains
the outside of the same truncation set on its far side. The horizon does not
enter the compact-containment argument. Source: `08-scanner.tex`, 900--911. -/
theorem terminalPartition_collar_geometry
    {I : Type} [Fintype I] [LinearOrder I] {Λ T : Finset (ℤ × ℤ)}
    (hT : T.Nonempty) (S : CollarScan ↥Λ I)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (H L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (j : terminalFamily S.K S.m S.M H) (g : Fin S.K) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    let σ := terminalPartition S H j g
    let U := positiveNear S.depth σ
    let Y := middle σ
    let V := receiving σ true
    receiving σ false = X ∪ U ∧
      U ∪ Y = positiveNearMiddle S.depth σ ∧
      V = (receiving σ false ∪ Y)ᶜ ∧
      Disjoint X U ∧ Disjoint X Y ∧ Disjoint X V ∧
      Disjoint U Y ∧ Disjoint U V ∧ Disjoint Y V ∧
      X ∪ U ∪ Y ∪ V = Finset.univ ∧ (S.truncationSet L)ᶜ ⊆ V := by
  classical
  intro X σ U Y V
  have hnear : receiving σ false = X ∪ U := by
    cases j with
    | inl j => exact (state_receiving_regions hT S hdepth j.2 g).1
    | inr j => exact (oldChargeState_receiving_regions hT S hdepth j.2 g).1
  have hmiddle : ∀ x, σ x = none → 0 < S.depth x := by
    cases j with
    | inl j =>
      exact fun x hx ↦ lt_of_lt_of_le (by decide : (0 : ℤ) < 1)
        (Finset.mem_Icc.mp (S.state_depth_bounds j.2 g hL x hx)).1
    | inr j =>
      exact fun x hx ↦ lt_of_lt_of_le (by decide : (0 : ℤ) < 1)
        (Finset.mem_Icc.mp (S.oldChargeState_depth_bounds j.2 g hL x hx)).1
  have hUYeq : U ∪ Y = positiveNearMiddle S.depth σ := by
    simp only [U, Y, positiveNear, positiveNearMiddle, Finset.filter_union,
      (Finset.filter_eq_self (s := middle σ) (p := fun x ↦ 0 < S.depth x)).mpr
        (fun x hx ↦ hmiddle x (Finset.mem_filter.mp hx).2)]
  have hfar : V = (receiving σ false ∪ Y)ᶜ := by
    ext x
    cases hx : σ x with
    | none => simp [V, Y, receiving, middle, hx]
    | some side => cases side <;> simp [V, Y, receiving, middle, hx]
  have hfar' : V = (X ∪ U ∪ Y)ᶜ := by rw [hfar, hnear]
  have hXU : Disjoint X U := Finset.disjoint_left.mpr fun x hx hu ↦ by
    have hd : S.depth x ≤ 0 := by
      simpa only [hdepth, Nat.cast_zero] using
        (ambientDepth_le_iff_mem_ambientDilation T hT x.val 0).mpr
          ((ambientDilation_zero T).symm ▸ (Finset.mem_filter.mp hx).2)
    exact (not_lt_of_ge hd) (Finset.mem_filter.mp hu).2
  have hnearY : Disjoint (receiving σ false) Y := by
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    rw [hx'] at hy'
    cases hy'
  have hXnear : X ⊆ receiving σ false := by rw [hnear]; exact Finset.subset_union_left
  have hUnear : U ⊆ receiving σ false := Finset.filter_subset _ _
  have hdisjoint (Q : Finset ↥Λ) (hQ : Q ⊆ X ∪ U ∪ Y) : Disjoint Q V := by
    rw [hfar']
    exact Finset.disjoint_left.mpr fun x hx hv ↦ (Finset.mem_compl.mp hv) (hQ hx)
  have hcover : X ∪ U ∪ Y ∪ V = Finset.univ := by
    rw [hfar']
    exact Finset.union_compl (X ∪ U ∪ Y)
  have hcompact : Vᶜ ⊆ S.truncationSet L := by
    cases j with
    | inl j => exact S.state_far_compl_subset_truncationSet j.2 g hL
    | inr j => exact S.oldChargeState_far_compl_subset_truncationSet j.2 g hL
  have hWfar : (S.truncationSet L)ᶜ ⊆ V := by
    intro x hx
    by_contra hv
    exact (Finset.mem_compl.mp hx) (hcompact (Finset.mem_compl.mpr hv))
  exact ⟨hnear, hUYeq, hfar, hXU, hnearY.mono_left hXnear,
    hdisjoint X (Finset.subset_union_left.trans Finset.subset_union_left),
    hnearY.mono_left hUnear,
    hdisjoint U (Finset.subset_union_right.trans Finset.subset_union_left),
    hdisjoint Y Finset.subset_union_right, hcover, hWfar⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end ActualTerminalCollarGeometry

section ActualTerminalPrefixEntropy

open ManyBody (abs_regionEntropy_union_sub_le)

noncomputable section

open ManyBody (ambientDilation planeDomainGraph ambientDepth)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals
open scoped symmDiff

private theorem abs_entropy_sub_le_of_nested
    {Λ : Finset (ℤ × ℤ)} {q : ℕ} (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    {R T : Finset ↥Λ} (hRT : R ⊆ T) {b : ℕ}
    (hcard : (T ∆ R).card ≤ b) :
    |ManyBody.regionEntropy Ω T - ManyBody.regionEntropy Ω R| ≤
      (b : ℝ) * Real.log q := by
  classical
  have hunion : R ∪ (T \ R) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hx ↦ hRT hx) And.left,
      fun h ↦ by by_cases hx : x ∈ R <;> tauto⟩
  have hdiff : T \ R ⊆ T ∆ R := by
    intro x hx
    exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  have hc : (T \ R).card ≤ b := (Finset.card_le_card hdiff).trans hcard
  have h := abs_regionEntropy_union_sub_le Λ q Ω hΩ R (T \ R)
    disjoint_sdiff_self_right
  rw [hunion] at h
  exact h.trans ((ManyBody.regionEntropy_le_card_mul_log hΩ (T \ R)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.log_natCast_nonneg q)))

open Classical in
/-- A source bound on the fixed positive-depth prefixes controls both actual
positive terminal regions, uniformly in history and band. Source:
`08-scanner.tex`, lines 868--877. -/
theorem terminalPartition_positiveEntropy_le
    {I : Type} [Fintype I] [LinearOrder I] {Λ T : Finset (ℤ × ℤ)} {q : ℕ}
    (hT : T.Nonempty) (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1) (Bsh : ℝ)
    (hsh : ∀ i : Fin (L + 1),
      ManyBody.regionEntropy Ωt (positiveDepthPrefix S.A S.depth (i.val : ℤ)) ≤ Bsh)
    (j : terminalFamily S.K S.m S.M (S.n * S.m)) (g : Fin S.K) :
    let σ := terminalPartition S (S.n * S.m) j g
    ManyBody.regionEntropy Ωt (positiveNear S.depth σ) ≤
        Bsh + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q ∧
      ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth σ) ≤
        Bsh + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q := by
  classical
  intro σ
  have hpref : ∃ iN iF : Fin (L + 1),
      positiveDepthPrefix S.A S.depth (iN.val : ℤ) ⊆ positiveNear S.depth σ ∧
      positiveNearMiddle S.depth σ ⊆ positiveDepthPrefix S.A S.depth (iF.val : ℤ) ∧
      (positiveNear S.depth σ ∆ positiveDepthPrefix S.A S.depth (iN.val : ℤ)).card ≤
        3 * S.n * S.D ∧
      (positiveNearMiddle S.depth σ ∆ positiveDepthPrefix S.A S.depth (iF.val : ℤ)).card ≤
        3 * S.n * S.D := by
    dsimp only [σ, terminalPartition]
    cases j with
    | inl j =>
      obtain ⟨hnear, hfar, _, _, hnearCard, hfarCard⟩ :=
        S.state_prefix_approximation_planeDomainGraph hT hgraph hdepth j.2 g hn
          (Nat.le_of_lt_succ j.1.isLt) hr hDpos hD hL hrows
      obtain ⟨⟨iN, hiN⟩, ⟨iF, hiF⟩⟩ :=
        S.front_positiveDepthPrefix_mem_fixed_family hn hL g (j.2.1 g) j.1.val
          (Nat.le_of_lt_succ j.1.isLt)
      exact ⟨iN, iF, by simpa only [hiN] using hnear, by simpa only [hiF] using hfar,
        by simpa only [hiN] using hnearCard, by simpa only [hiF] using hfarCard⟩
    | inr j =>
      obtain ⟨hnear, hfar, _, _, hnearCard, hfarCard⟩ :=
        S.oldChargeState_prefix_approximation_planeDomainGraph hT hgraph hdepth j.2 g hn
          (Nat.succ_le_of_lt j.1.isLt) hr hDpos hD hL hrows
      obtain ⟨⟨iN, hiN⟩, ⟨iF, hiF⟩⟩ :=
        S.front_positiveDepthPrefix_mem_fixed_family hn hL g (j.2.1 g) (j.1.val + 1)
          (Nat.succ_le_of_lt j.1.isLt)
      exact ⟨iN, iF, by simpa only [hiN] using hnear, by simpa only [hiF] using hfar,
        by simpa only [hiN] using hnearCard, by simpa only [hiF] using hfarCard⟩
  obtain ⟨iN, iF, hnear, hfar, hnearCard, hfarCard⟩ := hpref
  have hN := (abs_le.mp (abs_entropy_sub_le_of_nested Ωt hΩt hnear hnearCard)).2
  have hF := (abs_le.mp (abs_entropy_sub_le_of_nested Ωt hΩt hfar
    (by simpa only [symmDiff_comm] using hfarCard))).1
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hN hF
  exact ⟨by linarith [hsh iN], by linarith [hsh iF]⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end ActualTerminalPrefixEntropy

open ManyBody (regionEntropy_nonneg)

section ActualTerminalEntropyBounds

/-!
## Uniform bounds on the actual sharp pre-comparison entropy

Subadditivity, purity, and the actual positive-prefix approximation give
`0 ≤ gpre ≤ 2S(X) + 2Bsh + 6nD log q`. This bound controls the exact finite
maximum and the unchanged terminal-tree/band average used in the sharp
comparison. The source positive-prefix bound remains explicit.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 868--877, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section

open Matrix
open scoped BigOperators

open ManyBody (ambientDilation planeDomainGraph ambientDepth)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals

open Classical in
/-- Bounds on the literal pre-comparison entropy at each actual terminal.
The lower bound uses subadditivity on the near and far regions, whose union
is the complement of the middle region. Source: `08-scanner.tex`, 868--877. -/
theorem terminalPartition_preEntropy_bounds
    {I : Type} [Fintype I] [LinearOrder I] {Λ T : Finset (ℤ × ℤ)} {q : ℕ}
    (hT : T.Nonempty) (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hn : 0 < S.n) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1) (Bsh : ℝ)
    (hsh : ∀ i : Fin (L + 1),
      ManyBody.regionEntropy Ωt (positiveDepthPrefix S.A S.depth (i.val : ℤ)) ≤ Bsh)
    (j : terminalFamily S.K S.m S.M (S.n * S.m)) (g : Fin S.K) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    let σ := terminalPartition S (S.n * S.m) j g
    let Q := receiving σ false
    let Y := middle σ
    let gpre := ManyBody.regionEntropy Ωt Q +
      ManyBody.regionEntropy Ωt (Q ∪ Y)ᶜ - ManyBody.regionEntropy Ωt Y
    0 ≤ gpre ∧ gpre ≤ 2 * ManyBody.regionEntropy Ωt X +
      2 * Bsh + 6 * (S.n : ℝ) * (S.D : ℝ) * Real.log q := by
  classical
  intro X σ Q Y gpre
  let β := fun _ : ↥Λ ↦ Fin q
  let U := positiveNear S.depth σ
  let V := receiving σ true
  obtain ⟨hnear, hUYeq, hfar, hXU, hXY, hXV, _, hUV, _, _, _⟩ :=
    terminalPartition_collar_geometry hT S hdepth (S.n * S.m) L hL j g
  change Q = X ∪ U at hnear
  change U ∪ Y = positiveNearMiddle S.depth σ at hUYeq
  change V = (Q ∪ Y)ᶜ at hfar
  have hQV : Disjoint Q V := by
    refine Finset.disjoint_left.mpr fun x hx hv ↦ ?_
    rw [hnear] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp hXV hx hv
    · exact Finset.disjoint_left.mp hUV hx hv
  have hQVeq : Q ∪ V = Yᶜ := by
    ext x
    cases hx : σ x with
    | none => simp [Q, V, Y, receiving, middle, hx]
    | some side => cases side <;> simp [Q, V, Y, receiving, middle, hx]
  have hnonneg := ManyBody.regionEntropy_union_le β Ωt hΩt Q V hQV
  rw [hQVeq, ManyBody.regionEntropy_compl] at hnonneg
  have hpreEq : gpre = ManyBody.regionEntropy Ωt (X ∪ U) +
      ManyBody.regionEntropy Ωt (X ∪ (U ∪ Y)) - ManyBody.regionEntropy Ωt Y := by
    simp only [gpre, hnear, ManyBody.regionEntropy_compl, Finset.union_assoc]
  have hXUY : Disjoint X (U ∪ Y) := Finset.disjoint_left.mpr fun x hx hu ↦ by
    rcases Finset.mem_union.mp hu with hu | hy
    · exact Finset.disjoint_left.mp hXU hx hu
    · exact Finset.disjoint_left.mp hXY hx hy
  have hN := ManyBody.regionEntropy_union_le β Ωt hΩt X U hXU
  have hF := ManyBody.regionEntropy_union_le β Ωt hΩt X (U ∪ Y) hXUY
  obtain ⟨hU, hUY⟩ := terminalPartition_positiveEntropy_le hT S hgraph hdepth hn hr
    hDpos hD L hL hrows Ωt hΩt Bsh hsh j g
  have hY := regionEntropy_nonneg hΩt Y
  rw [← hUYeq] at hUY
  constructor
  · have hV : ManyBody.regionEntropy Ωt V = ManyBody.regionEntropy Ωt (Q ∪ Y)ᶜ := by
      rw [hfar]
    dsimp only [gpre]
    rw [← hV]
    linarith
  · rw [hpreEq]
    linarith

open Classical in
/-- The literal finite maximum and every actual terminal-tree average obey
the same uniform bound. In particular, no independent leaf distribution is
introduced. Source: `08-scanner.tex`, lines 868--890. -/
theorem terminalPartition_preEntropy_max_average_bounds
    {I : Type} [Fintype I] [LinearOrder I] {Λ T : Finset (ℤ × ℤ)} {q : ℕ}
    (hT : T.Nonempty) (S : CollarScan ↥Λ I)
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hn : 0 < S.n) (hK : 0 < S.K)
    (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1) (Bsh : ℝ)
    (hsh : ∀ i : Fin (L + 1),
      ManyBody.regionEntropy Ωt (positiveDepthPrefix S.A S.depth (i.val : ℤ)) ≤ Bsh) :
    let X := S.A.filter fun x ↦ x.val ∈ T
    let σ := terminalPartition S (S.n * S.m)
    let gpre := fun j g ↦ ManyBody.regionEntropy Ωt (receiving (σ j g) false) +
      ManyBody.regionEntropy Ωt (receiving (σ j g) false ∪ middle (σ j g))ᶜ -
      ManyBody.regionEntropy Ωt (middle (σ j g))
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j ↦ gpre j.1 j.2)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    let B := 2 * ManyBody.regionEntropy Ωt X +
      2 * Bsh + 6 * (S.n : ℝ) * (S.D : ℝ) * Real.log q
    0 ≤ gmax ∧ gmax ≤ max 0 B ∧
      ∀ tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m)),
        let Gpre := (∑ g, ∑ j, tree.weight j * gpre j g) / (S.K : ℝ)
        0 ≤ Gpre ∧ Gpre ≤ B := by
  classical
  intro X σ gpre gaps gmax B
  have hb := terminalPartition_preEntropy_bounds hT S hgraph hdepth hn hr hDpos hD
    L hL hrows Ωt hΩt Bsh hsh
  refine ⟨Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_left _ _
    · obtain ⟨⟨j, g⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hb j g).2.trans (le_max_right _ _)
  · intro tree Gpre
    have hKr : (0 : ℝ) < S.K := Nat.cast_pos.mpr hK
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (tree.weight_nonneg j) (hb j g).1) hKr.le
    · apply (div_le_iff₀ hKr).mpr
      calc
        (∑ g, ∑ j, tree.weight j * gpre j g) ≤ ∑ _g : Fin S.K, B := by
          apply Finset.sum_le_sum
          intro g _
          calc
            (∑ j, tree.weight j * gpre j g) ≤ ∑ j, tree.weight j * B :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hb j g).2 (tree.weight_nonneg j)
            _ = B := by rw [← Finset.sum_mul, tree.sum_weight, one_mul]
        _ = B * (S.K : ℝ) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm]

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end ActualTerminalEntropyBounds

section SourceActualTerminalEntropy

noncomputable section

open Filter
open Matrix
open scoped BigOperators

open ManyBody (ambientDilation planeDomainGraph ambientDepth)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals

open Classical in
/-- The source positive-prefix bound, at the same quantitative truncation,
gives the uniform actual pre-entropy bounds with the explicit `n^(-247)`
continuity loss at every `n` from the explicit threshold
`truncationEntropyThreshold q gap Cvol` on. Source: `08-scanner.tex`, lines 399--404 and
868--877. -/
theorem source_actualTerminal_preEntropy_bounds_of_truncationEntropyThreshold_le
    (q : ℕ) (hq : 1 ≤ q) (gap Cvol : ℝ) (hgap : 0 < gap) {n : ℕ}
    (hthr : truncationEntropyThreshold q gap Cvol ≤ n) :
    ∀ (I : Type) [Fintype I] [LinearOrder I] (Λ T : Finset (ℤ × ℤ))
      (hT : T.Nonempty) (S : CollarScan ↥Λ I),
    S.n = n → S.graph = planeDomainGraph Λ →
    S.depth = (fun x ↦ ambientDepth T hT x.val) →
    0 < S.n → 0 < S.K → S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m →
    ∀ L : ℕ, 8 * S.K * S.m ≤ L →
    (∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
    ∀ Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q), ‖Ω‖ = 1 → ‖Ωt‖ = 1 →
    ((depthPrefix S.A S.depth (L : ℤ)).card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 →
    Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
        (Matrix.vecMulVec Ω (star Ω)) ≤
      Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (gap / 4) / gap) →
    ∀ Ce η : ℝ,
    (∀ i : ℕ, i ≤ L →
      ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (i : ℤ)) ≤
        Ce * ((n : ℝ) * (L : ℝ) ^ η + n)) →
    let X := S.A.filter fun x ↦ x.val ∈ T
    let σ := terminalPartition S (S.n * S.m)
    let gpre := fun j g ↦ ManyBody.regionEntropy Ωt (receiving (σ j g) false) +
      ManyBody.regionEntropy Ωt (receiving (σ j g) false ∪ middle (σ j g))ᶜ -
      ManyBody.regionEntropy Ωt (middle (σ j g))
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j ↦ gpre j.1 j.2)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    let Bsh := Ce * ((n : ℝ) * (L : ℝ) ^ η + n) + (n : ℝ) ^ (-247 : ℝ)
    let B := 2 * ManyBody.regionEntropy Ωt X +
      2 * Bsh + 6 * (n : ℝ) * (S.D : ℝ) * Real.log q
    0 ≤ gmax ∧ gmax ≤ max 0 B ∧
      ∀ tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m)),
        let Gpre := (∑ g, ∑ j, tree.weight j * gpre j g) / (S.K : ℝ)
        0 ≤ Gpre ∧ Gpre ≤ B := by
  classical
  have htransfer := regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le
    q hq gap Cvol hgap hthr
  intro I _ _ Λ T hT S hSn hgraph hdepth hn hK hr hDpos hD
    L hL hrows Ω Ωt hΩ hΩt hcard htrace Ce η hsource X σ gpre gaps gmax Bsh B
  have hsh : ∀ i : Fin (L + 1),
      ManyBody.regionEntropy Ωt (positiveDepthPrefix S.A S.depth (i.val : ℤ)) ≤ Bsh := by
    intro i
    exact htransfer Λ Ω Ωt hΩ hΩt S.A S.depth L hcard htrace Ce η hsource
      i.val (Nat.le_of_lt_succ i.isLt)
  have hbound := terminalPartition_preEntropy_max_average_bounds hT S hgraph hdepth
    hn hK hr hDpos hD L hL hrows Ωt hΩt Bsh hsh
  simpa only [hSn] using hbound

open Classical in
/-- The source positive-prefix bound, at the same quantitative truncation,
gives the uniform actual pre-entropy bounds with the explicit `n^(-247)`
continuity loss. Source: `08-scanner.tex`, lines 868--877. -/
theorem eventually_source_actualTerminal_preEntropy_bounds
    (q : ℕ) (hq : 1 ≤ q) (gap Cvol : ℝ) (hgap : 0 < gap) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (I : Type) [Fintype I] [LinearOrder I] (Λ T : Finset (ℤ × ℤ))
        (hT : T.Nonempty) (S : CollarScan ↥Λ I),
      S.n = n → S.graph = planeDomainGraph Λ →
      S.depth = (fun x ↦ ambientDepth T hT x.val) →
      0 < S.n → 0 < S.K → S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m →
      ∀ L : ℕ, 8 * S.K * S.m ≤ L →
      (∀ d : ℕ, 1 ≤ d → d ≤ L →
        (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
      ∀ Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q), ‖Ω‖ = 1 → ‖Ωt‖ = 1 →
      ((depthPrefix S.A S.depth (L : ℤ)).card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 →
      Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
          (Matrix.vecMulVec Ω (star Ω)) ≤
        Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (gap / 4) / gap) →
      ∀ Ce η : ℝ,
      (∀ i : ℕ, i ≤ L →
        ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (i : ℤ)) ≤
          Ce * ((n : ℝ) * (L : ℝ) ^ η + n)) →
      let X := S.A.filter fun x ↦ x.val ∈ T
      let σ := terminalPartition S (S.n * S.m)
      let gpre := fun j g ↦ ManyBody.regionEntropy Ωt (receiving (σ j g) false) +
        ManyBody.regionEntropy Ωt (receiving (σ j g) false ∪ middle (σ j g))ᶜ -
        ManyBody.regionEntropy Ωt (middle (σ j g))
      let gaps := (Finset.univ :
        Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
          (fun j ↦ gpre j.1 j.2)
      let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
      let Bsh := Ce * ((n : ℝ) * (L : ℝ) ^ η + n) + (n : ℝ) ^ (-247 : ℝ)
      let B := 2 * ManyBody.regionEntropy Ωt X +
        2 * Bsh + 6 * (n : ℝ) * (S.D : ℝ) * Real.log q
      0 ≤ gmax ∧ gmax ≤ max 0 B ∧
        ∀ tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m)),
          let Gpre := (∑ g, ∑ j, tree.weight j * gpre j g) / (S.K : ℝ)
          0 ≤ Gpre ∧ Gpre ≤ B :=
  eventually_atTop.2 ⟨_, fun _ =>
    source_actualTerminal_preEntropy_bounds_of_truncationEntropyThreshold_le q hq gap Cvol hgap⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end SourceActualTerminalEntropy
