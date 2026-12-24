/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.DetectabilityRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeCost
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.MatrixMultiplicationCost
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# The frustration-free algorithm with logarithmically many refinement rounds

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, runs the merge tree of the frustration-free improving
families and then the last step of Figure `fig:algo1`. This module keeps the merge tree and replaces
the last step: the filter is the detectability operator of the range projections, the number of
rounds is `⌈log (2 / ρ) (4 + γ) / γ⌉` with `ρ` proportional to the target error, and the output is
the lowest Ritz vector of `1 - Kᴴ K`.

**Local fix (last step):** the printed filter `1 - H / ‖H‖` needs a number of rounds linear in the
length of the chain, which is incompatible with the printed running time; see
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.detectabilityRefinementProgram`: the replaced last step.
* `TNLean.MPS.AreaLaw.ALVV.ffRefinementCloseness`, `ffRefinementLoss`, `ffRefinementRounds`,
  `ffRefinementRadius`, `ffRefinementBond`: its parameters.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.detectabilityRefinementProgram_spec`: from a root subspace that is
  `1 / 2`-close to the ground line, the program returns a unit vector of overlap at least `1 - δ`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section Parameters

/-- Closeness `ρ = δ g / 4` required of the refined subspace, with `g = γ / (4 + γ)` the gap of
`1 - Kᴴ K` for the detectability operator `K`. -/
noncomputable def ffRefinementCloseness (γ δ : ℝ) : ℝ := δ * (γ / (4 + γ)) / 4

/-- Overlap loss `g² ρ / 32` allowed for one trimming. -/
noncomputable def ffRefinementLoss (γ δ : ℝ) : ℝ :=
  (γ / (4 + γ)) ^ 2 * ffRefinementCloseness γ δ / 32

/-- Number `⌈log (2 / ρ) / g⌉` of rounds, independent of the length of the chain. -/
noncomputable def ffRefinementRounds (γ δ : ℝ) : ℕ :=
  ⌈Real.log (2 / ffRefinementCloseness γ δ) / (γ / (4 + γ))⌉₊

/-- Trimming radius `ζ / (D √(L + 1))`, with `ζ` the allowed loss and `D` the bond of a reference
vector with squared error `ζ²`. -/
noncomputable def ffRefinementRadius (K : ℝ) (L q : ℕ) (γ δ : ℝ) : ℝ :=
  ffRefinementLoss γ δ /
    ((dgReferenceBond K L q 1 γ (ffRefinementLoss γ δ ^ 2) : ℝ) * Real.sqrt ((L : ℝ) + 1))

/-- Bond `count ⌈count / ξ²⌉` of the refined subspace, with `ξ` the trimming radius. -/
noncomputable def ffRefinementBond (K : ℝ) (L q count : ℕ) (γ δ : ℝ) : ℕ :=
  count * ⌈(count : ℝ) / ffRefinementRadius K L q γ δ ^ 2⌉₊

/-- Elementary bounds for the refinement parameters at `γ > 0` and `0 < δ < 1`. -/
theorem ffRefinement_parameter_bounds {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let g := γ / (4 + γ)
    let ρ := ffRefinementCloseness γ δ
    let ζ := ffRefinementLoss γ δ
    0 < g ∧ g < 1 ∧ 4 / (4 + γ) = 1 - g ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      1 ≤ ffRefinementRounds γ δ ∧ (4 / (4 + γ)) ^ ffRefinementRounds γ δ ≤ ρ / 2 := by
  intro g ρ ζ
  have h4 : 0 < 4 + γ := by linarith only [hγ]
  have hg : 0 < g := div_pos hγ h4
  have hg1 : g < 1 := (div_lt_one h4).mpr (by linarith only)
  have hκ : 4 / (4 + γ) = 1 - g := by dsimp only [g]; field_simp; ring
  have hδg : δ * g ≤ 1 := by nlinarith only [hδ1, hg, hg1]
  have hρ_eq : ρ = δ * g / 4 := rfl
  have hρ : 0 < ρ := by rw [hρ_eq]; positivity
  have hρ1 : ρ ≤ 1 / 4 := by rw [hρ_eq]; linarith only [hδg]
  have hζ_eq : ζ = g ^ 2 * ρ / 32 := rfl
  have hζ : 0 < ζ := by rw [hζ_eq]; positivity
  have hζ1 : ζ ≤ 1 := by
    have h1 : g ^ 2 * ρ ≤ 1 * 1 := by
      gcongr
      · exact pow_le_one₀ hg.le hg1.le
      · linarith only [hρ1]
    rw [hζ_eq]; linarith only [h1]
  have hlog : 0 < Real.log (2 / ρ) :=
    Real.log_pos ((one_lt_div hρ).mpr (by linarith only [hρ1]))
  refine ⟨hg, hg1, hκ, hρ, hρ1, hζ, hζ1, Nat.one_le_ceil_iff.mpr (div_pos hlog hg), ?_⟩
  have ht : Real.log (2 / ρ) ≤ g * (ffRefinementRounds γ δ : ℝ) := by
    have h1 : Real.log (2 / ρ) / g ≤ (ffRefinementRounds γ δ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hg] at h1
    linarith only [h1]
  rw [hκ]
  calc (1 - g) ^ ffRefinementRounds γ δ ≤ Real.exp (-g) ^ ffRefinementRounds γ δ :=
        pow_le_pow_left₀ (by linarith only [hg1]) (Real.one_sub_le_exp_neg g) _
    _ = Real.exp (-(g * (ffRefinementRounds γ δ : ℝ))) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-Real.log (2 / ρ)) := Real.exp_le_exp.mpr (neg_le_neg ht)
    _ = ρ / 2 := by rw [← Real.log_inv, Real.exp_log (by positivity), inv_div]

end Parameters

section Program

variable {L q : ℕ}

/-- The observable `1 - Kᴴ K` of the detectability matrix is Hermitian. -/
theorem isHermitian_one_sub_conjTranspose_mul_detectabilityMatrix
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) :
    (1 - (detectabilityMatrix Φ h0)ᴴ * detectabilityMatrix Φ h0).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self _)

/-- **The refinement program.** Starting from the root subspace `S₀`, apply the detectability matrix
and trim collectively `t` times, then return the lowest Ritz vector of `1 - Kᴴ K`. This takes the
place of the last step of ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1643. -/
noncomputable def detectabilityRefinementProgram (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (count Bnode Bout t : ℕ) (xiR : ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) := do
  let R ← ldFilterTrimLoopProgram (detectabilityMatrix Φ h0) count (max Bnode Bout) xiR S₀ t
  FreeM.lift (ALVVQuery.ritzExtract count Bout 1 _
    (isHermitian_one_sub_conjTranspose_mul_detectabilityMatrix Φ h0) R)

/-- Bond certificates for every query of the refinement program, for every valid oracle. -/
theorem forallQueries_isBondBounded_detectabilityRefinementProgram
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    {count Bnode Bout t : ℕ} {xiR : ℝ} (ht : 1 ≤ t) (hxiR : 0 < xiR)
    (hBout : Bout = count * ⌈(count : ℝ) / xiR ^ 2⌉₊)
    {S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hdim : Module.finrank ℂ S₀ ≤ count)
    (hbond : ∀ v ∈ S₀, IsIntervalOpenMPS (Nat.zero_le L) le_rfl Bnode v) :
    ForallQueries o ALVVQuery.IsBondBounded
      (detectabilityRefinementProgram Φ h0 count Bnode Bout t xiR S₀) := by
  obtain ⟨hQloop, hdimR, _, hBR⟩ := forallQueries_isBondBounded_ldFilterTrimLoopProgram_of_valid
    ho (detectabilityMatrix Φ h0)
    (IsOpenMPS.mono (isOpenMPS_detectabilityMatrix hq Φ h0) (Nat.le_add_right _ 2)) hxiR
    (by rw [← hBout]; exact le_max_right Bnode Bout) S₀ hdim
    (fun v hv ↦ IsOpenMPS.mono (hbond v hv) (le_max_left _ _)) t
  simp only [detectabilityRefinementProgram, forallQueries_bind, forallQueries_lift]
  exact ⟨hQloop, hdimR, fun v hv ↦ by rw [hBout]; exact hBR ht v hv⟩

/-- **Correctness of the refinement program.** Let `Γ` be the unique ground vector of a
frustration-free chain with gap `γ`, and let `Uref` be a subspace of open-boundary matrix product
states of bond `D = dgReferenceBond K L q 1 γ ζ²` that is `ζ²`-close to its line. From every
subspace of dimension at most `count` that is `1 / 2`-close to the line of `Γ`, the program returns
a unit vector of bond at most `ffRefinementBond` and of overlap at least `1 - δ` with `Γ`, for every
valid oracle. The analogue of the last step in the proof of ALVV, arXiv:1602.08828v2, Theorem
`t:unique`, lines 1829–1855. -/
theorem detectabilityRefinementProgram_spec
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ1 : ‖Γ‖ = 1)
    (hΓ : Φ.hamiltonian *ᵥ Γ.ofLp = 0)
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) {K : ℝ}
    (hDref : 1 ≤ dgReferenceBond K L q 1 γ (ffRefinementLoss γ δ ^ 2))
    {Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    (hUG : Submodule.IsCloseTo (ffRefinementLoss γ δ ^ 2) Uref (ℂ ∙ Γ))
    (hU : ∀ y ∈ Uref, IsOpenMPS L q
      (dgReferenceBond K L q 1 γ (ffRefinementLoss γ δ ^ 2)) (fun z ↦ y z))
    {count : ℕ} (Bnode : ℕ)
    {S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hdim : Module.finrank ℂ S₀ ≤ count)
    (hS₀ : Submodule.IsCloseTo (1 / 2) (nativeFullIntervalSpace L q S₀) (ℂ ∙ Γ)) :
    let z := FreeM.eval o (detectabilityRefinementProgram Φ h0 count Bnode
      (ffRefinementBond K L q count γ δ) (ffRefinementRounds γ δ)
      (ffRefinementRadius K L q γ δ) S₀) 0
    ‖z‖ = 1 ∧ IsOpenMPS L q (ffRefinementBond K L q count γ δ) (fun x ↦ z x) ∧
      1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖ := by
  intro z
  obtain ⟨hg, hg1, hκ, hρ, hρ1, hζ, _, ht1, ht⟩ := ffRefinement_parameter_bounds hγ hδ hδ1
  set Dref := dgReferenceBond K L q 1 γ (ffRefinementLoss γ δ ^ 2)
  set ζ := ffRefinementLoss γ δ
  set ρ := ffRefinementCloseness γ δ
  set t := ffRefinementRounds γ δ
  set xiR := ffRefinementRadius K L q γ δ
  set g := γ / (4 + γ)
  obtain ⟨hfix, hinner, hcontr⟩ := detectabilityMatrix_contraction Φ h0 h1 hγ hΓ huniq hgap
  have hDpos : (0 : ℝ) < Dref := by exact_mod_cast hDref
  have hsqrt : 0 < Real.sqrt ((L : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hxi : 0 < xiR := div_pos hζ (mul_pos hDpos hsqrt)
  have hloss : 16 * (xiR * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt (ζ ^ 2)) ≤
      (1 - 4 / (4 + γ)) ^ 2 * ρ := by
    have h2 : Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) ≤
        Dref * Real.sqrt ((L : ℝ) + 1) := by
      rw [Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hDpos.le, mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hDpos.le
      exact_mod_cast (by omega : L - 1 ≤ L + 1)
    have h3 : xiR * (Dref * Real.sqrt ((L : ℝ) + 1)) = ζ :=
      div_mul_cancel₀ _ (mul_pos hDpos hsqrt).ne'
    have h4 := mul_le_mul_of_nonneg_left h2 hxi.le
    have h5 : ζ = g ^ 2 * ρ / 32 := rfl
    rw [Real.sqrt_sq hζ.le, hκ, sub_sub_cancel]
    linarith only [h3, h4, h5]
  set R := fullIntervalFilterTrimIterate L q
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (detectabilityMatrix Φ h0)) xiR S₀ t
  have hR : Submodule.IsCloseTo ρ (nativeFullIntervalSpace L q R) (ℂ ∙ Γ) :=
    isCloseTo_fullIntervalFilterTrimIterate_of_contraction hDref hΓ1 hfix hinner hcontr
      (by positivity) (by linarith only [hκ, hg]) hxi hρ.le (by linarith only [hρ1]) hUG hU
      hloss hS₀ ht
  have hspan : IsIntervalSpanWithRankBound L q 0 L count xiR R := by
    obtain ⟨n, hn⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    dsimp only [R]; rw [hn]
    exact isIntervalSpanWithRankBound_fullIntervalFilterTrimIterate_succ hxi _ S₀ hdim n
  have hΓ0 : Γ ≠ 0 := by rintro rfl; simp at hΓ1
  have hfin : 1 ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R) := by
    have h2 := hR.finrank_le (by linarith only [hρ1])
    rwa [finrank_span_singleton hΓ0] at h2
  have hF := isHermitian_one_sub_conjTranspose_mul_detectabilityMatrix Φ h0
  obtain ⟨hle, hrdim, _, hclose⟩ := ritzSubspace_one_sub_conjTranspose_mul_isCloseTo hΓ1 hfix
    hinner hcontr (by linarith only [hκ, hg]) hF hρ.le (by linarith only [hρ1]) hR
  obtain ⟨horth, hmem⟩ := ho.ritzExtract count (ffRefinementBond K L q count γ δ) 1 _ hF R hfin
  have hz : z = o (ALVVQuery.ritzExtract count (ffRefinementBond K L q count γ δ) 1 _ hF R) 0 := by
    dsimp only [z, detectabilityRefinementProgram]
    rw [FreeM.eval_bind, FreeM.eval_lift, eval_ldFilterTrimLoopProgram_of_valid ho]
  have hz1 : ‖z‖ = 1 := by rw [hz]; exact horth.1 0
  have hzR : z ∈ (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hF) 1 := by rw [hz]; exact hmem 0
  have hz0 : z ≠ 0 := by rintro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  refine ⟨hz1, isOpenMPS_of_mem_nativeFullIntervalSpace_of_rankBound hxi hspan z (hle hzR), ?_⟩
  have hspanz : ℂ ∙ z = (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hF) 1 :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hzR)
      (by rw [finrank_span_singleton hz0, hrdim])
  refine unit_overlap_of_isCloseTo_span_singleton hz1 hΓ1 hδ.le ?_
  rw [hspanz]
  refine hclose.of_le ?_
  rw [hκ, sub_sub_cancel, div_le_iff₀ (mul_pos (by linarith only [hρ1]) hg)]
  have h2 : ρ = δ * g / 4 := rfl
  nlinarith only [h2, hρ1, mul_pos hδ hg]

/-- Cost of the refinement program for every oracle. -/
theorem matMulCost_detectabilityRefinementProgram_eq (M : ℕ → ℕ)
    (o : {ι : Type} → ALVVQuery L q ι → ι) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (count Bnode Bout t : ℕ) (xiR : ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    FreeM.cost o (ALVVQuery.matMulCost M)
        (detectabilityRefinementProgram Φ h0 count Bnode Bout t xiR S₀) =
      t * (applyAffineFilterCost L q (q ^ 2 + 2) count (max Bnode Bout) +
        collectiveTrimMatMulCost M L q count ((q ^ 2 + 2) * max Bnode Bout)) +
      ritzExtractMatMulCost M L q count Bout := by
  simp only [detectabilityRefinementProgram, FreeM.cost_bind, FreeM.cost_lift,
    matMulCost_ldFilterTrimLoopProgram_eq, ALVVQuery.matMulCost]

end Program

end TNLean.MPS.AreaLaw.ALVV
