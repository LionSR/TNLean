/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.DetectabilityRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.MatrixMultiplicationCost
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalMPS
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.RelativeRefinement
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Refining one approximate ground state at a bond dimension independent of the accuracy

The input is one unit vector `z` whose overlap with the unique ground state `Γ` of a gapped
frustration-free chain is at least `7 / 8`. Each round applies the detectability operator to the
line of `z` and trims it. The trimming radius `ξ_t` is proportional to the bound on the distance
from `Γ` that holds after the filter of round `t`, so it decreases geometrically with the rounds.
The error of a trimming is then relative to this distance, and the bond dimension of the trimmed
vector is at most `D (1 + 2 (L + 1) / c²)`, where `D` is the bond dimension of an approximation of
`Γ` at the final accuracy and `c` depends on the gap alone.

The bond bound holds when the input is close to `Γ`, which the randomized merge tree guarantees with
high probability. For the remaining inputs the program compares the ranks found by the trimming with
the budget `B` and replaces a line that exceeds it by the zero space. The declared budgets are
therefore correct for every input.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.relativeRefinementProgram`: the refinement of one vector.
* `TNLean.MPS.AreaLaw.ALVV.relRefinementConst`, `relRefinementRatio`, `relRefinementReferenceBond`,
  `relRefinementRadius`, `relRefinementBond`, `relRefinementRounds`: its parameters.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.relativeRefinementProgram_spec`: the program returns a unit vector of
  overlap at least `1 - δ` with `Γ`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1643) and Theorem `t:unique`
(lines 1829–1855).

**Local fix (last step):** see `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section Parameters

/-- The proportionality constant `c = g / 64` between the trimming loss and the distance from the
ground state, with `g = γ / (4 + γ)`. -/
noncomputable def relRefinementConst (γ : ℝ) : ℝ := γ / (4 + γ) / 64

/-- The bound `R_t = max ((1 - g / 2) ^ t / 2, δ)` on the excitation ratio before round `t`. -/
noncomputable def relRefinementRatio (γ δ : ℝ) (t : ℕ) : ℝ :=
  max ((1 - γ / (4 + γ) / 2) ^ t / 2) δ

/-- Bond dimension of a reference vector with squared error `c² κ δ`, `κ = 4 / (4 + γ)`. -/
noncomputable def relRefinementReferenceBond (K : ℝ) (L q : ℕ) (γ δ : ℝ) : ℕ :=
  dgReferenceBond K L q 1 γ (relRefinementConst γ ^ 2 * (4 / (4 + γ) * δ))

/-- Trimming radius `ξ_t = c √(κ R_t) / √(D (L + 1))` of round `t`. -/
noncomputable def relRefinementRadius (K : ℝ) (L q : ℕ) (γ δ : ℝ) (t : ℕ) : ℝ :=
  relRefinementConst γ * √(4 / (4 + γ) * relRefinementRatio γ δ t) /
    √((relRefinementReferenceBond K L q γ δ : ℝ) * ((L : ℝ) + 1))

/-- Bond `max (B₀, ⌈D (1 + 2 (L + 1) / c²)⌉)` of every vector of the refinement, with `B₀` the bond
of the input. The accuracy `δ` enters only through the bond `D` of the reference vector. -/
noncomputable def relRefinementBond (K : ℝ) (L q B₀ : ℕ) (γ δ : ℝ) : ℕ :=
  max B₀ ⌈(relRefinementReferenceBond K L q γ δ : ℝ) *
    (1 + 2 * ((L : ℝ) + 1) / relRefinementConst γ ^ 2)⌉₊

/-- Number `⌈2 log (1 / δ) / g⌉` of rounds. -/
noncomputable def relRefinementRounds (γ δ : ℝ) : ℕ :=
  ⌈Real.log (1 / δ) / (γ / (4 + γ) / 2)⌉₊

/-- Elementary bounds for the parameters of the refinement at `γ > 0` and `0 < δ < 1`. -/
theorem relRefinement_parameter_bounds {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let c := relRefinementConst γ
    let κ := 4 / (4 + γ)
    0 < c ∧ c ≤ 1 / 64 ∧ 0 < κ ∧ κ ≤ 1 ∧
      (∀ t, δ ≤ relRefinementRatio γ δ t ∧ relRefinementRatio γ δ t ≤ 1 ∧
        (1 + 16 * c) * (κ * relRefinementRatio γ δ t) ≤ relRefinementRatio γ δ (t + 1)) ∧
      1 / 2 ≤ relRefinementRatio γ δ 0 ∧
      relRefinementRatio γ δ (relRefinementRounds γ δ) ≤ δ := by
  intro c κ
  have h4 : 0 < 4 + γ := by linarith only [hγ]
  set g := γ / (4 + γ)
  have hg : 0 < g := div_pos hγ h4
  have hg1 : g < 1 := (div_lt_one h4).mpr (by linarith only)
  have hκ : κ = 1 - g := by dsimp only [κ, g]; field_simp; ring
  have hc : c = g / 64 := rfl
  have hθ0 : 0 ≤ 1 - g / 2 := by linarith only [hg1]
  have hθ1 : 1 - g / 2 ≤ 1 := by linarith only [hg]
  refine ⟨by rw [hc]; positivity, by linarith only [hc, hg1], by positivity,
    by linarith only [hκ, hg], fun t ↦ ⟨le_max_right _ _, max_le ?_ hδ1.le, ?_⟩, ?_,
    max_le ?_ le_rfl⟩
  · linarith only [pow_le_one₀ hθ0 hθ1 (n := t)]
  · have hcontr : (1 + 16 * c) * κ ≤ 1 - g / 2 := by
      rw [hc, hκ]; nlinarith only [hg, sq_nonneg g]
    have hR0 : 0 ≤ relRefinementRatio γ δ t := hδ.le.trans (le_max_right _ _)
    have h1 : (1 - g / 2) * relRefinementRatio γ δ t ≤ relRefinementRatio γ δ (t + 1) := by
      change (1 - g / 2) * max ((1 - g / 2) ^ t / 2) δ ≤ max ((1 - g / 2) ^ (t + 1) / 2) δ
      rw [mul_max_of_nonneg _ _ hθ0]
      refine max_le_max (le_of_eq (by rw [pow_succ]; ring)) ?_
      exact mul_le_of_le_one_left hδ.le hθ1
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hcontr hR0).trans h1
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [pow_zero]
  · have ht : Real.log (1 / δ) ≤ g / 2 * (relRefinementRounds γ δ : ℝ) := by
      have h1 : Real.log (1 / δ) / (g / 2) ≤ (relRefinementRounds γ δ : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at h1
      linarith only [h1]
    have h2 : (1 - g / 2) ^ relRefinementRounds γ δ ≤ δ := by
      calc (1 - g / 2) ^ relRefinementRounds γ δ
          ≤ Real.exp (-(g / 2)) ^ relRefinementRounds γ δ :=
            pow_le_pow_left₀ hθ0 (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-(g / 2 * (relRefinementRounds γ δ : ℝ))) := by
            rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (neg_le_neg ht)
        _ = δ := by rw [← Real.log_inv, Real.exp_log (by positivity), one_div, inv_inv]
    linarith only [h2, hδ]

end Parameters

section Program

variable {L q : ℕ}

open Classical in
/-- The space `S` if all its vectors have bond at most `B`, and the zero space otherwise. A trimmed
space is recorded with the ranks at its cuts, so the comparison needs no further query. -/
noncomputable def restrictToBond (B : ℕ)
    (S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)) :=
  if ∀ v ∈ S, IsIntervalOpenMPS (Nat.zero_le L) le_rfl B v then S else ⊥

theorem restrictToBond_eq_self {B : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (h : ∀ v ∈ S, IsIntervalOpenMPS (Nat.zero_le L) le_rfl B v) : restrictToBond B S = S :=
  ite_eq_left h

theorem restrictToBond_le (B : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    restrictToBond B S ≤ S := by
  unfold restrictToBond; split_ifs
  · exact le_rfl
  · exact bot_le

/-- Every vector of the restricted space satisfies the bond budget. -/
theorem isIntervalOpenMPS_of_mem_restrictToBond {B : ℕ}
    {S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    {v : EuclideanSpace ℂ (interval L 0 L → Fin q)} (hv : v ∈ restrictToBond B S) :
    IsIntervalOpenMPS (Nat.zero_le L) le_rfl B v := by
  unfold restrictToBond at hv; split_ifs at hv with h
  · exact h v hv
  · rw [isIntervalOpenMPS_fullInterval_iff]
    refine (isOpenMPS_fullIntervalRead_of_mem_span (n := 0) (D := 0) Fin.elim0
      (fun i ↦ i.elim0) ?_).mono (Nat.zero_le _)
    rw [(Submodule.mem_bot ℂ).mp hv]; exact Submodule.zero_mem _

/-- The loop of the refinement: `t` rounds of the filter `Kmat` and of trimming at the radii
`xi 0, …, xi (t - 1)`, on spaces of dimension one within the bond budget `B`. The form of ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640, with a radius for each round. -/
noncomputable def relativeRefinementLoop (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (B : ℕ) (xi : ℕ → ℝ) (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    ℕ → ALVVProgram L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
  | 0 => pure (restrictToBond B S₀)
  | t + 1 => do
      let St ← relativeRefinementLoop Kmat B xi S₀ t
      let Vt ← FreeM.lift (ALVVQuery.applyAffineFilter (q ^ 2) 1 B Kmat St)
      let Wt ← FreeM.lift (ALVVQuery.collectiveTrim 0 L (Nat.zero_le L) le_rfl 1 (q ^ 2 * B)
        (xi t) Vt)
      pure (restrictToBond B Wt)

/-- **The refinement of one vector.** Starting from the line of `z`, apply the detectability matrix
and trim at the radii `xi 0, …, xi (t - 1)`, then return a unit vector of the resulting line. ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1643, with a radius for each round. -/
noncomputable def relativeRefinementProgram (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (B : ℕ) (xi : ℕ → ℝ) (t : ℕ)
    (z : Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) :
    ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) := do
  let R ← relativeRefinementLoop (detectabilityMatrix Φ h0) B xi
    (ℂ ∙ (fullIntervalEquiv L q).symm (z 0)) t
  FreeM.lift (ALVVQuery.ritzExtract 1 B 1 (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    Matrix.isHermitian_one R)

/-- Every vector of a space computed by the loop satisfies the bond budget. -/
theorem isIntervalOpenMPS_of_mem_eval_relativeRefinementLoop
    {o : {ι : Type} → ALVVQuery L q ι → ι}
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (B : ℕ) (xi : ℕ → ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (t : ℕ)
    {v : EuclideanSpace ℂ (interval L 0 L → Fin q)}
    (hv : v ∈ FreeM.eval o (relativeRefinementLoop Kmat B xi S₀ t)) :
    IsIntervalOpenMPS (Nat.zero_le L) le_rfl B v := by
  cases t with
  | zero => exact isIntervalOpenMPS_of_mem_restrictToBond hv
  | succ t =>
    simp only [relativeRefinementLoop, FreeM.eval_bind, FreeM.eval_pure] at hv
    exact isIntervalOpenMPS_of_mem_restrictToBond hv

/-- Every query of the loop satisfies its declared bounds, for every valid oracle and every
input. -/
theorem forallQueries_isBondBounded_relativeRefinementLoop
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hK : IsOpenMPS L (q * q) (q ^ 2) (fun w ↦ Kmat
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)))
    (B : ℕ) {xi : ℕ → ℝ} (hxi : ∀ t, 0 < xi t)
    {S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))}
    (hS₀ : Module.finrank ℂ S₀ ≤ 1) (t : ℕ) :
    ForallQueries o ALVVQuery.IsBondBounded (relativeRefinementLoop Kmat B xi S₀ t) ∧
      Module.finrank ℂ (↥(FreeM.eval o (relativeRefinementLoop Kmat B xi S₀ t))) ≤ 1 := by
  induction t with
  | zero => exact ⟨trivial, (Submodule.finrank_mono (restrictToBond_le B S₀)).trans hS₀⟩
  | succ t ih =>
    obtain ⟨hQ, hdim⟩ := ih
    have hB := fun v ↦ isIntervalOpenMPS_of_mem_eval_relativeRefinementLoop (o := o) (v := v)
      Kmat B xi S₀ t
    set St := FreeM.eval o (relativeRefinementLoop Kmat B xi S₀ t)
    set Vt := St.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap
    have hdimV : Module.finrank ℂ Vt ≤ 1 := (Submodule.finrank_map_le _ St).trans hdim
    have hBV : ∀ v ∈ Vt, IsIntervalOpenMPS (Nat.zero_le L) le_rfl (q ^ 2 * B) v := by
      rintro _ ⟨v, hv, rfl⟩; exact isIntervalOpenMPS_fullIntervalFilter Kmat hK (hB v hv)
    have heval : FreeM.eval o (relativeRefinementLoop Kmat B xi S₀ (t + 1)) =
        restrictToBond B (intervalTrimSubspace L q 0 L (xi t) (fun i ↦
          ((stdOrthonormalBasis ℂ Vt) i : EuclideanSpace ℂ (interval L 0 L → Fin q)))) := by
      simp only [relativeRefinementLoop, FreeM.eval_bind, FreeM.eval_lift, ho.applyAffineFilter,
        ho.collectiveTrim]; rfl
    refine ⟨?_, ?_⟩
    · simp only [relativeRefinementLoop, forallQueries_bind, forallQueries_lift,
        FreeM.eval_lift, ho.applyAffineFilter]
      exact ⟨hQ, ⟨hK, hdim, hB⟩, ⟨hxi t, hdimV, hBV⟩, trivial⟩
    · rw [heval]
      exact (Submodule.finrank_mono (restrictToBond_le B _)).trans
        ((finrank_intervalTrimSubspace_le L q 0 L (xi t) _).trans hdimV)

/-- Every query of the refinement satisfies its declared bounds, for every valid oracle and every
input vector. -/
theorem forallQueries_isBondBounded_relativeRefinementProgram
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (B : ℕ) {xi : ℕ → ℝ}
    (hxi : ∀ t, 0 < xi t) (t : ℕ) (z : Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) :
    ForallQueries o ALVVQuery.IsBondBounded (relativeRefinementProgram Φ h0 B xi t z) := by
  obtain ⟨hQ, hdim⟩ := forallQueries_isBondBounded_relativeRefinementLoop ho
    (detectabilityMatrix Φ h0) (isOpenMPS_detectabilityMatrix hq Φ h0) B hxi
    ((finrank_span_le_card ({(fullIntervalEquiv L q).symm (z 0)} : Set _)).trans (by simp)) t
  simp only [relativeRefinementProgram, forallQueries_bind, forallQueries_lift]
  exact ⟨hQ, hdim, fun v hv ↦ isIntervalOpenMPS_of_mem_eval_relativeRefinementLoop _ _ _ _ _ hv⟩

/-- Cost of the refinement for every oracle. -/
theorem matMulCost_relativeRefinementProgram_eq (M : ℕ → ℕ)
    (o : {ι : Type} → ALVVQuery L q ι → ι) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (B : ℕ) (xi : ℕ → ℝ) (t : ℕ)
    (z : Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) :
    FreeM.cost o (ALVVQuery.matMulCost M) (relativeRefinementProgram Φ h0 B xi t z) =
      t * (applyAffineFilterCost L q (q ^ 2) 1 B + collectiveTrimMatMulCost M L q 1 (q ^ 2 * B)) +
        ritzExtractMatMulCost M L q 1 B := by
  have hloop (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
      FreeM.cost o (ALVVQuery.matMulCost M)
        (relativeRefinementLoop (detectabilityMatrix Φ h0) B xi S₀ t) =
      t * (applyAffineFilterCost L q (q ^ 2) 1 B +
        collectiveTrimMatMulCost M L q 1 (q ^ 2 * B)) := by
    induction t with
    | zero => simp [relativeRefinementLoop]
    | succ t ih =>
      simp only [relativeRefinementLoop, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, ih,
        ALVVQuery.matMulCost, Nat.sub_zero, add_zero]
      exact (Nat.add_one_mul t _).symm
  simp only [relativeRefinementProgram, FreeM.cost_bind, FreeM.cost_lift, hloop,
    ALVVQuery.matMulCost]

/-- **Correctness of the refinement of one vector.** Let `Γ` be the unique ground vector of a
frustration-free chain with gap `γ`, and let `Uref` be a space of open-boundary matrix product
states of bond `D = relRefinementReferenceBond K L q γ δ` that is `c² κ δ`-close to its line. For
every unit vector `z` of bond at most `B₀` and overlap at least `7 / 8` with `Γ`, the program
returns a unit vector of bond at most `relRefinementBond K L q B₀ γ δ` and of overlap at least `1 -
δ` with `Γ`, for every valid oracle. The analogue of the last step in the proof of ALVV,
arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855, with a trimming error relative to the
distance from `Γ`. -/
theorem relativeRefinementProgram_spec
    {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ1 : ‖Γ‖ = 1)
    (hΓ : Φ.hamiltonian *ᵥ Γ.ofLp = 0)
    (huniq : ∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) {K : ℝ}
    (hDref : 1 ≤ relRefinementReferenceBond K L q γ δ)
    {Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    (hUG : Submodule.IsCloseTo (relRefinementConst γ ^ 2 * (4 / (4 + γ) * δ)) Uref (ℂ ∙ Γ))
    (hU : ∀ y ∈ Uref, IsOpenMPS L q (relRefinementReferenceBond K L q γ δ) (fun z ↦ y z))
    {B₀ : ℕ} {z : Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)} (hz1 : ‖z 0‖ = 1)
    (hzB : IsOpenMPS L q B₀ (fun x ↦ z 0 x)) (hzΓ : 7 / 8 ≤ ‖⟪z 0, Γ⟫_ℂ‖) :
    let w := FreeM.eval o (relativeRefinementProgram Φ h0 (relRefinementBond K L q B₀ γ δ)
      (relRefinementRadius K L q γ δ) (relRefinementRounds γ δ) z) 0
    ‖w‖ = 1 ∧ IsOpenMPS L q (relRefinementBond K L q B₀ γ δ) (fun x ↦ w x) ∧
      1 - δ ≤ ‖⟪w, Γ⟫_ℂ‖ := by
  intro w
  obtain ⟨hc, hc64, hκ, hκ1, hratio, hR0, hRT⟩ := relRefinement_parameter_bounds hγ hδ hδ1
  obtain ⟨hfix, hinner, hcontr⟩ := detectabilityMatrix_contraction Φ h0 h1 hγ hΓ huniq hgap
  set c := relRefinementConst γ
  set κ := 4 / (4 + γ)
  set Dref := relRefinementReferenceBond K L q γ δ
  set B := relRefinementBond K L q B₀ γ δ
  set ξ := relRefinementRadius K L q γ δ
  set S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)) :=
    ℂ ∙ (fullIntervalEquiv L q).symm (z 0)
  have hDpos : (0 : ℝ) < Dref := by exact_mod_cast hDref
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hDL : 0 < (Dref : ℝ) * ((L : ℝ) + 1) := mul_pos hDpos hLpos
  have hN0 : 0 ≤ (Dref : ℝ) * (2 * ((L : ℝ) + 1) / c ^ 2) := by positivity
  have hBle : (Dref : ℝ) + (Dref : ℝ) * (2 * ((L : ℝ) + 1) / c ^ 2) ≤ B := by
    calc _ = (Dref : ℝ) * (1 + 2 * ((L : ℝ) + 1) / c ^ 2) := by ring
      _ ≤ ⌈(Dref : ℝ) * (1 + 2 * ((L : ℝ) + 1) / c ^ 2)⌉₊ := Nat.le_ceil _
      _ ≤ B := Nat.cast_le.mpr (le_max_right B₀ _)
  -- the reference vector
  set tn := Uref.starProjection Γ
  have htnorm : ‖Γ - tn‖ ≤ c * √(κ * δ) := by
    have h2 := Submodule.isCloseTo_iff.mp hUG Γ (Submodule.mem_span_singleton_self Γ)
    have h3 := Submodule.norm_sq_eq_add_norm_sq_starProjection Γ Uref
    rw [hΓ1, one_pow, mul_one] at h2
    rw [hΓ1, one_pow] at h3
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), show Γ - tn = Urefᗮ.starProjection Γ by
      rw [Submodule.starProjection_orthogonal_val]]
    linarith only [h2, h3]
  have ht : ‖(fullIntervalEquiv L q).symm Γ - (fullIntervalEquiv L q).symm tn‖ ≤
      c * √(κ * δ) := by rwa [← map_sub, LinearIsometryEquiv.norm_map]
  have htr : ∀ j < L - 1, schmidtRank (WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q)
      (intervalTrimCut L 0 L j) ((fullIntervalEquiv L q).symm tn))) ≤ Dref := by
    intro j hj
    have h2 := (isOpenMPS_iff_internal_cutMatrix_rank_le tn).mp
      (hU tn (Uref.starProjection_apply_mem Γ)) (j + 1) (by omega) (by omega)
    have h3 := rank_cutMatrix_fullIntervalRead ((fullIntervalEquiv L q).symm tn) (j + 1)
      (Nat.succ_pos j)
    rw [← fullIntervalEquiv_apply, LinearIsometryEquiv.apply_symm_apply] at h3
    exact h3 ▸ h2
  -- the invariant of the loop
  have hinv : ∀ t, IsLineWithExcitationRatio Γ (relRefinementRatio γ δ t)
      (FreeM.eval o (relativeRefinementLoop (detectabilityMatrix Φ h0) B ξ S₀ t)) := by
    intro t
    induction t with
    | zero =>
      have hself : restrictToBond B S₀ = S₀ := by
        refine restrictToBond_eq_self fun v hv ↦ ?_
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [isIntervalOpenMPS_fullInterval_iff, ← fullIntervalEquiv_apply, map_smul,
          LinearIsometryEquiv.apply_symm_apply]
        exact (hzB.smul a).mono (le_max_left _ _)
      change IsLineWithExcitationRatio Γ _ (restrictToBond B S₀)
      rw [hself]
      have hz0 : (fullIntervalEquiv L q).symm (z 0) ≠ 0 := by
        intro h
        rw [LinearIsometryEquiv.map_eq_zero_iff] at h
        rw [h, norm_zero] at hz1; exact zero_ne_one hz1
      refine IsLineWithExcitationRatio.mono ⟨finrank_span_singleton hz0, z 0,
        ⟨_, Submodule.mem_span_singleton_self _, (fullIntervalEquiv L q).apply_symm_apply _⟩,
        ?_, ?_⟩ hR0
      · rw [norm_inner_symm]; linarith only [hzΓ]
      · rw [norm_inner_symm, hz1]
        nlinarith only [pow_le_pow_left₀ (by norm_num) hzΓ 2]
    | succ t ih =>
      obtain ⟨hδR, hR1, hstep⟩ := hratio t
      set St := FreeM.eval o (relativeRefinementLoop (detectabilityMatrix Φ h0) B ξ S₀ t)
      have hR : 0 ≤ relRefinementRatio γ δ t := hδ.le.trans hδR
      set σ := √(κ * relRefinementRatio γ δ t)
      have hσ2 : σ ^ 2 = κ * relRefinementRatio γ δ t := Real.sq_sqrt (by positivity)
      have hσpos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hκ (hδ.trans_le hδR))
      have hξt : ξ t = c * σ / √((Dref : ℝ) * ((L : ℝ) + 1)) := rfl
      have hξpos : 0 < ξ t := by rw [hξt]; positivity
      have hmain := ih.fullIntervalFilterTrimStep (r := Dref) (B := B)
        (N := (Dref : ℝ) * (2 * ((L : ℝ) + 1) / c ^ 2)) (ξ := ξ t) (σ := σ) (c := c)
        hΓ1 hfix hinner hcontr hκ.le hσpos.le
        (Real.sqrt_le_one.mpr ((mul_le_of_le_one_left hR hκ1).trans hR1)) hξpos hc.le hc64 ht htr
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hδR hκ.le)) hc.le)
        (by
          have h2 : √(((L - 1 : ℕ) : ℝ) * Dref) ≤ √((Dref : ℝ) * ((L : ℝ) + 1)) := by
            rw [mul_comm]
            refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hDpos.le)
            exact_mod_cast (by omega : L - 1 ≤ L + 1)
          refine (mul_le_mul_of_nonneg_left h2 hξpos.le).trans_eq ?_
          rw [hξt, div_mul_cancel₀ _ (by positivity)])
        (by
          refine le_of_eq ?_
          rw [hξt, div_pow, mul_pow, Real.sq_sqrt hDL.le]
          field_simp)
        hBle hσ2.ge
      obtain ⟨hline, hspan⟩ := hmain
      have heval : FreeM.eval o (relativeRefinementLoop (detectabilityMatrix Φ h0) B ξ S₀
          (t + 1)) = restrictToBond B (fullIntervalFilterTrimStep L q
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (detectabilityMatrix Φ h0)) (ξ t) St) := by
        simp only [relativeRefinementLoop, FreeM.eval_bind, FreeM.eval_lift, ho.applyAffineFilter,
          ho.collectiveTrim]; rfl
      rw [heval, restrictToBond_eq_self]
      · exact hline.mono (by rw [hσ2]; exact hstep)
      · intro v hv
        have hBpos : (0 : ℝ) < B := by linarith only [hBle, hN0, hDpos]
        have h2 := isIntervalOpenMPS_of_isIntervalSpanWithRankBound (by positivity)
          (Nat.zero_le L) le_rfl hspan hv
        rwa [div_pow, one_pow, Real.sq_sqrt hBpos.le, Nat.cast_one, one_div_one_div,
          Nat.ceil_natCast, one_mul] at h2
  set R := FreeM.eval o (relativeRefinementLoop (detectabilityMatrix Φ h0) B ξ S₀
    (relRefinementRounds γ δ))
  have hR := (hinv (relRefinementRounds γ δ)).mono hRT
  have hdim : Module.finrank ℂ (nativeFullIntervalSpace L q R) = 1 := by
    rw [← hR.1]; exact LinearEquiv.finrank_map_eq (fullIntervalEquiv L q).toLinearEquiv R
  obtain ⟨horth, hmem⟩ := ho.ritzExtract 1 B 1 (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    Matrix.isHermitian_one R hdim.ge
  have hw : w = o (ALVVQuery.ritzExtract 1 B 1 (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      Matrix.isHermitian_one R) 0 := by
    dsimp only [w, relativeRefinementProgram]
    rw [FreeM.eval_bind, FreeM.eval_lift]
  have hw1 : ‖w‖ = 1 := by rw [hw]; exact horth.1 0
  have hwR : w ∈ nativeFullIntervalSpace L q R := by
    rw [hw]; exact Submodule.ritzSubspace_le _ _ _ (hmem 0)
  refine ⟨hw1, ?_, hR.one_sub_le_norm_inner hΓ1 hδ.le hwR hw1⟩
  obtain ⟨v, hv, hvw⟩ := hwR
  have hvB := isIntervalOpenMPS_of_mem_eval_relativeRefinementLoop _ _ _ _ _ hv
  rw [isIntervalOpenMPS_fullInterval_iff] at hvB
  rw [← hvw]
  exact hvB

end Program

end TNLean.MPS.AreaLaw.ALVV
