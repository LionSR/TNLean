/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.FiniteBoundarySelection
public import QICLean.Channel.Choi.TraceNormNet
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantRankCut
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.BoundaryNet
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.BoundaryNetPolynomial
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ViableLeadingBounds
import QICLean.ManyBody.Hamiltonian.Chain.RangeOne
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# The size-trimming selection, chosen before the ground state

For each actual bond dimension, minimize the left energy over the chosen boundary net.
The union of the resulting columns has polynomial cardinality and is viable whenever
the original family is viable, with the choice fixed before the ground state.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, equation `eq:conv`,
lines 472–478, Lemmas `l:leading` and `l:within`, lines 493–515, and Claim `c:2`,
lines 520–527.

**Scope restriction (physical viability applications):** The size-trimming viability
conclusions for physical chains assume `0 < L` and `2 ≤ q`, as recorded in
`docs/paper-gaps/lvv13_nontrivial_chain.tex`, and use the library's
uniform cut bound rather than the sharper AKLV dependence; see
`docs/paper-gaps/lvv13_constant_bond.tex`. Taking the union over actual bond dimensions
avoids extending a bond isometry beyond the dimension of the right physical space.
The boundary nets use the corrected matrix-space exponent recorded in
https://sirui-lu.com/QICLean/paper-gaps/lvv13_trace_norm_net.pdf.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace ChainInteraction ChainSupport interval interval_mono)

namespace TNLean.MPS.AreaLaw

/-- **The size-trimming selection of a net and a solver.** For every bond dimension `m ≤ D`,
take the boundary set `net m` and at each of its feasible points the left columns of the
leading vector `sol m X`. The selection depends only on the Hamiltonian, the gap parameter,
the family `S`, the nets and the solver; no ground pair enters. LVV13, `algo53.tex`,
equation `eq:conv`, lines 472–478, and Claim `c:2`, lines 520–527. -/
noncomputable def _root_.ManyBody.ChainInteraction.sizeTrimmingSelectionWith {L q k : ℕ}
    (_h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k))
    (net : (m : ℕ) → Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ))
    (sol : (m : ℕ) → Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) :
    Finset (LeftBlockVector L q k) :=
  haveI : NeZero q := ⟨Nat.ne_of_gt (lt_of_lt_of_le two_pos hq)⟩
  let c : ℝ := (Δ / 169) ^ 2
  let D := constantCutBond q 1 1 Δ c
  open Classical in Finset.univ.biUnion fun m : Fin (D + 1) ↦
    boundaryFamily (S : Set (LeftBlockVector L q k)) m.val (c / (2 * L)) (net m.val) (sol m.val)

/-- **The size-trimming selection.** For every bond dimension `m ≤ D`, take the chosen
trace-norm net of radius `c / (2L)` on the boundary space of the bond, and at each of its
feasible points the left columns of the leading vector of a chosen density of least left
energy supported on `span S`. The selection depends only on the Hamiltonian, the gap
parameter and the family `S`; no ground pair enters. LVV13, `algo53.tex`, equation
`eq:conv`, lines 472–478, and Claim `c:2`, lines 520–527, using all actual bond dimensions
up to the uniform cut bound. -/
noncomputable def _root_.ManyBody.ChainInteraction.sizeTrimmingSelection {L q k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k)) :
    Finset (LeftBlockVector L q k) :=
  haveI : NeZero q := ⟨by omega⟩
  h.sizeTrimmingSelectionWith hq Δ S
    (fun m ↦ traceNormNet (CutSite L q k × Fin m) ((Δ / 169) ^ 2 / (2 * L)))
    (fun m ↦ boundaryLeadingVector (S : Set (LeftBlockVector L q k))
      (leftCutOperator k (h.partialHamiltonian
        (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k)))
      m ((Δ / 169) ^ 2 / (2 * L)))

/-- The nets are admissible when each covers the boundary densities within `c / (2L)`
and has at most `K` points up to the uniform cut bound. -/
def _root_.ManyBody.ChainInteraction.IsAdmissibleNet {L q k : ℕ}
    (_h : ChainInteraction L q 1) (Δ : ℝ)
    (net : (m : ℕ) → Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)) :
    Prop :=
  let c : ℝ := (Δ / 169) ^ 2
  let D := constantCutBond q 1 1 Δ c
  ∀ m ≤ D, ∀ Y : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ,
    traceNorm Y ≤ 1 → ∃ X ∈ net m, traceNorm (Y - X) ≤ c / (2 * L)

/-- The solver is admissible when at every bond dimension it returns admissible leading
vectors for the left part of the Hamiltonian at tolerance `c / (2L)`. -/
def _root_.ManyBody.ChainInteraction.IsAdmissibleSolver {L q k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q)
    (Δ : ℝ) (S : Finset (LeftBlockVector L q k))
    (sol : (m : ℕ) → Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) : Prop :=
  haveI : NeZero q := ⟨Nat.ne_of_gt (lt_of_lt_of_le two_pos hq)⟩
  ∀ m, IsAdmissibleLeadingVector (S : Set (LeftBlockVector L q k))
    (leftCutOperator k (h.partialHamiltonian
      (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k)))
    m ((Δ / 169) ^ 2 / (2 * L)) (sol m)

/-- The selection of an admissible solver lies in the span of the input family.
LVV13, `algo53.tex`, Claim `c:2`, line 526. -/
theorem _root_.ManyBody.ChainInteraction.sizeTrimmingSelectionWith_subset_span {L q k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k))
    (net : (m : ℕ) → Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ))
    {sol : (m : ℕ) → Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)}
    (hsol : h.IsAdmissibleSolver hq Δ S sol) :
    (h.sizeTrimmingSelectionWith hq Δ S net sol : Set (LeftBlockVector L q k)) ⊆
      Submodule.span ℂ (S : Set (LeftBlockVector L q k)) := by
  classical
  intro v hv
  simp only [ManyBody.ChainInteraction.sizeTrimmingSelectionWith, Finset.mem_coe,
      Finset.mem_biUnion,
    Finset.mem_univ, true_and] at hv
  obtain ⟨m, hm⟩ := hv
  exact boundaryFamily_subset_span _ _ _ _ _ (hsol m.val) hm

/-- The selection lies in the span of the input family.
LVV13, `algo53.tex`, Claim `c:2`, line 526. -/
theorem _root_.ManyBody.ChainInteraction.sizeTrimmingSelection_subset_span {L q k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k)) :
    (h.sizeTrimmingSelection hq Δ S : Set (LeftBlockVector L q k)) ⊆
      Submodule.span ℂ (S : Set (LeftBlockVector L q k)) :=
  h.sizeTrimmingSelectionWith_subset_span hq Δ S _ fun m ↦
    isAdmissibleLeadingVector_boundaryLeadingVector _ _ m _

/-- Every retained column has norm at most one, since it is a column of a unit leading
vector. This bound depends on no ground pair or viability assumption.
LVV13, `algo53.tex`, column extraction, lines 477–478. -/
theorem _root_.ManyBody.ChainInteraction.norm_le_one_of_mem_sizeTrimmingSelection {L q k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ)
    (S : Finset (LeftBlockVector L q k)) {v : LeftBlockVector L q k}
    (hv : v ∈ h.sizeTrimmingSelection hq Δ S) : ‖v‖ ≤ 1 := by
  classical
  let : NeZero q := ⟨by omega⟩
  simp only [ManyBody.ChainInteraction.sizeTrimmingSelection,
      ManyBody.ChainInteraction.sizeTrimmingSelectionWith,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
  obtain ⟨m, hm⟩ := hv
  exact norm_le_one_of_mem_boundaryMinimizerFamily
    (S : Set (LeftBlockVector L q k))
    (leftCutOperator k (h.partialHamiltonian
      (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k))) _ _ _ hm

/-- The selection of nets with at most `K` points each has at most `(D + 1) D K` members.
LVV13, `algo53.tex`, Claim `c:2`, lines 520–527. -/
theorem _root_.ManyBody.ChainInteraction.card_sizeTrimmingSelectionWith_le {L q k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k))
    {net : (m : ℕ) → Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)}
    (sol : (m : ℕ) → Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) {K : ℕ}
    (hnet : ∀ m ≤ constantCutBond q 1 1 Δ ((Δ / 169) ^ 2), (net m).card ≤ K) :
    (h.sizeTrimmingSelectionWith hq Δ S net sol).card ≤
      (constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) + 1) * constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) *
        K := by
  classical
  set D := constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) with hD
  have hm (m : Fin (D + 1)) : (boundaryFamily (S : Set (LeftBlockVector L q k)) m.val
      ((Δ / 169) ^ 2 / (2 * L)) (net m.val) (sol m.val)).card ≤ D * K :=
    (card_boundaryFamily_le _ _ _ _ _).trans
      (Nat.mul_le_mul (Nat.le_of_lt_succ m.isLt) (hnet m.val (Nat.le_of_lt_succ m.isLt)))
  simpa only [ManyBody.ChainInteraction.sizeTrimmingSelectionWith, Finset.card_univ,
      Fintype.card_fin,
    Nat.mul_assoc] using Finset.card_biUnion_le_card_mul Finset.univ _ (D * K) fun m _ ↦ hm m

/-- The selection has at most `(D + 1) * D * K` members, with `K` the net bound.
LVV13, `algo53.tex`, Claim `c:2`, lines 520–527. -/
theorem _root_.ManyBody.ChainInteraction.card_sizeTrimmingSelection_le {L q k : ℕ}
    (h : ChainInteraction L q 1) (hL : 0 < L) (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (LeftBlockVector L q k)) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let K : ℕ := (2 * ⌈((q * D : ℕ) : ℝ) ^ 2 / (c / (2 * L))⌉₊ + 1) ^
      (2 * (q * D) ^ 2)
    (h.sizeTrimmingSelection hq Δ S).card ≤ (D + 1) * D * K := by
  intro c D K
  let : NeZero q := ⟨by omega⟩
  have hc : 0 < c := sq_pos_of_pos (div_pos hΔ (by norm_num))
  have hη : 0 < c / (2 * L) :=
    div_pos hc (mul_pos (by norm_num) (by exact_mod_cast hL))
  exact h.card_sizeTrimmingSelectionWith_le hq Δ S _ fun m hm ↦
    card_boundary_traceNormNet_le (by omega) hη hm

/-- The selection of nets with the standard point bound has explicit polynomial cardinality
in the chain length, with coefficient and degree independent of that length. LVV13,
`algo53.tex`, Claim `c:2`, lines 520–527. -/
theorem _root_.ManyBody.ChainInteraction.card_sizeTrimmingSelectionWith_le_polynomial {L q k : ℕ}
    (h : ChainInteraction L q 1) (hL : 0 < L) (hq : 2 ≤ q) {Δ : ℝ}
    (S : Finset (LeftBlockVector L q k))
    {net : (m : ℕ) → Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)}
    (sol : (m : ℕ) → Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m))
    (hnet : ∀ m ≤ constantCutBond q 1 1 Δ ((Δ / 169) ^ 2), (net m).card ≤
      (2 * ⌈((q * constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) : ℕ) : ℝ) ^ 2 /
        ((Δ / 169) ^ 2 / (2 * L))⌉₊ + 1) ^
        (2 * (q * constantCutBond q 1 1 Δ ((Δ / 169) ^ 2)) ^ 2)) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let p := 2 * (q * D) ^ 2
    let A := ⌈2 * ((q * D : ℕ) : ℝ) ^ 2 / c⌉₊
    let C := (D + 1) * D * (2 * A + 1) ^ p
    (h.sizeTrimmingSelectionWith hq Δ S net sol).card ≤ C * L ^ p := by
  intro c D p A C
  have hnet' := boundaryNet_card_bound_le_polynomial (q := q) (D := D) (c := c)
    (by omega : 1 ≤ L)
  simpa only [C, Nat.mul_assoc] using
    (h.card_sizeTrimmingSelectionWith_le hq Δ S sol hnet).trans
      (Nat.mul_le_mul_left ((D + 1) * D) hnet')

/-- The selection has explicit polynomial cardinality in the chain length, with coefficient
and degree independent of that length. LVV13, `algo53.tex`, Claim `c:2`, lines 520–527. -/
theorem _root_.ManyBody.ChainInteraction.card_sizeTrimmingSelection_le_polynomial {L q k : ℕ}
    (h : ChainInteraction L q 1) (hL : 0 < L) (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (LeftBlockVector L q k)) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let p := 2 * (q * D) ^ 2
    let A := ⌈2 * ((q * D : ℕ) : ℝ) ^ 2 / c⌉₊
    let C := (D + 1) * D * (2 * A + 1) ^ p
    (h.sizeTrimmingSelection hq Δ S).card ≤ C * L ^ p := by
  intro c D p A C
  let : NeZero q := ⟨by omega⟩
  have hc : 0 < c := sq_pos_of_pos (div_pos hΔ (by norm_num))
  have hη : 0 < c / (2 * L) :=
    div_pos hc (mul_pos (by norm_num) (by exact_mod_cast hL))
  exact h.card_sizeTrimmingSelectionWith_le_polynomial hL hq S _ fun m hm ↦
    card_boundary_traceNormNet_le (by omega) hη hm

/-- **Size trimming with any admissible nets and solver is chosen before the ground state.**
Whenever the input family is `c / L`-viable for a ground pair with gap at least `Δ`, the
selection is `1 / 12`-viable for it, with a witness given by an isometry `W` on a bond of
dimension `m ≤ D` and a unit vector `u` all of whose columns belong to the selection.
Library-bond version of LVV13, `algo53.tex`, Claim `c:2`, lines 520–527, for every solver
of the convex program returning optimal solutions. -/
theorem _root_.ManyBody.ChainInteraction.isViable_sizeTrimmingSelectionWith {L q k : ℕ}
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hpos : ∀ X, (h.term X).PosSemidef)
    (hL : 0 < L) (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (LeftBlockVector L q k))
    {net : (m : ℕ) → Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)}
    (hnet : h.IsAdmissibleNet Δ net)
    {sol : (m : ℕ) → Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)}
    (hsol : h.IsAdmissibleSolver hq Δ S sol)
    (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    (hviable : IsViable Γ ((Δ / 169) ^ 2 / L) (S : Set (LeftBlockVector L q k))) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    IsViable Γ (1 / 12)
        (h.sizeTrimmingSelectionWith hq Δ S net sol : Set (LeftBlockVector L q k)) ∧
      ∃ (m : ℕ) (W : Matrix (CutRight L q k) (Fin m) ℂ)
        (u : EuclideanSpace ℂ
          ((ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 k)) × Fin m)),
        Wᴴ * W = 1 ∧ m ≤ D ∧ ‖u‖ = 1 ∧
        (∀ a, WithLp.toLp 2 (fun x ↦ u (x, a)) ∈
          h.sizeTrimmingSelectionWith hq Δ S net sol) ∧
        1 - 1 / 12 ≤ ‖⟪Γ, WithLp.toLp 2 (fun z ↦ rightApply W u
          (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 k) z))⟫_ℂ‖ := by
  classical
  intro c D
  let : NeZero q := ⟨by omega⟩
  let P := reindex
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (spanProjection (S : Set (LeftBlockVector L q k)))
  have hc : 0 < c := sq_pos_of_pos (div_pos hΔ (by norm_num))
  have hη : 0 < c / (2 * L) :=
    div_pos hc (mul_pos (by norm_num) (by exact_mod_cast hL))
  let HL := leftCutOperator k (h.partialHamiltonian
    (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k))
  let N := net
  let T := fun m : ℕ ↦ boundaryFamily (S : Set (LeftBlockVector L q k)) m (c / (2 * L)) (N m)
    (sol m)
  have hTtotal : h.sizeTrimmingSelectionWith hq Δ S net sol =
      Finset.univ.biUnion fun m : Fin (D + 1) ↦
      T m.val := rfl
  obtain ⟨_, m, W, x, -, -, -, -, hW, hmD, -, hxnorm, hxP, huniform⟩ :=
    h.exists_uniform_leading_bounds_of_isViable hh hhJ hpos hL hq hΔ
      (h.partialHamiltonian (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k))
      (h.partialHamiltonian (Finset.univ.filter fun X : ChainSupport L 1 ↦
        ¬ X.val ⊆ interval L 0 k))
      (h.partialHamiltonian_filter_add_filter_not fun X : ChainSupport L 1 ↦
        X.val ⊆ interval L 0 k).symm
      (h.partialHamiltonian_mem_supportedOperators (D := interval L 0 k) fun X hX ↦
        (Finset.mem_filter.mp hX).2)
      (h.isSupportedOn_partialHamiltonian_not_subset k)
      (h.norm_partialHamiltonian_not_subset_le hhJ k) hΩ hgap hspan hviable
  let ρx := vecMulVec x (star x)
  have hρxp : ρx.PosSemidef := posSemidef_vecMulVec_self_star x
  have hρxt : ρx.trace = 1 := by
    change (vecMulVec (WithLp.ofLp (WithLp.toLp 2 x))
      (star (WithLp.ofLp (WithLp.toLp 2 x)))).trace = 1
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hxnorm]
    norm_num
  have hρxP : (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρx = ρx := by
    dsimp only [ρx]
    rw [mul_vecMulVec, hxP]
  let e := Equiv.prodAssoc (CutLeft L q k) (CutSite L q k) (Fin m)
  have hYp : (partialTraceFirst ρx).PosSemidef :=
    (hρxp.submatrix e.symm).partialTraceLeft
  have hYt : (partialTraceFirst ρx).trace = 1 := by
    rw [partialTraceFirst, trace_partialTraceLeft]
    exact (e.symm.sum_comp (fun i ↦ ρx i i)).trans hρxt
  have hYnorm : traceNorm (partialTraceFirst ρx) = 1 := by
    rw [traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg _ hYp.nonneg, hYt]
    norm_num
  let i : Fin (D + 1) := ⟨m, Nat.lt_succ_of_le hmD⟩
  obtain ⟨X, hXN, hX⟩ := hnet m hmD (partialTraceFirst ρx) hYnorm.le
  have hXfeasible : (feasibleBoundaryDensities (S : Set (LeftBlockVector L q k)) m
      (c / (2 * L)) X).Nonempty := ⟨ρx, hρxp, hρxt, hρxP, hX⟩
  have hXmem : X ∈ feasibleBoundaryPoints (S : Set (LeftBlockVector L q k)) m (c / (2 * L))
      (N m) := mem_feasibleBoundaryPoints.mpr ⟨hXN, hXfeasible⟩
  obtain ⟨σ, μ, hσ, htr, hσP, hσX, hmin, hu, -, heig, -, hmax⟩ := hsol m X hXfeasible
  set u := sol m X with hu_def
  obtain ⟨_, _, hvnorm, _, _, hvΓ⟩ := huniform X hX σ hσ htr hσP hσX hmin u μ hu heig hmax
  have hsubset : (T m : Set (LeftBlockVector L q k)) ⊆
      (h.sizeTrimmingSelectionWith hq Δ S net sol : Set (LeftBlockVector L q k)) := by
    rw [hTtotal]
    exact fun z hz ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩
  have hviable' : IsViable Γ (1 / 12)
      (h.sizeTrimmingSelectionWith hq Δ S net sol : Set (LeftBlockVector L q k)) := by
    refine ⟨_, hvnorm, ?_, ?_⟩
    · rw [norm_inner_symm]
      exact hvΓ
    · rw [gluingLeftCoordinates_rightApply W u]
      have hvT := rightApply_mem_leftSupportSubmodule_leftColumns
        (feasibleBoundaryPoints (S : Set (LeftBlockVector L q k)) m (c / (2 * L)) (N m))
        (fun z ↦ gluingLeftCoordinates L q k m (sol m z))
        hXmem W
      exact mem_leftSupportSubmodule.mpr fun β ↦
        Submodule.span_mono hsubset ((mem_leftSupportSubmodule.mp hvT) β)
  refine ⟨hviable', m, W, gluingLeftCoordinates L q k m u, hW, hmD, ?_, ?_, ?_⟩
  · rw [(gluingLeftCoordinates L q k m).norm_map]
    exact hu
  · intro a
    apply hsubset
    unfold T boundaryFamily leftColumns
    exact Finset.mem_image.mpr ⟨(X, a), Finset.mem_product.mpr
      ⟨hXmem, Finset.mem_univ a⟩, rfl⟩
  · rw [← gluingLeftCoordinates_rightApply W u]
    exact hvΓ

/-- **Size trimming is chosen before the ground state.** Whenever the input family is
`c / L`-viable for a ground pair with gap at least `Δ`, the selection is `1 / 12`-viable
for it, with a witness given by an isometry `W` on a bond of dimension `m ≤ D` and a unit
vector `u` all of whose columns belong to the selection. Library-bond version of LVV13,
`algo53.tex`, Claim `c:2`, lines 520–527. -/
theorem _root_.ManyBody.ChainInteraction.isViable_sizeTrimmingSelection {L q k : ℕ}
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hpos : ∀ X, (h.term X).PosSemidef)
    (hL : 0 < L) (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ)
    (S : Finset (LeftBlockVector L q k)) (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    (hviable : IsViable Γ ((Δ / 169) ^ 2 / L) (S : Set (LeftBlockVector L q k))) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    IsViable Γ (1 / 12) (h.sizeTrimmingSelection hq Δ S : Set (LeftBlockVector L q k)) ∧
      ∃ (m : ℕ) (W : Matrix (CutRight L q k) (Fin m) ℂ)
        (u : EuclideanSpace ℂ
          ((ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 k)) × Fin m)),
        Wᴴ * W = 1 ∧ m ≤ D ∧ ‖u‖ = 1 ∧
        (∀ a, WithLp.toLp 2 (fun x ↦ u (x, a)) ∈ h.sizeTrimmingSelection hq Δ S) ∧
        1 - 1 / 12 ≤ ‖⟪Γ, WithLp.toLp 2 (fun z ↦ rightApply W u
          (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 k) z))⟫_ℂ‖ := by
  let : NeZero q := ⟨by omega⟩
  have hc : 0 < (Δ / 169) ^ 2 := sq_pos_of_pos (div_pos hΔ (by norm_num))
  have hη : 0 < (Δ / 169) ^ 2 / (2 * L) :=
    div_pos hc (mul_pos (by norm_num) (by exact_mod_cast hL))
  exact h.isViable_sizeTrimmingSelectionWith hh hhJ hpos hL hq hΔ S
    (fun _ _ Y hY ↦ exists_mem_traceNormNet hη Y hY)
    (fun m ↦ isAdmissibleLeadingVector_boundaryLeadingVector _ _ m _) E₀ Γ hΩ hgap hspan hviable

end TNLean.MPS.AreaLaw
