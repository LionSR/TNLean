/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeProgram

/-!
# Costs in terms of matrix multiplication and interval lengths

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, states the running time of the frustration-free
algorithm as `O(n^{1 + o(1)} M(n))`, where `M(n)` is the time to multiply two `n × n` matrices. The
cost function `ALVVQuery.queryCost` charges every query on an interval for the whole chain and uses
cubic matrix multiplication. The cost function of this module charges an interval query for the
length of its interval, and charges the contraction or the singular value decomposition of matrices
of size `b` by `M b`, for an arbitrary function `M`.

Charging lengths matters for the merge tree. The intervals at one depth of the balanced tree have
total length `L`, and the tree has at most `⌈log₂ L⌉` levels above its leaves. Hence a cost
proportional to the length at every node sums to `L ⌈log₂ L⌉` in place of `L²`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.ALVVQuery.matMulCost`: the cost function.
* `TNLean.MPS.AreaLaw.ALVV.matMulNodeCost`: cost per unit length of one merge.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.matMulCost_wordTrimMergeTreeProgram_le`: the cost of the merge tree.
* `TNLean.MPS.AreaLaw.ALVV.matMulCost_ldFilterTrimLoopProgram_eq`: the cost of the filter loop.

The convention under which declared costs stand for the running time is recorded in
`docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib
open scoped MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- Cost of sampling `s` vectors from a subspace of dimension `≤ d` and bond `≤ b` on an interval
of length `n`: the Gram matrix and its orthonormalization, then `s` linear combinations. -/
def sampleSubspaceMatMulCost (M : ℕ → ℕ) (n q d b s : ℕ) : ℕ :=
  1 + n * q * M b * d ^ 3 + s * n * q * b ^ 2 * d

/-- Cost of trimming a subspace of dimension `≤ d` and bond `≤ b` across the cuts of an interval of
length `n`, with one singular value decomposition of size `d b` for every cut. -/
def collectiveTrimMatMulCost (M : ℕ → ℕ) (n q d b : ℕ) : ℕ := 1 + n * q * M (d * b)

/-- Cost of compressing an operator of bond `≤ q⁴ + 1` on `L` sites to a subspace of dimension
`≤ d` and bond `≤ b`, and of diagonalizing the compression. -/
def ritzExtractMatMulCost (M : ℕ → ℕ) (L q d b : ℕ) : ℕ :=
  1 + L * q ^ 2 * (q ^ 4 + 1) ^ 2 * M b * d ^ 3

/-- **Cost of a query with interval lengths and matrix multiplication cost `M`.** Contractions and
decompositions of matrices of size `b` are charged `M b`; writing down the tensors of a sum or of
an operator image is charged their number of entries. ALVV, arXiv:1602.08828v2, Theorem
`t:unique`, lines 1829–1855. -/
def ALVVQuery.matMulCost (M : ℕ → ℕ) {L q : ℕ} : {ι : Type} → ALVVQuery L q ι → ℕ
  | _, .leafSpace _ _ _ _ width => leafSpaceCost q width
  | _, .generateMPOFamily p r _ _ _ _ _ _ _ Dmax Bop => generateMPOCost (r - p) q Dmax Bop
  | _, .generateFFMPOFamily p r _ _ _ _ _ _ Dmax Bop => generateMPOCost (r - p) q Dmax Bop
  | _, .mergeSubspaces p _ r _ _ _ d1 d2 b1 b2 _ _ => mergeSubspacesCost (r - p) q d1 d2 b1 b2
  | _, .sampleSubspace p r _ _ d b s _ _ => sampleSubspaceMatMulCost M (r - p) q d b s
  | _, .applyWordFamily p r _ _ Nmax Bop power d b _ _ _ =>
      applyWordFamilyCost (r - p) q Nmax Bop power d b
  | _, .collectiveTrim p r _ _ d b _ _ => collectiveTrimMatMulCost M (r - p) q d b
  | _, .applyAffineFilter Bop d b _ _ => applyAffineFilterCost L q Bop d b
  | _, .ritzExtract d b _ _ _ _ => ritzExtractMatMulCost M L q d b

/-- Every query costs at least one unit. -/
theorem ALVVQuery.one_le_matMulCost (M : ℕ → ℕ) {L q : ℕ} {ι : Type} (op : ALVVQuery L q ι) :
    1 ≤ op.matMulCost M := by
  cases op <;> simp only [ALVVQuery.matMulCost, leafSpaceCost, generateMPOCost, mergeSubspacesCost,
    sampleSubspaceMatMulCost, applyWordFamilyCost, collectiveTrimMatMulCost,
    applyAffineFilterCost, ritzExtractMatMulCost] <;> omega

/-- Cost per unit length of the five queries of one merge. -/
noncomputable def matMulNodeCost (M : ℕ → ℕ) (q width Dmax Bop power s count : ℕ) (xi : ℝ) : ℕ :=
  let Bnode := ldTreeNodeBond q width count xi
  let Bmerge := ldTreeMergeBond q width count xi
  let Bword := ldTreeWordImageBond q width Dmax Bop power s count xi
  mergeSubspacesCost 1 q count count Bnode Bnode +
  sampleSubspaceMatMulCost M 1 q (count * count) Bmerge s +
  generateMPOCost 1 q Dmax Bop +
  applyWordFamilyCost 1 q Dmax Bop power s Bmerge +
  collectiveTrimMatMulCost M 1 q count Bword

/-- **Cost of the merge tree.** A cost proportional to the interval length at every merge gives at
most `n (c + ⌈log₂ n⌉ N)` on an interval of length `n ≥ 1`, with `c` the cost of a leaf and `N` the
cost of a merge per unit length. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`. -/
theorem matMulCost_wordTrimMergeTreeProgram_le (M : ℕ → ℕ) {L q : ℕ}
    (o : {ι : Type} → ALVVQuery L q ι → ι)
    (width : ℕ) (hwidth : 1 ≤ width) (Dmax Bop power s count : ℕ) (xi : ℝ)
    (U : IntervalSamplingChoices L q) (genQuery : IntervalMPOGenQuery L q)
    (hgenCost : ∀ p r (hpr : p ≤ r) (hrL : r ≤ L),
      (genQuery p r hpr hrL).matMulCost M = generateMPOCost (r - p) q Dmax Bop)
    (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) :
    FreeM.cost o (ALVVQuery.matMulCost M) (genericMergeTreeProgram width hwidth
        (wordTrimNodeStep width Dmax Bop power s count xi U genQuery) p r hpr hrL) ≤
      max 1 (r - p) * (leafSpaceCost q width +
        Nat.clog 2 (r - p) * matMulNodeCost M q width Dmax Bop power s count xi) := by
  set c := leafSpaceCost q width
  set N := matMulNodeCost M q width Dmax Bop power s count xi
  set step := wordTrimNodeStep width Dmax Bop power s count xi U genQuery
  have hstep : ∀ p k r (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L) (hlong : width < r - p) S1 S2,
      FreeM.cost o (ALVVQuery.matMulCost M) (step p k r hpk hkr hrL hlong S1 S2) ≤
        (r - p) * N := by
    intro p k r hpk hkr hrL hlong S1 S2
    simp only [step, wordTrimNodeStep, FreeM.cost_bind, FreeM.cost_lift, hgenCost]
    dsimp only [ALVVQuery.matMulCost, N, matMulNodeCost, mergeSubspacesCost,
      sampleSubspaceMatMulCost, generateMPOCost, applyWordFamilyCost, collectiveTrimMatMulCost]
    obtain ⟨m, hm⟩ : ∃ m, r - p = m + 1 := ⟨r - p - 1, by omega⟩
    rw [hm]
    ring_nf
    omega
  suffices hstrong : ∀ n p r (hpr : p ≤ r) (hrL : r ≤ L), r - p = n →
      FreeM.cost o (ALVVQuery.matMulCost M)
          (genericMergeTreeProgram width hwidth step p r hpr hrL) ≤
        max 1 n * (c + Nat.clog 2 n * N) from hstrong (r - p) p r hpr hrL rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p r hpr hrL hlen
    rw [genericMergeTreeProgram]
    split_ifs with hshort
    · rw [FreeM.cost_lift]
      exact (Nat.le_add_right c _).trans (Nat.le_mul_of_pos_left _ (by omega))
    · have hpk : p ≤ p + (r - p) / 2 := by omega
      have hkr : p + (r - p) / 2 ≤ r := by omega
      have hn2 : 2 ≤ n := by omega
      have h1 := ih (n / 2) (by omega) p (p + (r - p) / 2) hpk (hkr.trans hrL) (by omega)
      have h2 := ih ((n + 1) / 2) (by omega) (p + (r - p) / 2) r hkr hrL (by omega)
      have hst := hstep p (p + (r - p) / 2) r hpk hkr hrL (by omega)
        (FreeM.eval o (genericMergeTreeProgram width hwidth step p (p + (r - p) / 2) hpk
          (hkr.trans hrL)))
        (FreeM.eval o (genericMergeTreeProgram width hwidth step (p + (r - p) / 2) r hkr hrL))
      have hclog : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 :=
        Nat.clog_of_two_le Nat.one_lt_two hn2
      have hmono : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      rw [max_eq_right (by omega : 1 ≤ n / 2)] at h1
      rw [max_eq_right (by omega : 1 ≤ (n + 1) / 2)] at h2
      rw [max_eq_right (by omega : 1 ≤ n), hclog, FreeM.cost_bind, FreeM.cost_bind]
      replace hst := hst.trans_eq (congrArg (· * N) hlen)
      have hsum : n = n / 2 + (n + 1) / 2 := by omega
      set e := Nat.clog 2 ((n + 1) / 2)
      calc _ ≤ n / 2 * (c + e * N) + ((n + 1) / 2 * (c + e * N) + n * N) :=
            Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _
              (Nat.add_le_add_left (Nat.mul_le_mul_right N hmono) c))) (Nat.add_le_add h2 hst)
        _ = (n / 2 + (n + 1) / 2) * (c + e * N) + n * N := by ring
        _ = n * (c + (e + 1) * N) := by rw [← hsum]; ring

/-- Cost of `τ` rounds of filtering and trimming on the whole chain. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
theorem matMulCost_ldFilterTrimLoopProgram_eq (M : ℕ → ℕ) {L q : ℕ}
    (o : {ι : Type} → ALVVQuery L q ι → ι) (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (count BrefIn : ℕ) (xiR : ℝ)
    (S₀ : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) (τ : ℕ) :
    FreeM.cost o (ALVVQuery.matMulCost M)
        (ldFilterTrimLoopProgram Kmat count BrefIn xiR S₀ τ) =
      τ * (applyAffineFilterCost L q (q ^ 2 + 2) count BrefIn +
        collectiveTrimMatMulCost M L q count ((q ^ 2 + 2) * BrefIn)) := by
  induction τ with
  | zero => simp [ldFilterTrimLoopProgram]
  | succ t ih =>
    simp only [ldFilterTrimLoopProgram, FreeM.cost_bind, FreeM.cost_lift, ih,
      ALVVQuery.matMulCost, Nat.sub_zero]
    exact (Nat.add_one_mul t _).symm

end TNLean.MPS.AreaLaw.ALVV
