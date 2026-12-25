/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.ManyBody.Sites.Support
public import TNLean.MPS.Operator.Periodic.TraceChainOperator
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import QICLean.Analysis.ClusterExpansion.Truncation

/-!
# Counterexample to the minimal physical-support selector of ALVV Theorem 5.6

In Arad, Landau, Vazirani, and Vidick (ALVV), arXiv:1602.08828v2, Section `sec:soft-truncation`,
Theorem `thm:cluster` (lines 1298–1302) defines the truncated cluster operator `M_r(H)` by keeping
words `w` whose operator `f(w) = (-β)^{|w|} / |w|! · h_{w_1} ⋯ h_{w_{|w|}}` acts nontrivially on a
subset of physical sites all of whose connected components in the chain have size less than `r`,
and claims that `M_r(H)` is a matrix product operator of bond dimension at most `r^2 q^r` (with
explicit tensor `eq:Atensor` in lines 2036–2118).

Whereas the interaction-label truncation `ClusterExpansion.truncatedExp` admits that explicit MPO
(see `ExplicitClusterMPO.lean`), the literal minimal physical-support selector is **false** for
every `q ≥ 2`, `r ≥ 2`, and `β > 0`: taking `n = 4 k` qudits with nearest-neighbour negated swap
interactions `h_i = -SWAP_{i, i+1}` (Hermitian, `‖h_i‖ ≤ 1`, supported on `{i, i+1}`), every word
evaluates to `(β^{|w|} / |w|!) U_{π(w)}` with strictly positive weight and minimal physical support
`{v | π(w) v ≠ v}`. Because adjacent transpositions generate `S_{4k}` and there is no cancellation,
every long-range matching `π_s = ∏_{j < s} (2j, 2k + 2j)` (`0 ≤ s ≤ k`) has minimal physical support
contained in the even sites (an independent set of the path graph, so every connected component has
size `1 < 2 ≤ r`) and strictly positive coefficient across the middle cut `2k | 2k`. Realigning
the middle cut produces a `(k + 1) × (k + 1)` invertible diagonal submatrix, so the operator
Schmidt rank is at least `k + 1`, refuting `r^2 q^r` and any `n`-independent MPO bond dimension.

See `docs/paper-gaps/alvv16_cluster_approximation.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.minimalPhysicalSupport`: the minimal physical support of a chain operator.
* `TNLean.MPS.AreaLaw.physicalSupportTruncatedExp`: the truncated cluster expansion under the
  minimal physical-support selector.
* `TNLean.MPS.AreaLaw.negSwapInteraction`: the nearest-neighbour negated swap Hamiltonian
  `h_i = -SWAP_{i, i+1}`.

## Main results

* `TNLean.MPS.AreaLaw.operatorSchmidtRank_physicalSupportTruncatedExp_ge`: for every `k : ℕ`,
  `q ≥ 2`, `r ≥ 2`, and `β > 0`, the middle-cut operator Schmidt rank of the minimal-support
  truncated expansion of `negSwapInteraction (4 * k) q` is at least `k + 1`.
* `TNLean.MPS.AreaLaw.not_exists_mpo_physicalSupportTruncatedExp_le`: no `n`-independent MPO bond
  dimension `D` (in particular not `r^2 q^r`) represents `physicalSupportTruncatedExp` on all
  chains.
-/

@[expose] public section

open Finset Matrix SimpleGraph ClusterExpansion
open scoped BigOperators Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-! ## Minimal physical support and physical-support cluster truncation -/

open Classical in
/-- The minimal physical support of an operator on `Fin n` qudits of local dimension `q`: the set
of sites `v` outside which the operator is not supported.
ALVV, arXiv:1602.08828v2, Section `sec:soft-truncation`, lines 1270–1302. -/
noncomputable def minimalPhysicalSupport {n q : ℕ}
    (M : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ ¬ ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) M ({v}ᶜ : Finset (Fin n))

/-- Every valid support region of `M` contains `minimalPhysicalSupport M`. -/
theorem minimalPhysicalSupport_subset_of_isSupportedOn {n q : ℕ}
    {M : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} {D : Finset (Fin n)}
    (hM : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) M D) :
    minimalPhysicalSupport M ⊆ D := by
  classical
  intro v hv
  by_contra hvD
  have hsub : D ⊆ ({v}ᶜ : Finset (Fin n)) := fun u hu ↦ by
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hvD hu
  exact (Finset.mem_filter.mp hv).2 (hM.mono hsub)

open Classical in
/-- The degree-`m` term of the truncated cluster expansion under the literal minimal
physical-support selector: words of length `m` whose product has all connected components of its
minimal physical support in `pathGraph n` of size strictly less than `r`.
ALVV, arXiv:1602.08828v2, lines 1270–1302. -/
noncomputable def physicalSupportTruncatedExpTerm {n q : ℕ} (r : ℕ)
    (h : Fin (n - 1) → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (β : ℝ) (m : ℕ) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  ((-β) ^ m / m.factorial : ℝ) •
    ∑ w : Fin m → Fin (n - 1),
      if NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
          (minimalPhysicalSupport ((List.ofFn fun j ↦ h (w j)).prod)) then
        (List.ofFn fun j ↦ h (w j)).prod
      else 0

/-- The truncated cluster operator `M_r^{phys}(H)` under the literal minimal physical-support
selector of ALVV, arXiv:1602.08828v2, Theorem `thm:cluster`, lines 1298–1302. -/
noncomputable def physicalSupportTruncatedExp {n q : ℕ} (r : ℕ)
    (h : Fin (n - 1) → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (β : ℝ) : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  ∑' m, physicalSupportTruncatedExpTerm r h β m

/-! ## Permutation operators and negated nearest-neighbour swaps -/

/-- The site-permutation unitary `U_π` acting on qudit configurations by `(U_π ψ)(σ) = ψ(σ ∘ π)`. -/
def permMatrix {n q : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  fun σ τ ↦ if τ = σ ∘ π then 1 else 0

private theorem permMatrix_one {n q : ℕ} :
    permMatrix (n := n) (q := q) 1 = 1 := by
  ext σ τ
  simp [permMatrix, Matrix.one_apply, eq_comm]

private theorem permMatrix_mul {n q : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    permMatrix (n := n) (q := q) π * permMatrix ρ = permMatrix (π * ρ) := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ π)]
  · simp [permMatrix, Function.comp_def]
    rfl
  · intro η _ hη
    simp [permMatrix, hη]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMatrix_conjTranspose {n q : ℕ} (π : Equiv.Perm (Fin n)) :
    (permMatrix (n := n) (q := q) π)ᴴ = permMatrix π⁻¹ := by
  ext σ τ
  have hiff : σ = τ ∘ π ↔ τ = σ ∘ ↑π⁻¹ := by
    constructor <;> rintro rfl <;> funext v <;> simp [Function.comp_def]
  simp [permMatrix, Matrix.conjTranspose_apply, hiff]

private theorem permMatrix_isSupportedOn_iff {n q : ℕ} (hq : 2 ≤ q)
    (π : Equiv.Perm (Fin n)) (D : Finset (Fin n)) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (permMatrix π) D ↔ ∀ v ∉ D, π v = v := by
  constructor
  · intro hS v hvD
    by_contra hne
    let σ : Fin n → Fin q := fun u ↦
      if u = π v then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let τ : Fin n → Fin q := σ ∘ π
    have hdiff : σ v ≠ τ v := by
      simp only [σ, τ, Function.comp_apply, ↓reduceIte, ite_eq_right (Ne.symm hne)]
      intro h01
      have hval := congrArg Fin.val h01
      dsimp at hval
      omega
    have h0 := hS.1 σ τ ⟨v, hvD, hdiff⟩
    simp [permMatrix, τ] at h0
  · intro hfix
    refine ⟨fun σ τ ⟨v, hvD, hne⟩ ↦ ?_, fun σ τ σ' τ' hσ hτ hστ hσ'τ' ↦ ?_⟩
    · simp only [permMatrix]
      refine ite_eq_right fun h ↦ hne ?_
      rw [h, Function.comp_apply, hfix v hvD]
    · have hclosed : ∀ v ∈ D, π v ∈ D := fun v hvD ↦ by
        by_contra hnot
        have h1 : π (π v) = π v := hfix (π v) hnot
        have h2 : π v = v := π.injective h1
        exact hnot (h2.symm ▸ hvD)
      have hiff : τ = σ ∘ π ↔ τ' = σ' ∘ π := by
        constructor <;> intro heq <;> funext v
        · simp only [Function.comp_apply]
          by_cases hv : v ∈ D
          · rw [← hτ v hv, ← hσ (π v) (hclosed v hv), heq, Function.comp_apply]
          · rw [hfix v hv, ← hσ'τ' v hv]
        · simp only [Function.comp_apply]
          by_cases hv : v ∈ D
          · rw [hτ v hv, hσ (π v) (hclosed v hv), heq, Function.comp_apply]
          · rw [hfix v hv, ← hστ v hv]
      simp [permMatrix, hiff]

private theorem minimalPhysicalSupport_permMatrix {n q : ℕ} (hq : 2 ≤ q)
    (π : Equiv.Perm (Fin n)) :
    minimalPhysicalSupport (q := q) (permMatrix π) = Finset.univ.filter fun v ↦ π v ≠ v := by
  classical
  ext v
  simp only [minimalPhysicalSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    permMatrix_isSupportedOn_iff hq]
  constructor
  · intro h heq
    exact h fun u hu ↦ by
      simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hu
      exact hu ▸ heq
  · intro hne hall
    exact hne (hall v (by simp))

private theorem minimalPhysicalSupport_smul {n q : ℕ} {c : ℂ} (hc : c ≠ 0)
    (M : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    minimalPhysicalSupport (c • M) = minimalPhysicalSupport M := by
  classical
  ext v
  simp only [minimalPhysicalSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (Submodule.smul_mem_iff
    (ManyBody.supportedOperators (fun _ ↦ Fin q) ({v}ᶜ : Finset (Fin n))).toSubalgebra.toSubmodule
    hc)

private theorem l2_opNorm_permMatrix_le_one {n q : ℕ} (π : Equiv.Perm (Fin n)) :
    ‖permMatrix (n := n) (q := q) π‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin n → Fin q)
  · exact (norm_of_subsingleton _).trans_le zero_le_one
  · refine (CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff.mpr ?_)).le
    rw [Matrix.star_eq_conjTranspose, permMatrix_conjTranspose, permMatrix_mul, mul_inv_cancel,
      permMatrix_one]

/-- Nearest-neighbour negated swap interactions `h_i = -SWAP_{i, i+1}` on `Fin n` qudits. -/
def negSwapInteraction (n q : ℕ) :
    Fin (n - 1) → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
  fun i ↦ -(permMatrix (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩))

/-- Each term of `negSwapInteraction` is Hermitian, has operator norm at most `1`, and is supported
on `{i, i + 1}`. -/
theorem negSwapInteraction_properties {n q : ℕ} (hq : 2 ≤ q) (i : Fin (n - 1)) :
    (negSwapInteraction n q i).IsHermitian ∧
    ‖negSwapInteraction n q i‖ ≤ 1 ∧
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (negSwapInteraction n q i)
      ({⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩} : Finset (Fin n)) := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · change (-(permMatrix (n := n) (q := q) (Equiv.swap a b)))ᴴ = _
    rw [Matrix.conjTranspose_neg, permMatrix_conjTranspose, Equiv.Perm.inv_def, Equiv.symm_swap]
    rfl
  · change ‖-(permMatrix (n := n) (q := q) (Equiv.swap a b))‖ ≤ 1
    rw [norm_neg]
    exact l2_opNorm_permMatrix_le_one _
  · exact (ManyBody.supportedOperators (fun _ ↦ Fin q)
      ({a, b} : Finset (Fin n))).toSubalgebra.toSubmodule.neg_mem
      ((permMatrix_isSupportedOn_iff hq _ _).mpr fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2)

/-! ## Adjacent-transposition generation of `S_n` -/

private def wordPerm {n m : ℕ} (w : Fin m → Fin (n - 1)) : Equiv.Perm (Fin n) :=
  (List.ofFn fun j ↦ Equiv.swap (⟨(w j).val, by omega⟩ : Fin n) ⟨(w j).val + 1, by omega⟩).prod

private theorem negSwap_wordProd {n q m : ℕ} (w : Fin m → Fin (n - 1)) :
    (List.ofFn fun j ↦ negSwapInteraction n q (w j)).prod =
      (-1 : ℂ) ^ m • permMatrix (wordPerm w) := by
  induction m with
  | zero =>
    simp [wordPerm, permMatrix_one]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih]
    conv_rhs => unfold wordPerm
    rw [List.ofFn_succ, List.prod_cons, ← permMatrix_mul, negSwapInteraction]
    change (-(permMatrix _)) * ((-1 : ℂ) ^ m • permMatrix (wordPerm (fun j ↦ w j.succ))) = _
    rw [Matrix.mul_smul, Matrix.neg_mul, smul_neg, ← neg_one_smul ℂ, smul_smul, ← pow_succ']
    rfl

/-- Adjacent transpositions generate the symmetric group, so every permutation comes from a word. -/
private theorem exists_wordPerm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ (m : ℕ) (w : Fin m → Fin (n - 1)), wordPerm w = π := by
  cases n with
  | zero => exact ⟨0, Fin.elim0, Subsingleton.elim _ _⟩
  | succ n =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure
      (Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top π)
    obtain ⟨w, rfl⟩ : l ∈ Set.range (List.map fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rwa [Set.range_list_map]
    refine ⟨w.length, w.get, ?_⟩
    conv_rhs => rw [← List.ofFn_get w, List.map_ofFn]
    rfl

/-! ## Long-range even-site matchings and middle-cut Schmidt rank lower bound -/

/-- The matching `∏_{j < s} (2j, 2k + 2j)` of even sites. -/
private def evenMatchPerm {k s : ℕ} (hs : s ≤ k) : Equiv.Perm (Fin (4 * k)) :=
  Function.Involutive.toPerm (fun v ↦
    if hL : v.val % 2 = 0 ∧ v.val < 2 * s then ⟨2 * k + v.val, by omega⟩
    else if hR : v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s then
      ⟨v.val - 2 * k, by omega⟩
    else v) fun v ↦ by
      by_cases hL : v.val % 2 = 0 ∧ v.val < 2 * s
      · have h1 : ¬2 * k + v.val < 2 * s := by omega
        have h2 : (2 * k + v.val) % 2 = 0 := by omega
        simp [hL, h1, h2]
      · by_cases hR : v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s
        · have h1 : (v.val - 2 * k) % 2 = 0 ∧ v.val - 2 * k < 2 * s := by omega
          have h2 : 2 * k + (v.val - 2 * k) = v.val := by omega
          simp only [dite_eq_right hL, dite_eq_left hR, dite_eq_left h1, h2]
        · simp only [dite_eq_right hL, dite_eq_right hR]

private theorem evenMatchPerm_apply {k s : ℕ} (hs : s ≤ k) (v : Fin (4 * k)) :
    evenMatchPerm hs v =
      if hL : v.val % 2 = 0 ∧ v.val < 2 * s then ⟨2 * k + v.val, by omega⟩
      else if hR : v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s then
        ⟨v.val - 2 * k, by omega⟩
      else v := rfl

private theorem noLargeCluster_even_subset {n r : ℕ} (hr : 2 ≤ r) {A : Finset (Fin n)}
    (heven : ∀ v ∈ A, v.val % 2 = 0) :
    NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card) A := by
  intro C hC hcard
  have htwo : 2 ≤ C.card := hr.trans hcard
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  obtain ⟨p⟩ := hC.2.1 ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ =>
    have huA : u ∈ A := hC.1 hu
    have hwA : w.val ∈ A := hC.1 w.property
    have heu := heven u huA
    have hew := heven w.val hwA
    have hadj' : (pathGraph n).Adj u w.val := hadj
    rw [pathGraph_adj] at hadj'
    omega

/-- Middle bipartition of `Fin (4 * k)` into left sites `{0, ..., 2k - 1}` and right sites
`{2k, ..., 4k - 1}`. -/
def middleCutConfigEquiv (k q : ℕ) :
    ((Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q)) ≃ (Fin (4 * k) → Fin q) where
  toFun p v := if hv : v.val < 2 * k then p.1 ⟨v.val, hv⟩ else p.2 ⟨v.val - 2 * k, by omega⟩
  invFun σ := (fun j ↦ σ ⟨j.val, by omega⟩, fun j ↦ σ ⟨2 * k + j.val, by omega⟩)
  left_inv := fun ⟨σL, σR⟩ ↦ by
    ext j
    · simp [j.isLt]
    · have h : ¬ 2 * k + j.val < 2 * k := by omega
      simp [h]
  right_inv σ := by
    funext v
    by_cases hv : v.val < 2 * k
    · simp [hv]
    · simp only [dite_eq_right hv]
      congr 1; ext; dsimp; omega

private theorem summable_physicalSupportTruncatedExpTerm {n q : ℕ} (r : ℕ)
    (h : Fin (n - 1) → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (hnorm : ∀ i, ‖h i‖ ≤ 1) (β : ℝ) :
    Summable (physicalSupportTruncatedExpTerm r h β) := by
  classical
  refine Summable.of_norm_bounded (g := fun m ↦ (|β| * ((n - 1 : ℕ) : ℝ)) ^ m / m.factorial)
    (Real.summable_pow_div_factorial _) fun m ↦ ?_
  have hprod (l : List (Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)) (hl : ∀ A ∈ l, ‖A‖ ≤ 1) :
      ‖l.prod‖ ≤ 1 := by
    induction l with
    | nil => simpa only [List.prod_nil, permMatrix_one] using
        l2_opNorm_permMatrix_le_one (n := n) (q := q) 1
    | cons A l ih =>
      rw [List.prod_cons]
      simpa only [one_mul] using norm_mul_le_of_le (hl A List.mem_cons_self)
        (ih fun B hB ↦ hl B (List.mem_cons_of_mem _ hB))
  have hsum := norm_sum_le_of_le (f := fun w : Fin m → Fin (n - 1) ↦
    if NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
        (minimalPhysicalSupport ((List.ofFn fun j ↦ h (w j)).prod)) then
      (List.ofFn fun j ↦ h (w j)).prod
    else 0) (n := fun _ ↦ (1 : ℝ)) Finset.univ fun w _ ↦ by
      split_ifs
      · exact hprod _ fun A hA ↦ by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
          exact hnorm (w j)
      · simp
  unfold physicalSupportTruncatedExpTerm
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast, mul_pow,
    mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (by simp : ∑ _w : Fin m → Fin (n - 1),
    (1 : ℝ) = _)) (by positivity)
  convert hsum

private theorem neg_div_fact_smul_neg_one_pow (β : ℝ) (m : ℕ) (z : ℂ) :
    (((-β) ^ m / (m.factorial : ℝ) : ℝ) • ((-1 : ℂ) ^ m • z)) =
      ((β ^ m / (m.factorial : ℝ) : ℝ) • z) := by
  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, ← mul_pow]
  ring

/-- There is no cancellation: an entry of the truncated expansion of the negated swaps is nonzero
exactly when some retained word permutes the row configuration to the column configuration. -/
private theorem physicalSupportTruncatedExp_negSwap_entry_ne_zero_iff
    {n q : ℕ} (hq : 2 ≤ q) (r : ℕ) {β : ℝ} (hβ : 0 < β) (σ τ : Fin n → Fin q) :
    physicalSupportTruncatedExp r (negSwapInteraction n q) β σ τ ≠ 0 ↔
      ∃ (m : ℕ) (w : Fin m → Fin (n - 1)), NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
        (minimalPhysicalSupport ((List.ofFn fun j ↦ negSwapInteraction n q (w j)).prod)) ∧
          τ = σ ∘ wordPerm w := by
  classical
  let W (m : ℕ) := Finset.univ.filter fun w : Fin m → Fin (n - 1) ↦
    NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
      (minimalPhysicalSupport ((List.ofFn fun j ↦ negSwapInteraction n q (w j)).prod)) ∧
        τ = σ ∘ wordPerm w
  have hterm (m : ℕ) : physicalSupportTruncatedExpTerm r (negSwapInteraction n q) β m σ τ =
      ((β ^ m / m.factorial * (W m).card : ℝ) : ℂ) := by
    simp only [physicalSupportTruncatedExpTerm, Matrix.smul_apply, Matrix.sum_apply,
      Finset.smul_sum, W, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
        (minimalPhysicalSupport ((List.ofFn fun j ↦ negSwapInteraction n q (w j)).prod))
    · simp only [hw, true_and, ↓reduceIte]
      rw [negSwap_wordProd, Matrix.smul_apply, neg_div_fact_smul_neg_one_pow, permMatrix]
      by_cases h : τ = σ ∘ wordPerm w <;> simp [h]
    · simp [hw]
  let ev : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M σ τ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply σ τ }
  have hsum : HasSum (fun m ↦ physicalSupportTruncatedExpTerm r (negSwapInteraction n q) β m σ τ)
      (physicalSupportTruncatedExp r (negSwapInteraction n q) β σ τ) :=
    ev.hasSum (summable_physicalSupportTruncatedExpTerm r (negSwapInteraction n q)
      (fun i ↦ (negSwapInteraction_properties hq i).2.1) β).hasSum
  simp only [hterm] at hsum
  have hre := Complex.hasSum_re hsum
  have hz : physicalSupportTruncatedExp r (negSwapInteraction n q) β σ τ = 0 ↔
      ∀ m, (W m).card = 0 := by
    refine ⟨fun h m ↦ ?_, fun h ↦ hsum.unique (by simp [h, hasSum_zero])⟩
    rw [h] at hre
    have h0 := congrFun ((hasSum_zero_iff_of_nonneg fun m ↦ by
      rw [Complex.ofReal_re]; positivity).mp hre) m
    rw [Complex.ofReal_re, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h0
    exact h0.resolve_left (by positivity)
  rw [Ne, hz]
  simp [W, Finset.filter_eq_empty_iff]

/-- **Counterexample to the minimal physical-support selector of ALVV Theorem 5.6:** for every
`k : ℕ`, `q ≥ 2`, `r ≥ 2`, and `β > 0`, the nearest-neighbour negated swap Hamiltonian
`negSwapInteraction (4 * k) q` has middle-cut operator Schmidt rank at least `k + 1` under the
minimal physical-support cluster truncation `M_r^{phys}(H)`.
ALVV, arXiv:1602.08828v2, Theorem `thm:cluster`, lines 1298–1302;
see `docs/paper-gaps/alvv16_cluster_approximation.tex`. -/
theorem operatorSchmidtRank_physicalSupportTruncatedExp_ge
    {k q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) {β : ℝ} (hβ : 0 < β) :
    k + 1 ≤ Matrix.operatorSchmidtRank
      ((physicalSupportTruncatedExp r (negSwapInteraction (4 * k) q) β).reindex
        (middleCutConfigEquiv k q).symm (middleCutConfigEquiv k q).symm) := by
  let σL : Fin (k + 1) → (Fin (2 * k) → Fin q) := fun s j ↦
    if j.val % 2 = 0 ∧ j.val < 2 * s.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let zeroC : Fin (2 * k) → Fin q := fun _ ↦ ⟨0, by omega⟩
  let σ (s : Fin (k + 1)) := middleCutConfigEquiv k q (σL s, zeroC)
  let τ (s : Fin (k + 1)) := middleCutConfigEquiv k q (zeroC, σL s)
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun s t ↦
    physicalSupportTruncatedExp r (negSwapInteraction (4 * k) q) β (σ s) (τ t)
  have hmatch (s : Fin (k + 1)) : τ s = σ s ∘ evenMatchPerm (Nat.le_of_lt_succ s.isLt) := by
    have hs := s.isLt
    funext v
    rw [Function.comp_apply, evenMatchPerm_apply]
    simp only [σ, τ, middleCutConfigEquiv, Equiv.coe_fn_mk, σL, zeroC]
    split_ifs <;> (try dsimp only at *) <;> exfalso <;> omega
  -- the number of ones is invariant under permutations of the sites
  let ones (η : Fin (4 * k) → Fin q) := Finset.univ.filter fun v ↦ η v = ⟨1, by omega⟩
  have hones (η : Fin (4 * k) → Fin q) (π : Equiv.Perm (Fin (4 * k))) :
      (ones (η ∘ π)).card = (ones η).card :=
    Finset.card_equiv π fun v ↦ by simp [ones]
  have hcard (s : Fin (k + 1)) : (ones (σ s)).card = s.val := by
    have hs := s.isLt
    rw [← Finset.card_range s.val]
    refine Finset.card_bij' (fun v _ ↦ v.val / 2) (fun j hj ↦ ⟨2 * j, by
      have := Finset.mem_range.mp hj; omega⟩) ?_ ?_ ?_ ?_
    all_goals simp only [ones, σ, σL, zeroC, middleCutConfigEquiv, Equiv.coe_fn_mk,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, Fin.ext_iff]
    · intro v hv
      split_ifs at hv
      dsimp only at *
      omega
    · intro v hv
      split_ifs <;> (try dsimp only at *) <;> omega
    · intro v hv
      split_ifs at hv
      dsimp only at *
      omega
    · intro v _
      omega
  have hSdiag : S = Matrix.diagonal fun s ↦ S s s := by
    ext s t
    by_cases hst : s = t
    · rw [hst, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hst]
      by_contra hne
      obtain ⟨m, w, -, hw⟩ :=
        (physicalSupportTruncatedExp_negSwap_entry_ne_zero_iff hq r hβ _ _).mp hne
      refine hst (Fin.ext ?_)
      rw [← hcard s, ← hcard t, ← hones (σ s) (wordPerm w), ← hw, hmatch t, hones]
  have hSne (s : Fin (k + 1)) : S s s ≠ 0 := by
    obtain ⟨m, w, hw⟩ := exists_wordPerm_eq (evenMatchPerm (Nat.le_of_lt_succ s.isLt))
    refine (physicalSupportTruncatedExp_negSwap_entry_ne_zero_iff hq r hβ _ _).mpr
      ⟨m, w, ?_, by rw [hw, hmatch]⟩
    rw [negSwap_wordProd, minimalPhysicalSupport_smul (pow_ne_zero m (by norm_num)),
      minimalPhysicalSupport_permMatrix hq, hw]
    refine noLargeCluster_even_subset hr fun v hv ↦ ?_
    by_contra hodd
    exact (Finset.mem_filter.mp hv).2 (by simp [evenMatchPerm_apply, hodd])
  have hrank : S.rank = k + 1 := by rw [hSdiag, Matrix.rank_diagonal]; simp [hSne]
  rw [← hrank, Matrix.operatorSchmidtRank_eq_rank_realignment]
  let R : Matrix ((Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q))
      ((Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q)) ℂ := fun ij kl ↦
    physicalSupportTruncatedExp r (negSwapInteraction (4 * k) q) β
      (middleCutConfigEquiv k q (ij.1, kl.1)) (middleCutConfigEquiv k q (ij.2, kl.2))
  exact Matrix.rank_submatrix_le_of_finite_width R (fun s ↦ (σL s, zeroC)) fun s ↦ (zeroC, σL s)

/-- Every site-dependent trace-contracted MPO of bond dimension `D` on `4 * k` sites has
middle-cut operator Schmidt rank at most `D ^ 2`. -/
theorem operatorSchmidtRank_traceChainOperator_middleCut_le
    {k q D : ℕ} (A : Fin (4 * k) → MPOTensor q D) (C : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.operatorSchmidtRank
      ((MPOTensor.traceChainOperator A C).reindex
        (middleCutConfigEquiv k q).symm (middleCutConfigEquiv k q).symm) ≤ D ^ 2 := by
  let PL : (Fin (2 * k) → Fin q) → (Fin (2 * k) → Fin q) → Matrix (Fin D) (Fin D) ℂ :=
    fun σL τL ↦ C * (List.ofFn fun j : Fin (2 * k) ↦ A ⟨j.val, by omega⟩ (σL j, τL j)).prod
  let PR : (Fin (2 * k) → Fin q) → (Fin (2 * k) → Fin q) → Matrix (Fin D) (Fin D) ℂ :=
    fun σR τR ↦ (List.ofFn fun j : Fin (2 * k) ↦ A ⟨2 * k + j.val, by omega⟩ (σR j, τR j)).prod
  let Lfac : Fin (D ^ 2) → Matrix (Fin (2 * k) → Fin q) (Fin (2 * k) → Fin q) ℂ :=
    fun idx σL τL ↦
      let p := (finProdFinEquiv (m := D) (n := D)).symm (Fin.cast (pow_two D) idx)
      PL σL τL p.1 p.2
  let Rfac : Fin (D ^ 2) → Matrix (Fin (2 * k) → Fin q) (Fin (2 * k) → Fin q) ℂ :=
    fun idx σR τR ↦
      let p := (finProdFinEquiv (m := D) (n := D)).symm (Fin.cast (pow_two D) idx)
      PR σR τR p.2 p.1
  refine Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition ⟨Lfac, Rfac, ?_⟩
  ext ⟨σL, σR⟩ ⟨τL, τR⟩
  change Matrix.trace (C * (List.ofFn fun v : Fin (4 * k) ↦
      A v (middleCutConfigEquiv k q (σL, σR) v, middleCutConfigEquiv k q (τL, τR) v)).prod) = _
  have hsplit :
      (List.ofFn fun v : Fin (4 * k) ↦
        A v (middleCutConfigEquiv k q (σL, σR) v, middleCutConfigEquiv k q (τL, τR) v)) =
      (List.ofFn fun j : Fin (2 * k) ↦ A ⟨j.val, by omega⟩ (σL j, τL j)) ++
      (List.ofFn fun j : Fin (2 * k) ↦ A ⟨2 * k + j.val, by omega⟩ (σR j, τR j)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases hi : i < 2 * k
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [middleCutConfigEquiv, hi]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, List.length_ofFn, middleCutConfigEquiv, Equiv.coe_fn_mk,
          dite_eq_right hi]
        congr 1
        ext
        dsimp
        omega
  rw [hsplit, List.prod_append, ← Matrix.mul_assoc]
  change (PL σL τL * PR σR τR).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Lfac, Rfac]
  let e : Fin (D ^ 2) ≃ Fin D × Fin D :=
    (finCongr (pow_two D)).trans (finProdFinEquiv (m := D) (n := D)).symm
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  rfl

/-- **Refutation of any `n`-independent MPO bond dimension (in particular `r^2 q^r`) for the
minimal physical-support selector of ALVV Theorem 5.6:** for every local dimension `q ≥ 2`,
cutoff `r ≥ 2`, inverse temperature `β > 0`, and any proposed `n`-independent bond dimension `D`,
taking `n = 4 * D ^ 2` gives a nearest-neighbour Hermitian interaction with `‖h_i‖ ≤ 1` whose
minimal-support truncated cluster operator admits no MPO presentation of bond dimension `D`.
ALVV, arXiv:1602.08828v2, Theorem `thm:cluster`, lines 1298–1302;
see `docs/paper-gaps/alvv16_cluster_approximation.tex`. -/
theorem not_exists_mpo_physicalSupportTruncatedExp_le
    {q r D : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) {β : ℝ} (hβ : 0 < β) :
    ¬ ∃ (A : Fin (4 * D ^ 2) → MPOTensor q D) (C : Matrix (Fin D) (Fin D) ℂ),
      physicalSupportTruncatedExp r (negSwapInteraction (4 * D ^ 2) q) β =
        MPOTensor.traceChainOperator A C := by
  rintro ⟨A, C, hEq⟩
  have hge := operatorSchmidtRank_physicalSupportTruncatedExp_ge (k := D ^ 2) hq hr hβ
  have hle := operatorSchmidtRank_traceChainOperator_middleCut_le (k := D ^ 2) A C
  rw [hEq] at hge
  omega

end TNLean.MPS.AreaLaw
