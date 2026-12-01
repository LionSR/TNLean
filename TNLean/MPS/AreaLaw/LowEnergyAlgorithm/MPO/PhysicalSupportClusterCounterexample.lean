/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.ClusterExpansion.Path
import QICLean.Algebra.OperatorSchmidt.Basic
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.ManyBody.Sites.Support
import TNLean.MPS.Operator.Periodic.TraceChainOperator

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
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨fun σ τ hst ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
    · have h0 := h.1 σ τ hst
      simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or] at h0
      exact h0
    · have heq := h.2 σ τ σ' τ' h1 h2 h3 h4
      simp only [Matrix.smul_apply, smul_eq_mul] at heq
      exact mul_left_cancel₀ hc heq
  · refine ⟨fun σ τ hst ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
    · simp [Matrix.smul_apply, h.1 σ τ hst]
    · simp [Matrix.smul_apply, h.2 σ τ σ' τ' h1 h2 h3 h4]

private theorem l2_opNorm_permMatrix_le_one {n q : ℕ} (π : Equiv.Perm (Fin n)) :
    ‖permMatrix (n := n) (q := q) π‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanLin (permMatrix (n := n) (q := q) π) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hmul : ∀ σ : Fin n → Fin q,
        Matrix.toEuclideanLin (permMatrix (n := n) (q := q) π) x σ = x (σ ∘ π) := fun σ ↦ by
      change (permMatrix (n := n) (q := q) π *ᵥ x.ofLp) σ = x.ofLp (σ ∘ π)
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ ∘ π)]
      · simp [permMatrix]
      · intro τ _ hτ; simp [permMatrix, hτ]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hmul]
    let e : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
      { toFun := fun σ ↦ σ ∘ π
        invFun := fun σ ↦ σ ∘ ↑π⁻¹
        left_inv := fun σ ↦ by funext v; simp [Function.comp_def]
        right_inv := fun σ ↦ by funext v; simp [Function.comp_def] }
    exact Equiv.sum_comp e (fun σ ↦ ‖x σ‖ ^ 2)
  exact le_of_eq <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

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
  · have hS : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
        (permMatrix (n := n) (q := q) (Equiv.swap a b)) ({a, b} : Finset (Fin n)) :=
      (permMatrix_isSupportedOn_iff hq _ _).mpr fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2
    refine ⟨fun σ τ hst ↦ by simp [negSwapInteraction, a, b, hS.1 σ τ hst],
      fun σ τ σ' τ' h1 h2 h3 h4 ↦ by simp [negSwapInteraction, a, b, hS.2 σ τ σ' τ' h1 h2 h3 h4]⟩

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

private theorem exists_wordPerm_eq_swap {n : ℕ} (a b : Fin n) (hab : a.val < b.val) :
    ∃ (m : ℕ) (w : Fin m → Fin (n - 1)), wordPerm w = Equiv.swap a b := by
  suffices h : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 →
      ∃ (m : ℕ) (w : Fin m → Fin (n - 1)), wordPerm w = Equiv.swap a b by
    exact h (b.val - a.val - 1) a b (by omega)
  intro d
  induction d with
  | zero =>
    intro a b hba
    have hbLt : b.val < n := b.isLt
    refine ⟨1, fun _ ↦ ⟨a.val, by omega⟩, ?_⟩
    have hb : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext hba.symm
    simp [wordPerm, hb]
  | succ d ih =>
    intro a b hba
    have hbLt : b.val < n := b.isLt
    let c : Fin n := ⟨a.val + d + 1, by omega⟩
    have hc : c.val = a.val + d + 1 := rfl
    obtain ⟨m, w, hw⟩ := ih a c hc
    let s : Fin (n - 1) := ⟨c.val, by omega⟩
    have hsval : s.val = c.val := rfl
    have hsb : (⟨s.val + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp [s, c]; omega)
    let w' : Fin (m + 2) → Fin (n - 1) := fun j ↦
      if h0 : j.val = 0 then s
      else if h1 : j.val ≤ m then w ⟨j.val - 1, by omega⟩
      else s
    refine ⟨m + 2, w', ?_⟩
    have hlist :
        (List.ofFn fun j : Fin (m + 2) ↦
          Equiv.swap (⟨(w' j).val, by omega⟩ : Fin n) ⟨(w' j).val + 1, by omega⟩) =
        Equiv.swap c b ::
          ((List.ofFn fun j : Fin m ↦
            Equiv.swap (⟨(w j).val, by omega⟩ : Fin n) ⟨(w j).val + 1, by omega⟩) ++
          [Equiv.swap c b]) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        cases i with
        | zero => simp [w', hsb, s]
        | succ j =>
          simp only [List.getElem_cons_succ]
          by_cases hjm : j < m
          · rw [List.getElem_append_left (by simpa using hjm)]
            have h1 : j + 1 ≤ m := by omega
            simp [w', h1]
          · have hjeq : j = m := by
              simp only [List.length_ofFn] at hi1; omega
            rw [List.getElem_append_right (by simp; omega)]
            have h1 : ¬ (j + 1) ≤ m := by omega
            have hidx : j - (List.ofFn fun j : Fin m ↦
                Equiv.swap (⟨(w j).val, by omega⟩ : Fin n)
                  ⟨(w j).val + 1, by omega⟩).length = 0 := by
              simp; omega
            simp only [List.getElem_singleton, w', Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, dite_eq_right h1, hsb]
            rfl
    have hprod : wordPerm w' = Equiv.swap c b * wordPerm w * Equiv.swap c b := by
      unfold wordPerm
      rw [hlist, List.prod_cons, List.prod_append, List.prod_singleton, mul_assoc]
    rw [hprod, hw]
    ext x
    have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; omega
    have hab' : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
    have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
    simp only [Equiv.Perm.mul_apply]
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_of_ne_of_ne hac hab', Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hac hab', Equiv.swap_apply_right]
      · by_cases hxc : x = c
        · subst hxc
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab'.symm hcb.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        · rw [Equiv.swap_apply_of_ne_of_ne hxc hxb, Equiv.swap_apply_of_ne_of_ne hxa hxc,
            Equiv.swap_apply_of_ne_of_ne hxc hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem exists_wordPerm_mul {n m₁ m₂ : ℕ}
    (w₁ : Fin m₁ → Fin (n - 1)) (w₂ : Fin m₂ → Fin (n - 1)) :
    ∃ (m : ℕ) (w : Fin m → Fin (n - 1)), wordPerm w = wordPerm w₁ * wordPerm w₂ := by
  refine ⟨m₁ + m₂, Fin.append w₁ w₂, ?_⟩
  unfold wordPerm
  have happ :
      (List.ofFn fun j : Fin (m₁ + m₂) ↦
        Equiv.swap (⟨(Fin.append w₁ w₂ j).val, by omega⟩ : Fin n)
          ⟨(Fin.append w₁ w₂ j).val + 1, by omega⟩) =
      (List.ofFn fun j : Fin m₁ ↦
        Equiv.swap (⟨(w₁ j).val, by omega⟩ : Fin n) ⟨(w₁ j).val + 1, by omega⟩) ++
      (List.ofFn fun j : Fin m₂ ↦
        Equiv.swap (⟨(w₂ j).val, by omega⟩ : Fin n) ⟨(w₂ j).val + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      by_cases hi : i < m₁
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [Fin.append, Fin.addCases, hi]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, List.length_ofFn]
        have hfi : Fin.append w₁ w₂ ⟨i, by simp only [List.length_ofFn] at hi1; exact hi1⟩ =
            w₂ ⟨i - m₁, by simp only [List.length_ofFn] at hi1; omega⟩ := by
          have hidx : (⟨i, by simp only [List.length_ofFn] at hi1; exact hi1⟩ : Fin (m₁ + m₂)) =
              Fin.natAdd m₁ ⟨i - m₁, by simp only [List.length_ofFn] at hi1; omega⟩ := by
            ext; dsimp [Fin.natAdd]; omega
          rw [hidx, Fin.append_right]
        simp only [hfi]
  rw [happ, List.prod_append]

/-! ## Long-range even-site matchings and middle-cut Schmidt rank lower bound -/

private def evenMatchPerm (k : ℕ) : ℕ → Equiv.Perm (Fin (4 * k))
  | 0 => 1
  | s + 1 =>
    if hs : s < k then
      evenMatchPerm k s *
        Equiv.swap (⟨2 * s, by omega⟩ : Fin (4 * k)) ⟨2 * k + 2 * s, by omega⟩
    else evenMatchPerm k s

private theorem evenMatchPerm_apply {k s : ℕ} (hs : s ≤ k) (v : Fin (4 * k)) :
    evenMatchPerm k s v =
      if hL : v.val % 2 = 0 ∧ v.val < 2 * s then ⟨2 * k + v.val, by omega⟩
      else if hR : v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s then
        ⟨v.val - 2 * k, by omega⟩
      else v := by
  induction s generalizing v with
  | zero =>
    simp [evenMatchPerm]
  | succ s ih =>
    have hsk : s < k := by omega
    rw [evenMatchPerm, dite_eq_left hsk, Equiv.Perm.mul_apply]
    let a : Fin (4 * k) := ⟨2 * s, by omega⟩
    let b : Fin (4 * k) := ⟨2 * k + 2 * s, by omega⟩
    by_cases hva : v = a
    · subst hva
      rw [Equiv.swap_apply_left, ih (by omega)]
      have h1 : ¬ ((2 * k + 2 * s) % 2 = 0 ∧ 2 * k + 2 * s < 2 * s) := by omega
      have h2 : ¬ ((2 * k + 2 * s) % 2 = 0 ∧ 2 * k ≤ 2 * k + 2 * s ∧
          2 * k + 2 * s < 2 * k + 2 * s) := by omega
      have h3 : (2 * s) % 2 = 0 ∧ 2 * s < 2 * (s + 1) := by omega
      simp only [a, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
    · by_cases hvb : v = b
      · subst hvb
        rw [Equiv.swap_apply_right, ih (by omega)]
        have h1 : ¬ ((2 * s) % 2 = 0 ∧ 2 * s < 2 * s) := by omega
        have h2 : ¬ ((2 * s) % 2 = 0 ∧ 2 * k ≤ 2 * s ∧ 2 * s < 2 * k + 2 * s) := by omega
        have h3 : ¬ ((2 * k + 2 * s) % 2 = 0 ∧ 2 * k + 2 * s < 2 * (s + 1)) := by omega
        have h4 : (2 * k + 2 * s) % 2 = 0 ∧ 2 * k ≤ 2 * k + 2 * s ∧
            2 * k + 2 * s < 2 * k + 2 * (s + 1) := by omega
        ext
        simp only [b, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hva hvb, ih (by omega)]
        have hva' : v.val ≠ 2 * s := fun h ↦ hva (Fin.ext h)
        have hvb' : v.val ≠ 2 * k + 2 * s := fun h ↦ hvb (Fin.ext h)
        by_cases hL : v.val % 2 = 0 ∧ v.val < 2 * s
        · rw [dite_eq_left hL, dite_eq_left ⟨hL.1, by omega⟩]
        · have hL' : ¬ (v.val % 2 = 0 ∧ v.val < 2 * (s + 1)) := by omega
          rw [dite_eq_right hL, dite_eq_right hL']
          by_cases hR : v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s
          · rw [dite_eq_left hR, dite_eq_left ⟨hR.1, hR.2.1, by omega⟩]
          · have hR' : ¬ (v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * (s + 1)) := by omega
            rw [dite_eq_right hR, dite_eq_right hR']

private theorem exists_wordPerm_evenMatchPerm (k s : ℕ) :
    ∃ (m : ℕ) (w : Fin m → Fin (4 * k - 1)), wordPerm w = evenMatchPerm k s := by
  induction s with
  | zero => exact ⟨0, Fin.elim0, by simp [wordPerm, evenMatchPerm]⟩
  | succ s ih =>
    by_cases hs : s < k
    · obtain ⟨m₁, w₁, hw₁⟩ := ih
      obtain ⟨m₂, w₂, hw₂⟩ := exists_wordPerm_eq_swap (n := 4 * k)
        ⟨2 * s, by omega⟩ ⟨2 * k + 2 * s, by omega⟩ (by dsimp; omega)
      obtain ⟨m, w, hw⟩ := exists_wordPerm_mul w₁ w₂
      exact ⟨m, w, by rw [hw, hw₁, hw₂, evenMatchPerm, dite_eq_left hs]⟩
    · rw [evenMatchPerm, dite_eq_right hs]
      exact ih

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
    have hwA : w.1 ∈ A := hC.1 w.2
    have heu := heven u huA
    have hew := heven w.1 hwA
    have hadj' : (pathGraph n).Adj u w.1 := hadj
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

open Classical in
private theorem summable_physicalSupportTruncatedExpTerm {n q : ℕ} (r : ℕ)
    (h : Fin (n - 1) → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (hnorm : ∀ i, ‖h i‖ ≤ 1) (β : ℝ) :
    Summable (physicalSupportTruncatedExpTerm r h β) := by
  refine Summable.of_norm_bounded (g := fun m ↦ (|β| * ((n - 1 : ℕ) : ℝ)) ^ m / m.factorial) ?_ ?_
  · exact Real.summable_pow_div_factorial _
  · intro m
    unfold physicalSupportTruncatedExpTerm
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
    have hsum : ‖∑ w : Fin m → Fin (n - 1),
        if NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
            (minimalPhysicalSupport ((List.ofFn fun j ↦ h (w j)).prod)) then
          (List.ofFn fun j ↦ h (w j)).prod
        else 0‖ ≤ ((n - 1 : ℕ) : ℝ) ^ m := by
      calc ‖∑ w : Fin m → Fin (n - 1),
              if NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
                  (minimalPhysicalSupport ((List.ofFn fun j ↦ h (w j)).prod)) then
                (List.ofFn fun j ↦ h (w j)).prod
              else 0‖
          ≤ ∑ w : Fin m → Fin (n - 1),
              ‖if NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
                  (minimalPhysicalSupport ((List.ofFn fun j ↦ h (w j)).prod)) then
                (List.ofFn fun j ↦ h (w j)).prod
              else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _w : Fin m → Fin (n - 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            split_ifs
            · have hprod : ∀ l : List (Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ),
                  (∀ A ∈ l, ‖A‖ ≤ 1) → ‖l.prod‖ ≤ 1 := by
                intro l hl
                induction l with
                | nil =>
                  simp only [List.prod_nil]
                  rw [← permMatrix_one]
                  exact l2_opNorm_permMatrix_le_one (1 : Equiv.Perm (Fin n))
                | cons A tl ihtl =>
                  rw [List.prod_cons]
                  calc ‖A * tl.prod‖ ≤ ‖A‖ * ‖tl.prod‖ := norm_mul_le A tl.prod
                    _ ≤ 1 * 1 := mul_le_mul (hl A (List.mem_cons_self ..))
                        (ihtl fun B hB ↦ hl B (List.mem_cons_of_mem _ hB))
                        (norm_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
              exact hprod _ fun A hA ↦ by
                rw [List.mem_ofFn] at hA
                rcases hA with ⟨j, rfl⟩
                exact hnorm (w j)
            · simp
        _ = ((n - 1 : ℕ) : ℝ) ^ m := by simp
    calc |β| ^ m / (m.factorial : ℝ) * ‖∑ w : Fin m → Fin (n - 1), _‖
        ≤ |β| ^ m / (m.factorial : ℝ) * ((n - 1 : ℕ) : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (|β| * ((n - 1 : ℕ) : ℝ)) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; ring

private theorem neg_div_fact_smul_neg_one_pow (β : ℝ) (m : ℕ) (z : ℂ) :
    (((-β) ^ m / (m.factorial : ℝ) : ℝ) • ((-1 : ℂ) ^ m • z)) =
      ((β ^ m / (m.factorial : ℝ) : ℝ) • z) := by
  rw [Complex.real_smul, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, ← mul_pow]
  ring

private theorem physicalSupportTruncatedExpTerm_negSwap_entry_re_nonneg
    {n q : ℕ} (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (σ τ : Fin n → Fin q) :
    0 ≤ (physicalSupportTruncatedExpTerm r (negSwapInteraction n q) β m σ τ).re := by
  unfold physicalSupportTruncatedExpTerm
  simp only [Matrix.smul_apply, Matrix.sum_apply, Finset.smul_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs
  · rw [negSwap_wordProd, Matrix.smul_apply, neg_div_fact_smul_neg_one_pow, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_nonneg (by positivity) ?_
    simp only [permMatrix]
    split_ifs <;> norm_num
  · simp

open Classical in
private theorem physicalSupportTruncatedExpTerm_negSwap_entry_re_ge
    {n q : ℕ} (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (w : Fin m → Fin (n - 1))
    (σ τ : Fin n → Fin q)
    (hsupp : NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
      (minimalPhysicalSupport ((List.ofFn fun j ↦ negSwapInteraction n q (w j)).prod)))
    (hmatch : τ = σ ∘ wordPerm w) :
    β ^ m / (m.factorial : ℝ) ≤
      (physicalSupportTruncatedExpTerm r (negSwapInteraction n q) β m σ τ).re := by
  unfold physicalSupportTruncatedExpTerm
  simp only [Matrix.smul_apply, Matrix.sum_apply, Finset.smul_sum, Complex.re_sum]
  let f : (Fin m → Fin (n - 1)) → ℝ := fun u ↦
    ((((-β) ^ m / (m.factorial : ℝ) : ℝ) •
      (if NoLargeCluster (pathGraph n) (fun C ↦ r ≤ C.card)
          (minimalPhysicalSupport ((List.ofFn fun j ↦ negSwapInteraction n q (u j)).prod)) then
        (List.ofFn fun j ↦ negSwapInteraction n q (u j)).prod
      else 0) σ τ)).re
  change β ^ m / (m.factorial : ℝ) ≤ ∑ u : Fin m → Fin (n - 1), f u
  have hsingle : β ^ m / (m.factorial : ℝ) = f w := by
    dsimp only [f]
    rw [ite_eq_left hsupp, negSwap_wordProd, Matrix.smul_apply, neg_div_fact_smul_neg_one_pow,
      permMatrix, ite_eq_left hmatch, Complex.real_smul, mul_one, Complex.ofReal_re]
  rw [hsingle]
  refine Finset.single_le_sum (f := f) ?_ (Finset.mem_univ w)
  intro u _
  dsimp only [f]
  split_ifs
  · rw [negSwap_wordProd, Matrix.smul_apply, neg_div_fact_smul_neg_one_pow, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_nonneg (by positivity) ?_
    simp only [permMatrix]; split_ifs <;> norm_num
  · simp

private theorem physicalSupportTruncatedExp_negSwap_entry_eq_zero_of_card_ne
    {n q : ℕ} (hq : 2 ≤ q) (r : ℕ) (β : ℝ) {σ τ : Fin n → Fin q}
    (hne : (Finset.univ.filter fun v ↦ σ v = ⟨1, by omega⟩).card ≠
      (Finset.univ.filter fun v ↦ τ v = ⟨1, by omega⟩).card) :
    physicalSupportTruncatedExp r (negSwapInteraction n q) β σ τ = 0 := by
  have hterm : ∀ m, physicalSupportTruncatedExpTerm r (negSwapInteraction n q) β m σ τ = 0 := by
    intro m
    unfold physicalSupportTruncatedExpTerm
    simp only [Matrix.smul_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro w _
    split_ifs
    · rw [negSwap_wordProd, Matrix.smul_apply, smul_eq_mul, permMatrix]
      have hneq : τ ≠ σ ∘ wordPerm w := by
        rintro rfl
        apply hne
        refine Finset.card_bij (fun v _ ↦ (wordPerm w)⁻¹ v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hv ⊢
          simpa using hv
        · intro u _ v _ huv
          exact (wordPerm w)⁻¹.injective huv
        · intro u hu
          refine ⟨wordPerm w u, ?_, by simp⟩
          simpa [Function.comp_apply] using hu
      simp [hneq]
    · simp
  have hsum := summable_physicalSupportTruncatedExpTerm r (negSwapInteraction n q)
    (fun i ↦ (negSwapInteraction_properties hq i).2.1) β
  have heval : physicalSupportTruncatedExp r (negSwapInteraction n q) β σ τ =
      ∑' m, physicalSupportTruncatedExpTerm r (negSwapInteraction n q) β m σ τ := by
    let ev : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ →L[ℂ] ℂ :=
      { toFun := fun M ↦ M σ τ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_apply_apply σ τ }
    exact ev.map_tsum hsum
  rw [heval]
  simp [hterm]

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
  let M := (physicalSupportTruncatedExp r (negSwapInteraction (4 * k) q) β).reindex
    (middleCutConfigEquiv k q).symm (middleCutConfigEquiv k q).symm
  rw [Matrix.operatorSchmidtRank_eq_rank_realignment]
  let σL : Fin (k + 1) → (Fin (2 * k) → Fin q) := fun s j ↦
    if j.val % 2 = 0 ∧ j.val < 2 * s.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let zeroC : Fin (2 * k) → Fin q := fun _ ↦ ⟨0, by omega⟩
  let rowIdx : Fin (k + 1) → (Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q) :=
    fun s ↦ (σL s, zeroC)
  let colIdx : Fin (k + 1) → (Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q) :=
    fun s ↦ (zeroC, σL s)
  let R : Matrix ((Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q))
      ((Fin (2 * k) → Fin q) × (Fin (2 * k) → Fin q)) ℂ :=
    fun ij kl ↦ M (ij.1, kl.1) (ij.2, kl.2)
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := R.submatrix rowIdx colIdx
  have hSdiag : S = Matrix.diagonal (fun s : Fin (k + 1) ↦ S s s) := by
    ext s t
    by_cases hst : s = t
    · subst hst; simp
    · simp only [Matrix.diagonal_apply_ne _ hst]
      change physicalSupportTruncatedExp r (negSwapInteraction (4 * k) q) β
        (middleCutConfigEquiv k q (σL s, zeroC))
        (middleCutConfigEquiv k q (zeroC, σL t)) = 0
      apply physicalSupportTruncatedExp_negSwap_entry_eq_zero_of_card_ne hq
      have hcardL : (Finset.univ.filter fun v : Fin (4 * k) ↦
          middleCutConfigEquiv k q (σL s, zeroC) v = ⟨1, by omega⟩).card = s.val := by
        have hsle : s.val ≤ k := Nat.le_of_lt_succ s.isLt
        have hbij : Finset.univ.filter (fun v : Fin (4 * k) ↦
            middleCutConfigEquiv k q (σL s, zeroC) v = ⟨1, by omega⟩) =
            (Finset.range s.val).attach.image fun j ↦
              ⟨2 * j.val, by have := Finset.mem_range.mp j.2; omega⟩ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, middleCutConfigEquiv,
            Equiv.coe_fn_mk, σL, zeroC]
          constructor
          · intro hv
            by_cases hlt : v.val < 2 * k
            · rw [dite_eq_left hlt] at hv
              by_cases he : v.val % 2 = 0 ∧ v.val < 2 * s.val
              · exact ⟨v.val / 2, by omega, Fin.ext (by dsimp; omega)⟩
              · rw [ite_eq_right he] at hv
                have hval := congrArg Fin.val hv; dsimp at hval; omega
            · rw [dite_eq_right hlt] at hv
              have hval := congrArg Fin.val hv; dsimp at hval; omega
          · rintro ⟨j, hj, rfl⟩
            have hlt : 2 * j < 2 * k := by omega
            have he : (2 * j) % 2 = 0 ∧ 2 * j < 2 * s.val := by omega
            simp [hlt, he]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (by have hval := congrArg Fin.val hab; dsimp at hval; omega)
      have hcardR : (Finset.univ.filter fun v : Fin (4 * k) ↦
          middleCutConfigEquiv k q (zeroC, σL t) v = ⟨1, by omega⟩).card = t.val := by
        have htle : t.val ≤ k := Nat.le_of_lt_succ t.isLt
        have hbij : Finset.univ.filter (fun v : Fin (4 * k) ↦
            middleCutConfigEquiv k q (zeroC, σL t) v = ⟨1, by omega⟩) =
            (Finset.range t.val).attach.image fun j ↦
              ⟨2 * k + 2 * j.val, by have := Finset.mem_range.mp j.2; omega⟩ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, middleCutConfigEquiv,
            Equiv.coe_fn_mk, σL, zeroC]
          constructor
          · intro hv
            by_cases hlt : v.val < 2 * k
            · rw [dite_eq_left hlt] at hv
              have hval := congrArg Fin.val hv; dsimp at hval; omega
            · rw [dite_eq_right hlt] at hv
              by_cases he : (v.val - 2 * k) % 2 = 0 ∧ v.val - 2 * k < 2 * t.val
              · exact ⟨(v.val - 2 * k) / 2, by omega, Fin.ext (by dsimp; omega)⟩
              · rw [ite_eq_right he] at hv
                have hval := congrArg Fin.val hv; dsimp at hval; omega
          · rintro ⟨j, hj, rfl⟩
            have hlt : ¬ 2 * k + 2 * j < 2 * k := by omega
            simp [hlt, hj]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (by have hval := congrArg Fin.val hab; dsimp at hval; omega)
      rw [hcardL, hcardR]
      exact Fin.val_ne_of_ne hst
  have hSpos : ∀ s : Fin (k + 1), S s s ≠ 0 := by
    intro s
    let σ := middleCutConfigEquiv k q (σL s, zeroC)
    let τ := middleCutConfigEquiv k q (zeroC, σL s)
    obtain ⟨m, w, hw⟩ := exists_wordPerm_evenMatchPerm k s.val
    have hmatch : τ = σ ∘ wordPerm w := by
      funext v
      rw [hw, Function.comp_apply, evenMatchPerm_apply (Nat.le_of_lt_succ s.isLt)]
      dsimp only [σ, τ, middleCutConfigEquiv, Equiv.coe_fn_mk, σL, zeroC]
      by_cases hL : v.val % 2 = 0 ∧ v.val < 2 * s.val
      · have hv1 : v.val < 2 * k := by omega
        have hv2 : ¬ 2 * k + v.val < 2 * k := by omega
        simp [hL, hv1, hv2]
      · by_cases hR : v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s.val
        · have hv1 : ¬ v.val < 2 * k := by omega
          have hv0 : ¬ v.val < 2 * s.val := by omega
          have hv2 : v.val - 2 * k < 2 * k := by omega
          have hv3 : (v.val - 2 * k) % 2 = 0 ∧ v.val - 2 * k < 2 * s.val := by omega
          simp [hR, hv1, hv0, hv2, hv3]
        · by_cases hv1 : v.val < 2 * k
          · simp [hL, hR, hv1]
          · have hv3 : ¬ ((v.val - 2 * k) % 2 = 0 ∧ v.val - 2 * k < 2 * s.val) := by omega
            simp [hL, hR, hv1, hv3]
    have hsupp : NoLargeCluster (pathGraph (4 * k)) (fun C ↦ r ≤ C.card)
        (minimalPhysicalSupport ((List.ofFn fun j ↦ negSwapInteraction (4 * k) q (w j)).prod)) := by
      rw [negSwap_wordProd, minimalPhysicalSupport_smul (pow_ne_zero m (by norm_num)),
        minimalPhysicalSupport_permMatrix hq, hw]
      refine noLargeCluster_even_subset hr fun v hv ↦ ?_
      have hne : evenMatchPerm k s.val v ≠ v := (Finset.mem_filter.mp hv).2
      rw [evenMatchPerm_apply (Nat.le_of_lt_succ s.isLt)] at hne
      by_contra hodd
      have h1 : ¬ (v.val % 2 = 0 ∧ v.val < 2 * s.val) := fun h ↦ hodd h.1
      have h2 : ¬ (v.val % 2 = 0 ∧ 2 * k ≤ v.val ∧ v.val < 2 * k + 2 * s.val) :=
        fun h ↦ hodd h.1
      exact hne (by simp [h1, h2])
    have hsum := summable_physicalSupportTruncatedExpTerm r (negSwapInteraction (4 * k) q)
      (fun i ↦ (negSwapInteraction_properties hq i).2.1) β
    let evRe : Matrix (Fin (4 * k) → Fin q) (Fin (4 * k) → Fin q) ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp
        ({ toFun := fun X ↦ X σ τ
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl
           cont := continuous_apply_apply σ τ } :
          Matrix (Fin (4 * k) → Fin q) (Fin (4 * k) → Fin q) ℂ →L[ℝ] ℂ)
    have hre_sum : (S s s).re =
        ∑' n, (physicalSupportTruncatedExpTerm r (negSwapInteraction (4 * k) q) β n σ τ).re :=
      evRe.map_tsum hsum
    have hterm_ge : β ^ m / (m.factorial : ℝ) ≤
        (physicalSupportTruncatedExpTerm r (negSwapInteraction (4 * k) q) β m σ τ).re :=
      physicalSupportTruncatedExpTerm_negSwap_entry_re_ge r hβ.le m w σ τ hsupp hmatch
    have hre_pos : 0 < (S s s).re := by
      rw [hre_sum]
      refine lt_of_lt_of_le (by positivity : (0 : ℝ) < β ^ m / (m.factorial : ℝ)) ?_
      exact hterm_ge.trans <| Summable.le_tsum (evRe.summable hsum) m fun n _ ↦
        physicalSupportTruncatedExpTerm_negSwap_entry_re_nonneg r hβ.le n σ τ
    intro hz
    rw [hz, Complex.zero_re] at hre_pos
    exact lt_irrefl _ hre_pos
  have hSrank : S.rank = k + 1 := by
    rw [hSdiag, Matrix.rank_diagonal]
    simp [hSpos]
  calc k + 1 = S.rank := hSrank.symm
    _ ≤ R.rank := Matrix.rank_submatrix_le R rowIdx colIdx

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
