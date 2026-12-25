/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Gap.RegionalReplacementGap
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Support
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.ManyBody.Entropy.Filter.ChainEnergy
import QICLean.ManyBody.Sites.OperatorSchmidtRank
import QICLean.Algebra.Combinatorics.FinSum

/-!
# Rank of the regional frustration-free replacement

We use zero-based site and bond indices. The region of sites `[a,b+1)` replaces
exactly the bonds in `[a,b)`, retaining its boundary bonds. This is the coherent
reading of the explicit sum in ALVV, arXiv:1602.08828v2, Definition 5.10.

**Local fix (regional rank):** Theorem 5.14(2) needs the bound `d² + 3` for an
interior region. A prefix or suffix retains the bound `d² + 2`.
See `docs/paper-gaps/alvv16_ff_rank.tex` for the endpoint convention and examples.
-/

@[expose] public section

open ManyBody (interval mem_interval)

open Matrix ContinuousLinearMap
open scoped Kronecker

namespace TNLean.MPS.AreaLaw.ALVV

variable {L q : ℕ}

/-- Matrix coordinates for the regional parity product, in the same order as
`regionalProjection`. ALVV, Definition 5.10. -/
noncomputable def regionalProjectionMatrix
    (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (s : Finset ℕ) :
    ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ
  | 0 => 1
  | m + 1 => (if m ∈ s then 1 - h m else 1) * regionalProjectionMatrix h s m

/-- The matrix product is exactly the continuous-map regional product. -/
theorem toEuclideanCLM_regionalProjectionMatrix
    (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (s : Finset ℕ) (m : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) (regionalProjectionMatrix h s m) =
      regionalProjection
        (fun i ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) (h i)) s m := by
  classical
  induction m with
  | zero => simp only [regionalProjectionMatrix, map_one, regionalProjection, complementProd_zero]
  | succ m ih =>
    rw [regionalProjectionMatrix, map_mul, ih]
    change _ = (1 - restrictedTerm _ s m) * _
    congr 1
    by_cases hm : m ∈ s <;> simp [restrictedTerm, hm]

/-- Matrix coordinates for the regional replacement, including every exterior term.
ALVV, Definition 5.10. -/
noncomputable def regionalReplacementMatrix
    (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (s t : Finset ℕ) (m : ℕ) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  (∑ i ∈ Finset.range m, if i ∈ s ∪ t then 0 else h i) +
    (1 - regionalProjectionMatrix h s m) + (1 - regionalProjectionMatrix h t m)

/-- The matrix replacement is the operator replacement under the canonical star algebra
identification, not an independent rank model. -/
theorem toEuclideanCLM_regionalReplacementMatrix
    (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (s t : Finset ℕ) (m : ℕ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) (regionalReplacementMatrix h s t m) =
      regionalReplacement
        (fun i ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) (h i)) s t m := by
  classical
  simp only [regionalReplacementMatrix, regionalReplacement, map_add, map_sub, map_one,
    map_sum, toEuclideanCLM_regionalProjectionMatrix]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) rfl) rfl
  by_cases hs : i ∈ s ∪ t <;>
    simp [restrictedTerm, hs, Finset.mem_range.mp hi]

/-! ### Supports and cut ranks -/

local notation "𝒮" => ManyBody.supportedOperators fun _ : Fin L ↦ Fin q

private noncomputable abbrev cutRank (k : ℕ) (H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) : ℕ :=
  operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k) H)

/-- The operator Schmidt rank at a cut is subadditive on differences. -/
theorem operatorSchmidtRank_cutOperator_sub_le (B : Finset (Fin L))
    (X Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    operatorSchmidtRank (ManyBody.cutOperator B (X - Y)) ≤
      operatorSchmidtRank (ManyBody.cutOperator B X) +
        operatorSchmidtRank (ManyBody.cutOperator B Y) := by
  have hneg : operatorSchmidtRank (ManyBody.cutOperator B (-Y)) ≤
      operatorSchmidtRank (ManyBody.cutOperator B Y) := by
    simpa only [ManyBody.cutOperator, reindex_apply, Matrix.submatrix_neg, Pi.neg_apply,
      neg_one_smul] using operatorSchmidtRank_smul_le (-1 : ℂ) (ManyBody.cutOperator B Y)
  rw [sub_eq_add_neg]
  exact (operatorSchmidtRank_add_le _ _).trans (Nat.add_le_add_left hneg _)

private theorem cutRank_add_le (k : ℕ) (X Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    cutRank k (X + Y) ≤ cutRank k X + cutRank k Y :=
  operatorSchmidtRank_add_le _ _

private theorem edge_subset_left {i k : ℕ} (hi : i + 1 < k) :
    interval L i (i + 2) ⊆ interval L 0 k := fun x hx ↦ by
  simp only [mem_interval] at hx ⊢
  omega

private theorem edge_subset_right {i k : ℕ} (hi : k ≤ i) :
    interval L i (i + 2) ⊆ (interval L 0 k)ᶜ := fun x hx ↦ by
  simp only [Finset.mem_compl, mem_interval] at hx ⊢
  omega

private theorem cutRank_le_one {k : ℕ} {H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hH : H ∈ 𝒮 (interval L 0 k) ∨ H ∈ 𝒮 (interval L 0 k)ᶜ) : cutRank k H ≤ 1 :=
  hH.elim
    (fun hH ↦ ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_one hH
      (Or.inl (Finset.Subset.refl _)))
    fun hH ↦ ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_one hH
      (Or.inr disjoint_compl_left)

private theorem cutRank_le_two {k : ℕ} {H X Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hX : X ∈ 𝒮 (interval L 0 k)) (hY : Y ∈ 𝒮 (interval L 0 k)ᶜ) (hH : H = X + Y) :
    cutRank k H ≤ 2 :=
  hH ▸ (cutRank_add_le k X Y).trans
    (Nat.add_le_add (cutRank_le_one (Or.inl hX)) (cutRank_le_one (Or.inr hY)))

private theorem edge_rank_le_one {i k : ℕ} (hi : i + 1 ≠ k)
    {H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hH : H ∈ 𝒮 (interval L i (i + 2))) :
    cutRank k H ≤ 1 :=
  cutRank_le_one <| (lt_or_gt_of_ne hi).imp
    (fun hi ↦ ManyBody.supportedOperators_mono (edge_subset_left hi) hH)
    fun hi ↦ ManyBody.supportedOperators_mono (edge_subset_right (Nat.le_of_lt_succ hi)) hH

private theorem edge_rank_le_sq (hq : 1 ≤ q) {i k : ℕ}
    {H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hH : H ∈ 𝒮 (interval L i (i + 2))) :
    cutRank k H ≤ q ^ 2 :=
  (ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_pow_card hq hH).trans
    (Nat.pow_le_pow_right hq ((ManyBody.card_interval_le _ _).trans (by omega)))

/-- A regional product is supported wherever all its selected bonds are supported.
ALVV, Definition 5.10. -/
theorem regionalProjectionMatrix_supported
    {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (s : Finset ℕ) (m : ℕ) (D : Finset (Fin L))
    (hD : ∀ i < m, i ∈ s → interval L i (i + 2) ⊆ D) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (regionalProjectionMatrix h s m) D := by
  induction m with
  | zero => exact one_mem (𝒮 D)
  | succ m ih =>
    refine ManyBody.IsSupportedOn.mul ?_ (ih fun i hi hs ↦ hD i (by omega) hs)
    split_ifs with hm
    · exact sub_mem (one_mem (𝒮 D)) ((hh m).mono (hD m (by omega) hm))
    · exact one_mem (𝒮 D)

/-- A parity product with no selected bond crossing the cut has rank at most one.
The bound follows from supported-factor decompositions. -/
theorem rank_regionalProjectionMatrix_le_one
    {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (s : Finset ℕ) (m k : ℕ)
    (hcross : ∀ i < m, i ∈ s → i + 1 ≠ k) :
    operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k)
      (regionalProjectionMatrix h s m)) ≤ 1 := by
  induction m with
  | zero => exact cutRank_le_one (Or.inl (one_mem _))
  | succ m ih =>
    rw [regionalProjectionMatrix, Entropy.cutOperator_mul]
    refine (operatorSchmidtRank_mul_le _ _).trans
      ((Nat.mul_le_mul ?_ (ih fun i hi hs ↦ hcross i (by omega) hs)).trans_eq (one_mul 1))
    split_ifs with hm
    · exact edge_rank_le_one (hcross m (by omega) hm) (sub_mem (one_mem _) (hh m))
    · exact cutRank_le_one (Or.inl (one_mem _))

/-- A product using each nearest-neighbor bond at most once has rank at most `q²`
at any cut. This supplies the crossing-parity contribution in ALVV, Theorem 5.14. -/
theorem rank_regionalProjectionMatrix_le_sq
    {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hq : 1 ≤ q)
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (s : Finset ℕ) (m k : ℕ) :
    operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k)
      (regionalProjectionMatrix h s m)) ≤ q ^ 2 := by
  induction m with
  | zero => exact (cutRank_le_one (Or.inl (one_mem _))).trans (Nat.one_le_pow 2 q hq)
  | succ m ih =>
    have hfactor : (if m ∈ s then 1 - h m else 1) ∈ 𝒮 (interval L m (m + 2)) := by
      split_ifs
      exacts [sub_mem (one_mem _) (hh m), one_mem _]
    rw [regionalProjectionMatrix, Entropy.cutOperator_mul]
    refine (operatorSchmidtRank_mul_le _ _).trans ?_
    by_cases hk : m + 1 = k
    · exact (Nat.mul_le_mul (edge_rank_le_sq hq hfactor)
        (rank_regionalProjectionMatrix_le_one hh s m k fun i hi _ ↦ by omega)).trans_eq (mul_one _)
    · exact (Nat.mul_le_mul (edge_rank_le_one hk hfactor) ih).trans_eq (one_mul _)

/-! ### Rank of the regional replacement -/

/-- The sum of the retained exterior terms whose bond satisfies `P`. -/
private noncomputable def exteriorSum (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (s : Finset ℕ) (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  ∑ i ∈ Finset.range m with i ∉ s ∧ P i, h i

private theorem exteriorSum_mem {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) (interval L i (i + 2)))
    (s : Finset ℕ) (m : ℕ) {P : ℕ → Prop} [DecidablePred P] {D : Finset (Fin L)}
    (hP : ∀ i, P i → interval L i (i + 2) ⊆ D) : exteriorSum h s m P ∈ 𝒮 D :=
  sum_mem fun i hi ↦ (hh i).mono (hP i (Finset.mem_filter.mp hi).2.2)

private theorem exteriorSum_eq_zero (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    {s : Finset ℕ} {m : ℕ} {P : ℕ → Prop} [DecidablePred P] (hP : ∀ i < m, P i → i ∈ s) :
    exteriorSum h s m P = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by
    obtain ⟨hi, hs, hPi⟩ := Finset.mem_filter.mp hi
    exact absurd (hP i (Finset.mem_range.mp hi) hPi) hs

/-- The replacement splits into the exterior terms on the two sides of a cut, the exterior term
crossing it, and the two parity complements. -/
private theorem regionalReplacementMatrix_split
    (h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (s t : Finset ℕ) (m k : ℕ) :
    regionalReplacementMatrix h s t m =
      exteriorSum h (s ∪ t) m (· + 1 < k) + exteriorSum h (s ∪ t) m (k ≤ ·) + 1 + 1 -
        regionalProjectionMatrix h s m - regionalProjectionMatrix h t m +
          exteriorSum h (s ∪ t) m (· + 1 = k) := by
  have hsum : (∑ i ∈ Finset.range m, if i ∈ s ∪ t then 0 else h i) =
      exteriorSum h (s ∪ t) m (· + 1 < k) + exteriorSum h (s ∪ t) m (k ≤ ·) +
        exteriorSum h (s ∪ t) m (· + 1 = k) := by
    simp only [exteriorSum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : i ∈ s ∪ t
    · simp [hs]
    · simp only [hs, not_false_eq_true, true_and, ↓reduceIte]
      split_ifs <;> first | (simp only [add_zero, zero_add]; done) | (exfalso; omega)
  rw [regionalReplacementMatrix, hsum]
  abel

/-- The zero-based even bonds of the site region `[a,b+1)`: its last selected
bond is `b-1`, not `b`. ALVV, Definition 5.10's explicit regional sum. -/
def evenBonds (a b : ℕ) : Finset ℕ := (Finset.Ico a b).filter fun i ↦ i % 2 = 0

/-- The zero-based odd bonds in the same half-open bond interval. -/
def oddBonds (a b : ℕ) : Finset ℕ := (Finset.Ico a b).filter fun i ↦ i % 2 ≠ 0

private theorem mem_union_parityBonds {a b i : ℕ} :
    i ∈ evenBonds a b ∪ oddBonds a b ↔ a ≤ i ∧ i < b := by
  simp only [evenBonds, oddBonds, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
  omega

/-- Only one of the two parity products contains the bond crossing a cut, so their ranks at the
cut add up to at most `q² + 1`. ALVV, Theorem 5.14(2). -/
theorem rank_evenBonds_add_rank_oddBonds_le
    {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hq : 1 ≤ q)
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (a b m k : ℕ) :
    operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k)
        (regionalProjectionMatrix h (evenBonds a b) m)) +
      operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k)
        (regionalProjectionMatrix h (oddBonds a b) m)) ≤ q ^ 2 + 1 := by
  have hsq (s : Finset ℕ) := rank_regionalProjectionMatrix_le_sq hq hh s m k
  by_cases hk : k % 2 = 0
  · have := rank_regionalProjectionMatrix_le_one hh (evenBonds a b) m k fun i _ hi ↦ by
      have := (Finset.mem_filter.mp hi).2
      omega
    have := hsq (oddBonds a b)
    omega
  · have := rank_regionalProjectionMatrix_le_one hh (oddBonds a b) m k fun i _ hi ↦ by
      have := (Finset.mem_filter.mp hi).2
      omega
    have := hsq (evenBonds a b)
    omega

/-- At a cut inside the region, the two parity products add at most `q² + 1` to the rank of the
exterior sum with two identities. -/
private theorem rank_inside_le
    {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hq : 1 ≤ q)
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) {a b m k r : ℕ} (hin : a < k ∧ k ≤ b)
    (hr : cutRank k (exteriorSum h (evenBonds a b ∪ oddBonds a b) m (· + 1 < k) +
      exteriorSum h (evenBonds a b ∪ oddBonds a b) m (k ≤ ·) + 1 + 1) ≤ r) :
    cutRank k (regionalReplacementMatrix h (evenBonds a b) (oddBonds a b) m) ≤
      r + (q ^ 2 + 1) := by
  rw [regionalReplacementMatrix_split h _ _ m k, exteriorSum_eq_zero h (P := (· + 1 = k))
    fun i _ hi ↦ mem_union_parityBonds.mpr (by omega), add_zero]
  refine (operatorSchmidtRank_cutOperator_sub_le _ _ _).trans
    ((Nat.add_le_add_right (operatorSchmidtRank_cutOperator_sub_le _ _ _) _).trans ?_)
  rw [add_assoc]
  exact Nat.add_le_add hr (rank_evenBonds_add_rank_oddBonds_le hq hh a b m k)

/-- At a cut outside the region, both parity products lie on one side of the cut. -/
private theorem rank_outside_le
    {h : ℕ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hq : 1 ≤ q)
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) {a b m k : ℕ} (hout : ¬(a < k ∧ k ≤ b)) :
    cutRank k (regionalReplacementMatrix h (evenBonds a b) (oddBonds a b) m) ≤ q ^ 2 + 2 := by
  have hl := exteriorSum_mem hh (evenBonds a b ∪ oddBonds a b) m (P := (· + 1 < k))
    fun _ ↦ edge_subset_left
  have hr := exteriorSum_mem hh (evenBonds a b ∪ oddBonds a b) m (P := (k ≤ ·))
    fun _ ↦ edge_subset_right
  have hc : exteriorSum h (evenBonds a b ∪ oddBonds a b) m (· + 1 = k) ∈
      𝒮 (interval L (k - 1) (k - 1 + 2)) :=
    exteriorSum_mem hh _ m fun i hi ↦ by rw [show k - 1 = i by omega]
  -- the exterior terms on one side absorb both identities and both parity products
  have hside (D : Finset (Fin L)) {X} (hX : X ∈ 𝒮 D)
      (hD : ∀ i, a ≤ i → i < b → interval L i (i + 2) ⊆ D) :
      X + 1 + 1 - regionalProjectionMatrix h (evenBonds a b) m -
        regionalProjectionMatrix h (oddBonds a b) m ∈ 𝒮 D := by
    refine sub_mem (sub_mem (add_mem (add_mem hX (one_mem _)) (one_mem _)) ?_) ?_ <;>
    · refine regionalProjectionMatrix_supported hh _ m D fun i _ hi ↦ ?_
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      exact hD i hi.1 hi.2
  rw [regionalReplacementMatrix_split h _ _ m k, add_comm (q ^ 2)]
  refine (cutRank_add_le _ _ _).trans (Nat.add_le_add ?_ (edge_rank_le_sq hq hc))
  rcases (by omega : k ≤ a ∨ b < k) with hk | hk
  · exact cutRank_le_two hl (hside _ hr fun i hi _ ↦ edge_subset_right (hk.trans hi)) (by abel)
  · exact cutRank_le_two (hside _ hl fun i _ hi ↦ edge_subset_left (by omega)) hr (by abel)

/-- Extend the finite list of chain bonds by zero. This makes support assumptions
refer only to the original terms, including when the chain has no bonds. -/
noncomputable def bondTermExtension {m : ℕ}
    (h : Fin m → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (i : ℕ) :
    Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := if hi : i < m then h ⟨i, hi⟩ else 0

/-- Extending by zero preserves the nearest-neighbor supports. -/
theorem bondTermExtension_supported {m : ℕ}
    {h : Fin m → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (i : ℕ) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (bondTermExtension h i)
      (interval L i (i + 2)) := by
  classical
  unfold bondTermExtension
  split
  · exact hh _
  · exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- The corrected all-cut bound `q²+3` for a finite family of nearest-neighbor
terms. No hypothesis is imposed on nonexistent bonds or on a supplied decomposition.
ALVV, Theorem 5.14(2), corrected for interior intervals. -/
theorem rank_regionalReplacementMatrix_le_sq_add_three {m : ℕ}
    (h : Fin m → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hq : 1 ≤ q)
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (a b k : ℕ) :
    operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k)
      (regionalReplacementMatrix (bondTermExtension h) (evenBonds a b) (oddBonds a b) m)) ≤
      q ^ 2 + 3 := by
  have hh := bondTermExtension_supported hh
  by_cases hin : a < k ∧ k ≤ b
  · exact (rank_inside_le hq hh hin (r := 2) (cutRank_le_two
      (add_mem (exteriorSum_mem hh (evenBonds a b ∪ oddBonds a b) m fun _ ↦ edge_subset_left)
        (one_mem _))
      (add_mem (exteriorSum_mem hh (evenBonds a b ∪ oddBonds a b) m fun _ ↦ edge_subset_right)
        (one_mem _)) (by abel))).trans (by omega)
  · exact (rank_outside_le hq hh hin).trans (by omega)

/-- The source bound `q²+2` holds for every cut of the prefix/suffix replacement.
ALVV, Theorem 5.14(2), with the boundary-region scope stated explicitly. -/
theorem rank_regionalReplacementMatrix_le_sq_add_two_of_boundary {m : ℕ}
    (h : Fin m → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (hq : 1 ≤ q)
    (hh : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i)
      (interval L i (i + 2))) (a b k : ℕ) (hboundary : a = 0 ∨ m ≤ b) :
    operatorSchmidtRank (ManyBody.cutOperator (interval L 0 k)
      (regionalReplacementMatrix (bondTermExtension h) (evenBonds a b) (oddBonds a b) m)) ≤
      q ^ 2 + 2 := by
  have hh := bondTermExtension_supported hh
  by_cases hin : a < k ∧ k ≤ b
  · refine (rank_inside_le hq hh hin (r := 1) (cutRank_le_one ?_)).trans (by omega)
    rcases hboundary with ha | hb
    · right
      rw [exteriorSum_eq_zero _ (P := (· + 1 < k))
        fun i _ hi ↦ mem_union_parityBonds.mpr (by omega), zero_add]
      exact add_mem (add_mem (exteriorSum_mem hh _ m fun _ ↦ edge_subset_right) (one_mem _))
        (one_mem _)
    · left
      rw [exteriorSum_eq_zero _ (P := (k ≤ ·))
        fun i _ hi ↦ mem_union_parityBonds.mpr (by omega), add_zero]
      exact add_mem (add_mem (exteriorSum_mem hh _ m fun _ ↦ edge_subset_left) (one_mem _))
        (one_mem _)
  · exact rank_outside_le hq hh hin

end TNLean.MPS.AreaLaw.ALVV
