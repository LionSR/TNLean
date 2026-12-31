/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Tree.TreeEntropy
public import TNLean.Algebra.QubitBasics
import QICLean.Algebra.Hermitian.EigenvalueTracePower
import QICLean.Analysis.FunctionalCalculus.TraceCFC
import QICLean.Entropy.Renyi.VonNeumannBound
import QICLean.Analysis.Real.ComplexSqrt

/-!
# A tree tensor network with logarithmic entropy

A tree of isometries of virtual dimension four on `4^m` sites whose first `L` sites, for some
`1 ≤ L ≤ 4^m`, have entropy at least `m log 4`, so at least `log L`. With the upper bound of
`MPSPreparation.IsometryTree.vonNeumannEntropy_interval_le` this shows that the entropy of an
interval in a tree tensor network can grow with the logarithm of its length, and not faster.

The virtual index is a pair of bits. A vertex passes the first bit to the first bit of
the left
descendant, the second bit to the first bit of the right descendant, and puts the two remaining
bits in a maximally entangled state. So the vertex entangles the second and the fourth
quarter of
its sites. The cut lies near two thirds of the tree, and alternately near one third and two thirds
of the subtrees that contain it, so it separates such a pair at every depth.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 523 (Section II.F) and line 1003 (Section III)]
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

namespace MPSPreparation.IsometryTree

variable {d χ h n : ℕ}

/-- The purity of the sites in `S`, with the four indices at the root open. -/
noncomputable def openPurity (T : IsometryTree d χ 1 h n) (S : Fin n → Prop) [DecidablePred S]
    (i j k l : Fin χ) : ℂ :=
  ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
    T.matrix x i * star (T.matrix (fun s ↦ if S s then y s else x s) j) *
      (T.matrix y k * star (T.matrix (fun s ↦ if S s then x s else y s) l))

private lemma sum_star_mul_matrix (T : IsometryTree d χ 1 h n) (i j : Fin χ) :
    ∑ x, T.matrix x i * star (T.matrix x j) = if i = j then 1 else 0 := by
  have h : ∑ x, star (T.matrix x j) * T.matrix x i = if j = i then 1 else 0 := by
    have h0 := congrFun (congrFun (show T.matrixᴴ * T.matrix = 1 from T.isIsometry_matrix) j) i
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h0
  simp only [mul_comm (T.matrix _ i), h, eq_comm]

private lemma openPurity_of_forall (T : IsometryTree d χ 1 h n) (S : Fin n → Prop)
    [DecidablePred S] (hS : ∀ s, S s) (i j k l : Fin χ) :
    T.openPurity S i j k l = (if i = l then 1 else 0) * if k = j then 1 else 0 := by
  rw [← T.sum_star_mul_matrix, ← T.sum_star_mul_matrix, Finset.sum_mul_sum]
  simp only [openPurity, hS, ite_true]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma openPurity_of_forall_not (T : IsometryTree d χ 1 h n) (S : Fin n → Prop)
    [DecidablePred S] (hS : ∀ s, ¬S s) (i j k l : Fin χ) :
    T.openPurity S i j k l = (if i = j then 1 else 0) * if k = l then 1 else 0 := by
  rw [← T.sum_star_mul_matrix, ← T.sum_star_mul_matrix, Finset.sum_mul_sum]
  simp only [openPurity, hS, ite_false]

private lemma openPurity_congr (T : IsometryTree d χ 1 h n) {S S' : Fin n → Prop}
    [DecidablePred S] [DecidablePred S'] (hS : ∀ s, S s ↔ S' s) (i j k l : Fin χ) :
    T.openPurity S i j k l = T.openPurity S' i j k l := by
  simp only [openPurity, hS]

private lemma mul_four_sums {E : Type*} [Fintype E] (a b c e : E → ℂ) :
    (∑ x, a x) * (∑ x, b x) * ((∑ x, c x) * ∑ x, e x) =
      ∑ x : E × E × E × E, a x.1 * b x.2.1 * (c x.2.2.1 * e x.2.2.2) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma openPurity_fork {n₁ n₂ : ℕ} (l : IsometryTree d χ 1 h n₁)
    (r : IsometryTree d χ 1 h n₂) (W : Matrix (Fin 2 → Fin χ) (Fin χ) ℂ) (hW : W.IsIsometry)
    (S : Fin (n₁ + n₂) → Prop) [DecidablePred S] (i j k m : Fin χ) :
    (fork l r W hW).openPurity S i j k m =
      ∑ e₁, W e₁ i * ∑ e₂, star (W e₂ j) * ∑ e₃, W e₃ k * ∑ e₄, star (W e₄ m) *
        (l.openPurity (fun s ↦ S (Fin.castAdd n₂ s)) (e₁ 0) (e₂ 0) (e₃ 0) (e₄ 0) *
          r.openPurity (fun s ↦ S (Fin.natAdd n₁ s)) (e₁ 1) (e₂ 1) (e₃ 1) (e₄ 1)) := by
  let E := Fin 2 → Fin χ
  let L (p : (Fin n₁ → Fin d) × (Fin n₁ → Fin d)) (e : E × E × E × E) : ℂ :=
    l.matrix p.1 (e.1 0) *
      star (l.matrix (fun s ↦ if S (Fin.castAdd n₂ s) then p.2 s else p.1 s) (e.2.1 0)) *
      (l.matrix p.2 (e.2.2.1 0) *
        star (l.matrix (fun s ↦ if S (Fin.castAdd n₂ s) then p.1 s else p.2 s) (e.2.2.2 0)))
  let R (p : (Fin n₂ → Fin d) × (Fin n₂ → Fin d)) (e : E × E × E × E) : ℂ :=
    r.matrix p.1 (e.1 1) *
      star (r.matrix (fun s ↦ if S (Fin.natAdd n₁ s) then p.2 s else p.1 s) (e.2.1 1)) *
      (r.matrix p.2 (e.2.2.1 1) *
        star (r.matrix (fun s ↦ if S (Fin.natAdd n₁ s) then p.1 s else p.2 s) (e.2.2.2 1)))
  let w (e : E × E × E × E) : ℂ := W e.1 i * (star (W e.2.1 j) * (W e.2.2.1 k * star (W e.2.2.2 m)))
  have hR : ∑ e₁, W e₁ i * ∑ e₂, star (W e₂ j) * ∑ e₃, W e₃ k * ∑ e₄, star (W e₄ m) *
        (l.openPurity (fun s ↦ S (Fin.castAdd n₂ s)) (e₁ 0) (e₂ 0) (e₃ 0) (e₄ 0) *
          r.openPurity (fun s ↦ S (Fin.natAdd n₁ s)) (e₁ 1) (e₂ 1) (e₃ 1) (e₄ 1)) =
      ∑ e, w e * ((∑ p, L p e) * ∑ p, R p e) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, w, L, R, openPurity, mul_assoc]
    rfl
  have key (l₁ l₂ l₃ l₄ r₁ r₂ r₃ r₄ w₁ w₂ w₃ w₄ : ℂ) :
      l₁ * r₁ * w₁ * (l₂ * r₂ * w₂) * (l₃ * r₃ * w₃ * (l₄ * r₄ * w₄)) =
        w₁ * (w₂ * (w₃ * w₄)) * (l₁ * l₂ * (l₃ * l₄) * (r₁ * r₂ * (r₃ * r₄))) := by ring
  have hL : (fork l r W hW).openPurity S i j k m =
      ∑ p : ((Fin n₁ → Fin d) × (Fin n₁ → Fin d)) × ((Fin n₂ → Fin d) × (Fin n₂ → Fin d)),
        ∑ e, w e * (L p.1 e * R p.2 e) := by
    rw [openPurity, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv ((Equiv.prodCongr (Fin.appendEquiv n₁ n₂).symm
      (Fin.appendEquiv n₁ n₂).symm).trans (Equiv.prodProdProdComm _ _ _ _)) _ _ fun p ↦ ?_
    simp only [matrix_fork_apply, star_sum]
    rw [mul_four_sums]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [star_mul']
    exact key _ _ _ _ _ _ _ _ _ _ _ _
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum]

/-- The two indices after the vertex, for the bits `i` at the root and the bit `c` of
the new
pair. -/
private def pairIndex (i : Fin 4) (c : Fin 2) : Fin 2 → Fin 4 :=
  ![Fin.twoProdEquiv ((Fin.twoProdEquiv.symm i).1, c), Fin.twoProdEquiv ((Fin.twoProdEquiv.symm
      i).2, c)]

private lemma pairIndex_injective {i j : Fin 4} {c c' : Fin 2} :
    pairIndex i c = pairIndex j c' ↔ i = j ∧ c = c' := by
  revert i j c c'
  decide

/-- The vertex: the two bits at the root go to the first bits of the
descendants, and the second
bits of the descendants are maximally entangled. -/
private noncomputable def pairVertex : Matrix (Fin 2 → Fin 4) (Fin 4) ℂ :=
  .of fun e i ↦ ∑ c, if e = pairIndex i c then ((√2 : ℝ) : ℂ)⁻¹ else 0

private lemma star_pairVertex (e : Fin 2 → Fin 4) (i : Fin 4) :
    star (pairVertex e i) = pairVertex e i := by
  simp only [pairVertex, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

private lemma sum_pairVertex (i : Fin 4) (f : (Fin 2 → Fin 4) → ℂ) :
    ∑ e, pairVertex e i * f e = ((√2 : ℝ) : ℂ)⁻¹ * ∑ c, f (pairIndex i c) := by
  simp only [pairVertex, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [ite_mul]

private lemma pairVertex_isIsometry : pairVertex.IsIsometry := by
  change pairVertexᴴ * pairVertex = 1
  ext j i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_pairVertex, Matrix.one_apply]
  simp only [mul_comm (pairVertex _ j), sum_pairVertex]
  simp only [pairVertex, Matrix.of_apply, pairIndex_injective, Fin.sum_univ_two]
  by_cases hij : i = j
  · subst hij
    have h : ((√2 : ℝ) : ℂ)⁻¹ * (((√2 : ℝ) : ℂ)⁻¹ + ((√2 : ℝ) : ℂ)⁻¹) = 1 := by
      linear_combination 2 * (Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two)
    simpa using h
  · simp [hij, Ne.symm hij, eq_comm]

/-- The number of leaves. -/
private def leaves : ℕ → ℕ
  | 0 => 1
  | h + 1 => leaves h + leaves h

private lemma leaves_eq (h : ℕ) : leaves h = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [leaves, ih, pow_succ, mul_two]

/-- The identity, from the index of a leaf to its site. -/
private def leafMatrix : Matrix (Fin 1 → Fin 4) (Fin 4) ℂ := .of fun x i ↦ if x 0 = i then 1 else 0

private lemma leafMatrix_isIsometry : leafMatrix.IsIsometry := by
  change leafMatrixᴴ * leafMatrix = 1
  ext j i
  rw [Matrix.mul_apply, ← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  simp only [leafMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  revert i j
  simp [Fin.forall_fin_succ]

/-- The tree with the vertex `pairVertex` everywhere. -/
private noncomputable def pairTree : (h : ℕ) → IsometryTree 4 4 1 h (leaves h)
  | 0 => leaf leafMatrix leafMatrix_isIsometry one_pos le_rfl
  | h + 1 => fork (pairTree h) (pairTree h) pairVertex pairVertex_isIsometry

/-- The position of the cut. -/
private def cutPosition : ℕ → ℕ
  | 0 => 1
  | m + 1 => leaves (2 * m + 1) + cutPosition m

private lemma cutPosition_le (m : ℕ) : cutPosition m ≤ leaves (2 * m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change leaves (2 * m + 1) + cutPosition m ≤
      leaves (2 * m + 1) + (leaves (2 * m) + leaves (2 * m))
    omega

private lemma cutPosition_pos (m : ℕ) : 0 < cutPosition m := by
  cases m <;> simp [cutPosition, leaves_eq]

private lemma openPurity_pairTree (m : ℕ) (i j k l : Fin 4) :
    (pairTree (2 * m)).openPurity (fun s ↦ s.val < cutPosition m) i j k l =
      (4 : ℂ)⁻¹ ^ m * ((if i = l then 1 else 0) * if k = j then 1 else 0) := by
  induction m generalizing i j k l with
  | zero =>
    rw [openPurity_of_forall, pow_zero, one_mul]
    exact fun s ↦ s.isLt
  | succ m ih =>
    have hA (i j k l : Fin 4) : (pairTree (2 * m + 1)).openPurity (fun s ↦ s.val < cutPosition m)
        i j k l = 2⁻¹ * (4 : ℂ)⁻¹ ^ m *
          (((if (Fin.twoProdEquiv.symm i).1 = (Fin.twoProdEquiv.symm l).1 then 1 else 0) *
            if (Fin.twoProdEquiv.symm k).1 = (Fin.twoProdEquiv.symm j).1 then 1 else 0) *
          ((if (Fin.twoProdEquiv.symm i).2 = (Fin.twoProdEquiv.symm j).2 then 1 else 0) *
            if (Fin.twoProdEquiv.symm k).2 = (Fin.twoProdEquiv.symm l).2 then 1 else 0)) := by
      have h1 (i j k l : Fin 4) : (pairTree (2 * m)).openPurity
          (fun s ↦ (Fin.castAdd (leaves (2 * m)) s).val < cutPosition m) i j k l = _ := ih i j k l
      have h2 (i j k l : Fin 4) := (pairTree (2 * m)).openPurity_of_forall_not
        (fun s ↦ (Fin.natAdd (leaves (2 * m)) s).val < cutPosition m)
        (fun s ↦ by have := cutPosition_le m; simp only [Fin.val_natAdd]; omega) i j k l
      refine (openPurity_fork (pairTree (2 * m)) (pairTree (2 * m)) pairVertex
        pairVertex_isIsometry (fun s ↦ s.val < cutPosition m) i j k l).trans ?_
      simp only [star_pairVertex, sum_pairVertex, h1, h2]
      have hr := (Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two)
      generalize ((√2 : ℝ) : ℂ)⁻¹ = r at hr
      generalize (4 : ℂ)⁻¹ ^ m = q
      simp only [pairIndex, Matrix.cons_val_zero, Matrix.cons_val_one,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases e1 : (Fin.twoProdEquiv.symm i).1 = (Fin.twoProdEquiv.symm l).1 <;>
      by_cases e2 : (Fin.twoProdEquiv.symm k).1 = (Fin.twoProdEquiv.symm j).1 <;>
      by_cases e3 : (Fin.twoProdEquiv.symm i).2 = (Fin.twoProdEquiv.symm j).2 <;>
      by_cases e4 : (Fin.twoProdEquiv.symm k).2 = (Fin.twoProdEquiv.symm l).2 <;>
      simp [e1, e2, e3, e4]
      linear_combination (2 * q * (r * r + 2⁻¹)) * hr
    have h1 (i j k l : Fin 4) : (pairTree (2 * m + 1)).openPurity
        (fun s ↦ (Fin.natAdd (leaves (2 * m + 1)) s).val < cutPosition (m + 1)) i j k l = _ :=
      ((pairTree (2 * m + 1)).openPurity_congr
        (fun s ↦ by simp only [Fin.val_natAdd, cutPosition]; omega) i j k l).trans (hA i j k l)
    have h2 (i j k l : Fin 4) := (pairTree (2 * m + 1)).openPurity_of_forall
      (fun s ↦ (Fin.castAdd (leaves (2 * m + 1)) s).val < cutPosition (m + 1))
      (fun s ↦ by simp only [Fin.val_castAdd, cutPosition]; omega) i j k l
    refine (openPurity_fork (pairTree (2 * m + 1)) (pairTree (2 * m + 1)) pairVertex
      pairVertex_isIsometry (fun s ↦ s.val < cutPosition (m + 1)) i j k l).trans ?_
    simp only [star_pairVertex, sum_pairVertex, h1, h2]
    have hr := (Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two)
    generalize ((√2 : ℝ) : ℂ)⁻¹ = r at hr
    rw [pow_succ]
    generalize (4 : ℂ)⁻¹ ^ m = q
    have hi (i j : Fin 4) : i = j ↔ (Fin.twoProdEquiv.symm i).1 = (Fin.twoProdEquiv.symm j).1 ∧
        (Fin.twoProdEquiv.symm i).2 = (Fin.twoProdEquiv.symm j).2 := by
            rw [← Prod.ext_iff, Fin.twoProdEquiv.symm.injective.eq_iff]
    simp only [hi i l, hi k j]
    simp only [pairIndex, Matrix.cons_val_zero, Matrix.cons_val_one,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Equiv.symm_apply_apply]
    by_cases e1 : (Fin.twoProdEquiv.symm i).1 = (Fin.twoProdEquiv.symm l).1 <;>
    by_cases e2 : (Fin.twoProdEquiv.symm k).1 = (Fin.twoProdEquiv.symm j).1 <;>
    by_cases e3 : (Fin.twoProdEquiv.symm i).2 = (Fin.twoProdEquiv.symm l).2 <;>
    by_cases e4 : (Fin.twoProdEquiv.symm k).2 = (Fin.twoProdEquiv.symm j).2 <;>
    simp [e1, e2, e3, e4]
    linear_combination (q * (r * r + 2⁻¹)) * hr

/-- The purity of the reduced density matrix. -/
private lemma trace_regionMatrix_mul_self [NeZero χ] (T : IsometryTree d χ 1 h n)
    (S : Finset (Fin n)) (i : Fin χ) :
    (regionMatrix (β := fun _ ↦ Fin d) (vecMulVec (T.matrix *ᵥ Pi.single i 1)
        (star (T.matrix *ᵥ Pi.single i 1))) S *
      regionMatrix (β := fun _ ↦ Fin d) (vecMulVec (T.matrix *ᵥ Pi.single i 1)
        (star (T.matrix *ᵥ Pi.single i 1))) S).trace = T.openPurity (· ∈ S) i i i i := by
  let e := cutEquiv (fun _ ↦ Fin d) S
  rw [openPurity, ← Fintype.sum_prod_type', ← (Equiv.prodCongr e.symm e.symm).sum_comp]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, regionMatrix_apply, vecMulVec_apply,
    Pi.star_apply, Matrix.mulVec_single_one, Matrix.col_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x' _ ↦
    Finset.sum_congr rfl fun y' _ ↦ ?_
  have hg (x x' : RegionConfig (fun _ ↦ Fin d) S) (y y' : ComplConfig (fun _ ↦ Fin d) S) :
      (fun s ↦ if s ∈ S then e.symm (x', y') s else e.symm (x, y) s) = e.symm (x', y) := by
    funext s
    by_cases hs : s ∈ S <;> simp [e, hs]
  simp only [Equiv.prodCongr_apply, Prod.map, hg]
  rfl

/-- **The entropy of an interval in a tree can grow logarithmically.** For every `m` there is a tree
of isometries of virtual dimension four on `4^m` sites, a unit vector at its root, and a length
`1 ≤ L ≤ 4^m`, such that the entropy of the first `L` sites is at least `m log 4`, so at least
`log L`. Source: CPGSV21, lines 523 and 1003. -/
theorem exists_log_le_vonNeumannEntropy (m : ℕ) :
    ∃ (n : ℕ) (T : IsometryTree 4 4 1 (2 * m) n) (v : Fin 4 → ℂ) (L : ℕ),
      n = 4 ^ m ∧ star v ⬝ᵥ v = 1 ∧ 1 ≤ L ∧ L ≤ n ∧
        m * Real.log 4 ≤ vonNeumannEntropy (regionMatrix (β := fun _ ↦ Fin 4)
          (vecMulVec (T.matrix *ᵥ v) (star (T.matrix *ᵥ v))) {i | i.val < L})
          (regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star _) _).isHermitian ∧
        Real.log L ≤ vonNeumannEntropy (regionMatrix (β := fun _ ↦ Fin 4)
          (vecMulVec (T.matrix *ᵥ v) (star (T.matrix *ᵥ v))) {i | i.val < L})
          (regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star _) _).isHermitian := by
  have hn : leaves (2 * m) = 4 ^ m := by rw [leaves_eq, pow_mul]; norm_num
  have hv : star (Pi.single 0 1 : Fin 4 → ℂ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  let T := pairTree (2 * m)
  let ψ := T.matrix *ᵥ Pi.single 0 1
  have hS : m * Real.log 4 ≤ vonNeumannEntropy (regionMatrix (β := fun _ ↦ Fin 4)
      (vecMulVec ψ (star ψ)) {i | i.val < cutPosition m})
      (regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star _) _).isHermitian := by
    set ρ := regionMatrix (β := fun _ ↦ Fin 4) (vecMulVec ψ (star ψ))
      {i | i.val < cutPosition m} with hρ
    have hpos : ρ.PosSemidef := regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star _) _
    have htr : ρ.trace = 1 := by
      rw [hρ, trace_regionMatrix, trace_vecMulVec, dotProduct_comm]
      exact T.star_mulVec_dotProduct_mulVec hv
    have h2 : (ρ * ρ).trace = (4 : ℂ)⁻¹ ^ m := by
      rw [hρ, trace_regionMatrix_mul_self, openPurity_congr _
        (S' := fun s ↦ s.val < cutPosition m) (fun s ↦ by simp), openPurity_pairTree]
      simp
    refine le_trans (le_of_eq ?_) (renyiEntropy_le_vonNeumannEntropy_of_one_lt hpos.isHermitian
      hpos.eigenvalues_nonneg ?_ one_lt_two)
    · have h3 : (hpos.isHermitian.cfc fun x ↦ x ^ (2 : ℝ)).trace.re = (4 : ℝ)⁻¹ ^ m := by
        have h4 := hpos.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2
        rw [pow_two, h2] at h4
        change RCLike.re (hpos.isHermitian.cfc fun x ↦ x ^ (2 : ℝ)).trace = _
        rw [hpos.isHermitian.trace_cfc_eq_sum_re]
        simp only [Real.rpow_two]
        apply Complex.ofReal_injective
        simpa using h4.symm
      rw [renyiEntropy, ite_eq_right two_ne_zero, ite_eq_right (by norm_num), h3, Real.log_pow,
        Real.log_inv]
      ring
    · have h5 := congrArg Complex.re (hpos.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr)
      simpa using h5
  refine ⟨_, pairTree (2 * m), Pi.single 0 1, cutPosition m, hn, hv, cutPosition_pos m,
    cutPosition_le m, hS, le_trans ?_ hS⟩
  rw [← Real.log_pow]
  refine Real.log_le_log (by exact_mod_cast cutPosition_pos m) ?_
  exact_mod_cast (cutPosition_le m).trans_eq hn

end MPSPreparation.IsometryTree
