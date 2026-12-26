/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.Chain.TwoCutEdgeSupports
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import TNLean.MPS.AreaLaw.Spectral.TwoWindowPolynomialRank
import QICLean.Algebra.OperatorSchmidt.Bounds

/-!
# Rank of a polynomial of the two-window family at one cut

A cut inside one bulk region meets only the bulk operator of that region and the two terms of
the family that cross the cut. Across such a cut the sum of the family has operator Schmidt rank
at most `B + 2`, where `B` bounds the rank of the bulk operator, so every polynomial of degree at
most `k` has rank at most `(B + 2) ^ (k + 1)`. This gives Theorem 4.2, item 4, of ALVV at cuts in
the middle, left and right regions of the two-window family. Padding a single window with
zero-interaction spectators gives the single-window bound at one cut used for AKLV, Lemma 4.2, and
padding the chain on both sides gives the bound across an interval at any distance from its ends.

## References

ALVV, arXiv:1602.08828v2, `thm:Cheby-AGSP`, item 4, lines 825–826 and 848, and
`eq:H-mid-cut`, lines 813–821.
-/

@[expose] public section

open ManyBody (interval interval_mono mem_interval)

open Matrix
open scoped BigOperators Kronecker

/-! ### Cuts inside one bulk region -/

noncomputable section
namespace TNLean.MPS.AreaLaw


/-- **Rank of a polynomial at a cut inside one bulk region.** Let `H = ∑ β, F β` be a finite
sum of operators on `ι → Fin q`, and let `S` be a set of sites. Suppose that every term other
than `F β₀` acts on `S` or on its complement, and that `F β₀` has operator Schmidt rank at most
`B` across `(S, Sᶜ)`. Then every polynomial `P(H)` of degree at most `k` has operator Schmidt
rank at most `(B + 2) ^ (k + 1)` across `(S, Sᶜ)`.

This is the argument of ALVV, arXiv:1602.08828v2, Theorem `thm:Cheby-AGSP`, item 4,
lines 825–826, with proof at line 848: across the cut, `H` has rank at most `B + 2`, and `P(H)`
is a combination of the powers `H ^ j` with `j ≤ k`. -/
theorem operatorSchmidtRank_aeval_sum_le_pow_of_bulk
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {q : ℕ} [DecidableEq (ι → Fin q)]
    (S : Finset ι)
    (F : α → Matrix (ι → Fin q) (ι → Fin q) ℂ) (β₀ : α)
    (hside : ∀ β, β ≠ β₀ → F β ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S ∨
      F β ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (Sᶜ : Finset ι))
    {B : ℕ} (hB : operatorSchmidtRank
        ((F β₀).reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) S) (ManyBody.cutEquiv (fun _ ↦ Fin q) S))
        ≤ B)
    (k : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ k) :
    operatorSchmidtRank ((Polynomial.aeval (∑ β, F β) P).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q) S) (ManyBody.cutEquiv (fun _ ↦ Fin q) S)) ≤ (B + 2) ^
            (k + 1) := by
  classical
  let g := ManyBody.cutEquiv (fun _ ↦ Fin q) S
  let M := ∑ β, F β
  have htransport : (Polynomial.aeval M P).reindex g g =
      Polynomial.aeval (M.reindex g g) P := by
    simpa only [Matrix.coe_reindexAlgEquiv] using
      (Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv ℂ ℂ g) M P).symm
  -- The terms acting on `S` and those acting on `Sᶜ`.
  let s := (Finset.univ.erase β₀).filter fun β ↦ F β ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S
  let t := (Finset.univ.erase β₀).filter fun β ↦ F β ∉ ManyBody.supportedOperators (fun _ ↦ Fin q) S
  have hM : M = F β₀ + ((∑ β ∈ s, F β) + ∑ β ∈ t, F β) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.add_sum_erase _ _ (Finset.mem_univ β₀)]
  have hleft : (∑ β ∈ s, F β) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S :=
    sum_mem fun β hβ ↦ (Finset.mem_filter.mp hβ).2
  have hright : (∑ β ∈ t, F β) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (Sᶜ : Finset ι) := by
    refine sum_mem fun β hβ ↦ ?_
    obtain ⟨hβ, hnot⟩ := Finset.mem_filter.mp hβ
    exact (hside β (Finset.ne_of_mem_erase hβ)).resolve_left hnot
  obtain ⟨X, hX⟩ : ∃ X : Matrix (S → Fin q) (S → Fin q) ℂ,
      (∑ β ∈ s, F β).submatrix g.symm g.symm = X ⊗ₖ 1 := by
    obtain ⟨K, hK⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hleft
    exact ⟨K, by rw [hK]; exact ManyBody.cutOperator_place K⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix ({v // v ∉ S} → Fin q) ({v // v ∉ S} → Fin q) ℂ,
      (∑ β ∈ t, F β).submatrix g.symm g.symm = 1 ⊗ₖ Y := by
    obtain ⟨K, hK⟩ := ManyBody.exists_eq_one_kronecker_of_mem_supportedOperators
      (disjoint_compl_left : Disjoint Sᶜ S) hright
    exact ⟨K, by
      rw [hK, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]⟩
  have hrankM : operatorSchmidtRank (M.reindex g g) ≤ B + 2 := by
    rw [hM, Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_add]
    refine (operatorSchmidtRank_add_le _ _).trans ?_
    refine (Nat.add_le_add hB (operatorSchmidtRank_add_le _ _)).trans ?_
    have h1 : operatorSchmidtRank ((∑ β ∈ s, F β).submatrix g.symm g.symm) ≤ 1 := by
      rw [hX]
      exact operatorSchmidtRank_kronecker_le_one _ _
    have h2 : operatorSchmidtRank ((∑ β ∈ t, F β).submatrix g.symm g.symm) ≤ 1 := by
      rw [hY]
      exact operatorSchmidtRank_kronecker_le_one _ _
    omega
  rw [htransport]
  refine (Matrix.operatorSchmidtRank_aeval_le_sum (M.reindex g g) P k hdeg).trans ?_
  calc ∑ r ∈ Finset.range (k + 1), operatorSchmidtRank ((M.reindex g g) ^ r)
      ≤ ∑ r ∈ Finset.range (k + 1), (B + 2) ^ r :=
        Finset.sum_le_sum fun r _ ↦ (Matrix.operatorSchmidtRank_pow_le _ r).trans
          (Nat.pow_le_pow_left hrankM r)
    _ ≤ (B + 2) ^ (k + 1) :=
        (Nat.geomSum_lt (by omega) fun r hr ↦ Finset.mem_range.mp hr).le

/-- Sites of `[x, y)` with `c ≤ x` lie to the right of the cut `[0, c)`. -/
theorem coe_interval_subset_compl {L c x y : ℕ} (hcx : c ≤ x) :
    (interval L x y : Set (Fin L)) ⊆ ((interval L 0 c)ᶜ : Finset (Fin L)) := by
  intro i hi
  simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, mem_interval] at hi ⊢
  omega

/-- Sites of `[x, y)` with `y ≤ c` lie to the left of the cut `[0, c)`. -/
theorem coe_interval_subset_left {L c x y : ℕ} (hyc : y ≤ c) :
    (interval L x y : Set (Fin L)) ⊆ (interval L 0 c : Finset (Fin L)) :=
  Finset.coe_subset.mpr (interval_mono (Nat.zero_le x) hyc)

/-- An operator supported on `[x, y)` acts on one side of every cut that does not separate two
sites of `[x, y)`. -/
theorem mem_supportedOperators_side {L q : ℕ} {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    {c x y : ℕ}
    (hX : X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L x y : Finset (Fin L)))
    (hxy : y ≤ c ∨ c ≤ x) :
    X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L 0 c : Finset (Fin L)) ∨
      X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) ((interval L 0 c)ᶜ : Finset (Fin L)) :=
  hxy.imp (fun h ↦ ManyBody.supportedOperators_mono (coe_interval_subset_left h) hX)
    fun h ↦ ManyBody.supportedOperators_mono (coe_interval_subset_compl h) hX

/-- **Theorem 4.2, item 4** (ALVV, arXiv:1602.08828v2, `thm:Cheby-AGSP`, lines 825–826 and 848).
In the two-window family of `eq:H-mid-cut`, lines 813–821, consider the cut between sites `c - 1`
and `c`, inside one of the regions `J_L = [0, a]`, `J_M = [a + 2ℓ, b]` and `J_R = [b + 2ℓ, L)`. If
the bulk operator of that region has operator Schmidt rank at most `B` at this cut, then every
polynomial of degree at most `k` in `∑ α, F α` has operator Schmidt rank at most `(B + 2) ^ (k + 1)`
there.

For `B ≥ 2` this is at most `B ^ (2k + 2)`, the printed bound `B ^ O(k)`. The two boundary terms
cannot be absorbed when `B ≤ 1`; see
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_near_ground_slope.pdf. -/
theorem operatorSchmidtRank_aeval_two_window_bulk_cut_le
    {L q ℓ a b c B : ℕ} {F : TwoWindowLabel ℓ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hF : IsTwoWindowFamily a b F) (hab : a ≤ b)
    (hB : let R := fun i ↦ operatorSchmidtRank ((F (Sum.inr i)).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 c))
        (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 c)))
      (c ≤ a ∧ R 0 ≤ B) ∨ (a + 2 * ℓ + 1 ≤ c ∧ c ≤ b ∧ R 1 ≤ B) ∨ (b + 2 * ℓ + 1 ≤ c ∧ R 2 ≤ B))
    (k : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ k) :
    operatorSchmidtRank ((Polynomial.aeval (∑ α, F α) P).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 c))
            (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 c))) ≤
      (B + 2) ^ (k + 1) := by
  obtain ⟨i, hcut, hrank⟩ : ∃ i : Fin 3,
      (i = 0 ∧ c ≤ a ∨ i = 1 ∧ a + 2 * ℓ + 1 ≤ c ∧ c ≤ b ∨ i = 2 ∧ b + 2 * ℓ + 1 ≤ c) ∧
        operatorSchmidtRank ((F (Sum.inr i)).reindex
          (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 c))
          (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 c))) ≤ B := by
    rcases hB with ⟨h, hr⟩ | ⟨h, h', hr⟩ | ⟨h, hr⟩
    exacts [⟨0, by simp [h], hr⟩, ⟨1, by simp [h, h'], hr⟩, ⟨2, by simp [h], hr⟩]
  refine operatorSchmidtRank_aeval_sum_le_pow_of_bulk _ F (Sum.inr i) ?_ hrank k P hdeg
  rintro ((r | r) | j) hj
  · exact mem_supportedOperators_side (hF.left r) (by omega)
  · exact mem_supportedOperators_side (hF.right r) (by omega)
  · have hji : j ≠ i := fun h ↦ hj (congrArg Sum.inr h)
    fin_cases j
    · exact mem_supportedOperators_side hF.leftBulk (by simp at hji; omega)
    · exact mem_supportedOperators_side hF.middleBulk (by simp at hji; omega)
    · exact mem_supportedOperators_side hF.rightBulk (by simp at hji; omega)

end TNLean.MPS.AreaLaw
end

/-! ### A single cut through zero-interaction spectators

Zero-interaction spectator sites allow the two-window polynomial estimate to control a single
cut. Fixing the spectator configurations cannot increase operator Schmidt rank. Supporting AKLV,
arXiv:1301.1162v1, Lemma 4.2; the ordered-gap count includes the correction recorded at
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf. The explicit
bound is proportional to `w + k/(2*w)` in the exponent; the further optimization over the window
width is separate. -/

open ManyBody (interval mem_interval)

open Matrix QuantumCircuit
open TNLean.MPS.AreaLaw
open scoped BigOperators

noncomputable section

namespace TNLean.MPS.AreaLaw.AKLV

/-- Restricting spectator sites to fixed configurations recovers the
original cut operator without increasing its operator Schmidt rank. -/
theorem operatorSchmidtRank_le_placeAlong
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {q : ℕ} (e : V ↪ W) (A : Finset V) (B : Finset W)
    (hAB : ∀ v, e v ∈ B ↔ v ∈ A) (τ : W → Fin q)
    (K : Matrix (V → Fin q) (V → Fin q) ℂ) :
    operatorSchmidtRank (K.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) A)
        (ManyBody.cutEquiv (fun _ ↦ Fin q) A)) ≤
      operatorSchmidtRank ((ManyBody.placeAlong (X := fun _ ↦ Fin q) e K).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q) B) (ManyBody.cutEquiv (fun _ ↦ Fin q) B)) := by
  classical
  let eA : A → B := fun i ↦ ⟨e i, (hAB i).mpr i.property⟩
  let eC : {v // v ∉ A} → {v // v ∉ B} := fun i ↦ ⟨e i, fun h ↦ i.property ((hAB i).mp h)⟩
  have heA : Function.Injective eA := fun i j hij ↦
    Subtype.ext (e.injective (congrArg Subtype.val hij))
  have heC : Function.Injective eC := fun i j hij ↦
    Subtype.ext (e.injective (congrArg Subtype.val hij))
  let f : (A → Fin q) → (B → Fin q) := fun x ↦
    Function.extend eA x (fun j ↦ τ j)
  let g : ({v // v ∉ A} → Fin q) → ({v // v ∉ B} → Fin q) := fun x ↦
    Function.extend eC x (fun j ↦ τ j)
  have hread (x : A → Fin q) (y : {v // v ∉ A} → Fin q) :
      (ManyBody.cutEquiv (fun _ ↦ Fin q) B).symm (f x, g y) ∘ e =
          (ManyBody.cutEquiv (fun _ ↦ Fin q) A).symm (x, y) := by
    funext i
    by_cases hi : i ∈ A
    · have hei : e i ∈ B := (hAB i).mpr hi
      simp only [Function.comp_apply,
        ManyBody.cutEquiv_symm_apply_mem _ _ hei,
        ManyBody.cutEquiv_symm_apply_mem _ _ hi]
      exact heA.extend_apply x (fun j ↦ τ j) ⟨i, hi⟩
    · have hei : e i ∉ B := fun h ↦ hi ((hAB i).mp h)
      simp only [Function.comp_apply,
        ManyBody.cutEquiv_symm_apply_not_mem _ _ hei,
        ManyBody.cutEquiv_symm_apply_not_mem _ _ hi]
      exact heC.extend_apply y (fun j ↦ τ j) ⟨i, hi⟩
  have hout (x : A → Fin q) (y : {v // v ∉ A} → Fin q) (j : W)
      (hj : ∀ i, e i ≠ j) : (ManyBody.cutEquiv (fun _ ↦ Fin q) B).symm (f x, g y) j = τ j := by
    by_cases hB : j ∈ B
    · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hB]
      exact Function.extend_apply' (f := eA) x (fun j ↦ τ j) ⟨j, hB⟩ (by
        rintro ⟨i, hi⟩
        exact hj i (congrArg Subtype.val hi))
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hB]
      exact Function.extend_apply' (f := eC) y (fun j ↦ τ j) ⟨j, hB⟩ (by
        rintro ⟨i, hi⟩
        exact hj i (congrArg Subtype.val hi))
  have hmatrix : K.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) A)
      (ManyBody.cutEquiv (fun _ ↦ Fin q) A) =
      ((ManyBody.placeAlong (X := fun _ ↦ Fin q) e K).reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q) B) (ManyBody.cutEquiv (fun _ ↦ Fin q) B)).submatrix
            (Prod.map f g) (Prod.map f g) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [reindex_apply, submatrix_apply, ManyBody.placeAlong_apply, Prod.map]
    rw [ite_eq_left (show ∀ j, (∀ i, e i ≠ j) → (ManyBody.cutEquiv (fun _ ↦ Fin q) B).symm
        (f x₁, g x₂) j =
        (ManyBody.cutEquiv (fun _ ↦ Fin q) B).symm (f y₁, g y₂) j from
        fun j hj ↦ (hout x₁ x₂ j hj).trans (hout y₁ y₂ j hj).symm)]
    exact congrArg₂ K (hread x₁ x₂).symm (hread y₁ y₂).symm
  rw [hmatrix]
  exact operatorSchmidtRank_submatrix_prod_le _ f f g g

/-- A polynomial in a single physical window and its two exterior
operators has the rank bound inherited from the two-window estimate.
The auxiliary window consists of zero interactions on spectator sites.
Supporting AKLV, arXiv:1301.1162v1, Lemma 4.2, with the corrected
ordered-gap count retained in the two-window estimate. -/
theorem operatorSchmidtRank_aeval_single_window_le_pow
    {L q w c : ℕ} [instConfig : DecidableEq (Fin L → Fin q)]
    (W : Fin (2 * w) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hW : ∀ r, W r ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L (c + r.val) (c + r.val + 2) : Finset (Fin L)))
    (hPL : PL ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L 0 (c + 1) : Finset (Fin L)))
    (hPR : PR ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
        (interval L (c + 2 * w) L : Finset (Fin L)))
    (hw : 1 ≤ w) (hc : c + 2 * w ≤ L - 1) (τ : Fin q)
    (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ k) :
    let A := interval L 0 (c + w + 1)
    operatorSchmidtRank ((Polynomial.aeval ((∑ r, W r) + PL + PR) P).reindex
      (ManyBody.cutEquiv (fun _ ↦ Fin q) A) (ManyBody.cutEquiv (fun _ ↦ Fin q) A)) ≤ (q * k) ^
          (17 * (w + k / (2 * w))) := by
  have hd : instConfig = fun x y ↦ Fintype.decidablePiFintype x y := Subsingleton.elim _ _
  cases hd
  intro A
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * w + 1 := ⟨_, rfl⟩
  -- The chain with `N` spectators on its left.
  let e : Fin L ↪ Fin (N + L) := Fin.natAddEmb N
  let E := (ManyBody.placeAlongHom (X := fun _ ↦ Fin q) e).toAlgHom
  let F : TwoWindowLabel w → Matrix (Fin (N + L) → Fin q) (Fin (N + L) → Fin q) ℂ :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun r ↦ E (W r))) ![0, E PL, E PR]
  have hmove {x y x' y' : ℕ} {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
      (hX : X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L x y : Finset (Fin L)))
      (hx : x' ≤ N + x) (hy : N + y ≤ y') :
      E X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
        (interval (N + L) x' y' : Finset (Fin (N + L))) := by
    refine ManyBody.supportedOperators_mono (fun j hj ↦ ?_)
      (ManyBody.placeAlong_mem_supportedOperators_map (X := fun _ ↦ Fin q) e hX)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simp only [mem_interval, e, Fin.natAddEmb_apply, Fin.val_natAdd] at hi ⊢
    omega
  have hF : IsTwoWindowFamily 0 (N + c) F :=
    ⟨fun _ ↦ zero_mem _, fun r ↦ hmove (hW r) (by omega) (by omega), zero_mem _,
      hmove hPL (by omega) (by omega), hmove hPR (by omega) le_rfl⟩
  have hrank := operatorSchmidtRank_aeval_two_window_le_pow hF (by omega) (by omega) hw k hk P
    hdeg (0 : Fin 2)
  have hsum : (∑ i, F i) = E ((∑ r, W r) + PL + PR) := by
    simp [F, Fintype.sum_sum_type, Fin.sum_univ_succ, map_add, map_sum, add_assoc]
  rw [hsum, Polynomial.aeval_algHom_apply] at hrank
  refine (operatorSchmidtRank_le_placeAlong e A _ (fun i ↦ ?_) (fun _ ↦ τ) _).trans hrank
  simp only [A, mem_interval, e, Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_zero]
  omega

/-- **The rank across a middle interval of a chain.** Let `M` be the sum of the bond terms at
distance less than `ℓ` from the two ends of the interval `[x, y)` and of three operators supported
on the sites further away: to the left of `x`, inside `[x, y)` and to the right of `y`. If
`2ℓ < y - x`, a polynomial of degree at most `k` in `M` has operator Schmidt rank at most
`(q k) ^ (17 (ℓ + ⌊k / (2ℓ)⌋))` between `[x, y)` and its complement. The interval may be
arbitrarily close to the ends of the chain: `ℓ` spectator sites are added on each side.
Supporting ALVV, arXiv:1602.08828v2, Corollary `c:goodagsphardtrunc`, lines 979–1005. -/
theorem operatorSchmidtRank_aeval_middle_interval_le_pow {L q ℓ x y : ℕ}
    (Φ : ManyBody.BondInteraction L q) (BL BM BR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hBL : BL ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L 0 (x + 1 - ℓ) : Finset (Fin L)))
    (hBM : BM ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L (x + ℓ) (y - ℓ) : Finset (Fin L)))
    (hBR : BR ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval L (y + ℓ - 1) L : Finset (Fin L)))
    (hℓ : 1 ≤ ℓ) (hxy : x + 2 * ℓ < y) (hy : y ≤ L) (τ : Fin q)
    (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ k) :
    operatorSchmidtRank ((Polynomial.aeval
        ((∑ i with x ≤ i.val + ℓ ∧ i.val + ℓ < x + 2 * ℓ, Φ.term i) +
          (∑ i with y - 1 ≤ i.val + ℓ ∧ i.val + ℓ < y - 1 + 2 * ℓ, Φ.term i) + BL + BM + BR)
          P).reindex
      (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L x y))
      (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L x y))) ≤ (q * k) ^
          (17 * (ℓ + k / (2 * ℓ))) := by
  let e : Fin L ↪ Fin (ℓ + L + ℓ) := (Fin.natAddEmb ℓ).trans (Fin.castAddEmb ℓ)
  have he (i : Fin L) : (e i).val = ℓ + i.val := rfl
  let E := (ManyBody.placeAlongHom (X := fun _ ↦ Fin q) e).toAlgHom
  -- The term of the bond which has the position `c + r` in the longer chain, if there is one.
  let W (c : ℕ) (r : Fin (2 * ℓ)) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    ∑ i with i.val + ℓ = c + r.val, Φ.term i
  have hW (c : ℕ) : ∑ r, W c r = ∑ i with c ≤ i.val + ℓ ∧ i.val + ℓ < c + 2 * ℓ, Φ.term i := by
    simp only [W, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.val + ℓ - c, by omega⟩]
      · exact ite_eq_left (by dsimp only; omega)
      · intro r _ hr
        refine ite_eq_right fun h' ↦ hr (Fin.ext ?_)
        dsimp only
        omega
      · simp
    · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
  let F : TwoWindowLabel ℓ → Matrix (Fin (ℓ + L + ℓ) → Fin q) (Fin (ℓ + L + ℓ) → Fin q) ℂ :=
    Sum.elim (Sum.elim (fun r ↦ E (W x r)) (fun r ↦ E (W (y - 1) r))) ![E BL, E BM, E BR]
  have hmove {a b a' b' : ℕ} {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
      (hX : X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L a b : Finset (Fin L)))
      (h : ∀ i, a ≤ i → i < b → i < L → a' ≤ ℓ + i ∧ ℓ + i < b') :
      E X ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
        (interval (ℓ + L + ℓ) a' b' : Finset (Fin (ℓ + L + ℓ))) := by
    refine ManyBody.supportedOperators_mono (fun j hj ↦ ?_)
      (ManyBody.placeAlong_mem_supportedOperators_map (X := fun _ ↦ Fin q) e hX)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simp only [mem_interval] at hi ⊢
    exact h i hi.1 hi.2 i.isLt
  have hEW (c : ℕ) (r : Fin (2 * ℓ)) : E (W c r) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval (ℓ + L + ℓ) (c + r.val) (c + r.val + 2) : Finset (Fin (ℓ + L + ℓ))) := by
    rw [map_sum]
    refine sum_mem fun i hi ↦ hmove (Φ.mem i) ?_
    have := (Finset.mem_filter.mp hi).2
    omega
  have hF : IsTwoWindowFamily x (y - 1) F :=
    ⟨hEW x, hEW (y - 1), hmove hBL (by omega), hmove hBM (by omega), hmove hBR (by omega)⟩
  have hrank := operatorSchmidtRank_aeval_two_window_le_pow hF (by omega) (by omega) hℓ k hk P
    hdeg (0 : Fin 2)
  have hsum : (∑ i, F i) = E ((∑ r, W x r) + (∑ r, W (y - 1) r) + BL + BM + BR) := by
    simp [F, Fintype.sum_sum_type, Fin.sum_univ_succ, map_add, map_sum, add_assoc]
  rw [hsum, Polynomial.aeval_algHom_apply, hW, hW] at hrank
  refine (operatorSchmidtRank_le_placeAlong e _ _ (fun i ↦ ?_) (fun _ ↦ τ) _).trans hrank
  simp only [mem_interval, he, Fin.val_zero]
  omega

end TNLean.MPS.AreaLaw.AKLV
