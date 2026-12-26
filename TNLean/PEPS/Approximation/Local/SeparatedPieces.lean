/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.SquareClustering
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Channel.BoundarySDP.Basic
import QICLean.ManyBody.Hamiltonian.NegativeFrequency
import QICLean.Channel.Choi.OperatorNormFrobenius
import QICLean.Analysis.Norm.MatrixL2Contraction

/-!
# Factor the target marginal over separated pieces

Test a regional density matrix with two physical basis configurations. Splitting off
one piece costs one connected correlation, regardless of how many components remain.
Since entries of unit-state marginals have norm at most one, these errors add along
the partition. Sum the entry errors only once, on the tested region.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.Approximation

local notation "V[" L "]" => SquareLatticeVertex L L
local notation "M[" L "," q "]" => Matrix (V[L] → Fin q) (V[L] → Fin q) ℂ

variable {L q : ℕ}

/-- Evaluate a physical marginal at restrictions of two global configurations. -/
noncomputable def regionalEntry (Ω : EuclideanSpace ℂ (V[L] → Fin q)) (R : Finset (V[L]))
    (x y : V[L] → Fin q) : ℂ :=
  regionState Ω R (fun v ↦ x v.val) (fun v ↦ y v.val)

private def unitTest (R : Finset (V[L])) (x y : V[L] → Fin q) :
    Matrix (RegionConfig (Qudits (V[L]) q) R) (RegionConfig (Qudits (V[L]) q) R) ℂ :=
  single (fun v ↦ y v.val) (fun v ↦ x v.val) 1

private theorem inner_unitTest (Ω : EuclideanSpace ℂ (V[L] → Fin q)) (R : Finset (V[L]))
    (x y : V[L] → Fin q) :
    ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (place R (unitTest R x y)) Ω⟫_ℂ = regionalEntry Ω R x y := by
  change ⟪Ω, toEuclideanLin (place R _) Ω⟫_ℂ = _
  simp only [inner_place, unitTest, trace_mul_single, MulOpposite.op_one, one_smul, regionalEntry]

private theorem norm_test_le (R : Finset (V[L])) (x y : V[L] → Fin q) :
    ‖place R (unitTest R x y)‖ ≤ 1 :=
  (norm_place_le _).trans (l2_opNorm_single_one _ _).le

/-- A matrix entry of a normalized target's regional state has norm at most one. -/
theorem norm_regionalEntry_le (Ω : EuclideanSpace ℂ (V[L] → Fin q)) (hΩ : ‖Ω‖ = 1)
    (R : Finset (V[L])) (x y : V[L] → Fin q) : ‖regionalEntry Ω R x y‖ ≤ 1 := by
  have hne : Ω ≠ 0 := by intro h; simp [h] at hΩ
  have h := norm_inner_div_norm_sq_le hne (place R (unitTest R x y))
  rw [hΩ, one_pow, Complex.ofReal_one, div_one, inner_unitTest] at h
  exact h.trans (norm_test_le ..)

private theorem inner_two_tests (Ω : EuclideanSpace ℂ (V[L] → Fin q)) {S U : Finset (V[L])}
    (h : Disjoint S U) (x y : V[L] → Fin q) :
    ⟪Ω, toEuclideanCLM (𝕜 := ℂ) (place S (unitTest S x y) * place U (unitTest U x y)) Ω⟫_ℂ =
      regionalEntry Ω (S ∪ U) x y := by
  let e := regionUnionEquiv (β := Qudits (V[L]) q) h
  let a (z : V[L] → Fin q) : RegionConfig (Qudits (V[L]) q) (S ∪ U) := fun v ↦ z v.val
  have he := inner_place_units h Ω (e (a x)) (e (a y))
  have h₁ (z : V[L] → Fin q) : (e (a z)).1 = fun v ↦ z v.val := by
    funext v
    exact regionUnionEquiv_apply_fst h (a z) v
  have h₂ (z : V[L] → Fin q) : (e (a z)).2 = fun v ↦ z v.val := by
    funext v
    exact regionUnionEquiv_apply_snd h (a z) v
  simp only [h₁, h₂] at he
  simpa only [e, a, regionalEntry, unitTest, submatrix_apply, Equiv.symm_apply_apply] using he

/-- The entrywise tensor product of the target's own marginals on a finite family of
pieces, expressed directly on their union in the physical basis. -/
noncomputable def productOfMarginals (hq : 0 < q) (Ω : EuclideanSpace ℂ (V[L] → Fin q))
    (P : Finset (Finset (V[L]))) :
    Matrix (RegionConfig (Qudits (V[L]) q) (P.biUnion id))
      (RegionConfig (Qudits (V[L]) q) (P.biUnion id)) ℂ :=
  let e (a : RegionConfig (Qudits (V[L]) q) (P.biUnion id)) :=
    (cutEquiv _ (P.biUnion id)).symm (a, fun _ ↦ ⟨0,hq⟩)
  fun a b ↦ ∏ S ∈ P, regionalEntry Ω S (e a) (e b)

private theorem empty_entry (Ω : EuclideanSpace ℂ (V[L] → Fin q)) (hΩ : ‖Ω‖ = 1)
    (x y : V[L] → Fin q) : regionalEntry Ω ∅ x y = 1 := by
  let z : RegionConfig (Qudits (V[L]) q) ∅ :=
    fun v ↦ False.elim (Finset.notMem_empty v.val v.property)
  have small : Subsingleton (RegionConfig (Qudits (V[L]) q) ∅) :=
    ⟨fun a b ↦ funext fun v ↦ False.elim (Finset.notMem_empty v.val v.property)⟩
  let : Unique (RegionConfig (Qudits (V[L]) q) ∅) := ⟨⟨z⟩, fun _ ↦ Subsingleton.elim ..⟩
  have h := trace_regionState_eq_one (D := ∅) hΩ
  simpa [regionalEntry, Matrix.trace, Matrix.diag_apply, Subsingleton.elim (fun v ↦ x v.val) z,
    Subsingleton.elim (fun v ↦ y v.val) z, Subsingleton.elim (default : RegionConfig _ _) z] using h

private theorem entries_telescope (Ω : EuclideanSpace ℂ (V[L] → Fin q)) (hΩ : ‖Ω‖ = 1)
    (ε : Finset (V[L]) → ℝ) (P : Finset (Finset (V[L]))) (x y : V[L] → Fin q)
    (hsplit : ∀ S ∈ P, ∀ F ⊆ P, S ∉ F →
      ‖regionalEntry Ω (S ∪ F.biUnion id) x y -
        regionalEntry Ω S x y * regionalEntry Ω (F.biUnion id) x y‖ ≤ ε S) :
    ‖regionalEntry Ω (P.biUnion id) x y - ∏ S ∈ P, regionalEntry Ω S x y‖ ≤ ∑ S ∈ P, ε S := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [empty_entry Ω hΩ]
  | @insert S F hS ih =>
    have hold := ih fun T hT U hU h ↦ hsplit T (Finset.mem_insert_of_mem hT) U
      (hU.trans (Finset.subset_insert ..)) h
    have hnew := hsplit S (Finset.mem_insert_self ..) F (Finset.subset_insert ..) hS
    rw [Finset.biUnion_insert, id_eq, Finset.sum_insert hS, Finset.prod_insert hS]
    let a := regionalEntry Ω S x y
    let b := regionalEntry Ω (F.biUnion id) x y
    let z := regionalEntry Ω (S ∪ F.biUnion id) x y
    let p := ∏ T ∈ F, regionalEntry Ω T x y
    change ‖z - a * p‖ ≤ _
    calc
      _ = ‖(z - a * b) + a * (b - p)‖ := by congr 1; ring
      _ ≤ ‖z - a * b‖ + ‖a‖ * ‖b - p‖ := by rw [← norm_mul]; exact norm_add_le ..
      _ ≤ ε S + 1 * (∑ T ∈ F, ε T) := add_le_add hnew
        (mul_le_mul (norm_regionalEntry_le Ω hΩ ..) hold (norm_nonneg _) zero_le_one)
      _ = _ := by simp

/-- Convert supported-observable clustering into a full trace-norm estimate against the
product of all piece marginals. A separated piece is compared with an arbitrary union of
other pieces, so the estimate also applies to disconnected clusters. -/
theorem traceNorm_productOfMarginals_le (hq : 0 < q) (Ω : EuclideanSpace ℂ (V[L] → Fin q))
    (hΩ : ‖Ω‖ = 1) (P : Finset (Finset (V[L]))) (ε : Finset (V[L]) → ℝ)
    (hdis : ∀ S ∈ P, ∀ F ⊆ P, S ∉ F → Disjoint S (F.biUnion id))
    (hcov : ∀ S ∈ P, ∀ F ⊆ P, S ∉ F → ∀ (A B : M[L,q]),
      A ∈ supportedOperators (Qudits (V[L]) q) S →
      B ∈ supportedOperators (Qudits (V[L]) q) (F.biUnion id) →
      ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ -
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ * ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤ ε S) :
    traceNorm (regionState Ω (P.biUnion id) - productOfMarginals hq Ω P) ≤
      (q : ℝ) ^ (2 * (P.biUnion id).card) * ∑ S ∈ P, ε S := by
  classical
  apply (BoundarySDP.traceNorm_le_card_sq_mul_of_entry_norm_le
    (ε := ∑ S ∈ P, ε S) _ ?_).trans_eq
  · change ((Fintype.card ((P.biUnion id) → Fin q) : ℕ) : ℝ)^2 * _ = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, ← pow_mul,
      Nat.mul_comm]
  · intro a b
    let ext (a : RegionConfig (Qudits (V[L]) q) (P.biUnion id)) :=
      (cutEquiv _ (P.biUnion id)).symm (a, fun _ ↦ ⟨0,hq⟩)
    have he (a : RegionConfig (Qudits (V[L]) q) (P.biUnion id)) :
        (fun v : P.biUnion id ↦ ext a v.val) = a := by
      funext v
      exact cutEquiv_symm_apply_mem ..
    have ht := entries_telescope Ω hΩ ε P (ext a) (ext b) fun S hS F hF hn ↦ by
      have h := hcov S hS F hF hn _ _
        (place_mem_supportedOperators _) (place_mem_supportedOperators _)
        (norm_test_le S (ext a) (ext b)) (norm_test_le (F.biUnion id) (ext a) (ext b))
      rwa [inner_two_tests Ω (hdis S hS F hF hn), inner_unitTest, inner_unitTest] at h
    change ‖regionState Ω (P.biUnion id) a b - ∏ S ∈ P, regionalEntry Ω S (ext a) (ext b)‖ ≤ _
    simpa only [regionalEntry, he] using ht

/-- A unique gapped open-square ground state's marginal factorizes approximately over
any family of pairwise separated nonempty pieces. For a total of `k` tested sites the
full trace-norm cost is at most `2 C k q^(2k) exp(-κ n)`. -/
theorem exists_open_square_separated_product (r : ℕ) (J Δ : ℝ) (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ (L q : ℕ) (hq : 0 < q) {I : Type} [Fintype I] {T : I → Finset (V[L])}
      (Φ : Interaction (Qudits (V[L]) q) T), (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      SquareInteractionStrengthLE Φ J → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (V[L] → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (P : Finset (Finset (V[L]))), (∀ S ∈ P, S.Nonempty) →
      (P : Set (Finset (V[L]))).PairwiseDisjoint id → ∀ n : ℕ, 1 ≤ n →
      (∀ S ∈ P, ∀ U ∈ P, S ≠ U → ∀ x ∈ S, ∀ y ∈ U, (n : ℕ∞) ≤
        (squareLatticeGraph L L).edist x y) →
      let k := (P.biUnion id).card
      traceNorm (regionState Ω (P.biUnion id) - productOfMarginals hq Ω P) ≤
        (q : ℝ) ^ (2 * k) * (2 * C * k * Real.exp (-κ * n)) := by
  obtain ⟨C, κ, hC, hκ, hcluster⟩ := exists_open_square_connected_clustering r J Δ hJ hΔ
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro L q hq I _ T Φ hHerm hdiam hstrength E hgap Ω hΩ hline P hne hdis n hn hsep
  let decay := Real.exp (-κ * n)
  have hd S (hS : S ∈ P) F (hF : F ⊆ P) (hnF : S ∉ F) : Disjoint S (F.biUnion id) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxF
    obtain ⟨U, hU, hxU⟩ := Finset.mem_biUnion.mp hxF
    exact Finset.disjoint_left.mp (hdis hS (hF hU) (fun he ↦ hnF (he ▸ hU))) hx hxU
  have bound := traceNorm_productOfMarginals_le hq Ω hΩ P (fun S ↦ C * (S.card + 1) * decay)
    hd fun S hS F hF hnF A B hA hB ha hb ↦ by
      have hfar x (hx : x ∈ S) y (hy : y ∈ F.biUnion id) : (n : ℕ∞) ≤
          (squareLatticeGraph L L).edist x y := by
        obtain ⟨U, hU, hyU⟩ := Finset.mem_biUnion.mp hy
        exact hsep S hS U (hF hU) (fun he ↦ hnF (he ▸ hU)) x hx y hyU
      apply (hcluster L q Φ hHerm hdiam hstrength hgap Ω hΩ hline S (F.biUnion id)
        (hd S hS F hF hnF) n hn hfar A B hA hB).trans
      calc
        _ ≤ C * (S.card + 1) * 1 * 1 * decay := by dsimp [decay]; gcongr
        _ = _ := by ring
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum : (∑ S ∈ P, S.card) = (P.biUnion id).card := (Finset.card_biUnion hdis).symm
  have hnum : P.card ≤ (P.biUnion id).card := by
    rw [← hsum]
    simpa using Finset.sum_le_sum (s := P) (f := fun _ ↦ 1) (g := Finset.card)
      fun S hS ↦ (hne S hS).card_pos
  have hsum' : (∑ S ∈ P, (S.card : ℝ)) = ((P.biUnion id).card : ℝ) := by exact_mod_cast hsum
  have hnum' : (P.card : ℝ) ≤ ((P.biUnion id).card : ℝ) := by exact_mod_cast hnum
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hsum']
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  dsimp only [decay]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hnum' hC.le]

end TNLean.PEPS.Approximation
