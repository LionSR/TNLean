/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
import QICLean.Algebra.Matrix.RankOneFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.Ring

/-!
# A finite test for splitting a register of physical qubits

A linear map to two registers distributes whole input qubits between them
if its outputs on a grid of three rays per input qubit have rank at most one.
This also works for a noninjective linear map. Vanishing of the minors on
the grid gives polynomial identities. Extracting a common divisor from
one column factors the polynomial matrix. Each variable occurs on at most
one side since every entry has degree at most one in that variable.

## References

* R. Westwick, *Transformations on tensor spaces*, Pacific J. Math. 23
  (1967), Theorem 3.4, for preservers of nonzero decomposable tensors.
-/

@[expose] public section

open Finset

namespace MPSTensor.LayerCut

section Domain

variable {α β R : Type*} [Finite α] [CommRing R] [IsDomain R]

private theorem factor_of_minors [NormalizedGCDMonoid R] {P : α → β → R}
    (h : ∀ a a' b b', P a b * P a' b' = P a b' * P a' b) :
    ∃ (L : α → R) (M : β → R), ∀ a b, P a b = L a * M b := by
  classical
  let := Fintype.ofFinite α
  by_cases he : ∀ a b, P a b = 0
  · exact ⟨0, 0, fun a b ↦ by simp [he]⟩
  push Not at he
  obtain ⟨i, j, hij⟩ := he
  let c a := P a j
  let d := univ.gcd c
  obtain ⟨L, hL, hg⟩ := Finset.extract_gcd c (s := univ) ⟨i, mem_univ i⟩
  have hcol (a) : P a j = d * L a := hL a (mem_univ _)
  rw [hcol] at hij
  have hm (a b) : P a b * L i = L a * P i b := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hij)
    rw [mul_left_comm, ← hcol, ← mul_assoc, ← hcol, h]
  have hv (b) : L i ∣ P i b := by
    have hdiv : L i ∣ univ.gcd (fun a ↦ L a * P i b) := by
      refine Finset.dvd_gcd fun a _ ↦ ?_
      rw [← hm]
      exact dvd_mul_left _ _
    have hass := univ.gcd_mul_right' L (P i b)
    rw [hg, one_mul] at hass
    exact hdiv.trans hass.dvd
  choose M hM using hv
  refine ⟨L, M, fun a b ↦ mul_right_cancel₀ (right_ne_zero_of_mul hij) ?_⟩
  rw [hm, hM]
  ring

end Domain

open MvPolynomial

variable {ι α β : Type*} [Fintype ι]

local notation "Bits" => ι → Fin 2
local notation "Poly" => MvPolynomial ι ℂ

/-- A product probe with local entries \(1-z_i,z_i\). -/
noncomputable def probe (z : ι → ℂ) (x : Bits) : ℂ :=
  ∏ i, if x i = 0 then 1 - z i else z i

variable [DecidableEq ι]

/-- The output of the register map on a product probe, as a bipartite array. -/
noncomputable def output (W : Matrix (α × β) Bits ℂ) (z : ι → ℂ) : Matrix α β ℂ :=
  Matrix.of fun a b ↦ ∑ x, W (a, b) x * probe z x

private noncomputable def poly (W : Matrix (α × β) Bits ℂ) (a : α) (b : β) : Poly :=
  ∑ x : Bits, C (W (a, b) x) * ∏ i, if x i = 0 then 1 - X i else X i

private theorem eval_poly (W : Matrix (α × β) Bits ℂ) (a : α) (b : β) (z : ι → ℂ) :
    eval z (poly W a b) = output W z a b := by
  simp [poly, output, probe, apply_ite (eval z)]

private theorem degree_poly (W : Matrix (α × β) Bits ℂ) (a : α) (b : β) (i : ι) :
    degreeOf i (poly W a b) ≤ 1 := by
  classical
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ ↦ ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  calc
    _ ≤ ∑ j : ι, (if i = j then 1 else 0 : ℕ) := by
      refine sum_le_sum fun j _ ↦ ?_
      by_cases h : x j = 0
      · rw [ite_eq_left h]
        simpa [degreeOf_X] using degreeOf_sub_le i (1 : Poly) (X j)
      · simp [h, degreeOf_X]
    _ = 1 := by simp

private theorem eval_basis (W : Matrix (α × β) Bits ℂ) (a : α) (b : β) (x : Bits) :
    eval (fun i ↦ if x i = 0 then 0 else 1) (poly W a b) = W (a, b) x := by
  rw [eval_poly, output, Matrix.of_apply, sum_eq_single x]
  · rw [probe, prod_eq_one, mul_one]
    intro i _
    split <;> simp_all
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [probe, prod_eq_zero (mem_univ i), mul_zero]
    have hv : y i = 0 ↔ x i ≠ 0 := by omega
    by_cases hx : x i = 0 <;> simp [hv, hx]
  · simp

/-- Splitting a physical register assigns each input qubit to one
of the two outputs. Arbitrary linear maps within each part are allowed. -/
def Splits (W : Matrix (α × β) Bits ℂ) (A : Finset ι) : Prop :=
  ∃ (L : Matrix α (A → Fin 2) ℂ) (R : Matrix β (↥Aᶜ → Fin 2) ℂ),
    ∀ a b x, W (a, b) x = L a (fun i ↦ x i.val) * R b (fun i ↦ x i.val)

private theorem minor_degree (W : Matrix (α × β) Bits ℂ) (a a' : α) (b b' : β) (i : ι) :
    degreeOf i (poly W a b * poly W a' b' - poly W a b' * poly W a' b) ≤ 2 := by
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    exact (degreeOf_mul_le _ _ _).trans (add_le_add (degree_poly ..) (degree_poly ..))

private theorem splits_of_factors {W : Matrix (α × β) Bits ℂ}
    {L : α → Poly} {R : β → Poly} (h : ∀ a b, poly W a b = L a * R b) :
    ∃ A, Splits W A := by
  classical
  let A := univ.filter fun i ↦ ∃ a, i ∈ (L a).vars
  have hl (a) : (L a).vars ⊆ A := fun i hi ↦ mem_filter.mpr ⟨mem_univ _, a, hi⟩
  have hr (b) : (R b).vars ⊆ Aᶜ := by
    intro i hi
    rw [mem_compl]
    intro hA
    obtain ⟨a, ha⟩ := (mem_filter.mp hA).2
    have hL : L a ≠ 0 := by intro he; simp [he] at ha
    have hR : R b ≠ 0 := by intro he; simp [he] at hi
    have hd := degree_poly W a b i
    rw [h, degreeOf_mul_eq hL hR] at hd
    rw [mem_vars_iff_degreeOf_ne_zero] at ha hi
    omega
  let w (S : Finset ι) (x : S → Fin 2) (i : ι) : ℂ :=
    if hi : i ∈ S then if x ⟨i, hi⟩ = 0 then 0 else 1 else 0
  have he (P : Poly) (S : Finset ι) (hS : P.vars ⊆ S) (x : Bits) :
      eval (fun i ↦ if x i = 0 then 0 else 1) P =
        eval (w S fun i ↦ x i.val) P := by
    exact eval₂Hom_congr' rfl (fun i hi _ ↦ by simp [w, hS hi]) rfl
  refine ⟨A, Matrix.of (fun a x ↦ eval (w A x) (L a)),
    Matrix.of (fun b x ↦ eval (w Aᶜ x) (R b)), fun a b x ↦ ?_⟩
  rw [← eval_basis W a b x, h, map_mul, he _ _ (hl a) x, he _ _ (hr b) x]
  rfl

private theorem splits_of_minors [Finite α] {W : Matrix (α × β) Bits ℂ}
    (h : ∀ a a' b b', poly W a b * poly W a' b' = poly W a b' * poly W a' b) :
    ∃ A, Splits W A := by
  classical
  let : StrongNormalizationMonoid Poly := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid Poly := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨L, R, he⟩ := factor_of_minors h
  exact splits_of_factors he

/-- **Finite product test.** If the outputs have vanishing minors on a product
of at least three distinct local rays per qubit, the map splits along a
partition of the qubits. No hypothesis is made about zero outputs. -/
theorem exists_splits_of_grid [Finite α] {W : Matrix (α × β) Bits ℂ}
    (S : ι → Finset ℂ) (hS : ∀ i, 3 ≤ (S i).card)
    (h : ∀ z : ι → ℂ, (∀ i, z i ∈ S i) → ∀ a a' b b',
      output W z a b * output W z a' b' = output W z a b' * output W z a' b) :
    ∃ A, Splits W A := by
  have hp (a a' : α) (b b' : β) :
      poly W a b * poly W a' b' = poly W a b' * poly W a' b := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ S
    · exact fun i ↦ lt_of_lt_of_le (Nat.lt_succ_of_le (minor_degree W a a' b b' i)) (hS i)
    · intro z hz
      simp only [map_sub, map_mul, eval_poly, h z hz, sub_self]
  exact splits_of_minors hp

/-- A tensor grid with at least two rays per axis spans the register. -/
theorem eq_zero_of_probe_sum (S : ι → Finset ℂ) (hS : ∀ i, 2 ≤ (S i).card)
    (w : Bits → ℂ) (h : ∀ z : ι → ℂ, (∀ i, z i ∈ S i) → ∑ x, w x * probe z x = 0) :
    ∀ c, w c = 0 := by
  let B : Matrix (Unit × Unit) Bits ℂ := Matrix.of fun _ ↦ w
  have he : poly B () () = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ S
    · exact fun i ↦ (Nat.lt_succ_of_le (degree_poly B () () i)).trans_le (hS i)
    · intro z hz
      rw [eval_poly]
      exact h z hz
  intro c
  rw [show w c = B ((), ()) c from rfl, ← eval_basis B () () c, he, map_zero]

omit [DecidableEq ι] in
/-- A probe vector is always nonzero. -/
theorem probe_ne_zero (z : ι → ℂ) : probe z ≠ 0 := by
  classical
  let x (i : ι) : Fin 2 := if z i = 0 then 0 else 1
  have hn : probe z x ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases h : z i = 0 <;> simp [x, h]
  exact fun h ↦ hn (congrFun h _)

theorem sum_probe (z : ι → ℂ) : ∑ x, probe z x = 1 := by
  classical
  rw [show (∑ x, probe z x) = ∏ i, ∑ c : Fin 2, (if c = 0 then 1 - z i else z i) from
    (Fintype.prod_sum (fun i (c : Fin 2) ↦ if c = 0 then 1 - z i else z i)).symm]
  simp [Fin.sum_univ_two]

omit [DecidableEq ι] in
theorem probe_injective : Function.Injective (probe (ι := ι)) := by
  classical
  have hm (i : ι) (z : ι → ℂ) :
      ∑ x : Bits, (if x i = 1 then probe z x else 0) = z i := by
    let f (j : ι) (c : Fin 2) :=
      if j = i ∧ c ≠ 1 then (0 : ℂ) else if c = 0 then 1 - z j else z j
    calc
      _ = ∑ x : Bits, ∏ j, f j (x j) := by
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases h : x i = 1
        · rw [ite_eq_left h]
          exact prod_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj, f, h]
        · rw [ite_eq_right h, prod_eq_zero (mem_univ i) (by simp [h, f])]
      _ = z i := by
        rw [← Fintype.prod_sum f, prod_eq_single i]
        · simp [f]
        · intro j _ hj
          simp [f, hj, Fin.sum_univ_two]
        · simp
  intro z w h
  funext i
  rw [← hm i z, ← hm i w, h]

/-- If every point of a product grid is an eigenvector, a linear
operator on the qubits is scalar. Three settings per qubit suffice. -/
theorem scalar_of_probe_modes (S : ι → Finset ℂ) (hs : ∀ i, 3 ≤ (S i).card)
    (W : Matrix Bits Bits ℂ)
    (h : ∀ z : ι → ℂ, (∀ i, z i ∈ S i) →
      ∃ c : ℂ, ∀ a, ∑ b, W a b * probe z b = c * probe z a) :
    ∃ c : ℂ, W = c • (1 : Matrix Bits Bits ℂ) := by
  let V : Matrix ((ι → Fin 2) × Unit) Bits ℂ := Matrix.of fun p ↦ W p.1
  let I : Matrix ((ι → Fin 2) × Unit) Bits ℂ := Matrix.of fun p ↦ (1 : Matrix Bits Bits ℂ) p.1
  let r : Matrix (Unit × Unit) Bits ℂ := Matrix.of fun _ b ↦ ∑ a, W a b
  have hi (z : ι → ℂ) (a : Bits) : eval z (poly I a ()) = probe z a := by
    simp [eval_poly, output, I, Matrix.one_apply]
  have hp (a : Bits) : poly V a () = poly r () () * poly I a () := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ S
    · intro i
      refine lt_of_le_of_lt ((degreeOf_sub_le _ _ _).trans ?_) (show 2 < _ from hs i)
      exact max_le ((degree_poly ..).trans (by decide))
        ((degreeOf_mul_le _ _ _).trans (add_le_add (degree_poly ..) (degree_poly ..)))
    · intro z hz
      obtain ⟨c, hc⟩ := h z hz
      have hr : eval z (poly r () ()) = c := by
        rw [eval_poly, output, Matrix.of_apply]
        simp only [r, Matrix.of_apply, sum_mul]
        rw [sum_comm]
        simp_rw [hc, ← mul_sum, sum_probe, mul_one]
      rw [map_sub, map_mul, hr, hi, eval_poly, sub_eq_zero]
      exact hc a
  have hd (a b : Bits) : W a b = (∑ j, W j b) * (1 : Matrix Bits Bits ℂ) a b := by
    have he := congrArg (eval (fun i ↦ if b i = 0 then 0 else 1)) (hp a)
    rw [map_mul, eval_basis, eval_basis, eval_basis] at he
    exact he
  let z : ι → ℂ := fun _ ↦ 2
  refine ⟨eval z (poly r () ()), ?_⟩
  ext a b
  by_cases he : a = b
  · subst b
    have hn : probe z a ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ by split <;> norm_num [z]
    apply mul_right_cancel₀ hn
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    conv_rhs => rw [← hi, ← map_mul, ← hp, eval_poly, output, Matrix.of_apply]
    rw [sum_eq_single a]
    · rfl
    · intro b _ hb
      change W a b * _ = 0
      rw [hd a b, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
    · simp
  · rw [hd, Matrix.one_apply_ne he, mul_zero, Matrix.smul_apply, Matrix.one_apply_ne he, smul_zero]

/-- **Quantitative test.** A map that does not split entangles at least
\(2^k\) probes from any grid of four settings per qubit. Indeed, a nonzero
minor times an arbitrary multiaffine polynomial still has degree below
four in every variable. Its evaluations determine the polynomial. -/
theorem le_entangled_card [Finite α] [Finite β] {W : Matrix (α × β) Bits ℂ}
    (z : ι → Fin 4 → ℂ) (hz : ∀ i, Function.Injective (z i))
    (h : ¬ ∃ A, Splits W A) :
    2 ^ Fintype.card ι ≤
      Nat.card {x : ι → Fin 4 // 1 < (output W (fun i ↦ z i (x i))).rank} := by
  classical
  obtain ⟨a, a', b, b', hm⟩ :
      ∃ a a' b b', poly W a b * poly W a' b' - poly W a b' * poly W a' b ≠ 0 := by
    by_contra! hall
    exact h (splits_of_minors fun i j k l ↦ sub_eq_zero.mp (hall i j k l))
  let m := poly W a b * poly W a' b' - poly W a b' * poly W a' b
  let test (x : ι → Fin 4) := fun i ↦ z i (x i)
  let T := {x : ι → Fin 4 // 1 < (output W (test x)).rank}
  let v (c : Bits) (x : T) := probe (test x.val) c
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw c
    let B : Matrix (Unit × Unit) Bits ℂ := Matrix.of fun _ ↦ w
    have he : m * poly B () () = 0 := by
      apply eq_zero_of_eval_zero_at_prod_finset _
        (fun i ↦ univ.image (z i))
      · intro i
        rw [card_image_of_injective _ (hz i), card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le ((degreeOf_mul_le _ _ _).trans
          (add_le_add (minor_degree W a a' b b' i) (degree_poly B () () i)))
      · intro y hy
        choose x hx using fun i ↦ (mem_image.mp (hy i)).imp fun _ h ↦ h.2
        rw [show y = test x from (funext hx).symm, map_mul]
        by_cases he : 1 < (output W (test x)).rank
        · have he' := congrFun hw (⟨x, he⟩ : T)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at he'
          rw [eval_poly, output, Matrix.of_apply]
          exact mul_eq_zero_of_right _ he'
        · have hm' := Matrix.cross_mul_eq_of_rank_le_one _ (not_lt.mp he) a a' b b'
          simp only [m, map_sub, map_mul, eval_poly, hm', sub_self, zero_mul]
    rw [show w c = B ((), ()) c from rfl, ← eval_basis B () () c,
      (mul_eq_zero.mp he).resolve_left hm, map_zero]
  simpa only [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card] using hv.fintype_card_le_finrank

end MPSTensor.LayerCut
