/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongCoreMPO
import Mathlib.Data.Nat.Choose.Vandermonde
import QICLean.ManyBody.Sites.Product.ProductVector
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank

/-!
# Exact midpoint operator Schmidt rank lower bound for the core Ping-Pong Hamiltonian

This module proves the exact exponential midpoint operator Schmidt rank lower bound for
`Polynomial.aeval (pingPongCoreHam hq B k) P` for every bond dimension `B ≥ 2`, every local
dimension `q ≥ 2`, and every polynomial `P ∈ ℂ[X]` of degree `k = j + 4 * s` with nonzero
degree-`k` coefficient `P.coeff k ≠ 0`:

* `operatorSchmidtRank_cutOperator_pingPongCoreMPO_eq`: for `B ≥ 2`, `q ≥ 2`, and `k ≥ 1`, the
  midpoint operator Schmidt rank of `pingPongCoreMPO hq B k` is exactly `B`.
* `operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge`:
  `B ^ j * (j + 1).choose (2 * s) ≤ operatorSchmidtRank (cutOperator midCut (aeval H_core P))`.
* `operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_bond_two_ge`:
  at `B = 2` and `k = 12 * m`, `7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤ rank`.
* `operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_general_ge`:
  at general `B ≥ 2`, `s = m`, `j = 4 * B ^ 2 * m`, `k = (4 * B ^ 2 + 4) * m`,
  `4 ^ m * B ^ k ≤ B ^ j * j.choose (2 * s) ≤ rank`.

The core Hamiltonian maps a product vector labelled by the two end states and a word to a sum of
such vectors: `H_M` writes one letter, whose clock labels are the end states, and each endpoint
projection resets one end state. Product functionals built from word isolators detect a single
word, and the coefficient they read off satisfies the recursion solved in `transfer_eq`.

## References

Supporting the `B ≥ 2` exponential refutation of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix QuantumCircuit
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Test vectors and the operator Schmidt rank -/

private theorem productVector_dotProduct {N q : ℕ} (φ ψ : Fin N → Fin q → ℂ) :
    productVector φ ⬝ᵥ productVector ψ = ∏ v, φ v ⬝ᵥ ψ v := by
  simp only [dotProduct, productVector, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun v y ↦ φ v y * ψ v y).symm

/-- Pairing an operator with product vectors whose left factors depend on the row label and whose
right factors depend on the column label bounds its operator Schmidt rank from below by the rank
of the pairing matrix. -/
private theorem card_le_operatorSchmidtRank_cutOperator_of_pairing {N q : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Fin N)) (X : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (u : ι → Fin N → Fin q → ℂ) (φ : Fin N → Fin q → ℂ)
    (hinj : Function.Injective (Matrix.of fun i j : ι ↦
      productVector (fun v ↦ if v ∈ S then u i v else u j v) ⬝ᵥ
        (X *ᵥ productVector φ)).mulVec) :
    Fintype.card ι ≤ Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) S X) := by
  classical
  rw [Matrix.operatorSchmidtRank_eq_rank_realignment]
  set R : Matrix ((S → Fin q) × (S → Fin q))
      (({v // v ∉ S} → Fin q) × ({v // v ∉ S} → Fin q)) ℂ := fun ij kl ↦
    ManyBody.cutOperator (X := fun _ ↦ Fin q) S X (ij.1, kl.1) (ij.2, kl.2)
  let U : Matrix ι ((S → Fin q) × (S → Fin q)) ℂ := fun i a ↦
    productVector (fun v : S ↦ u i v) a.1 * productVector (fun v : S ↦ φ v) a.2
  let W : Matrix (({v // v ∉ S} → Fin q) × ({v // v ∉ S} → Fin q)) ι ℂ := fun b j ↦
    productVector (fun v : {v // v ∉ S} ↦ u j v) b.1 *
      productVector (fun v : {v // v ∉ S} ↦ φ v) b.2
  have hfac : (Matrix.of fun i j : ι ↦
      productVector (fun v ↦ if v ∈ S then u i v else u j v) ⬝ᵥ
        (X *ᵥ productVector φ)) = U * R * W := by
    ext i j
    let e := ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S
    have hu (a : S → Fin q) (b : {v // v ∉ S} → Fin q) :
        productVector (fun v ↦ if v ∈ S then u i v else u j v) (e.symm (a, b)) =
          productVector (fun v : S ↦ u i v) a *
            productVector (fun v : {v // v ∉ S} ↦ u j v) b := by
      rw [productVector_cutEquiv_symm]
      congr 2 <;> funext v
      · rw [ite_eq_left v.property]
      · rw [ite_eq_right v.property]
    simp only [Matrix.of_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [← e.symm.sum_comp]
    simp_rw [← e.symm.sum_comp (fun τ ↦ _ * (X _ τ * _))]
    simp only [Fintype.sum_prod_type, hu, e, productVector_cutEquiv_symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (S → Fin q)))
      (t := (Finset.univ : Finset ({v // v ∉ S} → Fin q)))]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun a' _ ↦ ?_
    simp only [U, W, R, ManyBody.cutOperator, Matrix.reindex_apply, Matrix.submatrix_apply]
    ring
  calc
    Fintype.card ι = (U * R * W).rank := by
      rw [← hfac, ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_pi]
    _ ≤ (U * R).rank := Matrix.rank_mul_le_left _ _
    _ ≤ R.rank := Matrix.rank_mul_le_right _ _

/-! ## Action of the core Hamiltonian on product vectors -/

/-- The basis vector `|p⟩` at an end site. -/
private def pinKet {q : ℕ} (hq : 2 ≤ q) (p : Fin 2) : Fin q → ℂ :=
  Pi.single ⟨p.val, by omega⟩ 1

/-- The vector `A_{w₁} ⋯ A_{w_r} (|0⟩ + |1⟩)` of a word `w`. -/
private def wordKet {q K : ℕ} (hq : 2 ≤ q) (w : List (Fin K)) : Fin q → ℂ :=
  wordProdMat hq (w.map Fin.val) *ᵥ coneInitVec hq

/-- The product vector recording the end states `p`, `p'` and the word `l`: its letters
`(α, b, β)` are written into the left clock, the bulk and the right clock. -/
private def coreKet {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) (p : Fin 2)
    (l : List (Fin 2 × Fin B × Fin 2)) (p' : Fin 2) (v : Fin (pingPongCoreLen B k)) :
    Fin q → ℂ :=
  if v.val = 0 then pinKet hq p
  else if v.val < 1 + wordSiteCount 2 k then wordKet hq (l.map (·.1))
  else if v.val < 1 + wordSiteCount 2 k + 2 * wordSiteCount B k then wordKet hq (l.map (·.2.1))
  else if v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k then
    wordKet hq (l.map (·.2.2))
  else pinKet hq p'

private theorem segment_last {B k : ℕ} {α : Type*} (a b c d e : α) (v : Fin (pingPongCoreLen B k))
    (hv : v.val = pingPongCoreLen B k - 1) :
    (if v.val = 0 then a else if v.val < 1 + wordSiteCount 2 k then b
      else if v.val < 1 + wordSiteCount 2 k + 2 * wordSiteCount B k then c
      else if v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k then d else e) = e := by
  simp only [pingPongCoreLen] at hv
  split_ifs <;> first | rfl | omega

private theorem pinProj_mulVec {q : ℕ} (hq : 2 ≤ q) (a p : Fin 2) :
    pinProj hq a *ᵥ pinKet hq p = if a = p then pinKet hq p else 0 := by
  rw [pinKet, Matrix.mulVec_single_one]
  ext i
  by_cases hap : a = p
  · subst hap; simp [pinProj, Matrix.single_apply, Pi.single_apply, eq_comm]
  · simp [pinProj, Fin.val_inj, hap]

private theorem pinWindowOp_mulVec {q : ℕ} (hq : 2 ≤ q) (p : Fin 2) :
    pinWindowOp hq *ᵥ pinKet hq p = (1 / 2 : ℂ) • (pinKet hq 0 + pinKet hq 1) := by
  rw [pinKet, Matrix.mulVec_single_one]
  ext i
  have hp := p.isLt
  by_cases h0 : i.val = 0
  · simp [pinWindowOp, padMat2, pinKet, Pi.single_apply, Fin.ext_iff, h0]
    fin_cases p <;> simp
  · by_cases h1 : i.val = 1
    · simp [pinWindowOp, padMat2, pinKet, Pi.single_apply, Fin.ext_iff, h1]
      fin_cases p <;> simp
    · simp [pinWindowOp, padMat2, pinKet, Fin.ext_iff, h0, h1]
      omega

private theorem coneMat_mulVec_wordKet {q K : ℕ} (hq : 2 ≤ q) (b : Fin K) (w : List (Fin K)) :
    coneMat hq b.val *ᵥ wordKet hq w = wordKet hq (b :: w) := by
  simp [wordKet, wordProdMat, Matrix.mulVec_mulVec]

private theorem singleSiteProductOp_mulVec {N q : ℕ} (O : Fin N → Matrix (Fin q) (Fin q) ℂ)
    (φ : Fin N → Fin q → ℂ) :
    singleSiteProductOp O *ᵥ productVector φ = productVector fun v ↦ O v *ᵥ φ v :=
  piKronecker_mulVec_productVector _ _

private theorem productVector_eq_zero {N q : ℕ} {φ : Fin N → Fin q → ℂ} (v : Fin N)
    (h : φ v = 0) : productVector φ = 0 :=
  funext fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ v) (congrFun h _)

private theorem productVector_eq_half_add {N q : ℕ} {φ φ₀ φ₁ : Fin N → Fin q → ℂ} (i : Fin N)
    (hi : φ i = (1 / 2 : ℂ) • (φ₀ i + φ₁ i)) (h₀ : ∀ v ≠ i, φ v = φ₀ v)
    (h₁ : ∀ v ≠ i, φ v = φ₁ v) :
    productVector φ = (1 / 2 : ℂ) • (productVector φ₀ + productVector φ₁) := by
  funext σ
  simp only [productVector, Pi.smul_apply, Pi.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun v ↦ φ₀ v (σ v)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun v ↦ φ₁ v (σ v)) (Finset.mem_univ i),
    ← Finset.prod_congr rfl fun v hv ↦ congrFun (h₀ v (Finset.ne_of_mem_erase hv)) (σ v),
    ← Finset.prod_congr rfl fun v hv ↦ congrFun (h₁ v (Finset.ne_of_mem_erase hv)) (σ v), hi]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The operator `H_M` writes one more letter, whose clock labels are the end states. -/
private theorem pingPongCoreMPO_mulVec {q B k : ℕ} (hq : 2 ≤ q) (p : Fin 2)
    (l : List (Fin 2 × Fin B × Fin 2)) (p' : Fin 2) :
    pingPongCoreMPO hq B k *ᵥ productVector (coreKet hq B k p l p') =
      ∑ b, productVector (coreKet hq B k p ((p, b, p') :: l) p') := by
  have hlen : 0 < pingPongCoreLen B k := by simp [pingPongCoreLen]
  simp only [pingPongCoreMPO, Matrix.sum_mulVec, singleSiteProductOp_mulVec]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single p']
    · congr 1
      funext v
      simp only [pingPongCoreFactor, coreKet, List.map_cons]
      split_ifs <;> simp [pinProj_mulVec, coneMat_mulVec_wordKet]
    · intro β _ hβ
      refine productVector_eq_zero ⟨pingPongCoreLen B k - 1, by omega⟩ ?_
      rw [show pingPongCoreFactor hq B k p b β _ = pinProj hq β from
          segment_last _ _ _ _ _ _ rfl,
        show coreKet hq B k p l p' _ = pinKet hq p' from segment_last _ _ _ _ _ _ rfl,
        pinProj_mulVec, ite_eq_right hβ]
    · simp
  · intro α _ hα
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun β _ ↦
      productVector_eq_zero ⟨0, hlen⟩ ?_
    simp [pingPongCoreFactor, coreKet, pinProj_mulVec, hα]
  · simp

/-- The core Hamiltonian writes a letter or resets one of the end states. -/
private theorem pingPongCoreHam_mulVec {q B k : ℕ} (hq : 2 ≤ q) (p : Fin 2)
    (l : List (Fin 2 × Fin B × Fin 2)) (p' : Fin 2) :
    pingPongCoreHam hq B k *ᵥ productVector (coreKet hq B k p l p') =
      ∑ b, productVector (coreKet hq B k p ((p, b, p') :: l) p') +
        (1 / 2 : ℂ) • (productVector (coreKet hq B k 0 l p') +
          productVector (coreKet hq B k 1 l p')) +
        (1 / 2 : ℂ) • (productVector (coreKet hq B k p l 0) +
          productVector (coreKet hq B k p l 1)) := by
  have hlen : 0 < pingPongCoreLen B k := by simp [pingPongCoreLen]
  rw [pingPongCoreHam, Matrix.add_mulVec, Matrix.add_mulVec, pingPongCoreMPO_mulVec,
    pingPongLeftPin, pingPongRightPin, singleSiteProductOp_mulVec, singleSiteProductOp_mulVec]
  congr 1
  · congr 1
    refine productVector_eq_half_add ⟨0, hlen⟩ (by simp [coreKet, pinWindowOp_mulVec])
      (fun v hv ↦ ?_) (fun v hv ↦ ?_) <;>
    · have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
      simp [coreKet, hv0]
  · have hlast (r : Fin 2) :
        coreKet hq B k p l r ⟨pingPongCoreLen B k - 1, by omega⟩ = pinKet hq r :=
      segment_last _ _ _ _ _ _ rfl
    refine productVector_eq_half_add ⟨pingPongCoreLen B k - 1, by omega⟩
      (by simp [hlast, pinWindowOp_mulVec]) (fun v hv ↦ ?_) (fun v hv ↦ ?_) <;>
    · have hv0 : v.val ≠ pingPongCoreLen B k - 1 := fun h ↦ hv (Fin.ext h)
      have hv1 : v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k := by
        have := v.isLt
        simp only [pingPongCoreLen] at this hv0
        omega
      simp [coreKet, hv0, hv1]

/-! ## The transfer recursion -/

private def mismatch (a b : Fin 2) : ℕ := if a = b then 0 else 1

private def stepWeight (a b a' b' : Fin 2) : ℂ := if a = b ∧ a' = b' then 1 else 1 / 2

/-- Let `F d p l p'` be the pairing of a test functional with the `d`-th power of the core
Hamiltonian applied to the state `(p, l, p')`, where the functional detects only the state
`(0, T 0, 0)`. To reach it from `(p, T r, p')` one has to write `r` letters, and to reset an end
state at each change of its label. With fewer steps the pairing vanishes. With exactly as many
steps as needed it is a product of one factor for each letter, `1 / 2` if some label changes. -/
private theorem transfer_eq {B j K : ℕ}
    {F : ℕ → Fin 2 → List (Fin 2 × Fin B × Fin 2) → Fin 2 → ℂ} {c : ℂ} {C C' : ℕ → Fin 2}
    {T : ℕ → List (Fin 2 × Fin B × Fin 2)}
    (hstep : ∀ d p l p', F (d + 1) p l p' = ∑ b, F d p ((p, b, p') :: l) p' +
      1 / 2 * (F d 0 l p' + F d 1 l p') + 1 / 2 * (F d p l 0 + F d p l 1))
    (hbase : ∀ p l p', l.length ≤ K → F 0 p l p' = if p = 0 ∧ p' = 0 ∧ l = T 0 then c else 0)
    (hC : C 0 = 0) (hC' : C' 0 = 0) (hTj : T j = [])
    (hT : ∀ r < j, ∃ b, T r = (C (r + 1), b, C' (r + 1)) :: T (r + 1)) (d : ℕ) (hd : d ≤ K)
    (hdj : d ≤ mismatch (C j) 0 + mismatch (C' j) 0 +
      (j + ∑ u ∈ Finset.range j, (mismatch (C u) (C (u + 1)) + mismatch (C' u) (C' (u + 1))))) :
    F d 0 [] 0 = if d = mismatch (C j) 0 + mismatch (C' j) 0 +
        (j + ∑ u ∈ Finset.range j,
          (mismatch (C u) (C (u + 1)) + mismatch (C' u) (C' (u + 1)))) then
      c * stepWeight (C j) 0 (C' j) 0 *
        ∏ u ∈ Finset.range j, stepWeight (C u) (C (u + 1)) (C' u) (C' (u + 1)) else 0 := by
  have hlen (r : ℕ) (hr : r ≤ j) : (T r).length = j - r := by
    induction hr using Nat.decreasingInduction with
    | self => simp [hTj]
    | of_succ r hr ih =>
      obtain ⟨b, hb⟩ := hT r hr
      rw [hb, List.length_cons, ih]
      omega
  -- A word that is not one of the `T r` cannot be completed to `T 0`.
  have hoff (d : ℕ) : ∀ p l p', l.length + d ≤ K → (∀ r ≤ j, l ≠ T r) → F d p l p' = 0 := by
    induction d with
    | zero =>
      intro p l p' hl h
      rw [hbase p l p' hl, ite_eq_right fun h' ↦ h 0 (Nat.zero_le _) h'.2.2]
    | succ d ih =>
      intro p l p' hl h
      rw [hstep, ih _ _ _ (by omega) h, ih _ _ _ (by omega) h, ih _ _ _ (by omega) h,
        ih _ _ _ (by omega) h, Finset.sum_eq_zero fun b _ ↦ ih _ _ _ ?_ fun r hr hr' ↦ ?_]
      · simp
      · rw [List.length_cons]; omega
      · rcases hr.lt_or_eq with hr | rfl
        · obtain ⟨b', hb'⟩ := hT r hr
          exact h (r + 1) hr (List.cons.inj (hr'.trans hb')).2
        · simp [hTj] at hr'
  have htwo (f : Fin 2 → ℂ) (a : Fin 2) : f 0 + f 1 = f a + f (a + 1) := by
    fin_cases a
    · rfl
    · exact add_comm _ _
  have hself (a : Fin 2) : mismatch a a = 0 := by simp [mismatch]
  have hflip (a : Fin 2) : mismatch a (a + 1) = 1 := by fin_cases a <;> decide
  have hne (a : Fin 2) : (a = a + 1) = False := by fin_cases a <;> decide
  have hw₀ (a b : Fin 2) : stepWeight a a b b = 1 := by simp [stepWeight]
  have hw₁ (a b b' : Fin 2) : stepWeight a (a + 1) b b' = 1 / 2 := by simp [stepWeight]
  have hw₁' (a a' b : Fin 2) : stepWeight a a' b (b + 1) = 1 / 2 := by simp [stepWeight]
  have key (d : ℕ) : ∀ r p p', r ≤ j → j - r + d ≤ K →
      d ≤ mismatch (C r) p + mismatch (C' r) p' + (r + ∑ u ∈ Finset.range r,
        (mismatch (C u) (C (u + 1)) + mismatch (C' u) (C' (u + 1)))) →
      F d p (T r) p' = if d = mismatch (C r) p + mismatch (C' r) p' + (r + ∑ u ∈ Finset.range r,
          (mismatch (C u) (C (u + 1)) + mismatch (C' u) (C' (u + 1)))) then
        c * stepWeight (C r) p (C' r) p' *
          ∏ u ∈ Finset.range r, stepWeight (C u) (C (u + 1)) (C' u) (C' (u + 1)) else 0 := by
    induction d with
    | zero =>
      intro r p p' hr hK _
      rw [hbase _ _ _ (by rw [hlen r hr]; omega)]
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hp : p = 0 <;> by_cases hp' : p' = 0 <;>
          simp [hC, hC', hp, hp', mismatch, stepWeight, eq_comm]
      · have hne : T r ≠ T 0 := fun h ↦ by
          have := congrArg List.length h
          rw [hlen r hr, hlen 0 (Nat.zero_le _)] at this
          omega
        rw [ite_eq_right fun h ↦ hne h.2.2, ite_eq_right (by omega)]
    | succ d ih =>
      intro r p p' hr hK hle
      set base := r + ∑ u ∈ Finset.range r,
        (mismatch (C u) (C (u + 1)) + mismatch (C' u) (C' (u + 1)))
      set W := ∏ u ∈ Finset.range r, stepWeight (C u) (C (u + 1)) (C' u) (C' (u + 1))
      -- Writing a letter helps only if both end states carry the labels of the next letter.
      have hwrite : ∑ b, F d p ((p, b, p') :: T r) p' =
          if C r = p ∧ C' r = p' ∧ d + 1 = base then c * W else 0 := by
        by_cases h : r ≠ 0 ∧ C r = p ∧ C' r = p'
        · obtain ⟨hr0, rfl, rfl⟩ := h
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          obtain ⟨b, hb⟩ := hT r (by omega)
          simp only [hself, zero_add] at hle
          have hb' : base = mismatch (C r) (C (r + 1)) + mismatch (C' r) (C' (r + 1)) +
              (r + ∑ u ∈ Finset.range r,
                (mismatch (C u) (C (u + 1)) + mismatch (C' u) (C' (u + 1)))) + 1 := by
            simp only [base, Finset.sum_range_succ, Nat.succ_eq_add_one]
            omega
          rw [Finset.sum_eq_single b, Nat.succ_eq_add_one, ← hb,
            ih r _ _ (by omega) (by omega) (by omega)]
          · simp only [true_and, hb', add_left_inj]
            split_ifs
            · simp only [W, Finset.prod_range_succ]; ring
            · rfl
          · intro b' _ hne
            refine hoff d _ _ _ (by rw [List.length_cons, hlen _ hr]; omega) fun s hs h ↦ ?_
            have hl := congrArg List.length h
            rw [List.length_cons, hlen _ hr, hlen _ hs] at hl
            obtain rfl : s = r := by omega
            rw [hb] at h
            simp only [List.cons.injEq, Prod.mk.injEq] at h
            exact hne h.1.2.1
          · simp
        · rw [ite_eq_right]
          · refine Finset.sum_eq_zero fun b _ ↦
              hoff d _ _ _ (by rw [List.length_cons, hlen r hr]; omega) fun s hs hs' ↦ h ?_
            have hl := congrArg List.length hs'
            rw [List.length_cons, hlen _ hr, hlen _ hs] at hl
            obtain rfl : r = s + 1 := by omega
            obtain ⟨b', hb'⟩ := hT s (by omega)
            rw [hb'] at hs'
            simp only [List.cons.injEq, Prod.mk.injEq] at hs'
            exact ⟨by omega, hs'.1.1.symm, hs'.1.2.2.symm⟩
          · rintro ⟨h1, h2, h3⟩
            refine h ⟨?_, h1, h2⟩
            rintro rfl
            simp [base] at h3
      have hreset (x x' : Fin 2) (hx : d ≤ mismatch (C r) x + mismatch (C' r) x' + base) :
          F d x (T r) x' = if d = mismatch (C r) x + mismatch (C' r) x' + base then
            c * stepWeight (C r) x (C' r) x' * W else 0 :=
        ih r x x' hr (by omega) hx
      have hcases : ∀ a x : Fin 2, x = a ∨ x = a + 1 := by decide
      rw [hstep, hwrite, htwo (fun x ↦ F d x (T r) p') (C r), htwo (fun x ↦ F d p (T r) x) (C' r)]
      obtain rfl | rfl := hcases (C r) p <;> obtain rfl | rfl := hcases (C' r) p' <;>
      · simp only [hself, hflip] at hle ⊢
        repeat rw [hreset _ _ (by simp only [hself, hflip]; omega)]
        simp only [hself, hflip, hw₀, hw₁, hw₁', hne, true_and, false_and, and_false]
        split_ifs <;> first | (exfalso; omega) | ring
  simpa only [hTj] using key d j 0 0 le_rfl (by omega) hdj

/-! ## Test functionals -/

/-- The word `w` as a bounded word. -/
private abbrev toBoundedWord {K j k : ℕ} (hj : j ≤ k) (w : Fin j → Fin K) : BoundedWord K k :=
  ⟨⟨j, by omega⟩, w⟩

private theorem wordIsolatorBra_dotProduct_ne_zero_iff {q K j k : ℕ} (hq : 2 ≤ q) (hj : j ≤ k)
    (w : Fin j → Fin K) (l : List (Fin K)) (hl : l.length ≤ k) :
    (∀ site, wordIsolatorBra hq K k (toBoundedWord hj w) site ⬝ᵥ wordKet hq l ≠ 0) ↔
      l = List.ofFn w := by
  have hket (x : BoundedWord K k) : wordKet hq (List.ofFn x.2) =
      wordProdMat hq (boundedWordList x) *ᵥ coneInitVec hq := by
    rw [wordKet, List.map_ofFn]; rfl
  constructor
  · intro h
    by_contra hne
    have hx := hket (toBoundedWord hl l.get)
    rw [show List.ofFn (toBoundedWord hl l.get).2 = l from List.ofFn_get l] at hx
    refine Finset.prod_ne_zero_iff.mpr (fun site _ ↦ hx ▸ h site)
      (wordIsolator_prod_eq_zero_of_ne hq fun h' ↦ hne ?_)
    have := congrArg (fun x : BoundedWord K k ↦ List.ofFn x.2) h'
    simpa using this
  · rintro rfl site
    rw [hket (toBoundedWord hj w)]
    exact Finset.prod_ne_zero_iff.mp (wordIsolator_prod_ne_zero_self hq (toBoundedWord hj w))
      site (Finset.mem_univ _)

/-- The product functional that reads the clock word `α` in both clocks, the bulk word `w` in both
halves of the bulk, and the state `|0⟩` at both ends. -/
private def coreBra {q B j k : ℕ} (hq : 2 ≤ q) (hj : j ≤ k) (α : Fin j → Fin 2)
    (w : Fin j → Fin B) (v : Fin (pingPongCoreLen B k)) : Fin q → ℂ :=
  if h0 : v.val = 0 then pinKet hq 0
  else if h1 : v.val < 1 + wordSiteCount 2 k then
    wordIsolatorBra hq 2 k (toBoundedWord hj α) ⟨v.val - 1, by omega⟩
  else if h2 : v.val < 1 + wordSiteCount 2 k + wordSiteCount B k then
    wordIsolatorBra hq B k (toBoundedWord hj w) ⟨v.val - (1 + wordSiteCount 2 k), by omega⟩
  else if h3 : v.val < 1 + wordSiteCount 2 k + 2 * wordSiteCount B k then
    wordIsolatorBra hq B k (toBoundedWord hj w)
      ⟨v.val - (1 + wordSiteCount 2 k + wordSiteCount B k), by omega⟩
  else if h4 : v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k then
    wordIsolatorBra hq 2 k (toBoundedWord hj α)
      ⟨v.val - (1 + wordSiteCount 2 k + 2 * wordSiteCount B k), by omega⟩
  else pinKet hq 0

/-- The sites to the left of the midpoint cut. -/
private abbrev leftHalf (B k : ℕ) : Finset (Fin (pingPongCoreLen B k)) :=
  interval (pingPongCoreLen B k) 0 (pingPongMidCut B k)

private abbrev coreWord {B j : ℕ} (α : Fin j → Fin 2) (w : Fin j → Fin B) (α' : Fin j → Fin 2) :
    List (Fin 2 × Fin B × Fin 2) :=
  List.ofFn fun t ↦ (α t, w t, α' t)

private theorem pinKet_dotProduct {q : ℕ} (hq : 2 ≤ q) (p : Fin 2) :
    pinKet hq 0 ⬝ᵥ pinKet hq p = if p = 0 then 1 else 0 := by
  rw [pinKet, single_one_dotProduct, pinKet, Pi.single_apply]
  exact if_congr (by rw [Fin.ext_iff, Fin.ext_iff, eq_comm]) rfl rfl

/-- The left functional of `(α, w)` and the right functional of `(α', w')` together detect only
the word with clock labels `α`, `α'` and bulk word `w = w'`, and only the end states `0`. -/
private theorem coreBra_dotProduct_ne_zero_iff {q B j k : ℕ} (hq : 2 ≤ q) (hj : j ≤ k)
    (α α' : Fin j → Fin 2) (w w' : Fin j → Fin B) (p : Fin 2)
    (l : List (Fin 2 × Fin B × Fin 2)) (p' : Fin 2) (hl : l.length ≤ k) :
    (∀ v, (if v ∈ leftHalf B k then coreBra hq hj α w v else coreBra hq hj α' w' v) ⬝ᵥ
        coreKet hq B k p l p' v ≠ 0) ↔
      w = w' ∧ p = 0 ∧ p' = 0 ∧ l = coreWord α w α' := by
  have hNL := wordSiteCount_pos 2 k
  have hiso {K : ℕ} (x : Fin j → Fin K) (f : Fin 2 × Fin B × Fin 2 → Fin K) :=
    wordIsolatorBra_dotProduct_ne_zero_iff hq hj x (l.map f) (by simpa using hl)
  constructor
  · intro h
    have h₁ := (hiso α (·.1)).mp fun s ↦ by
      have := h ⟨1 + s.val, by simp only [pingPongCoreLen]; omega⟩
      simp only [coreBra, coreKet, mem_interval, pingPongMidCut] at this
      split_ifs at this <;> first | (exfalso; omega) | simpa using this
    have h₂ := (hiso w (·.2.1)).mp fun s ↦ by
      have := h ⟨1 + wordSiteCount 2 k + s.val, by simp only [pingPongCoreLen]; omega⟩
      simp only [coreBra, coreKet, mem_interval, pingPongMidCut] at this
      split_ifs at this <;> first | (exfalso; omega) | simpa using this
    have h₃ := (hiso w' (·.2.1)).mp fun s ↦ by
      have := h ⟨1 + wordSiteCount 2 k + wordSiteCount B k + s.val, by
        simp only [pingPongCoreLen]; omega⟩
      simp only [coreBra, coreKet, mem_interval, pingPongMidCut] at this
      split_ifs at this <;> first | (exfalso; omega) | simpa using this
    have h₄ := (hiso α' (·.2.2)).mp fun s ↦ by
      have := h ⟨1 + wordSiteCount 2 k + 2 * wordSiteCount B k + s.val, by
        simp only [pingPongCoreLen]; omega⟩
      simp only [coreBra, coreKet, mem_interval, pingPongMidCut] at this
      split_ifs at this <;> first | (exfalso; omega) | simpa using this
    have h₀ : p = 0 := by
      have := h ⟨0, by simp only [pingPongCoreLen]; omega⟩
      simpa [coreBra, coreKet, pinKet_dotProduct] using this
    have h₅ : p' = 0 := by
      have hlast (α : Fin j → Fin 2) (w : Fin j → Fin B) :
          coreBra hq hj α w ⟨pingPongCoreLen B k - 1, by simp only [pingPongCoreLen]; omega⟩ =
            pinKet hq 0 := by
        simp only [coreBra]
        split_ifs with h0 h1 h2 h3 h4 <;> first
          | rfl
          | (exfalso; simp only [pingPongCoreLen] at *; omega)
      have := h ⟨pingPongCoreLen B k - 1, by simp only [pingPongCoreLen]; omega⟩
      rw [hlast, hlast, ite_self, show coreKet hq B k p l p' _ = pinKet hq p' from
        segment_last _ _ _ _ _ _ rfl, pinKet_dotProduct] at this
      simpa using this
    refine ⟨List.ofFn_injective (h₂.symm.trans h₃), h₀, h₅, List.ext_getElem ?_ fun t ht _ ↦ ?_⟩
    · simpa using congrArg List.length h₁
    · have e₁ := List.getElem_of_eq h₁ (i := t) (by simpa using ht)
      have e₂ := List.getElem_of_eq h₂ (i := t) (by simpa using ht)
      have e₄ := List.getElem_of_eq h₄ (i := t) (by simpa using ht)
      simp only [List.getElem_map, List.getElem_ofFn] at e₁ e₂ e₄ ⊢
      exact Prod.ext e₁ (Prod.ext e₂ e₄)
  · rintro ⟨rfl, rfl, rfl, rfl⟩ v
    have h₁ := (hiso α (·.1)).mpr (by simp [List.map_ofFn, Function.comp_def])
    have h₂ := (hiso w (·.2.1)).mpr (by simp [List.map_ofFn, Function.comp_def])
    have h₄ := (hiso α' (·.2.2)).mpr (by simp [List.map_ofFn, Function.comp_def])
    have hpin : pinKet hq 0 ⬝ᵥ pinKet hq 0 ≠ 0 := by simp [pinKet_dotProduct]
    have hv := v.isLt
    simp only [pingPongCoreLen] at hv
    simp only [coreBra, coreKet, mem_interval, pingPongMidCut]
    split_ifs <;> first
      | (exfalso; omega)
      | with_reducible first | exact hpin | exact h₁ _ | exact h₂ _ | exact h₄ _

/-- The value of the pairing is a product of two nonzero constants, one for each side of the
midpoint cut. -/
private theorem exists_coreBra_dotProduct_eq {q B j k : ℕ} (hq : 2 ≤ q) (hj : j ≤ k) :
    ∃ cL cR : (Fin j → Fin 2) → (Fin j → Fin B) → ℂ, (∀ α w, cL α w ≠ 0) ∧ (∀ α w, cR α w ≠ 0) ∧
      ∀ α w α' w' p l p', l.length ≤ k →
        productVector (fun v ↦ if v ∈ leftHalf B k then coreBra hq hj α w v
            else coreBra hq hj α' w' v) ⬝ᵥ productVector (coreKet hq B k p l p') =
          if p = 0 ∧ p' = 0 ∧ l = coreWord α w α' then
            (if w = w' then cL α w * cR α' w' else 0) else 0 := by
  let g (α : Fin j → Fin 2) (w : Fin j → Fin B) (v : Fin (pingPongCoreLen B k)) : ℂ :=
    coreBra hq hj α w v ⬝ᵥ coreKet hq B k 0 (coreWord α w α) 0 v
  have hg α w v : g α w v ≠ 0 := by
    simpa using (coreBra_dotProduct_ne_zero_iff hq hj α α w w 0 (coreWord α w α) 0
      (by simpa using hj)).mpr ⟨rfl, rfl, rfl, rfl⟩ v
  refine ⟨fun α w ↦ ∏ v ∈ leftHalf B k, g α w v, fun α w ↦ ∏ v ∈ (leftHalf B k)ᶜ, g α w v,
    fun α w ↦ Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg α w v,
    fun α w ↦ Finset.prod_ne_zero_iff.mpr fun v _ ↦ hg α w v, fun α w α' w' p l p' hl ↦ ?_⟩
  rw [productVector_dotProduct]
  have hiff := coreBra_dotProduct_ne_zero_iff hq hj α α' w w' p l p' hl
  by_cases h : w = w' ∧ p = 0 ∧ p' = 0 ∧ l = coreWord α w α'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left rfl,
      ← Finset.prod_mul_prod_compl (leftHalf B k)]
    congr 1 <;> refine Finset.prod_congr rfl fun v hv ↦ ?_
    · rw [ite_eq_left hv]
      have hv' := mem_interval.mp hv
      simp only [pingPongMidCut] at hv'
      simp only [g, coreKet, List.map_ofFn, Function.comp_def]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right (Finset.mem_compl.mp hv)]
      have hv' := mt mem_interval.mpr (Finset.mem_compl.mp hv)
      simp only [pingPongMidCut] at hv'
      simp only [g, coreKet, List.map_ofFn, Function.comp_def]
      split_ifs <;> first | rfl | omega
  · have h0 : ∏ v, (if v ∈ leftHalf B k then coreBra hq hj α w v else coreBra hq hj α' w' v) ⬝ᵥ
        coreKet hq B k p l p' v = 0 := by
      by_contra h0
      exact h (hiff.mp fun v ↦ Finset.prod_ne_zero_iff.mp h0 v (Finset.mem_univ v))
    rw [h0]
    split_ifs with h₁ h₂
    · exact absurd ⟨h₂, h₁⟩ h
    · rfl
    · rfl

/-! ## Midpoint rank of the core operator -/

/-- For `B ≥ 2`, `q ≥ 2`, and `k ≥ 1`, the midpoint operator Schmidt rank of
`pingPongCoreMPO hq B k` is exactly `B`. Combined with `pingPongCoreMPO_isOpenMPS`, this
certifies exact open-boundary MPO bond dimension `B`. -/
theorem operatorSchmidtRank_cutOperator_pingPongCoreMPO_eq
    {q B k : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (hk : 1 ≤ k) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (pingPongCoreLen B k) 0 (pingPongMidCut B k))
          (pingPongCoreMPO hq B k)) = B := by
  classical
  refine le_antisymm ((MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le _).mp
    (pingPongCoreMPO_isOpenMPS hq hB k) _ (by simp only [pingPongMidCut]; omega)
    (by simp only [pingPongMidCut, pingPongCoreLen]; omega)) ?_
  obtain ⟨cL, cR, hcL, hcR, hc⟩ := exists_coreBra_dotProduct_eq (q := q) (B := B) hq hk
  have h := card_le_operatorSchmidtRank_cutOperator_of_pairing (leftHalf B k)
    (pingPongCoreMPO hq B k) (fun b : Fin B ↦ coreBra hq hk (fun _ ↦ 0) fun _ ↦ b)
    (coreKet hq B k 0 [] 0) ?_
  · simpa using h
  have hpair : (Matrix.of fun b b' : Fin B ↦
      productVector (fun v ↦ if v ∈ leftHalf B k then coreBra hq hk (fun _ ↦ 0) (fun _ ↦ b) v
        else coreBra hq hk (fun _ ↦ 0) (fun _ ↦ b') v) ⬝ᵥ
          (pingPongCoreMPO hq B k *ᵥ productVector (coreKet hq B k 0 [] 0))) =
      Matrix.diagonal fun b ↦ cL (fun _ ↦ 0) (fun _ ↦ b) * cR (fun _ ↦ 0) fun _ ↦ b := by
    ext b b'
    simp only [Matrix.of_apply, pingPongCoreMPO_mulVec, dotProduct_sum, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single b, hc _ _ _ _ _ _ _ (by simpa using hk)]
    · by_cases hb : b = b'
      · subst hb; simp
      · simp [hb, funext_iff]
    · intro x _ hx
      rw [hc _ _ _ _ _ _ _ (by simpa using hk), ite_eq_right]
      simpa using hx
    · simp
  rw [hpair]
  refine Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
    fun b ↦ ?_))
  exact (mul_ne_zero (hcL _ _) (hcR _ _)).isUnit

/-! ## Label words with prescribed changes -/

/-- The parity of the number of elements of `A` below `u`. -/
private def parity {n : ℕ} (A : Finset (Fin n)) (u : ℕ) : Fin 2 :=
  ⟨(A.filter (·.val < u)).card % 2, Nat.mod_lt _ two_pos⟩

private theorem parity_eq_succ_iff {n : ℕ} (A : Finset (Fin n)) (u : Fin n) :
    parity A u = parity A (u + 1) ↔ u ∉ A := by
  have h : A.filter (·.val < u.val + 1) = A.filter (·.val < u.val) ∪ A.filter (· = u) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun v _ ↦ ?_
    rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
  have hdis : Disjoint (A.filter (·.val < u.val)) (A.filter (· = u)) :=
    Finset.disjoint_filter.mpr fun v _ hv h ↦ hv.ne (congrArg Fin.val h)
  simp only [parity, Fin.ext_iff]
  rw [h, Finset.card_union_of_disjoint hdis, Finset.filter_eq']
  by_cases hu : u ∈ A
  · simp only [hu, ↓reduceIte, Finset.card_singleton, not_true_eq_false, iff_false]
    omega
  · simp [hu]

/-! ## Exact midpoint cut-rank lower bound -/

/-- The pairing of the test functionals with `P(H_core)`: only the leading coefficient of `P`
contributes, with one factor `1 / 2` for each change of a label and a factor `2` for each
position at which both labels change. -/
private theorem coreBra_dotProduct_aeval {q B j s : ℕ} (hq : 2 ≤ q) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ j + 4 * s) {A A' : Finset (Fin (j + 1))} (hA : A.card = 2 * s)
    (hA' : A'.card = 2 * s) (w w' : Fin j → Fin B) {c : ℂ}
    (hc : ∀ p l p', l.length ≤ j + 4 * s →
      productVector (fun v ↦ if v ∈ leftHalf B (j + 4 * s) then
          coreBra hq (Nat.le_add_right _ _) (fun t : Fin j ↦ parity A (t + 1)) w v
        else coreBra hq (Nat.le_add_right _ _) (fun t : Fin j ↦ parity A' (t + 1)) w' v) ⬝ᵥ
          productVector (coreKet hq B (j + 4 * s) p l p') =
        if p = 0 ∧ p' = 0 ∧
            l = coreWord (fun t ↦ parity A (t + 1)) w (fun t ↦ parity A' (t + 1)) then c else 0) :
    productVector (fun v ↦ if v ∈ leftHalf B (j + 4 * s) then
          coreBra hq (Nat.le_add_right _ _) (fun t : Fin j ↦ parity A (t + 1)) w v
        else coreBra hq (Nat.le_add_right _ _) (fun t : Fin j ↦ parity A' (t + 1)) w' v) ⬝ᵥ
      (Polynomial.aeval (pingPongCoreHam hq B (j + 4 * s)) P *ᵥ
        productVector (coreKet hq B (j + 4 * s) 0 [] 0)) =
      P.coeff (j + 4 * s) * (c * ((1 / 2) ^ (4 * s) * 2 ^ (A ∩ A').card)) := by
  set φ := productVector fun v ↦ if v ∈ leftHalf B (j + 4 * s) then
      coreBra hq (Nat.le_add_right _ _) (fun t : Fin j ↦ parity A (t + 1)) w v
    else coreBra hq (Nat.le_add_right _ _) (fun t : Fin j ↦ parity A' (t + 1)) w' v
  set H := pingPongCoreHam hq B (j + 4 * s)
  have hzero (A : Finset (Fin (j + 1))) : parity A 0 = 0 := by simp [parity]
  have hend {A : Finset (Fin (j + 1))} (hA : A.card = 2 * s) : parity A (j + 1) = 0 := by
    have h : A.filter (·.val < j + 1) = A := Finset.filter_true_of_mem fun v _ ↦ v.isLt
    refine Fin.ext ?_
    simp only [parity, h, hA, Nat.mul_mod_right, Fin.val_zero]
  have hmis (A : Finset (Fin (j + 1))) (u : Fin (j + 1)) :
      mismatch (parity A u) (parity A (u + 1)) = if u ∈ A then 1 else 0 := by
    by_cases hu : u ∈ A <;> simp [mismatch, parity_eq_succ_iff, hu]
  have hcost : mismatch (parity A j) 0 + mismatch (parity A' j) 0 +
      (j + ∑ u ∈ Finset.range j, (mismatch (parity A u) (parity A (u + 1)) +
        mismatch (parity A' u) (parity A' (u + 1)))) = j + 4 * s := by
    have h : ∑ u ∈ Finset.range (j + 1), (mismatch (parity A u) (parity A (u + 1)) +
        mismatch (parity A' u) (parity A' (u + 1))) = 4 * s := by
      rw [Finset.sum_range]
      simp only [hmis, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hA, hA', Nat.cast_id]
      omega
    rw [Finset.sum_range_succ, hend hA, hend hA'] at h
    omega
  have hweight : stepWeight (parity A j) 0 (parity A' j) 0 *
      ∏ u ∈ Finset.range j, stepWeight (parity A u) (parity A (u + 1)) (parity A' u)
        (parity A' (u + 1)) = (1 / 2) ^ (4 * s) * 2 ^ (A ∩ A').card := by
    have h : ∏ u ∈ Finset.range (j + 1), stepWeight (parity A u) (parity A (u + 1))
        (parity A' u) (parity A' (u + 1)) = (1 / 2) ^ (4 * s) * 2 ^ (A ∩ A').card := by
      have hterm (u : Fin (j + 1)) : stepWeight (parity A u) (parity A (u + 1)) (parity A' u)
          (parity A' (u + 1)) = (if u ∈ A then 1 / 2 else 1) * (if u ∈ A' then 1 / 2 else 1) *
            if u ∈ A ∩ A' then 2 else 1 := by
        by_cases hu : u ∈ A <;> by_cases hu' : u ∈ A' <;>
          simp [stepWeight, parity_eq_succ_iff, hu, hu']
      rw [Finset.prod_range]
      simp only [hterm, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_const, hA, hA']
      rw [← pow_add]
      congr 2
      omega
    rw [Finset.prod_range_succ, hend hA, hend hA'] at h
    rw [← h, mul_comm]
  have hF (d : ℕ) (hd : d ≤ j + 4 * s) :
      φ ⬝ᵥ (H ^ d *ᵥ productVector (coreKet hq B (j + 4 * s) 0 [] 0)) =
        if d = j + 4 * s then c * ((1 / 2) ^ (4 * s) * 2 ^ (A ∩ A').card) else 0 := by
    have h := transfer_eq (K := j + 4 * s) (j := j) (c := c) (C := parity A) (C' := parity A')
      (F := fun d p l p' ↦ φ ⬝ᵥ (H ^ d *ᵥ productVector (coreKet hq B (j + 4 * s) p l p')))
      (T := fun r ↦ (coreWord (fun t ↦ parity A (t + 1)) w (fun t ↦ parity A' (t + 1))).drop r)
      (fun d p l p' ↦ by
        rw [pow_succ, ← Matrix.mulVec_mulVec, pingPongCoreHam_mulVec]
        simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_sum, dotProduct_smul, smul_eq_mul])
      (fun p l p' hl ↦ by rw [pow_zero, Matrix.one_mulVec, hc p l p' hl, List.drop_zero])
      (hzero A) (hzero A') (by simp)
      (fun r hr ↦ ⟨w ⟨r, hr⟩, by rw [List.drop_eq_getElem_cons (by simpa using hr)]; simp⟩)
      d hd (by rw [hcost]; exact hd)
    simpa only [hcost, mul_assoc, hweight] using h
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Matrix.sum_mulVec, dotProduct_sum,
    Finset.sum_range_succ, Finset.sum_eq_zero fun d hd ↦ ?_, zero_add, Matrix.smul_mulVec,
    dotProduct_smul, hF _ le_rfl, ite_eq_left rfl, smul_eq_mul]
  have hd := Finset.mem_range.mp hd
  rw [Matrix.smul_mulVec, dotProduct_smul, hF d hd.le, ite_eq_right hd.ne, smul_zero]

/-- **Core Ping-Pong midpoint cut-rank lower bound:** for every bond dimension `B`, local
dimension `q ≥ 2`, `j s : ℕ`, `k = j + 4 * s`, and every polynomial `P ∈ ℂ[X]` of degree at
most `k` with nonzero degree-`k` coefficient `P.coeff k ≠ 0`, the midpoint operator Schmidt
rank of `Polynomial.aeval (pingPongCoreHam hq B k) P` is at least
`B ^ j * (j + 1).choose (2 * s)`.

Supporting the exponential refutation of the printed `B ^ k` bound in ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333; see `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`. -/
theorem operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge
    {q B j s : ℕ} (hq : 2 ≤ q) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ j + 4 * s) (hlead : P.coeff (j + 4 * s) ≠ 0) :
    B ^ j * (j + 1).choose (2 * s) ≤
      Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (pingPongCoreLen B (j + 4 * s)) 0 (pingPongMidCut B (j + 4 * s)))
          (Polynomial.aeval (pingPongCoreHam hq B (j + 4 * s)) P)) := by
  classical
  let ι := (Fin j → Fin B) × {A : Finset (Fin (j + 1)) // A.card = 2 * s}
  have hcard : Fintype.card ι = B ^ j * (j + 1).choose (2 * s) := by
    simp [ι, Fintype.card_prod]
  let α (A : {A : Finset (Fin (j + 1)) // A.card = 2 * s}) (t : Fin j) : Fin 2 :=
    parity A.val (t + 1)
  obtain ⟨cL, cR, hcL, hcR, hc⟩ := exists_coreBra_dotProduct_eq (q := q) (B := B) hq
    (Nat.le_add_right j (4 * s))
  rw [← hcard]
  refine card_le_operatorSchmidtRank_cutOperator_of_pairing (leftHalf B (j + 4 * s)) _
    (fun i : ι ↦ coreBra hq (Nat.le_add_right _ _) (α i.2) i.1)
    (coreKet hq B (j + 4 * s) 0 [] 0) ?_
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).mpr fun x hx ↦ ?_
  funext ⟨w, A⟩
  have hz : overlapGramMatrix (j + 1) (2 * s) *ᵥ (fun A' ↦ cR (α A') w * x (w, A')) = 0 := by
    funext A'
    have hrow := congrFun hx (w, A')
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.zero_apply, ι, Fintype.sum_prod_type] at hrow
    have hterm (w' : Fin j → Fin B) (A'' : {A : Finset (Fin (j + 1)) // A.card = 2 * s}) :=
      coreBra_dotProduct_aeval hq P hdeg A'.property A''.property w w'
        (hc (α A') w (α A'') w')
    simp only [dotProduct, Matrix.mulVec] at hterm
    simp only [α, hterm] at hrow
    rw [Finset.sum_eq_single w (fun w' _ hw' ↦ by simp [hw'.symm]) (by simp)] at hrow
    refine (mul_eq_zero.mp (Eq.trans ?_ hrow)).resolve_left
      (mul_ne_zero (mul_ne_zero hlead (hcL (α A') w))
        (pow_ne_zero (4 * s) (one_div_ne_zero (two_ne_zero (α := ℂ)))))
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ↓reduceIte, overlapGramMatrix, α]
    exact Finset.sum_congr rfl fun A'' _ ↦ by ring
  have := congrFun (overlapGramMatrix_mulVec_injective (j + 1) (2 * s)
    (hz.trans (Matrix.mulVec_zero _).symm)) A
  exact (mul_eq_zero.mp this).resolve_left (hcR _ _)

/-! ## Explicit exponential bounds for `B = 2` and general `B ≥ 2` -/

private theorem choose_pow_le_choose_mul (a c m : ℕ) :
    (a.choose c) ^ m ≤ (a * m).choose (c * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (a * m).choose (c * m) * a.choose c ≤ (a * m + a).choose (c * m + c) := by
      rw [Nat.add_choose_eq]
      have hmem : (c * m, c) ∈ Finset.HasAntidiagonal.antidiagonal (c * m + c) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ (a * m).choose p.1 * a.choose p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem
    calc
      (a.choose c) ^ (m + 1) = (a.choose c) ^ m * a.choose c := pow_succ _ m
      _ ≤ (a * m).choose (c * m) * a.choose c := Nat.mul_le_mul_right _ ih
      _ ≤ (a * m + a).choose (c * m + c) := hstep
      _ = (a * (m + 1)).choose (c * (m + 1)) := by ring_nf

/-- Explicit exponential gap at `B = 2` and `k = 12 * m`:
`7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤ operatorSchmidtRank`, surpassing
`2 ^ (12 * m) = 4096 ^ m` by an exponential factor `(7 / 4) ^ m`. -/
theorem operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_bond_two_ge
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ 12 * m) (hlead : P.coeff (12 * m) ≠ 0) :
    7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ∧
      2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤
        Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q)
            (interval (pingPongCoreLen 2 (12 * m)) 0 (pingPongMidCut 2 (12 * m)))
            (Polynomial.aeval (pingPongCoreHam hq 2 (12 * m)) P)) := by
  have hk : 8 * m + 4 * m = 12 * m := by omega
  refine ⟨?_, ?_⟩
  · have h28 : Nat.choose 8 2 = 28 := by decide
    have hch : 28 ^ m ≤ (8 * m + 1).choose (2 * m) := by
      calc
        28 ^ m = (Nat.choose 8 2) ^ m := by rw [h28]
        _ ≤ (8 * m).choose (2 * m) := choose_pow_le_choose_mul 8 2 m
        _ ≤ (8 * m + 1).choose (2 * m) := Nat.choose_le_choose (2 * m) (Nat.le_succ _)
    calc
      7168 ^ m = (2 ^ 8 * 28) ^ m := by norm_num
      _ = 2 ^ (8 * m) * 28 ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) := Nat.mul_le_mul_left _ hch
  · rw [← hk] at hdeg hlead ⊢
    exact operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge
      (q := q) (B := 2) (j := 8 * m) (s := m) hq P hdeg hlead

/-- Explicit exponential lower bound for general `B ≥ 2` at `s = m`, `j = 4 * B ^ 2 * m`,
`k = (4 * B ^ 2 + 4) * m`:
`4 ^ m * B ^ k ≤ B ^ j * j.choose (2 * s) ≤ operatorSchmidtRank`. -/
theorem operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_general_ge
    {q B : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (m : ℕ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ (4 * B ^ 2 + 4) * m)
    (hlead : P.coeff ((4 * B ^ 2 + 4) * m) ≠ 0) :
    4 ^ m * B ^ ((4 * B ^ 2 + 4) * m) ≤
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ∧
      B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ≤
        Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q)
            (interval (pingPongCoreLen B ((4 * B ^ 2 + 4) * m)) 0
              (pingPongMidCut B ((4 * B ^ 2 + 4) * m)))
            (Polynomial.aeval (pingPongCoreHam hq B ((4 * B ^ 2 + 4) * m)) P)) := by
  have hk : 4 * B ^ 2 * m + 4 * m = (4 * B ^ 2 + 4) * m := by ring
  refine ⟨?_, ?_⟩
  · have hbase : 4 * B ^ 4 ≤ (4 * B ^ 2).choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 4 * B ^ 2 * (4 * B ^ 2 - 1) / 2 = 2 * B ^ 2 * (4 * B ^ 2 - 1) := by
        have : 4 * B ^ 2 * (4 * B ^ 2 - 1) = 2 * (2 * B ^ 2 * (4 * B ^ 2 - 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      rw [h1]
      have h2 : 2 * B ^ 2 ≤ 4 * B ^ 2 - 1 := by
        have hB2 : 4 ≤ B ^ 2 := by nlinarith only [hB]
        omega
      calc
        4 * B ^ 4 = 2 * B ^ 2 * (2 * B ^ 2) := by ring
        _ ≤ 2 * B ^ 2 * (4 * B ^ 2 - 1) := Nat.mul_le_mul_left _ h2
    have hch : (4 * B ^ 4) ^ m ≤ (4 * B ^ 2 * m).choose (2 * m) :=
      (Nat.pow_le_pow_left hbase m).trans (choose_pow_le_choose_mul (4 * B ^ 2) 2 m)
    have hpoweq : 4 ^ m * B ^ ((4 * B ^ 2 + 4) * m) =
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 4) ^ m := by
      rw [← hk, pow_add, mul_pow, ← pow_mul]
      ring
    rw [hpoweq]
    exact Nat.mul_le_mul_left _ hch
  · rw [← hk] at hdeg hlead ⊢
    have hstep := operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_ge
      (q := q) (B := B) (j := 4 * B ^ 2 * m) (s := m) hq P hdeg hlead
    have hmono : B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ≤
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m + 1).choose (2 * m) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose (2 * m) (Nat.le_succ _))
    exact hmono.trans hstep

end TNLean.MPS.AreaLaw

end
