/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Real.ComplexSqrt
import TNLean.MPS.MPU.Index.IdentityIndex
import TNLean.MPS.MPU.Index.RepresentativeIndex
import TNLean.MPS.MPU.Index.RepresentativeIndexTensorProduct
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.Transfer.Scaling

/-!
# Finite-blocking transient obstructions for nonminimal MPUs

While `RawBlockedSourceRanks.lean` proves that the raw blocked source-cut ranks
of an arbitrary (possibly nonminimal) MPU tensor stabilize to the canonical-form-II
ranks for all `k ≥ 3 * D * D` (and at `k = D ^ 4`), this module shows that blocking
past the nilpotent virtual transient is strictly necessary:

* In bond dimension `D = 3`, a bordered qubit identity has raw ranks `(3, 3)` versus
  CFII ranks `(2, 2)`, and a bordered qubit right shift has raw ranks `(4, 2)` versus
  CFII ranks `(4, 1)` with wrong raw index `(1 / 2) * log₂(4 / 2) = 1 / 2 ≠ 1`.
* In bond dimension `D = 4`, an asymmetric bordered qubit identity has raw ranks
  `(3, 4)` versus CFII ranks `(2, 2)`, giving a nonzero raw index
  `(1 / 2) * log₂(3 / 4) ≠ 0`.
* For every `m ≥ 2`, a bond-`(m + 1)` nilpotent Jordan-chain bordered qubit identity
  has exact raw blocked source ranks `r[U.blockOp k] = ℓ[U.blockOp k] = 2 ^ k + (m - k)`
  for every `k ≥ 1`, failing to match the CFII ranks `(2 ^ k, 2 ^ k)` for every
  `1 ≤ k ≤ m - 1`.

## Main results

* `MPOTensor.exists_isMPU_bondThree_identity_rawRanks_ne_cfii`:
  `D = 3` bordered qubit identity with raw ranks `(3, 3)` vs CFII `(2, 2)`.
* `MPOTensor.exists_isMPU_bondThree_shift_rawIndex_ne_index`:
  `D = 3` bordered qubit right shift with raw ranks `(4, 2)` vs CFII `(4, 1)` and
  wrong raw index.
* `MPOTensor.exists_isMPU_bondThree_rawRanks_ne_cfii`:
  combined `D = 3` bordered-identity and bordered-shift obstructions.
* `MPOTensor.exists_isMPU_bondFour_rawIndex_ne_index`:
  `D = 4` asymmetric bordered qubit identity with raw ranks `(3, 4)` and wrong raw index.
* `MPOTensor.exists_isMPU_arbitrary_transient_rawRanks_ne_cfii`:
  for every `m ≥ 2`, a `D = m + 1` Jordan-chain bordered identity whose raw blocked
  source ranks disagree with the CFII ranks for every `1 ≤ k ≤ m - 1`.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV.
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open scoped Matrix BigOperators ComplexOrder

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

/-! ### Exact rank computation from a factorization and identity submatrix -/

private theorem rank_eq_of_factor_and_selector_one
    {ι κ ι₀ : Type} [Finite ι] [Finite κ] [Fintype ι₀] [DecidableEq ι₀]
    (M : Matrix ι κ ℂ) (L : Matrix ι ι₀ ℂ) (R : Matrix ι₀ κ ℂ)
    (rSel : ι₀ → ι) (cSel : ι₀ → κ)
    (hLR : ∀ i j, M i j = ∑ p : ι₀, L i p * R p j)
    (hSel : ∀ p q : ι₀, M (rSel p) (cSel q) = if p = q then 1 else 0) :
    M.rank = Fintype.card ι₀ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have hM : M = L * R := by
    ext i j
    change M i j = ∑ p : ι₀, L i p * R p j
    exact hLR i j
  let P : Matrix ι₀ ι ℂ := fun p i => if i = rSel p then 1 else 0
  let Q : Matrix κ ι₀ ℂ := fun j q => if j = cSel q then 1 else 0
  have hPMQ : P * M * Q = 1 := by
    ext p q
    change (∑ j : κ, (∑ i : ι, P p i * M i j) * Q j q) = (1 : Matrix ι₀ ι₀ ℂ) p q
    rw [Fintype.sum_eq_single (cSel q)]
    · rw [Fintype.sum_eq_single (rSel p)]
      · simp only [P, Q, ite_true, one_mul, mul_one, Matrix.one_apply]
        exact hSel p q
      · intro i hi
        simp [P, hi]
    · intro j hj
      simp [Q, hj]
  apply le_antisymm
  · rw [hM]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · calc
      Fintype.card ι₀ = (1 : Matrix ι₀ ι₀ ℂ).rank := Matrix.rank_one.symm
      _ = (P * M * Q).rank := by rw [hPMQ]
      _ ≤ (P * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _

private theorem rank_partialPerm {ι κ ι₀ : Type} [Finite ι] [Finite κ] [Fintype ι₀]
    [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (rowIdx : ι₀ → ι) (colIdx : ι₀ → κ)
    (hrow : Function.Injective rowIdx) (hcol : Function.Injective colIdx)
    (hM : ∀ i j, M i j = ∑ p : ι₀, (if i = rowIdx p then (1 : ℂ) else 0) *
      (if j = colIdx p then 1 else 0)) :
    M.rank = Fintype.card ι₀ := by
  classical
  refine rank_eq_of_factor_and_selector_one M
    (fun i p => if i = rowIdx p then 1 else 0)
    (fun p j => if j = colIdx p then 1 else 0)
    rowIdx colIdx hM (fun p q => ?_)
  rw [hM (rowIdx p) (colIdx q), Fintype.sum_eq_single p]
  · simp only [ite_true, one_mul, hcol.eq_iff, eq_comm]
  · intro r hr
    have hne : rowIdx p ≠ rowIdx r := fun h => hr (hrow h).symm
    simp [hne]

/-! ### Blocked source ranks of the qubit identity tensor -/

private theorem identityMPUTensor_blockOp_apply (k : ℕ) (σ τ : Fin k → Fin 2)
    (a b : Fin 1) :
    (identityMPUTensor 2).blockOp k (σ, τ) a b = if σ = τ then 1 else 0 := by
  induction k with
  | zero =>
      have hσ : σ = τ := funext fun i => Fin.elim0 i
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha; subst hb
      simp [hσ]
  | succ k ih =>
      rw [MPTensor.blockOp_succ_apply, Matrix.mul_apply, Fin.sum_univ_one]
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha; subst hb
      rw [ih (σ ∘ Fin.succ) (τ ∘ Fin.succ)]
      have hhead : identityMPUTensor 2 (σ 0, τ 0) 0 0 = if σ 0 = τ 0 then 1 else 0 := by
        by_cases h : σ 0 = τ 0 <;> simp [identityMPUTensor, idTensor, h]
      rw [hhead]
      by_cases h0 : σ 0 = τ 0
      · by_cases hs : σ ∘ Fin.succ = τ ∘ Fin.succ
        · have heq : σ = τ := funext fun i => Fin.cases h0 (fun j => congrFun hs j) i
          simp [heq]
        · have hne : σ ≠ τ := fun h => hs (congrArg (· ∘ Fin.succ) h)
          simp [h0, hs, hne]
      · have hne : σ ≠ τ := fun h => h0 (congrFun h 0)
        simp [h0, hne]

private theorem rightRank_identityMPUTensor_blockOp (k : ℕ) :
    r[(identityMPUTensor 2).blockOp k] = 2 ^ k := by
  have hr := rank_partialPerm (sourceCutM₁ ((identityMPUTensor 2).blockOp k))
    (fun σ : Fin k → Fin 2 => (σ, (0 : Fin 1)))
    (fun σ : Fin k → Fin 2 => ((0 : Fin 1), σ))
    (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ h => (Prod.mk.inj h).2)
    (fun ⟨σ, b⟩ ⟨a, τ⟩ => by
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha; subst hb
      rw [sourceCutM₁_apply, identityMPUTensor_blockOp_apply, Fintype.sum_eq_single σ]
      · simp [eq_comm]
      · intro σ' hσ'
        simp [hσ'.symm])
  simpa [rightRank, Fintype.card_fun, Fintype.card_fin] using hr

private theorem leftRank_identityMPUTensor_blockOp (k : ℕ) :
    ℓ[(identityMPUTensor 2).blockOp k] = 2 ^ k := by
  have hAdj : physicalAdjointTensor (identityMPUTensor 2) = identityMPUTensor 2 := by
    ext ⟨i, j⟩ a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb
    by_cases h : i = j <;> simp [physicalAdjointTensor_apply, identityMPUTensor, idTensor, h,
      eq_comm]
  rw [← rightRank_physicalAdjointTensor, physicalAdjointTensor_blockOp, hAdj]
  exact rightRank_identityMPUTensor_blockOp k

/-! ### Arbitrary-length nilpotent Jordan-chain bordered qubit identity -/

/-- A bond-`(m + 1)` qubit tensor placing the bond-1 identity on virtual coordinate `0`
and an `m × m` nilpotent Jordan block on virtual coordinates `{1, ..., m}` at `(0, 0)`. -/
private def jordanBorderedIdentity (m : ℕ) : MPOTensor 2 (m + 1) :=
  fun (i, j) a b =>
    (if a.val = 0 ∧ b.val = 0 ∧ i = j then (1 : ℂ) else 0) +
    (if i = 0 ∧ j = 0 ∧ 1 ≤ a.val ∧ b.val = a.val + 1 then 1 else 0)

private theorem jordanBorderedIdentity_blockOp_succ_apply (m n : ℕ)
    (σ τ : Fin (n + 1) → Fin 2) (a b : Fin (m + 1)) :
    (jordanBorderedIdentity m).blockOp (n + 1) (σ, τ) a b =
      (if a.val = 0 ∧ b.val = 0 ∧ σ = τ then (1 : ℂ) else 0) +
      (if σ = (fun _ => 0) ∧ τ = (fun _ => 0) ∧ 1 ≤ a.val ∧ b.val = a.val + (n + 1)
        then 1 else 0) := by
  induction n generalizing a b with
  | zero =>
      rw [MPTensor.blockOp_one]
      have hστ : σ = τ ↔ σ 0 = τ 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
      have hσ0 : σ = (fun _ => 0) ↔ σ 0 = 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
      have hτ0 : τ = (fun _ => 0) ↔ τ 0 = 0 :=
        ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
      simp only [jordanBorderedIdentity, hστ, hσ0, hτ0]
  | succ n ih =>
      rw [MPTensor.blockOp_succ_apply, Matrix.mul_apply]
      have hστ : σ = τ ↔ σ 0 = τ 0 ∧ σ ∘ Fin.succ = τ ∘ Fin.succ :=
        ⟨fun h => ⟨congrFun h 0, congrArg (· ∘ Fin.succ) h⟩,
         fun ⟨h0, hs⟩ => funext fun i => Fin.cases h0 (fun j => congrFun hs j) i⟩
      have hσ0 : σ = (fun _ => 0) ↔ σ 0 = 0 ∧ σ ∘ Fin.succ = (fun _ => 0) :=
        ⟨fun h => ⟨congrFun h 0, by funext j; exact congrFun h j.succ⟩,
         fun ⟨h0, hs⟩ => funext fun i => Fin.cases h0 (fun j => congrFun hs j) i⟩
      have hτ0 : τ = (fun _ => 0) ↔ τ 0 = 0 ∧ τ ∘ Fin.succ = (fun _ => 0) :=
        ⟨fun h => ⟨congrFun h 0, by funext j; exact congrFun h j.succ⟩,
         fun ⟨h0, hs⟩ => funext fun i => Fin.cases h0 (fun j => congrFun hs j) i⟩
      by_cases ha0 : a.val = 0
      · rw [Fintype.sum_eq_single (0 : Fin (m + 1))]
        · rw [ih (σ ∘ Fin.succ) (τ ∘ Fin.succ) 0 b]
          have h0lt : ¬ (1 ≤ (0 : ℕ)) := by omega
          simp only [jordanBorderedIdentity, ha0, Fin.val_zero, h0lt,
            false_and, and_false, ite_false, add_zero, true_and, hστ]
          by_cases h0 : σ 0 = τ 0 <;> by_cases hb0 : b.val = 0 <;>
            by_cases hs : σ ∘ Fin.succ = τ ∘ Fin.succ <;> simp [h0, hb0, hs]
        · intro c hc
          have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
          have h0lt : ¬ (1 ≤ (0 : ℕ)) := by omega
          simp [jordanBorderedIdentity, ha0, hc0, h0lt]
      · have ha1 : 1 ≤ a.val := by omega
        by_cases hlt : a.val + 1 < m + 1
        · let c₀ : Fin (m + 1) := ⟨a.val + 1, hlt⟩
          rw [Fintype.sum_eq_single c₀]
          · rw [ih (σ ∘ Fin.succ) (τ ∘ Fin.succ) c₀ b]
            have hc₀0 : c₀.val ≠ 0 := by simp [c₀]
            have hc₀1 : 1 ≤ c₀.val := by simp [c₀]
            have hadd : b.val = c₀.val + (n + 1) ↔ b.val = a.val + (n + 1 + 1) := by
              simp [c₀]; omega
            simp only [jordanBorderedIdentity, ha0, ha1, hc₀0, hc₀1, false_and,
              ite_false, zero_add, hσ0, hτ0, hadd]
            have hc₀val : c₀.val = a.val + 1 := rfl
            rw [hc₀val]
            simp only [and_true]
            by_cases h1 : σ 0 = 0 <;> by_cases h2 : τ 0 = 0 <;>
              by_cases h3 : σ ∘ Fin.succ = (fun _ => 0) <;>
              by_cases h4 : τ ∘ Fin.succ = (fun _ => 0) <;>
              by_cases h5 : b.val = a.val + (n + 1 + 1) <;>
              simp [h1, h2, h3, h4, h5]
          · intro c hc
            have hne : c.val ≠ a.val + 1 := fun h => hc (Fin.ext h)
            simp [jordanBorderedIdentity, ha0, hne]
        · have hzero : ∀ c : Fin (m + 1),
              jordanBorderedIdentity m (σ 0, τ 0) a c = 0 := by
            intro c
            have hne : c.val ≠ a.val + 1 := by omega
            simp [jordanBorderedIdentity, ha0, hne]
          have hbne : b.val ≠ a.val + (n + 1 + 1) := by omega
          simp [hzero, ha0, hbne]

private theorem mpo_jordanBorderedIdentity (m N : ℕ) (hN : 0 < N) :
    mpo (jordanBorderedIdentity m) N = mpo (identityMPUTensor 2) N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  ext σ τ
  rw [mpo_apply, mpoMatrixEntry, ← blockOp_apply_eq_evalWord, Matrix.trace,
    mpo_identityMPUTensor, Matrix.one_apply]
  change ∑ a : Fin (m + 1), (jordanBorderedIdentity m).blockOp (n + 1) (σ, τ) a a =
    if σ = τ then 1 else 0
  rw [Fintype.sum_eq_single (0 : Fin (m + 1))]
  · rw [jordanBorderedIdentity_blockOp_succ_apply]
    simp
  · intro a ha
    have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
    rw [jordanBorderedIdentity_blockOp_succ_apply]
    simp [ha0]

private theorem jordanBorderedIdentity_isMPU (m : ℕ) :
    IsMPU (jordanBorderedIdentity m) := by
  intro N hN
  rw [mpo_jordanBorderedIdentity m N (by omega)]
  exact identityMPUTensor_isMPU 2 N hN

private theorem rightRank_jordanBorderedIdentity_blockOp (m k : ℕ) (hk : 1 ≤ k) :
    r[(jordanBorderedIdentity m).blockOp k] = 2 ^ k + (m - k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let rowFn : ((Fin (n + 1) → Fin 2) ⊕ Fin (m - (n + 1))) →
      (Fin (n + 1) → Fin 2) × Fin (m + 1) :=
    Sum.elim (fun σ => (σ, 0)) (fun t => (fun _ => 0, ⟨t.val + 1 + (n + 1), by omega⟩))
  let colFn : ((Fin (n + 1) → Fin 2) ⊕ Fin (m - (n + 1))) →
      Fin (m + 1) × (Fin (n + 1) → Fin 2) :=
    Sum.elim (fun σ => (0, σ)) (fun t => (⟨t.val + 1, by omega⟩, fun _ => 0))
  have hrow : Function.Injective rowFn := by
    rintro (σ | t) (σ' | t') h
    · exact congrArg Sum.inl (Prod.mk.inj h).1
    · exfalso; have := congrArg Fin.val (Prod.mk.inj h).2; simp at this
    · exfalso; have := congrArg Fin.val (Prod.mk.inj h).2; simp at this
    · have := congrArg Fin.val (Prod.mk.inj h).2; simp at this
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hcol : Function.Injective colFn := by
    rintro (σ | t) (σ' | t') h
    · exact congrArg Sum.inl (Prod.mk.inj h).2
    · exfalso; have := congrArg Fin.val (Prod.mk.inj h).1; simp at this
    · exfalso; have := congrArg Fin.val (Prod.mk.inj h).1; simp at this
    · have := congrArg Fin.val (Prod.mk.inj h).1; simp at this
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hr := rank_partialPerm (sourceCutM₁ ((jordanBorderedIdentity m).blockOp (n + 1)))
    rowFn colFn hrow hcol (fun ⟨σ, b⟩ ⟨a, τ⟩ => by
      rw [sourceCutM₁_apply, jordanBorderedIdentity_blockOp_succ_apply, Fintype.sum_sum_type]
      simp only [rowFn, colFn, Sum.elim_inl, Sum.elim_inr]
      congr 1
      · rw [Fintype.sum_eq_single σ]
        · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hστ : σ = τ <;>
            simp [ha, hb, hστ, eq_comm]
        · intro σ' hσ'
          simp [hσ'.symm]
      · by_cases hcond : 1 ≤ a.val ∧ b.val = a.val + (n + 1)
        · have hlt : a.val - 1 < m - (n + 1) := by omega
          let t₀ : Fin (m - (n + 1)) := ⟨a.val - 1, hlt⟩
          rw [Fintype.sum_eq_single t₀]
          · have haEq : a = ⟨t₀.val + 1, by omega⟩ := Fin.ext (by simp [t₀]; omega)
            have hbEq : b = ⟨t₀.val + 1 + (n + 1), by omega⟩ :=
              Fin.ext (by simp [t₀]; omega)
            simp only [Prod.mk.injEq, haEq, hbEq, true_and]
            by_cases hσ : σ = (fun _ => 0) <;> by_cases hτ : τ = (fun _ => 0) <;>
              simp [hσ, hτ]
          · intro t ht
            have hne : a ≠ ⟨t.val + 1, by omega⟩ := fun h => by
              have hv : a.val = t.val + 1 := congrArg Fin.val h
              exact ht (Fin.ext (by change t.val = a.val - 1; omega))
            simp [hne]
        · symm
          have hfalse : ¬ (σ = (fun _ => 0) ∧ τ = (fun _ => 0) ∧
              1 ≤ a.val ∧ b.val = a.val + (n + 1)) :=
            fun h => hcond ⟨h.2.2.1, h.2.2.2⟩
          simp only [hfalse, ite_false]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases haEq : a = ⟨t.val + 1, by omega⟩
          · have ha1 : 1 ≤ a.val := by rw [haEq]; simp
            have hbne : b ≠ ⟨t.val + 1 + (n + 1), by omega⟩ := fun hbEq => by
              apply hcond
              refine ⟨ha1, ?_⟩
              rw [haEq, hbEq]
            simp [hbne]
          · simp [haEq])
  simpa [rightRank, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin] using hr

private theorem leftRank_jordanBorderedIdentity_blockOp (m k : ℕ) (hk : 1 ≤ k) :
    ℓ[(jordanBorderedIdentity m).blockOp k] = 2 ^ k + (m - k) := by
  have hAdj : physicalAdjointTensor (jordanBorderedIdentity m) = jordanBorderedIdentity m := by
    ext ⟨i, j⟩ a b
    simp only [physicalAdjointTensor_apply, jordanBorderedIdentity, star_add]
    congr 1
    · by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hij : i = j <;>
        simp [ha, hb, hij, eq_comm]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        by_cases hab : 1 ≤ a.val ∧ b.val = a.val + 1 <;>
        simp [hi, hj, hab]
  calc
    ℓ[(jordanBorderedIdentity m).blockOp k]
      = r[physicalAdjointTensor ((jordanBorderedIdentity m).blockOp k)] :=
          (rightRank_physicalAdjointTensor _).symm
    _ = r[(physicalAdjointTensor (jordanBorderedIdentity m)).blockOp k] := by
          rw [physicalAdjointTensor_blockOp]
    _ = r[(jordanBorderedIdentity m).blockOp k] := by rw [hAdj]
    _ = 2 ^ k + (m - k) := rightRank_jordanBorderedIdentity_blockOp m k hk

/-! ### Bond-three bordered qubit right shift -/

/-- The bond-2 qubit right-shift tensor `S(i, j) = E_{i, j}`. -/
private def qubitShift : MPOTensor 2 2 :=
  fun (i, j) => Matrix.single i j 1

private theorem qubitShift_blockOp_succ_apply (n : ℕ) (σ τ : Fin (n + 1) → Fin 2)
    (a b : Fin 2) :
    qubitShift.blockOp (n + 1) (σ, τ) a b =
      if a = σ 0 ∧ b = τ (Fin.last n) ∧
        ∀ t : Fin n, τ t.castSucc = σ t.succ then 1 else 0 := by
  induction n generalizing a b with
  | zero =>
      simp [qubitShift, Matrix.single, eq_comm]
  | succ n ih =>
      rw [MPTensor.blockOp_succ_apply, Matrix.mul_apply, Fintype.sum_eq_single (τ 0)]
      · rw [ih (σ ∘ Fin.succ) (τ ∘ Fin.succ) (τ 0) b]
        have hhead : qubitShift (σ 0, τ 0) a (τ 0) = if a = σ 0 then 1 else 0 := by
          simp [qubitShift, Matrix.single, eq_comm]
        rw [hhead]
        have hfor : (∀ t : Fin (n + 1), τ t.castSucc = σ t.succ) ↔
            τ 0 = σ (Fin.succ 0) ∧ ∀ t : Fin n, τ t.succ.castSucc = σ t.succ.succ := by
          constructor
          · intro h
            exact ⟨h 0, fun t => h t.succ⟩
          · intro ⟨h0, hs⟩ t
            exact Fin.cases h0 hs t
        by_cases ha : a = σ 0 <;> by_cases hb : b = τ (Fin.last (n + 1)) <;>
          by_cases h0 : τ 0 = σ (Fin.succ 0) <;>
          simp [ha, hb, h0, hfor, Fin.succ_last]
      · intro c hc
        simp [qubitShift, Matrix.single, hc.symm]

private theorem mpo_qubitShift_apply (n : ℕ) (σ τ : Fin (n + 1) → Fin 2) :
    mpo qubitShift (n + 1) σ τ = if (fun t : Fin (n + 1) => σ (t + 1)) = τ then 1 else 0 := by
  rw [mpo_apply, mpoMatrixEntry, ← blockOp_apply_eq_evalWord, Matrix.trace]
  change ∑ a : Fin 2, qubitShift.blockOp (n + 1) (σ, τ) a a = _
  rw [Fintype.sum_eq_single (σ 0)]
  · rw [qubitShift_blockOp_succ_apply]
    have hshift : (fun t : Fin (n + 1) => σ (t + 1)) = τ ↔
        σ 0 = τ (Fin.last n) ∧ ∀ t : Fin n, τ t.castSucc = σ t.succ := by
      have hlastAdd : Fin.last n + (1 : Fin (n + 1)) = 0 := by
        ext
        simp
      have hsuccAdd : ∀ s : Fin n, s.castSucc + (1 : Fin (n + 1)) = s.succ := by
        intro s
        ext
        simp
      constructor
      · intro h
        refine ⟨?_, fun t => ?_⟩
        · have hlast := congrFun h (Fin.last n)
          rwa [hlastAdd] at hlast
        · have ht := congrFun h t.castSucc
          rw [hsuccAdd t] at ht
          exact ht.symm
      · intro ⟨hlast, hs⟩
        funext t
        refine Fin.lastCases ?_ (fun s => ?_) t
        · rw [hlastAdd]
          exact hlast
        · rw [hsuccAdd s]
          exact (hs s).symm
    simp [hshift]
  · intro a ha
    rw [qubitShift_blockOp_succ_apply]
    simp [ha]

private theorem qubitShift_isMPU : IsMPU qubitShift := by
  intro N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  let e : (Fin (n + 1) → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
    { toFun := fun σ t => σ (t - 1)
      invFun := fun σ t => σ (t + 1)
      left_inv := fun σ => by funext t; simp
      right_inv := fun σ => by funext t; simp }
  have hm : ∀ σ τ, mpo qubitShift (n + 1) σ τ = if e.symm σ = τ then 1 else 0 :=
    fun σ τ => mpo_qubitShift_apply n σ τ
  ext τ₁ τ₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, hm]
  rw [Fintype.sum_eq_single (e τ₁)]
  · simp
  · intro σ hσ
    have hne : e.symm σ ≠ τ₁ := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
    simp [hne]

private noncomputable def qubitShiftCanonicalFormII : IsMPUCanonicalFormII qubitShift := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hρpd : ρ.PosDef := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    simpa [ρ, Complex.real_smul] using Matrix.PosDef.one.smul hpos
  have hρdiag : ρ.IsDiag := Matrix.isDiag_smul_one _ _
  have hTraw : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      Kraus.mapLM qubitShift X = X.trace • 1 := by
    intro X
    rw [Kraus.transferMap_apply]
    simp only [Fintype.sum_prod_type, qubitShift, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_mul_single, one_mul, mul_one]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Matrix.single, Matrix.trace, Matrix.smul_apply]
  have hTnorm : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      Kraus.mapLM (normalizedFlattening qubitShift) X = X.trace • ρ := by
    intro X
    have hflat : normalizedFlattening qubitShift =
        fun p => ((Real.sqrt 2 : ℂ)⁻¹) • qubitShift p := by
      funext p
      simp [normalizedFlattening]
    rw [hflat, MPSTensor.transferMap_smul, hTraw]
    simp only [map_inv₀, Complex.conj_ofReal, smul_smul, ρ]
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
      simpa [one_div] using Complex.ofReal_sqrt_inv_mul_self 2 zero_le_two
    rw [hinv, mul_comm]
  have hE : transferMatrix (Kraus.mapLM (normalizedFlattening qubitShift)) ^ 1 =
      Matrix.vecMulVec ρ.vec (1 : Matrix (Fin 2) (Fin 2) ℂ).vec := by
    rw [pow_one]
    ext ⟨j, i⟩ ⟨l, k⟩
    rw [transferMatrix_apply, hTnorm]
    simp [Matrix.vecMulVec_apply, Matrix.vec, Matrix.trace, Matrix.single,
      Matrix.smul_apply, Matrix.one_apply, ite_and, mul_comm, eq_comm]
  exact qubitShift_isMPU.canonicalFormIIOfSuppliedTransferPower ρ hρpd hρdiag 1 hE

private theorem rightRank_qubitShift : r[qubitShift] = 4 := by
  have hr := rank_partialPerm (sourceCutM₁ qubitShift)
    (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) (id : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    Function.injective_id Function.injective_id (fun ⟨i, b⟩ ⟨a, j⟩ => by
      rw [sourceCutM₁_apply, Fintype.sum_eq_single (i, b)]
      · simp [qubitShift, Matrix.single, eq_comm]
      · intro p hp
        simp [hp.symm])
  simpa [rightRank] using hr

private theorem leftRank_qubitShift : ℓ[qubitShift] = 1 := by
  have hℓ := rank_eq_of_factor_and_selector_one (sourceCutM₂ qubitShift)
    (fun (a, i) (_ : Fin 1) => if a = i then 1 else 0)
    (fun (_ : Fin 1) (j, b) => if j = b then 1 else 0)
    (fun _ => ((0 : Fin 2), (0 : Fin 2)))
    (fun _ => ((0 : Fin 2), (0 : Fin 2)))
    (fun ⟨a, i⟩ ⟨j, b⟩ => by
      by_cases h1 : a = i <;> by_cases h2 : j = b <;>
        simp [sourceCutM₂_apply, qubitShift, Matrix.single, h1, h2, eq_comm])
    (fun p q => by
      have hp : p = 0 := Subsingleton.elim _ _
      have hq : q = 0 := Subsingleton.elim _ _
      subst hp; subst hq
      simp [sourceCutM₂_apply, qubitShift, Matrix.single])
  simpa [leftRank] using hℓ

private theorem qubitShift_index : qubitShift_isMPU.index = 1 := by
  have hS : IsMPUSimple qubitShift :=
    (qubitShiftCanonicalFormII.isMPUSimple_tfae.out 1 2).mpr (by
      rw [rightRank_qubitShift, leftRank_qubitShift]; simp)
  have hS₁ : IsMPUSimple (qubitShift.blockOp 1) := by
    rw [blockOp_one_eq_reindexPhysical]
    exact hS.reindexPhysical (Equiv.funUnique (Fin 1) (Fin 2))
  rw [qubitShift_isMPU.index_eq_canonical_representative qubitShiftCanonicalFormII (fun _ _ => rfl),
    qubitShiftCanonicalFormII.index_eq_logb_of_isMPUSimple_blockOp Nat.one_pos hS₁,
    blockOp_one_eq_reindexPhysical, rightRank_reindexPhysical, leftRank_reindexPhysical,
    rightRank_qubitShift, leftRank_qubitShift]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h4, h1, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_one]
  norm_num

/-- A bond-3 upper-triangular bordering of `qubitShift` with a single extra entry
at `(i, j) = (1, 0)` and virtual coordinates `(0, 2)`. -/
private def borderedQubitShift : MPOTensor 2 3 :=
  fun (i, j) a b =>
    (if a.val = i.val ∧ b.val = j.val then (1 : ℂ) else 0) +
    (if i = 1 ∧ j = 0 ∧ a = 0 ∧ b = 2 then 1 else 0)

private theorem borderedQubitShift_castSucc (i j a b : Fin 2) :
    borderedQubitShift (i, j) a.castSucc b.castSucc = qubitShift (i, j) a b := by
  have hbne : b.castSucc ≠ (2 : Fin 3) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have haEq : a.castSucc.val = i.val ↔ a = i := by simp [Fin.ext_iff]
  have hbEq : b.castSucc.val = j.val ↔ b = j := by simp [Fin.ext_iff]
  simp only [borderedQubitShift, hbne, and_false, ite_false, add_zero, haEq, hbEq,
    qubitShift, Matrix.single, Matrix.of_apply, eq_comm]

private theorem borderedQubitShift_row_two (i j : Fin 2) (b : Fin 3) :
    borderedQubitShift (i, j) 2 b = 0 := by
  have h1 : (2 : ℕ) ≠ i.val := by omega
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  simp [borderedQubitShift, h1, h2]

private theorem evalWord_borderedQubitShift (is js : List (Fin 2))
    (hlen : is.length = js.length) (hne : is ≠ []) :
    (∀ a b : Fin 2,
      evalWord borderedQubitShift is js a.castSucc b.castSucc = evalWord qubitShift is js a b) ∧
    (∀ b : Fin 3, evalWord borderedQubitShift is js 2 b = 0) := by
  induction is generalizing js with
  | nil => exact absurd rfl hne
  | cons i is ih =>
      cases js with
      | nil => simp at hlen
      | cons j js =>
          cases is with
          | nil =>
              cases js with
              | nil =>
                  refine ⟨fun a b => ?_, fun b => ?_⟩
                  · simpa only [evalWord_cons, evalWord_nil, Matrix.mul_one] using
                      borderedQubitShift_castSucc i j a b
                  · simpa only [evalWord_cons, evalWord_nil, Matrix.mul_one] using
                      borderedQubitShift_row_two i j b
              | cons _ _ => simp at hlen
          | cons i' is' =>
              have hlen' : (i' :: is').length = js.length := by simpa using hlen
              obtain ⟨htop, hbot⟩ := ih js hlen' (List.cons_ne_nil _ _)
              refine ⟨fun a b => ?_, fun b => ?_⟩
              · rw [evalWord_cons, evalWord_cons, Matrix.mul_apply, Matrix.mul_apply,
                  Fin.sum_univ_castSucc]
                rw [show (Fin.last 2 : Fin 3) = 2 from rfl, hbot b.castSucc, mul_zero, add_zero]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [htop c b, borderedQubitShift_castSucc]
              · rw [evalWord_cons, Matrix.mul_apply]
                refine Finset.sum_eq_zero fun c _ => ?_
                rw [borderedQubitShift_row_two, zero_mul]

private theorem mpo_borderedQubitShift (N : ℕ) (hN : 0 < N) :
    mpo borderedQubitShift N = mpo qubitShift N := by
  ext σ τ
  simp only [mpo_apply, mpoMatrixEntry, Matrix.trace, Matrix.diag_apply]
  have hne : List.ofFn σ ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨htop, hbot⟩ := evalWord_borderedQubitShift (List.ofFn σ) (List.ofFn τ) (by simp) hne
  rw [Fin.sum_univ_castSucc, show (Fin.last 2 : Fin 3) = 2 from rfl, hbot 2, add_zero]
  exact Finset.sum_congr rfl fun a _ => htop a a

private theorem borderedQubitShift_isMPU : IsMPU borderedQubitShift := by
  intro N hN
  rw [mpo_borderedQubitShift N (by omega)]
  exact qubitShift_isMPU N hN

private theorem rightRank_borderedQubitShift : r[borderedQubitShift] = 4 := by
  have hr := rank_eq_of_factor_and_selector_one (sourceCutM₁ borderedQubitShift)
    (fun (i, b) (p : Fin 2 × Fin 2) => borderedQubitShift (i, p.2) p.1.castSucc b)
    (fun (p : Fin 2 × Fin 2) (a, j) => if a = p.1.castSucc ∧ j = p.2 then 1 else 0)
    (fun (p : Fin 2 × Fin 2) => (p.1, p.2.castSucc))
    (fun (p : Fin 2 × Fin 2) => (p.1.castSucc, p.2))
    (fun ⟨i, b⟩ ⟨a, j⟩ => by
      rw [sourceCutM₁_apply]
      fin_cases a
      · rw [Fintype.sum_eq_single ((0 : Fin 2), j)]
        · simp
        · intro ⟨a', j'⟩ hp
          fin_cases a'
          · have hj : j ≠ j' := fun h => hp (by subst h; rfl)
            simp [hj]
          · simp
      · rw [Fintype.sum_eq_single ((1 : Fin 2), j)]
        · simp
        · intro ⟨a', j'⟩ hp
          fin_cases a'
          · simp
          · have hj : j ≠ j' := fun h => hp (by subst h; rfl)
            simp [hj]
      · change borderedQubitShift (i, j) 2 b = _
        rw [borderedQubitShift_row_two]
        symm
        refine Finset.sum_eq_zero fun ⟨a', j'⟩ _ => ?_
        have hne : (2 : Fin 3) ≠ a'.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne])
    (fun ⟨i', b'⟩ ⟨a', j'⟩ => by
      rw [sourceCutM₁_apply, borderedQubitShift_castSucc]
      simp [qubitShift, Matrix.single, eq_comm])
  simpa [rightRank] using hr

private theorem leftRank_borderedQubitShift : ℓ[borderedQubitShift] = 2 := by
  have hℓ := rank_eq_of_factor_and_selector_one (sourceCutM₂ borderedQubitShift)
    (fun (a, i) (q : Fin 2) =>
      if q = 0 then (if a.val = i.val then 1 else 0) else (if a = 0 ∧ i = 1 then 1 else 0))
    (fun (q : Fin 2) (j, b) =>
      if q = 0 then (if b.val = j.val then 1 else 0) else (if j = 0 ∧ b = 2 then 1 else 0))
    (fun q : Fin 2 => if q = 0 then ((0 : Fin 3), (0 : Fin 2)) else ((0 : Fin 3), (1 : Fin 2)))
    (fun q : Fin 2 => if q = 0 then ((0 : Fin 2), (0 : Fin 3)) else ((0 : Fin 2), (2 : Fin 3)))
    (fun ⟨a, i⟩ ⟨j, b⟩ => by
      rw [sourceCutM₂_apply, Fin.sum_univ_two]
      simp only [borderedQubitShift, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
      congr 1
      · by_cases h1 : a.val = i.val <;> by_cases h2 : b.val = j.val <;> simp [h1, h2]
      · by_cases h1 : a = 0 <;> by_cases h2 : i = 1 <;> by_cases h3 : j = 0 <;>
          by_cases h4 : b = 2 <;> simp [h1, h2, h3, h4])
    (fun p q => by
      fin_cases p <;> fin_cases q <;> simp [sourceCutM₂_apply, borderedQubitShift])
  simpa [leftRank] using hℓ

/-! ### Bond-four asymmetric bordered qubit identity -/

/-- A bond-4 asymmetric nilpotent bordering of the qubit identity:
`U(0, 0) = E_{0,0} + E_{1,2}`, `U(1, 1) = E_{0,0}`, `U(1, 0) = E_{1,3}`, `U(0, 1) = 0`. -/
private def asymBorderedIdentity : MPOTensor 2 4 :=
  fun (i, j) a b =>
    (if a = 0 ∧ b = 0 ∧ i = j then (1 : ℂ) else 0) +
    (if a = 1 ∧ b = 2 ∧ i = 0 ∧ j = 0 then 1 else 0) +
    (if a = 1 ∧ b = 3 ∧ i = 1 ∧ j = 0 then 1 else 0)

/-- The entries of `asymBorderedIdentity` as integers, on which the finite identities are
decided. -/
private def asymBorderedEntry (i j : Fin 2) (a b : Fin 4) : ℤ :=
  (if a = 0 ∧ b = 0 ∧ i = j then 1 else 0) +
    (if a = 1 ∧ b = 2 ∧ i = 0 ∧ j = 0 then 1 else 0) +
    (if a = 1 ∧ b = 3 ∧ i = 1 ∧ j = 0 then 1 else 0)

private theorem asymBorderedIdentity_apply (i j : Fin 2) (a b : Fin 4) :
    asymBorderedIdentity (i, j) a b = asymBorderedEntry i j a b := by
  simp only [asymBorderedIdentity, asymBorderedEntry, Int.cast_add, Int.cast_ite, Int.cast_one,
    Int.cast_zero]

private theorem asymBorderedIdentity_mul (i₁ j₁ i₂ j₂ : Fin 2) :
    asymBorderedIdentity (i₁, j₁) * asymBorderedIdentity (i₂, j₂) =
      if i₁ = j₁ ∧ i₂ = j₂ then Matrix.single 0 0 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [asymBorderedIdentity, Matrix.single]
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [ha0, hb0, h1, h2, eq_comm]

private theorem evalWord_asymBorderedIdentity_length_ge_two (is js : List (Fin 2))
    (hlen : is.length = js.length) (h2 : 2 ≤ is.length) :
    evalWord asymBorderedIdentity is js = if is = js then Matrix.single 0 0 1 else 0 := by
  induction is generalizing js with
  | nil => simp at h2
  | cons i₁ is ih =>
      cases js with
      | nil => simp at hlen
      | cons j₁ js =>
          cases is with
          | nil => simp at h2
          | cons i₂ is' =>
              cases js with
              | nil => simp at hlen
              | cons j₂ js' =>
                  cases is' with
                  | nil =>
                      cases js' with
                      | nil =>
                          simpa [evalWord_cons, evalWord_nil] using
                            asymBorderedIdentity_mul i₁ j₁ i₂ j₂
                      | cons _ _ => simp at hlen
                  | cons i₃ is'' =>
                      have hlen' : (i₂ :: i₃ :: is'').length = (j₂ :: js').length := by
                        simpa using hlen
                      have h2' : 2 ≤ (i₂ :: i₃ :: is'').length := by simp
                      rw [evalWord_cons, ih (j₂ :: js') hlen' h2']
                      by_cases htail : i₂ :: i₃ :: is'' = j₂ :: js'
                      · simp only [htail, ite_true]
                        ext a b
                        rw [Matrix.mul_apply, Fin.sum_univ_four]
                        simp only [asymBorderedIdentity, Matrix.single]
                        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
                          by_cases h1 : i₁ = j₁ <;> simp [ha0, hb0, h1, eq_comm]
                      · simp [htail]

private theorem mpo_asymBorderedIdentity (N : ℕ) (hN : 0 < N) :
    mpo asymBorderedIdentity N = mpo (identityMPUTensor 2) N := by
  ext σ τ
  rw [mpo_apply, mpoMatrixEntry, mpo_identityMPUTensor, Matrix.one_apply]
  by_cases h1 : N = 1
  · subst h1
    have hστ : σ = τ ↔ σ 0 = τ 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
    simp [Matrix.trace, Fin.sum_univ_four, asymBorderedIdentity, hστ]
  · have h2 : 2 ≤ (List.ofFn σ).length := by simp; omega
    rw [evalWord_asymBorderedIdentity_length_ge_two (List.ofFn σ) (List.ofFn τ) (by simp) h2]
    have hlist : List.ofFn σ = List.ofFn τ ↔ σ = τ :=
      ⟨fun h => funext fun i => by
        have := congrArg (fun l => l[i.val]?) h
        simpa using this,
       fun h => by rw [h]⟩
    by_cases hστ : σ = τ
    · simp [hστ, Matrix.trace_single_eq_same]
    · simp [hστ, show List.ofFn σ ≠ List.ofFn τ from fun h => hστ (hlist.mp h)]

private theorem asymBorderedIdentity_isMPU : IsMPU asymBorderedIdentity := by
  intro N hN
  rw [mpo_asymBorderedIdentity N (by omega)]
  exact identityMPUTensor_isMPU 2 N hN

private theorem rightRank_asymBorderedIdentity : r[asymBorderedIdentity] = 3 := by
  have hr := rank_eq_of_factor_and_selector_one (sourceCutM₁ asymBorderedIdentity)
    (fun (i, b) (q : Fin 3) => match q with
      | 0 => if i = 0 ∧ b = 0 then 1 else 0
      | 1 => if i = 1 ∧ b = 0 then 1 else 0
      | 2 => if (i = 0 ∧ b = 2) ∨ (i = 1 ∧ b = 3) then 1 else 0)
    (fun (q : Fin 3) (a, j) => match q with
      | 0 => if a = 0 ∧ j = 0 then 1 else 0
      | 1 => if a = 0 ∧ j = 1 then 1 else 0
      | 2 => if a = 1 ∧ j = 0 then 1 else 0)
    (![((0 : Fin 2), (0 : Fin 4)), (1, 0), (0, 2)])
    (![((0 : Fin 4), (0 : Fin 2)), (0, 1), (1, 0)])
    (fun ⟨i, b⟩ ⟨a, j⟩ => by
      have h : ∀ (i : Fin 2) (b a : Fin 4) (j : Fin 2), asymBorderedEntry i j a b =
          (if i = 0 ∧ b = 0 then 1 else 0) * (if a = 0 ∧ j = 0 then 1 else 0) +
          (if i = 1 ∧ b = 0 then 1 else 0) * (if a = 0 ∧ j = 1 then 1 else 0) +
          (if (i = 0 ∧ b = 2) ∨ (i = 1 ∧ b = 3) then 1 else 0) *
            (if a = 1 ∧ j = 0 then 1 else 0) := by decide +kernel
      rw [sourceCutM₁_apply, Fin.sum_univ_three, asymBorderedIdentity_apply, h]
      push_cast
      rfl)
    (fun p q => by
      fin_cases p <;> fin_cases q <;> simp [sourceCutM₁_apply, asymBorderedIdentity])
  simpa [rightRank] using hr

private theorem leftRank_asymBorderedIdentity : ℓ[asymBorderedIdentity] = 4 := by
  let rowFn : Fin 4 → Fin 4 × Fin 2 := ![((0 : Fin 4), (0 : Fin 2)), (0, 1), (1, 0), (1, 1)]
  let colFn : Fin 4 → Fin 2 × Fin 4 := ![((0 : Fin 2), (0 : Fin 4)), (1, 0), (0, 2), (0, 3)]
  have hrow : Function.Injective rowFn := by
    intro p q h; fin_cases p <;> fin_cases q <;> simp [rowFn] at h ⊢
  have hcol : Function.Injective colFn := by
    intro p q h; fin_cases p <;> fin_cases q <;> simp [colFn] at h ⊢
  have hℓ := rank_partialPerm (sourceCutM₂ asymBorderedIdentity) rowFn colFn hrow hcol
    (fun ⟨a, i⟩ ⟨j, b⟩ => by
      have h : ∀ (a : Fin 4) (i j : Fin 2) (b : Fin 4), asymBorderedEntry i j a b =
          ∑ p, (if (a, i) = rowFn p then 1 else 0) * (if (j, b) = colFn p then 1 else 0) := by
        decide +kernel
      rw [sourceCutM₂_apply, asymBorderedIdentity_apply, h]
      push_cast
      rfl)
  simpa [leftRank] using hℓ

/-! ### Public counterexample theorems -/

/-- **Bond-three bordered qubit identity obstruction.** There is a bond-3 MPU tensor
generating the qubit identity whose raw source ranks are `(3, 3)`, strictly larger
than the canonical-form-II ranks `(2, 2)`. -/
theorem exists_isMPU_bondThree_identity_rawRanks_ne_cfii :
    ∃ (U : MPOTensor 2 3) (_hU : IsMPU U) (V : MPOTensor 2 1) (_hV : IsMPUCanonicalFormII V),
      (∀ N, 0 < N → mpo V N = mpo U N) ∧
      r[U] = 3 ∧ ℓ[U] = 3 ∧ r[V] = 2 ∧ ℓ[V] = 2 ∧
      r[U] ≠ r[V] ∧ ℓ[U] ≠ ℓ[V] := by
  have hr : r[jordanBorderedIdentity 2] = 3 := by
    have h1 := rightRank_jordanBorderedIdentity_blockOp 2 1 le_rfl
    rw [blockOp_one_eq_reindexPhysical, rightRank_reindexPhysical] at h1
    exact h1
  have hℓ : ℓ[jordanBorderedIdentity 2] = 3 := by
    have h1 := leftRank_jordanBorderedIdentity_blockOp 2 1 le_rfl
    rw [blockOp_one_eq_reindexPhysical, leftRank_reindexPhysical] at h1
    exact h1
  refine ⟨jordanBorderedIdentity 2, jordanBorderedIdentity_isMPU 2,
    identityMPUTensor 2, identityMPUTensorCanonicalFormII 2,
    fun N hN => (mpo_jordanBorderedIdentity 2 N hN).symm,
    hr, hℓ, rightRank_identityMPUTensor 2, leftRank_identityMPUTensor 2, ?_, ?_⟩
  · rw [hr, rightRank_identityMPUTensor]; decide
  · rw [hℓ, leftRank_identityMPUTensor]; decide

/-- **Bond-three bordered right-shift obstruction.** There is a bond-3 MPU tensor
generating the qubit right shift whose raw source ranks are `(4, 2)` versus the
canonical-form-II ranks `(4, 1)`, yielding a wrong unblocked raw index
`(1 / 2) * log₂(4 / 2) = 1 / 2 ≠ 1`. -/
theorem exists_isMPU_bondThree_shift_rawIndex_ne_index :
    ∃ (U : MPOTensor 2 3) (hU : IsMPU U) (V : MPOTensor 2 2) (_hV : IsMPUCanonicalFormII V),
      (∀ N, 0 < N → mpo V N = mpo U N) ∧
      r[U] = 4 ∧ ℓ[U] = 2 ∧ r[V] = 4 ∧ ℓ[V] = 1 ∧
      hU.index = 1 ∧
      (1 / 2 : ℝ) * Real.logb 2 ((r[U] : ℝ) / (ℓ[U] : ℝ)) ≠ hU.index := by
  have hidx : borderedQubitShift_isMPU.index = 1 := by
    rw [borderedQubitShift_isMPU.index_eq_of_mpo_eq qubitShift_isMPU
      (fun N hN => mpo_borderedQubitShift N (by omega)), qubitShift_index]
  refine ⟨borderedQubitShift, borderedQubitShift_isMPU,
    qubitShift, qubitShiftCanonicalFormII,
    fun N hN => (mpo_borderedQubitShift N hN).symm,
    rightRank_borderedQubitShift, leftRank_borderedQubitShift,
    rightRank_qubitShift, leftRank_qubitShift, hidx, ?_⟩
  rw [rightRank_borderedQubitShift, leftRank_borderedQubitShift, hidx]
  have hdiv : ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hdiv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- **Combined bond-three raw source-rank obstructions.** In bond dimension `D = 3`,
both a bordered qubit identity (raw ranks `(3, 3)` vs CFII `(2, 2)`) and a bordered
qubit right shift (raw ranks `(4, 2)` vs CFII `(4, 1)`, wrong raw index `1 / 2 ≠ 1`)
fail unblocked raw source-rank agreement with their canonical-form-II representatives. -/
theorem exists_isMPU_bondThree_rawRanks_ne_cfii :
    (∃ (U : MPOTensor 2 3) (_hU : IsMPU U) (V : MPOTensor 2 1) (_hV : IsMPUCanonicalFormII V),
      (∀ N, 0 < N → mpo V N = mpo U N) ∧
      r[U] = 3 ∧ ℓ[U] = 3 ∧ r[V] = 2 ∧ ℓ[V] = 2 ∧
      r[U] ≠ r[V] ∧ ℓ[U] ≠ ℓ[V]) ∧
    (∃ (U : MPOTensor 2 3) (hU : IsMPU U) (V : MPOTensor 2 2) (_hV : IsMPUCanonicalFormII V),
      (∀ N, 0 < N → mpo V N = mpo U N) ∧
      r[U] = 4 ∧ ℓ[U] = 2 ∧ r[V] = 4 ∧ ℓ[V] = 1 ∧
      hU.index = 1 ∧
      (1 / 2 : ℝ) * Real.logb 2 ((r[U] : ℝ) / (ℓ[U] : ℝ)) ≠ hU.index) :=
  ⟨exists_isMPU_bondThree_identity_rawRanks_ne_cfii,
   exists_isMPU_bondThree_shift_rawIndex_ne_index⟩

/-- **Bond-four asymmetric bordered identity obstruction.** There is a bond-4 MPU
tensor generating the qubit identity (index `0`) whose raw source ranks are `(3, 4)`
versus the canonical-form-II ranks `(2, 2)`, giving a strictly negative raw index
`(1 / 2) * log₂(3 / 4) ≠ 0`. -/
theorem exists_isMPU_bondFour_rawIndex_ne_index :
    ∃ (U : MPOTensor 2 4) (hU : IsMPU U) (V : MPOTensor 2 1) (_hV : IsMPUCanonicalFormII V),
      (∀ N, 0 < N → mpo V N = mpo U N) ∧
      r[U] = 3 ∧ ℓ[U] = 4 ∧ r[V] = 2 ∧ ℓ[V] = 2 ∧
      hU.index = 0 ∧
      (1 / 2 : ℝ) * Real.logb 2 ((r[U] : ℝ) / (ℓ[U] : ℝ)) ≠ hU.index := by
  have hidx : asymBorderedIdentity_isMPU.index = 0 := by
    rw [asymBorderedIdentity_isMPU.index_eq_of_mpo_eq (identityMPUTensor_isMPU 2)
      (fun N hN => mpo_asymBorderedIdentity N (by omega)), IsMPU.index_identityMPUTensor]
  refine ⟨asymBorderedIdentity, asymBorderedIdentity_isMPU,
    identityMPUTensor 2, identityMPUTensorCanonicalFormII 2,
    fun N hN => (mpo_asymBorderedIdentity N hN).symm,
    rightRank_asymBorderedIdentity, leftRank_asymBorderedIdentity,
    rightRank_identityMPUTensor 2, leftRank_identityMPUTensor 2, hidx, ?_⟩
  rw [rightRank_asymBorderedIdentity, leftRank_asymBorderedIdentity, hidx]
  have hneg : Real.logb 2 (((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) < 0 :=
    Real.logb_neg (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
  linarith

/-- **Arbitrary-length nilpotent transient obstruction.** For every `m ≥ 2`, there is
a bond-`(m + 1)` MPU tensor generating the qubit identity whose raw blocked source
ranks are `2 ^ k + (m - k)` and therefore fail to equal the canonical-form-II ranks
`2 ^ k` for every `1 ≤ k ≤ m - 1`. Blocking past the nilpotent transient is therefore
strictly necessary for raw source-rank stabilization. -/
theorem exists_isMPU_arbitrary_transient_rawRanks_ne_cfii (m : ℕ) (hm : 2 ≤ m) :
    ∃ (U : MPOTensor 2 (m + 1)) (_hU : IsMPU U)
      (V : MPOTensor 2 1) (_hV : IsMPUCanonicalFormII V),
      (∀ N, 0 < N → mpo V N = mpo U N) ∧
      ∀ k, 1 ≤ k → k < m →
        r[U.blockOp k] = 2 ^ k + (m - k) ∧ ℓ[U.blockOp k] = 2 ^ k + (m - k) ∧
        r[V.blockOp k] = 2 ^ k ∧ ℓ[V.blockOp k] = 2 ^ k ∧
        r[U.blockOp k] ≠ r[V.blockOp k] ∧ ℓ[U.blockOp k] ≠ ℓ[V.blockOp k] := by
  have _ := hm
  refine ⟨jordanBorderedIdentity m, jordanBorderedIdentity_isMPU m,
    identityMPUTensor 2, identityMPUTensorCanonicalFormII 2,
    fun N hN => (mpo_jordanBorderedIdentity m N hN).symm, fun k hk1 hkm => ?_⟩
  have hr := rightRank_jordanBorderedIdentity_blockOp m k hk1
  have hℓ := leftRank_jordanBorderedIdentity_blockOp m k hk1
  have hrV := rightRank_identityMPUTensor_blockOp k
  have hℓV := leftRank_identityMPUTensor_blockOp k
  exact ⟨hr, hℓ, hrV, hℓV, by omega, by omega⟩

end MPOTensor
