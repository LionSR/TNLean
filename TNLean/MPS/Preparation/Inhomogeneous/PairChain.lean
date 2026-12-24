/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.BlockUnitary
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
import QICLean.Algebra.Matrix.MatrixCyclicPathSum
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness

/-!
# Products of pairs as chains of site-dependent tensors

Cut a ring of `N` sites into blocks of lengths `ℓ k ≥ 2 r₁` and place on block `k` the
configuration `|l, 0 ⋯ 0, r⟩` of its two bond indices. The state which pairs the right register of
each block with the left register of the next by `ω^k` is a matrix product state of bond dimension
`D`: the blocked tensor of block `k` is `E_k Ω_k`, where `E_k(σ)_{l r}` is one if
`σ = |l, 0 ⋯ 0, r⟩` and zero otherwise, and `Ω_k` is the matrix of `ω^k`.

This description does not depend on the partition, so the blocks may be merged. It is used to
replace short blocks by long ones in the preparation of coherent sums of pair products
(arXiv:2307.01696, "Long-range MPS using measurements").

* `MPSPreparation.exists_chain_placementTensor`: the chain on a ring.
* `MPSPreparation.blockSite_blockSite`: blocks of blocks.
* `MPSPreparation.sum_star_prod_mul_prod`: orthonormality of the merged blocks.
* `MPSPreparation.blockMatVector_pairFamilyVector_eq_trace`: the trace form of a pair product
  under matrices on the blocks.
-/

@[expose] public section

open Matrix MPSTensor
open MPSChainTensor (eval)
open scoped BigOperators

namespace MPSPreparation

variable {d D M N : ℕ}

/-! ### Chains with prescribed products -/

private theorem exists_chain_diagonal {n : ℕ} (f : Fin n → Fin d → Fin D → ℂ) :
    ∃ A : MPSChainTensor (Fin d) (Fin D) n, ∀ σ,
      eval A σ = diagonal fun x => ∏ i, f i (σ i) x := by
  refine ⟨fun i s => diagonal (f i s), fun σ => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MPSChainTensor.eval_succ, ih (fun i => f i.succ) (fun i => σ i.succ),
      diagonal_mul_diagonal]
    simp_rw [Fin.prod_univ_succ]

private theorem exists_chain_mul {n : ℕ} (hn : 0 < n) (A : MPSChainTensor (Fin d) (Fin D) n)
    (Z : Matrix (Fin D) (Fin D) ℂ) :
    ∃ A' : MPSChainTensor (Fin d) (Fin D) n, ∀ σ, eval A' σ = eval A σ * Z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun i s => if i = Fin.last m then A i s * Z else A i s, fun σ => ?_⟩
  rw [MPSChainTensor.eval_succ', MPSChainTensor.eval_succ']
  simp [Matrix.mul_assoc, Fin.castSucc_ne_last]

private theorem exists_chain_append {n₁ n₂ : ℕ} (A : MPSChainTensor (Fin d) (Fin D) n₁)
    (B : MPSChainTensor (Fin d) (Fin D) n₂) :
    ∃ C : MPSChainTensor (Fin d) (Fin D) (n₁ + n₂), ∀ σ,
      eval C σ =
        eval A (fun i => σ (Fin.castAdd n₂ i)) * eval B (fun i => σ (Fin.natAdd n₁ i)) := by
  refine ⟨Fin.addCases A B, fun σ => ?_⟩
  simp only [MPSChainTensor.eval_eq_prod_ofFn, List.ofFn_add, List.prod_append,
    Fin.addCases_right]
  congr 2
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  exact congrFun (Fin.addCases_left (motive := fun _ => Fin d → Matrix (Fin D) (Fin D) ℂ) i) _

/-- The tensor which places the two bond indices on a block of `q` sites: its entry `(l, r)` at
`σ` is one if `σ = |l, 0 ⋯ 0, r⟩` and zero otherwise. -/
def placementTensor (hd : 0 < d) {r₁ : ℕ} (q : ℕ) (dig : Fin D → Cfg d r₁) :
    MPTensor (Cfg d q) (Fin D) :=
  fun σ => of fun l r => if σ = blockInputCfg hd q dig l r then 1 else 0

theorem sum_star_placementTensor_mul (hd : 0 < d) {r₁ q : ℕ} (hq : r₁ + r₁ ≤ q)
    {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig) (l r l' r' : Fin D) :
    ∑ σ, star (placementTensor hd q dig σ l r) * placementTensor hd q dig σ l' r' =
      if l = l' ∧ r = r' then 1 else 0 := by
  classical
  simp only [placementTensor, of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact if_congr ⟨blockInputCfg_injective hd hq hdig, fun h => by rw [h.1, h.2]⟩ rfl rfl

/-- The placement of the two bond indices as a matrix `|l, r⟩ ↦ |l, 0 ⋯ 0, r⟩`. -/
def placementMatrix (hd : 0 < d) {r₁ : ℕ} (q : ℕ) (dig : Fin D → Cfg d r₁) :
    Matrix (Fin q → Fin d) (Fin (D * D)) ℂ :=
  of fun σ x => placementTensor hd q dig σ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

theorem isIsometry_placementMatrix (hd : 0 < d) {r₁ q : ℕ} (hq : r₁ + r₁ ≤ q)
    {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig) :
    (placementMatrix hd q dig).IsIsometry := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (sum_star_placementTensor_mul hd hq hdig _ _ _ _).trans (if_congr ?_ rfl rfl)
  rw [← Prod.ext_iff, finProdFinEquiv.symm.injective.eq_iff]

private theorem exists_chain_placementTensor_mul (hd : 0 < d) {r₁ q : ℕ} (hr₁ : 1 ≤ r₁)
    (hq : 2 * r₁ ≤ q) (dig : Fin D → Cfg d r₁) (Z : Matrix (Fin D) (Fin D) ℂ) :
    ∃ A : MPSChainTensor (Fin d) (Fin D) q, ∀ σ, eval A σ = placementTensor hd q dig σ * Z := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, q = r₁ + m := ⟨q - r₁, by omega⟩
  obtain ⟨A₁, h₁⟩ := exists_chain_diagonal (d := d) (D := D) (n := r₁)
    fun i s x => if s = dig x i then 1 else 0
  obtain ⟨A₂, h₂⟩ := exists_chain_mul (by omega) A₁ (of fun _ _ => 1)
  obtain ⟨A₃, h₃⟩ := exists_chain_diagonal (d := d) (D := D) (n := m)
    fun i s x => if s = blockInputCfg hd (r₁ + m) dig x x (Fin.natAdd r₁ i) then 1 else 0
  obtain ⟨A₄, h₄⟩ := exists_chain_append A₂ A₃
  obtain ⟨A₅, h₅⟩ := exists_chain_mul (by omega) A₄ Z
  refine ⟨A₅, fun σ => ?_⟩
  rw [h₅, h₄, h₂, h₁, h₃]
  congr 1
  ext l r
  rw [mul_diagonal, diagonal_mul, Finset.prod_ite_zero, Finset.prod_ite_zero]
  simp only [placementTensor, of_apply, Finset.prod_const_one, mul_one, Finset.mem_univ,
    true_implies, mul_ite, mul_zero, ← ite_and]
  refine if_congr ⟨fun h => funext fun p => ?_, fun h => ?_⟩ rfl rfl
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) p
    · rw [h.2 i]; simp [blockInputCfg]
    · rw [h.1 i]; simp [blockInputCfg]
  · subst h
    exact ⟨fun i => by simp [blockInputCfg], fun i => by simp [blockInputCfg]⟩

/-- **Pair products are chains of bond dimension `D`.** For blocks of lengths at least `2 r₁` and
any matrices `Z k`, some chain has blocked tensors `E_k Z_k`, with `E_k` the placement tensor. -/
theorem exists_chain_placementTensor (hd : 0 < d) {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {ℓ : Fin M → ℕ}
    (hN : ∑ k, ℓ k = N) (hℓ : ∀ k, 2 * r₁ ≤ ℓ k) (dig : Fin D → Cfg d r₁)
    (Z : Fin M → Matrix (Fin D) (Fin D) ℂ) :
    ∃ A : MPSChainTensor (Fin d) (Fin D) N, ∀ k σ,
      chainBlockTensor A hN k σ = placementTensor hd (ℓ k) dig σ * Z k := by
  choose B hB using fun k => exists_chain_placementTensor_mul hd hr₁ (hℓ k) dig (Z k)
  refine ⟨fun i => B ((blockSigmaEquiv hN).symm i).1 ((blockSigmaEquiv hN).symm i).2,
    fun k σ => ?_⟩
  rw [← hB, chainBlockTensor]
  congr 1
  funext j
  rw [show blockSite hN k j = blockSigmaEquiv hN ⟨k, j⟩ from rfl, Equiv.symm_apply_apply]

/-! ### Blocks of blocks -/

section Nested

variable {ℓ : Fin M → ℕ} {M' : ℕ} {m : Fin M' → ℕ}

/-- The lengths of the merged blocks add up to the number of sites. -/
theorem sum_mergedLength (hN : ∑ k, ℓ k = N) (hM : ∑ K, m K = M) :
    ∑ K, ∑ a, ℓ (blockSite hM K a) = N := by
  rw [← hN, ← (blockSigmaEquiv hM).sum_comp, Fintype.sum_sigma]
  rfl

private theorem blockOffset_blockSite (hM : ∑ K, m K = M) (K : Fin M') (a : Fin (m K)) :
    blockOffset ℓ (blockSite hM K a).val =
      blockOffset (fun K => ∑ a, ℓ (blockSite hM K a)) K.val +
        blockOffset (fun a => ℓ (blockSite hM K a)) a.val := by
  have hsingle : blockOffset (fun a => ℓ (blockSite hM K a)) a.val =
      ∑ K' : Fin M', if h : K' = K then
        ∑ a' : Fin (m K'), if a'.val < a.val then ℓ (blockSite hM K' a') else 0 else 0 := by
    rw [Finset.sum_eq_single K (fun K' _ h => by simp [h]) (by simp)]
    simp [blockOffset]
  rw [hsingle, blockOffset, blockOffset, ← Finset.sum_add_distrib,
    ← (blockSigmaEquiv hM).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K' _ => ?_
  simp only [blockSigmaEquiv_apply, blockSite_val]
  rcases lt_trichotomy K'.val K.val with h | h | h
  · rw [ite_eq_left h, dite_eq_right (fun e => by rw [e] at h; omega), add_zero]
    refine Finset.sum_congr rfl fun a' _ => ite_eq_left ?_
    have h1 := blockOffset_succ m K'
    have h2 := blockOffset_mono m (show K'.val + 1 ≤ K.val from h)
    have := a'.isLt
    omega
  · obtain rfl : K' = K := Fin.ext h
    simp
  · rw [ite_eq_right (by omega), dite_eq_right (fun e => by rw [e] at h; omega), add_zero]
    refine Finset.sum_eq_zero fun a' _ => ite_eq_right ?_
    have h1 := blockOffset_succ m K
    have h2 := blockOffset_mono m (show K.val + 1 ≤ K'.val from h)
    have := a.isLt
    omega

/-- The sites of block `a` inside the merged block `K` are those of the corresponding block. -/
theorem blockSite_blockSite (hN : ∑ k, ℓ k = N) (hM : ∑ K, m K = M) (K : Fin M')
    (a : Fin (m K)) (p : Fin (ℓ (blockSite hM K a))) :
    blockSite (sum_mergedLength hN hM) K
        (blockSite (ℓ := fun a => ℓ (blockSite hM K a)) rfl a p) =
      blockSite hN (blockSite hM K a) p := by
  apply Fin.ext
  have := blockOffset_blockSite (ℓ := ℓ) hM K a
  simp only [blockSite_val] at this ⊢
  omega

/-- The blocked tensor of a merged block is the ordered product of those of its blocks. -/
theorem chainBlockTensor_merged (A : MPSChainTensor (Fin d) (Fin D) N) (hN : ∑ k, ℓ k = N)
    (hM : ∑ K, m K = M) (K : Fin M') (σ : Cfg d (∑ a, ℓ (blockSite hM K a))) :
    chainBlockTensor A (sum_mergedLength hN hM) K σ =
      (List.ofFn fun a => chainBlockTensor A hN (blockSite hM K a)
        (blockCfgEquiv d (ℓ := fun a => ℓ (blockSite hM K a)) rfl σ a)).prod := by
  rw [chainBlockTensor, MPSChainTensor.eval_eq_prod_ofFn,
    prod_ofFn_blockSite (fun a => ℓ (blockSite hM K a)) rfl]
  congr 1
  refine List.ofFn_inj.mpr (funext fun a => ?_)
  rw [chainBlockTensor, MPSChainTensor.eval_eq_prod_ofFn]
  simp only [blockSite_blockSite hN hM, blockCfgEquiv_apply, Function.comp_apply]

end Nested

/-! ### Orthonormality of merged blocks -/

/-- **Merged blocks are orthonormal in the bond indices and the label.** Let the tensors `E_a`
have orthonormal entries, and let the matrices `Z^j_a` be orthonormal in the label `j` for every
`a` but the last. For at least two factors, the products
`E_0 Z^j_0 E_1 Z^j_1 ⋯ E_n` have orthonormal entries, jointly in `j` and the two bond indices.

arXiv:2307.01696, "Long-range MPS using measurements": the coherent sum of eq. (19) carries its
label in every pair. -/
theorem sum_star_prod_mul_prod {b m : ℕ} (hm : 2 ≤ m) {κ : Fin m → Type*} [∀ a, Fintype (κ a)]
    (E : ∀ a, MPTensor (κ a) (Fin D))
    (hE : ∀ a l r l' r', ∑ σ, star (E a σ l r) * E a σ l' r' = if l = l' ∧ r = r' then 1 else 0)
    (Z : Fin b → Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hZ : ∀ j j', ∀ a : Fin m, a.val + 1 < m → ∑ x, ∑ y,
      star (Z j a x y) * Z j' a x y = if j = j' then 1 else 0)
    (hlast : ∀ j, ∀ a : Fin m, a.val + 1 = m → Z j a = 1) (j j' : Fin b) (l r l' r' : Fin D) :
    ∑ t : ∀ a, κ a, star ((List.ofFn fun a => E a (t a) * Z j a).prod l r) *
        (List.ofFn fun a => E a (t a) * Z j' a).prod l' r' =
      if j = j' ∧ l = l' ∧ r = r' then 1 else 0 := by
  classical
  -- One more factor at the head.
  have step : ∀ {n : ℕ} {κ : Fin (n + 1) → Type _} [∀ a, Fintype (κ a)]
      (E : ∀ a, MPTensor (κ a) (Fin D)) (Z Z' : Fin (n + 1) → Matrix (Fin D) (Fin D) ℂ)
      (c g : ℂ), ∑ x, ∑ y, star (Z 0 x y) * Z' 0 x y = c →
      (∀ l r l' r', ∑ σ, star (E 0 σ l r) * E 0 σ l' r' = if l = l' ∧ r = r' then 1 else 0) →
      (∀ l r l' r', ∑ t : ∀ a : Fin n, κ a.succ,
        star ((List.ofFn fun a => E a.succ (t a) * Z a.succ).prod l r) *
          (List.ofFn fun a => E a.succ (t a) * Z' a.succ).prod l' r' =
        if l = l' ∧ r = r' then g else 0) →
      ∀ l r l' r', ∑ t : ∀ a, κ a, star ((List.ofFn fun a => E a (t a) * Z a).prod l r) *
          (List.ofFn fun a => E a (t a) * Z' a).prod l' r' =
        if l = l' ∧ r = r' then c * g else 0 := by
    intro n κ _ E Z Z' c g hc h0 ht l r l' r'
    have hentry : ∀ (Y : Fin (n + 1) → Matrix (Fin D) (Fin D) ℂ) (s : κ 0)
        (t : ∀ a : Fin n, κ a.succ) (l r : Fin D),
        (List.ofFn fun a => E a (Fin.cons (α := κ) s t a) * Y a).prod l r =
          ∑ p : Fin D × Fin D, E 0 s l p.1 * Y 0 p.1 p.2 *
            (List.ofFn fun a => E a.succ (t a) * Y a.succ).prod p.2 r := by
      intro Y s t l r
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_apply, Finset.sum_mul]
    have hcomm : ∀ F : κ 0 → (∀ a : Fin n, κ a.succ) → Fin D × Fin D → Fin D × Fin D → ℂ,
        ∑ s, ∑ t, ∑ p, ∑ p', F s t p p' = ∑ p, ∑ p', ∑ s, ∑ t, F s t p p' := fun F => by
      rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    rw [← (Fin.consEquiv κ).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, hentry, star_sum, Finset.sum_mul_sum]
    rw [hcomm]
    calc _ = ∑ p : Fin D × Fin D, ∑ p' : Fin D × Fin D, star (Z 0 p.1 p.2) * Z' 0 p'.1 p'.2 *
          ((∑ s, star (E 0 s l p.1) * E 0 s l' p'.1) *
          ∑ t : ∀ a : Fin n, κ a.succ,
            star ((List.ofFn fun a => E a.succ (t a) * Z a.succ).prod p.2 r) *
              (List.ofFn fun a => E a.succ (t a) * Z' a.succ).prod p'.2 r') := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [star_mul']
          ring
      _ = ∑ p : Fin D × Fin D, ∑ p' : Fin D × Fin D, if p = p' then
            (if l = l' ∧ r = r' then star (Z 0 p.1 p.2) * Z' 0 p.1 p.2 * g else 0) else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
          rw [h0, ht]
          obtain ⟨x, y⟩ := p
          obtain ⟨x', y'⟩ := p'
          simp only [Prod.mk.injEq]
          split_ifs <;> simp_all
      _ = _ := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          split_ifs
          · rw [← Finset.sum_mul, Fintype.sum_prod_type, hc]
          · simp
  -- The tail of `n + 1` factors, by induction.
  have tail : ∀ {n : ℕ} {κ : Fin (n + 1) → Type _} [∀ a, Fintype (κ a)]
      (E : ∀ a, MPTensor (κ a) (Fin D)) (Z : Fin b → Fin (n + 1) → Matrix (Fin D) (Fin D) ℂ),
      (∀ a l r l' r', ∑ σ, star (E a σ l r) * E a σ l' r' = if l = l' ∧ r = r' then 1 else 0) →
      (∀ j j', ∀ a : Fin n, ∑ x, ∑ y,
        star (Z j a.castSucc x y) * Z j' a.castSucc x y = if j = j' then 1 else 0) →
      (∀ j, Z j (Fin.last _) = 1) → ∀ j j' l r l' r',
      ∑ t : ∀ a, κ a, star ((List.ofFn fun a => E a (t a) * Z j a).prod l r) *
          (List.ofFn fun a => E a (t a) * Z j' a).prod l' r' =
        if l = l' ∧ r = r' then (if n = 0 ∨ j = j' then 1 else 0) else 0 := by
    intro n
    induction n with
    | zero =>
      intro κ _ E Z hE _ hlast j j' l r l' r'
      have h1 : ∀ j, Z j 0 = 1 := hlast
      have hprod : ∀ j (t : ∀ a, κ a), (List.ofFn fun a => E a (t a) * Z j a).prod = E 0 (t 0) :=
        fun j t => by rw [List.ofFn_succ, h1, Matrix.mul_one]; simp
      simp only [hprod, true_or, ite_true]
      rw [← (Equiv.piUnique (α := Fin 1) κ).symm.sum_comp]
      exact hE 0 l r l' r'
    | succ n ih =>
      intro κ _ E Z hE hZ hlast j j' l r l' r'
      rw [step E (Z j) (Z j') _ _ (hZ j j' 0) (hE 0)
        (ih (fun a => E a.succ) (fun j a => Z j a.succ) (fun a => hE a.succ)
          (fun j j' a => hZ j j' a.succ) hlast j j')]
      by_cases hj : j = j' <;> simp [hj]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [tail E Z hE (fun j j' a => hZ j j' a.castSucc (by simp; omega))
    (fun j => hlast j _ (by simp))]
  by_cases hj : j = j' <;> simp [hj]

/-! ### Pair products under matrices on the blocks -/

/-- **A pair product under matrices on the blocks is a trace.** For matrices `W_k` on the blocks,
`((⊗ₖ W_k) ⊗ₖ |ω^k⟩)(s) = Tr ∏ₖ W_k(s_k) Ω_k`, where `W_k(σ)` is read as a `D × D` matrix and
`Ω_k` is the matrix of the pair `ω^k`.

arXiv:2307.01696, eqs. (10) and (19). -/
theorem blockMatVector_pairFamilyVector_eq_trace [NeZero M] {ℓ : Fin M → ℕ}
    (W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ) (hN : ∑ k, ℓ k = N)
    (ω : Fin M → Fin D × Fin D → ℂ) (s : Cfg d N) :
    blockMatVector W hN (pairFamilyVector ω) s =
      Matrix.trace (List.ofFn fun k =>
        (of fun l r => W k (blockCfgEquiv d hN s k) (finProdFinEquiv (l, r))) *
          of fun r l => ω k (r, l)).prod := by
  classical
  obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne M)).symm⟩
  rw [Matrix.trace_ofFn_prod_eq_sum_cyclic, blockMatVector_apply]
  simp only [Matrix.mul_apply, of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    pairFamilyVector_apply, pairFamilyState]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.piCongrRight fun _ => finProdFinEquiv.symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)) _ _ fun τ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => congrArg₂ _ (congrArg _ ?_) rfl
  exact (finProdFinEquiv.apply_symm_apply (τ k)).symm

end MPSPreparation
