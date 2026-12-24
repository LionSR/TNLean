/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Word.OrderedProduct
public import TNLean.MPS.Tensor.Chain.BlockTensor
public import TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC
public import TNLean.MPS.Tensor.Overlap

/-!
# Periodic chains with bond dimensions at most `D`

A periodic chain on a ring of `N` sites whose bond dimensions `D_0, …, D_{N-1}` may vary along
the ring and are at most `D` (`VaryingBondChain`): site `k` carries rectangular matrices `A_k^i`
of size `D_k × D_{k+1}`, the bond `k` being the one to the left of site `k`, and the state has
coefficients `Tr(A_0^{s_0} ⋯ A_{N-1}^{s_{N-1}})`. This is the periodic counterpart of the
open-boundary chains `OBCChainTensor` of `TNLean.MPS.Tensor.VaryingBond.VaryingBondOBC`.

Padding every matrix with zeros to a `D × D` matrix (`VaryingBondChain.zeroPad`, built from
`Matrix.zeroPad`) gives a chain with the common bond dimension `D` and, on a ring of `N ≥ 1`
sites, the same state (`VaryingBondChain.coeff_zeroPad`). A product of padded matrices along
consecutive sites vanishes outside the rectangle of the bonds at its two ends
(`MPSChainTensor.eval_eq_zero_of_support`, `MPSChainTensor.eval_eq_zero_of_support_of_pos`).

This is the setting of arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS",
for matrix product states "with bond dimension at most `D`".

## References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS".
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix

/-- A site-dependent periodic MPS chain on `n` sites with local physical dimensions
`d : Fin n → ℕ` and bond dimensions `D : Fin n → ℕ`: site `k` carries rectangular matrices
`A_k^i` of size `D k × D (finRotate n k)` (arXiv:1804.04964, Section `normal_alt`,
lines 1915--2255 of `Papers/1804.04964/paper_normal.tex`; arXiv:2307.01696, paragraph
"Inhomogeneous short-range correlated MPS"). -/
abbrev VaryingChainTensor {n : ℕ} (d D : Fin n → ℕ) : Type :=
  (k : Fin n) → Fin (d k) → Matrix (Fin (D k)) (Fin (D (finRotate n k))) ℂ

/-- A periodic chain of tensors on a ring of `N` sites with **bond dimensions at most `D`**: the
bond `k`, to the left of site `k`, has dimension `D_k ≤ D`, and site `k` carries the rectangular
matrices `A_k^i` of size `D_k × D_{k+1}`, indices taken cyclically.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS": a sequence of matrix
product states "with bond dimension at most `D`", not translation invariant. -/
structure VaryingBondChain (d D N : ℕ) where
  /-- The dimension of the bond to the left of each site. -/
  bondDim : Fin N → ℕ
  /-- Every bond dimension is at most `D`: arXiv:2307.01696, paragraph "Inhomogeneous
  short-range correlated MPS", matrix product states "with bond dimension at most `D`". -/
  bondDim_le : ∀ k, bondDim k ≤ D
  /-- The rectangular matrix of a site and a physical index. -/
  tensor : VaryingChainTensor (fun _ : Fin N => d) bondDim

namespace VaryingBondChain

open MPSTensor

variable {d D N : ℕ}

/-- Regard a chain with common bond dimension as a chain with that same bound. -/
def ofChain (A : MPSChainTensor (Fin d) (Fin D) N) : VaryingBondChain d D N where
  bondDim := fun _ => D
  bondDim_le := fun _ => le_rfl
  tensor := A

/-- The cyclic bond dimensions extended to `ℕ`, defaulting to `1` on an empty chain. -/
def bondDimNat (A : VaryingBondChain d D N) (i : ℕ) : ℕ :=
  if h : 0 < N then A.bondDim ⟨i % N, Nat.mod_lt i h⟩ else 1

theorem bondDimNat_of_pos (A : VaryingBondChain d D N) (hN : 0 < N) (i : ℕ) :
    A.bondDimNat i = A.bondDim ⟨i % N, Nat.mod_lt i hN⟩ :=
  dite_eq_left hN

@[simp] theorem bondDimNat_length (A : VaryingBondChain d D N) :
    A.bondDimNat N = A.bondDimNat 0 := by
  simp [bondDimNat]

theorem bondDimNat_val (A : VaryingBondChain d D N) (k : Fin N) :
    A.bondDimNat k.val = A.bondDim k := by
  rw [bondDimNat_of_pos A (Nat.zero_lt_of_lt k.isLt)]
  exact congrArg A.bondDim (Fin.ext (Nat.mod_eq_of_lt k.isLt))

theorem bondDimNat_succ (A : VaryingBondChain d D N) (k : Fin N) :
    A.bondDimNat (k.val + 1) = A.bondDim (finRotate N k) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [bondDimNat_of_pos A hN]
  apply congrArg A.bondDim
  apply Fin.ext
  cases n with
  | zero => simp [Fin.eq_zero]
  | succ n =>
    simp [finRotate_apply, Fin.val_add]

theorem bondDimNat_le [NeZero N] (A : VaryingBondChain d D N) (i : ℕ) :
    A.bondDimNat i ≤ D := by
  rw [bondDimNat_of_pos A (NeZero.pos N)]
  exact A.bondDim_le _

/-- The rectangular site matrices viewed on the `ℕ`-indexed cyclic bond spaces. -/
def siteTensorNat (A : VaryingBondChain d D N) (k : Fin N) (i : Fin d) :
    Matrix (Fin (A.bondDimNat k.val)) (Fin (A.bondDimNat (k.val + 1))) ℂ :=
  (A.tensor k i).submatrix
    (Fin.cast (A.bondDimNat_val k))
    (Fin.cast (A.bondDimNat_succ k))

/-- Ordered rectangular matrix product along a varying-bond periodic chain, closed at
the `0`/`N` bond identification. -/
def eval (A : VaryingBondChain d D N) (s : Fin N → Fin d) :
    Matrix (Fin (A.bondDimNat 0)) (Fin (A.bondDimNat 0)) ℂ :=
  (Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (A.bondDimNat i)) A.siteTensorNat s).submatrix
    id (Fin.cast A.bondDimNat_length.symm)

/-- The coefficient `Tr(A_0^{s_0} ⋯ A_{N-1}^{s_{N-1}})` of the state of the chain. -/
def coeff (A : VaryingBondChain d D N) (s : Fin N → Fin d) : ℂ :=
  Matrix.trace (A.eval s)

/-- The chain coefficient expands as the sum over cyclic virtual paths of the entry
products around the ring. -/
theorem coeff_eq_sum_cyclic (A : VaryingBondChain d D N) (s : Fin N → Fin d) :
    A.coeff s =
      ∑ α : (k : Fin N) → Fin (A.bondDim k), ∏ k, A.tensor k (s k) (α k) (α (finRotate N k)) := by
  cases N with
  | zero =>
    rw [coeff, eval, Kraus.Chain.eval_zero]
    have h1 : (1 : Matrix (Fin (A.bondDimNat 0)) (Fin (A.bondDimNat 0)) ℂ).submatrix
        id (Fin.cast A.bondDimNat_length.symm) = 1 := by
      ext i j; simp [Matrix.one_apply, Fin.ext_iff]
    rw [h1, Matrix.trace_one]
    simp [bondDimNat]
  | succ n =>
    have htr : A.coeff s =
        ∑ a : Fin (A.bondDimNat 0),
          Kraus.Chain.eval (fun _ => Fin d) (fun i => Fin (A.bondDimNat i))
            A.siteTensorNat s a ((finCongr A.bondDimNat_length.symm) a) := rfl
    rw [htr, Kraus.Chain.sum_diag_eval_eq_sum_cyclic (fun _ => Fin d)
      (fun i => Fin (A.bondDimNat i)) A.siteTensorNat s (finCongr A.bondDimNat_length.symm)]
    let e : ((k : Fin (n + 1)) → Fin (A.bondDimNat k.val)) ≃
        ((k : Fin (n + 1)) → Fin (A.bondDim k)) :=
      Equiv.piCongrRight fun k => finCongr (A.bondDimNat_val k)
    refine Fintype.sum_equiv e _ _ fun g => Finset.prod_congr rfl fun k _ => ?_
    simp only [siteTensorNat, Matrix.submatrix_apply]
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast, e, Equiv.piCongrRight_apply, finCongr_apply]
    have hsnoc : ∀ (j : Fin (n + 2)),
        (Fin.snoc (α := fun m : Fin (n + 2) => Fin (A.bondDimNat m.val)) g
          (Fin.cast A.bondDimNat_length.symm (g ⟨0, Nat.succ_pos n⟩)) j).val =
        if h : j.val < n + 1 then (g ⟨j.val, h⟩).val else (g ⟨0, Nat.succ_pos n⟩).val := by
      intro j
      refine Fin.lastCases ?_ (fun p => ?_) j
      · simp [Fin.snoc_last]; rfl
      · simp [Fin.snoc_castSucc, p.isLt]
    rw [hsnoc k.succ]
    simp only [Fin.val_succ]
    by_cases hk : k.val + 1 < n + 1
    · rw [dite_eq_left hk]
      have hrot : finRotate (n + 1) k = ⟨k.val + 1, hk⟩ := by
        apply Fin.ext
        cases n with
        | zero => omega
        | succ m => simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt hk]
      rw [hrot]; rfl
    · rw [dite_eq_right hk]
      have hrot : finRotate (n + 1) k = ⟨0, Nat.succ_pos n⟩ := by
        apply Fin.ext
        cases n with
        | zero => simp [Fin.eq_zero]
        | succ m =>
          have hkv : k.val = m + 1 := by omega
          simp [finRotate_apply, Fin.val_add, hkv]
      rw [hrot]; rfl

/-- The state `|φ_N⟩ = ∑_s Tr(A_0^{s_0} ⋯ A_{N-1}^{s_{N-1}}) |s⟩` of the chain. -/
noncomputable def state (A : VaryingBondChain d D N) : MPVSpace (Fin d) N :=
  (EuclideanSpace.equiv (ι := Cfg d N) (𝕜 := ℂ)).symm fun s => coeff A s

@[simp] theorem state_apply (A : VaryingBondChain d D N) (s : Cfg d N) :
    state A s = coeff A s := by
  simp [state, EuclideanSpace.equiv, PiLp.toLp_apply]

/-- **Zero padding**: every matrix `A_k^i` of size `D_k × D_{k+1}` is extended by zeros to a
`D × D` matrix (`Matrix.zeroPad`), giving a chain with the common bond dimension `D`. -/
def zeroPad (A : VaryingBondChain d D N) : MPSChainTensor (Fin d) (Fin D) N :=
  fun k i => Matrix.zeroPad D (A.tensor k i)

@[simp] theorem zeroPad_ofChain (A : MPSChainTensor (Fin d) (Fin D) N) :
    zeroPad (ofChain A) = A := by
  funext j i a b
  simp [ofChain, zeroPad, Matrix.zeroPad]

/-- An entry of a padded matrix outside the rectangle `[0, D_k) × [0, D_{k+1})` vanishes. -/
theorem zeroPad_eq_zero (A : VaryingBondChain d D N) {k : Fin N} {i : Fin d} {a b : Fin D}
    (h : ¬(a.val < A.bondDim k ∧ b.val < A.bondDim (finRotate N k))) : zeroPad A k i a b = 0 :=
  Matrix.zeroPad_apply_eq_zero _ h

/-- **Zero padding preserves the state**: on a ring of `N ≥ 1` sites the padded chain has the
coefficients `Tr(A_0^{s_0} ⋯ A_{N-1}^{s_{N-1}})` of the chain. -/
theorem coeff_zeroPad [NeZero N] (A : VaryingBondChain d D N) (s : Fin N → Fin d) :
    MPSChainTensor.coeff (zeroPad A) s = coeff A s := by
  have hpad : (fun k i => Matrix.zeroPad D (A.siteTensorNat k i)) = zeroPad A := by
    funext k i a b
    simp only [siteTensorNat, zeroPad, Matrix.zeroPad, Matrix.submatrix_apply,
      A.bondDimNat_val k, A.bondDimNat_succ k]
    split_ifs <;> rfl
  rw [MPSChainTensor.coeff_eq, MPSChainTensor.eval, ← hpad,
    ← Kraus.Chain.zeroPad_eval (fun _ => Fin d) A.bondDimNat A.siteTensorNat s
      (fun i _ => A.bondDimNat_le i) (NeZero.pos N)]
  have htrace : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ D) (M : Matrix (Fin a) (Fin b) ℂ),
      Matrix.trace (Matrix.zeroPad D M) = Matrix.trace (M.submatrix id (Fin.cast hab)) := by
    rintro a _ rfl ha M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, id_eq, Fin.cast_refl,
      Matrix.zeroPad]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin D => i.val < a)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun i : Fin D => ¬ i.val < a),
        (if h₁ : x.val < a then if h₂ : x.val < a then M ⟨x.val, h₁⟩ ⟨x.val, h₂⟩ else 0 else 0) =
        0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [dite_eq_right hx]
    rw [hzero, add_zero]
    refine (Finset.sum_nbij (fun i : Fin a => Fin.castLE ha i) ?_ ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i _ j _ h; exact Fin.ext (congrArg (Fin.val : Fin D → ℕ) h)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x.val, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro i _; simp [i.isLt]
  exact htrace A.bondDimNat_length.symm (A.bondDimNat_le 0) _

/-- The state of the chain is the state of the padded chain. -/
theorem state_eq_chainState_zeroPad [NeZero N] (A : VaryingBondChain d D N) (s : Cfg d N) :
    state A s = MPSChainTensor.coeff (zeroPad A) s := by
  rw [state_apply, coeff_zeroPad]

end VaryingBondChain

namespace MPSChainTensor

variable {d D : ℕ}

/-- A product of `n + 1` matrices whose factor `j` is supported on `[0, b_j) × [0, b_{j+1})` is
supported on `[0, b_0) × [0, b_{n+1})`. -/
theorem eval_eq_zero_of_support {n : ℕ} (C : MPSChainTensor (Fin d) (Fin D) (n + 1))
    (b : Fin (n + 2) → ℕ)
    (hC : ∀ j i (α β : Fin D), ¬(α.val < b j.castSucc ∧ β.val < b j.succ) → C j i α β = 0)
    (σ : Fin (n + 1) → Fin d) {α β : Fin D} (h : ¬(α.val < b 0 ∧ β.val < b (Fin.last (n + 1)))) :
    eval C σ α β = 0 := by
  rcases not_and_or.mp h with hα | hβ
  · rw [eval_succ, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun γ _ => by
      rw [hC 0 _ α γ fun h' => hα h'.1, zero_mul]
  · rw [eval_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [hC (Fin.last n) _ γ β fun h' => hβ (by simpa using h'.2), mul_zero]

/-- The blocked tensor of a chain of `q ≥ 1` sites whose site `j` is supported on
`[0, b_j) × [0, b_{j+1})` is supported on `[0, b_0) × [0, b_q)`. -/
theorem eval_eq_zero_of_support_of_pos {q : ℕ} (C : MPSChainTensor (Fin d) (Fin D) q) (hq : 0 < q)
    (b : Fin (q + 1) → ℕ)
    (hC : ∀ j i (α β : Fin D), ¬(α.val < b j.castSucc ∧ β.val < b j.succ) → C j i α β = 0)
    (σ : Fin q → Fin d) {α β : Fin D}
    (h : ¬(α.val < b 0 ∧ β.val < b (Fin.last q))) :
    eval C σ α β = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  exact eval_eq_zero_of_support C b hC _ h

end MPSChainTensor
