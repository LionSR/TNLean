/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.ZeroCorrelationLength
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.ManyBody.Sites.Lattice.Chain
import QICLean.Kraus.Transfer

/-!
# Correlators of block observables in a translation-invariant matrix product state

For operators `X, Y` on `L` consecutive sites, the connected correlator
`G_N(X,Y;s) = ⟨X_1 Y_s⟩ - ⟨X_1⟩⟨Y_s⟩` in the normalized vector
`|φ_N⟩ = ∑ Tr(A^{i_1} ⋯ A^{i_N}) |i_1 ⋯ i_N⟩` is the quantity bounded below in
arXiv:2307.01696, Supplemental Material, Lemma 2. This file expresses it through
inserted transfer maps: for `N = L + m + L + n`,
`⟨φ_N|X_1 Y_{L+m+1}|φ_N⟩ = tr(E_X E_A^m E_Y E_A^n)` as a trace of a linear map
on virtual matrices.

## Main declarations

* `placeAlong_chainWindow_apply`: entries of the operator `X` placed on the sites
  `a+1, …, a+L` of a chain of `N` sites, identity elsewhere.
* `mpvExpectation A N O`: the expectation of `O` in the normalized vector `φ_N`.
* `mpvConnectedCorrelator`: the connected correlator of two window operators.
* `inner_mpvState_toEuclideanLin`: `⟨φ_N|O|φ_N⟩ = tr E_O`.
* `physicalObservableTransfer_appendObservable`: the inserted transfer map of a
  tensor product of block observables is the composition of the two maps.
* `inner_mpvState_placeAlong_chainWindow_mul`: the two-window trace formula.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators InnerProductSpace Kronecker

namespace MPSTensor

section BlockObservables

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Tensor products of block observables -/

/-- The tensor product of an operator on `L₁` consecutive sites and an operator on
the next `L₂` sites, as an operator on `L₁ + L₂` sites. This is the product of
block observables in the correlators of arXiv:2307.01696, Supplemental Material,
proof of Lemma 2. -/
noncomputable def appendObservable {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → α) (Fin L₁ → α) ℂ)
    (O₂ : Matrix (Fin L₂ → α) (Fin L₂ → α) ℂ) :
    Matrix (Fin (L₁ + L₂) → α) (Fin (L₁ + L₂) → α) ℂ :=
  Matrix.reindex (Fin.appendEquiv L₁ L₂) (Fin.appendEquiv L₁ L₂) (O₁ ⊗ₖ O₂)

omit [DecidableEq α] [Fintype α] in
/-- Matrix entries of a tensor product of block observables (arXiv:2307.01696,
Supplemental Material, proof of Lemma 2). -/
theorem appendObservable_apply {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → α) (Fin L₁ → α) ℂ)
    (O₂ : Matrix (Fin L₂ → α) (Fin L₂ → α) ℂ)
    (τ σ : Fin (L₁ + L₂) → α) :
    appendObservable O₁ O₂ τ σ =
      O₁ (fun i ↦ τ (Fin.castAdd L₂ i)) (fun i ↦ σ (Fin.castAdd L₂ i)) *
        O₂ (fun i ↦ τ (Fin.natAdd L₁ i)) (fun i ↦ σ (Fin.natAdd L₁ i)) := by
  simp [appendObservable, Matrix.kroneckerMap_apply]

omit [DecidableEq α] [Fintype α] in
/-- Matrix entries of a tensor product of block observables at concatenated
configurations (arXiv:2307.01696, Supplemental Material, proof of Lemma 2). -/
theorem appendObservable_append [Finite α] {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → α) (Fin L₁ → α) ℂ)
    (O₂ : Matrix (Fin L₂ → α) (Fin L₂ → α) ℂ)
    (τ₁ σ₁ : Fin L₁ → α) (τ₂ σ₂ : Fin L₂ → α) :
    appendObservable O₁ O₂ (Fin.append τ₁ τ₂) (Fin.append σ₁ σ₂) =
      O₁ τ₁ σ₁ * O₂ τ₂ σ₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp [appendObservable_apply]

omit [DecidableEq α] in
/-- Tensor products of block observables multiply factorwise. This is used for the
correlators of arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem appendObservable_mul {L₁ L₂ : ℕ}
    (O₁ P₁ : Matrix (Fin L₁ → α) (Fin L₁ → α) ℂ)
    (O₂ P₂ : Matrix (Fin L₂ → α) (Fin L₂ → α) ℂ) :
    appendObservable O₁ O₂ * appendObservable P₁ P₂ =
      appendObservable (O₁ * P₁) (O₂ * P₂) := by
  simp only [appendObservable, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

omit [Fintype α] in
/-- The tensor product of identities is the identity (arXiv:2307.01696,
Supplemental Material, proof of Lemma 2, `E_𝟙 = E_A^L`). -/
@[simp] theorem appendObservable_one_one {L₁ L₂ : ℕ} :
    appendObservable (1 : Matrix (Fin L₁ → α) (Fin L₁ → α) ℂ)
      (1 : Matrix (Fin L₂ → α) (Fin L₂ → α) ℂ) = 1 := by
  simp [appendObservable]

omit [DecidableEq α] in
/-- The inserted transfer map of a tensor product of block observables is the
composition of the inserted transfer maps, `E_{O₁ ⊗ O₂} = E_{O₁} E_{O₂}`: the
words of length `L₁ + L₂` are the concatenations of words of lengths `L₁` and
`L₂`. This is the factorization of the transfer-matrix expression of
correlators in arXiv:2307.01696, Supplemental Material, proof of Lemma 2, and in
arXiv:1606.00608, lines 490--496. -/
theorem physicalObservableTransfer_appendObservable (A : MPTensor α (Fin D)) {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → α) (Fin L₁ → α) ℂ)
    (O₂ : Matrix (Fin L₂ → α) (Fin L₂ → α) ℂ) :
    physicalObservableTransfer A (L₁ + L₂) (appendObservable O₁ O₂) =
      physicalObservableTransfer A L₁ O₁ * physicalObservableTransfer A L₂ O₂ := by
  classical
  have hsum : ∀ f : (Fin (L₁ + L₂) → α) → Matrix (Fin D) (Fin D) ℂ,
      ∑ σ, f σ = ∑ σ₁ : Fin L₁ → α, ∑ σ₂ : Fin L₂ → α, f (Fin.append σ₁ σ₂) := by
    intro f
    rw [← (Fin.appendEquiv L₁ L₂).sum_comp, Fintype.sum_prod_type]
    rfl
  apply LinearMap.ext
  intro Z
  rw [mul_apply_eq_comp, physicalObservableTransfer_apply, hsum]
  simp_rw [hsum, physicalObservableTransfer_apply, appendObservable_append, List.ofFn_fin_append,
    Kraus.evalWord_append, Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul, Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The identity observable on `L` sites inserts the `L`-th power of the transfer
map, `E_{𝟙} = E_A^L`. -/
theorem physicalObservableTransfer_one (A : MPTensor α (Fin D)) (L : ℕ) :
    physicalObservableTransfer A L (1 : Matrix (Fin L → α) (Fin L → α) ℂ) =
      Kraus.mapLM A ^ L := by
  classical
  apply LinearMap.ext
  intro Z
  rw [Kraus.mapLM_pow_apply, physicalObservableTransfer_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Fintype.sum_eq_single σ (fun τ hτ ↦ by rw [Matrix.one_apply_ne hτ, zero_smul]),
  Matrix.one_apply_eq, one_smul]

end BlockObservables

variable {d D : ℕ}

/-! ### Expectations as traces of inserted transfer maps -/

/-- The trace of a two-sided multiplication is the product of the two matrix traces,
`tr(X ↦ M X K) = tr M · tr K`. -/
theorem trace_mulLeft_comp_mulRight (M K : Matrix (Fin D) (Fin D) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
      (LinearMap.mulLeft ℂ M ∘ₗ LinearMap.mulRight ℂ K) = Matrix.trace M * Matrix.trace K := by
  rw [Matrix.linearMap_trace_eq_sum_apply_single]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    ← Matrix.mul_assoc, Matrix.entry_mul_single_mul, Matrix.trace, Finset.sum_mul_sum,
    Matrix.diag_apply]

/-- The expectation of an operator `O` on the chain in the vector `φ_N` is the
trace of its inserted transfer map, `⟨φ_N|O|φ_N⟩ = tr E_O`. This is the trace
formula for expectations in arXiv:2307.01696, Supplemental Material, proof of
Lemma 2, and arXiv:1606.00608, lines 490--496, for an operator on all `N`
sites. -/
theorem inner_mpvState_toEuclideanLin (A : MPSTensor d D) (N : ℕ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    ⟪mpvState A N, Matrix.toEuclideanLin O (mpvState A N)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) (physicalObservableTransfer A N O) := by
  simp only [physicalObservableTransfer, map_sum, map_smul, trace_mulLeft_comp_mulRight,
    smul_eq_mul, Matrix.trace_conjTranspose, RCLike.star_def]
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    mpvState_apply, mpv_eq, coeff_eq, RCLike.inner_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- The squared norm of `φ_N` is `tr E_A^N` (arXiv:2307.01696, Supplemental Material, proof
of Lemma 2, normalization of the correlator). -/
theorem inner_mpvState_self_eq_trace (A : MPSTensor d D) (N : ℕ) :
    ⟪mpvState A N, mpvState A N⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) (Kraus.mapLM A ^ N) := by
  have h := inner_mpvState_toEuclideanLin A N 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at h
  rwa [physicalObservableTransfer_one] at h

/-! ### Operators on windows of consecutive sites -/

/-- Entries of the operator `X` placed on the window of the `L` consecutive sites
`a, …, a + L - 1` of a chain of `N` sites, a window that does not wrap around the ring: `X`
on the window and the identity elsewhere. This is the operator `O_s` of arXiv:2307.01696,
Supplemental Material, Lemma 2, on the block of sites starting at `s = a + 1`. -/
theorem placeAlong_chainWindow_apply {L N a : ℕ} (haL : a + L ≤ N)
    (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (τ σ : Cfg d N) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a haL) X τ σ =
      if ∀ k : Fin N, ¬ (a ≤ k.val ∧ k.val < a + L) → τ k = σ k then
        X (fun j ↦ τ ⟨a + j.val, by omega⟩) (fun j ↦ σ ⟨a + j.val, by omega⟩)
      else 0 := by
  have hc : (∀ v, (∀ u, ManyBody.chainWindow a haL u ≠ v) → τ v = σ v) ↔
      ∀ k : Fin N, ¬ (a ≤ k.val ∧ k.val < a + L) → τ k = σ k := by
    refine ⟨fun h k hk ↦ h k fun u hu ↦ hk ?_, fun h v hv ↦ h v fun hk ↦ ?_⟩
    · subst hu
      have := u.isLt
      simp only [ManyBody.val_chainWindow]
      omega
    · exact hv ⟨v.val - a, by omega⟩
        (Fin.ext (by simp only [ManyBody.val_chainWindow]; omega))
  rw [ManyBody.placeAlong_apply]
  by_cases h : ∀ k : Fin N, ¬ (a ≤ k.val ∧ k.val < a + L) → τ k = σ k
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h]

/-- A window in the first `p` sites of a chain of `p + q` sites. This is used for the
correlators of arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem placeAlong_chainWindow_add_left {L p q a : ℕ} (haL : a + L ≤ p)
    (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a (by omega : a + L ≤ p + q))
        X =
      appendObservable (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a haL) X)
        1 := by
  classical
  ext τ σ
  rw [placeAlong_chainWindow_apply, appendObservable_apply, placeAlong_chainWindow_apply haL,
    Matrix.one_apply]
  have hiff : (∀ k : Fin (p + q), ¬ (a ≤ k.val ∧ k.val < a + L) → τ k = σ k) ↔
      (∀ k : Fin p, ¬ (a ≤ k.val ∧ k.val < a + L) →
        τ (Fin.castAdd q k) = σ (Fin.castAdd q k)) ∧
      ((fun i ↦ τ (Fin.natAdd p i)) = fun i ↦ σ (Fin.natAdd p i)) := by
    constructor
    · intro h
      refine ⟨fun k hk ↦ h _ hk, funext fun i ↦ h _ ?_⟩
      simp only [Fin.natAdd]
      omega
    · rintro ⟨h₁, h₂⟩ k hk
      refine Fin.addCases (fun k hk ↦ h₁ k hk) (fun i _ ↦ congrFun h₂ i) k hk
  by_cases h₁ : ∀ k : Fin p, ¬ (a ≤ k.val ∧ k.val < a + L) →
      τ (Fin.castAdd q k) = σ (Fin.castAdd q k)
  · by_cases h₂ : (fun i ↦ τ (Fin.natAdd p i)) = fun i ↦ σ (Fin.natAdd p i)
    · rw [ite_eq_left (hiff.2 ⟨h₁, h₂⟩), ite_eq_left h₁, ite_eq_left h₂, mul_one]
      rfl
    · rw [ite_eq_right fun h ↦ h₂ (hiff.1 h).2, ite_eq_right h₂, mul_zero]
  · rw [ite_eq_right fun h ↦ h₁ (hiff.1 h).1, ite_eq_right h₁, zero_mul]

/-- A window in the last `q` sites of a chain of `p + q` sites. This is used for the
correlators of arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem placeAlong_chainWindow_add_right {L p q a : ℕ} (hpa : p ≤ a) (haL : a + L ≤ p + q)
    (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a haL) X =
      appendObservable 1 (ManyBody.placeAlong (X := fun _ ↦ Fin d)
        (ManyBody.chainWindow (a - p) (by omega : a - p + L ≤ q)) X) := by
  classical
  ext τ σ
  rw [placeAlong_chainWindow_apply haL, appendObservable_apply, placeAlong_chainWindow_apply,
    Matrix.one_apply]
  have hiff : (∀ k : Fin (p + q), ¬ (a ≤ k.val ∧ k.val < a + L) → τ k = σ k) ↔
      ((fun i ↦ τ (Fin.castAdd q i)) = fun i ↦ σ (Fin.castAdd q i)) ∧
      (∀ k : Fin q, ¬ (a - p ≤ k.val ∧ k.val < a - p + L) →
        τ (Fin.natAdd p k) = σ (Fin.natAdd p k)) := by
    constructor
    · intro h
      refine ⟨funext fun i ↦ h _ ?_, fun k hk ↦ h _ ?_⟩
      · simp only [Fin.castAdd, Fin.castLE]
        omega
      · simp only [Fin.natAdd]
        omega
    · rintro ⟨h₁, h₂⟩ k hk
      refine Fin.addCases (fun i _ ↦ congrFun h₁ i) (fun k hk ↦ h₂ k ?_) k hk
      simp only [Fin.natAdd] at hk
      omega
  have hX : ∀ ν : Fin (p + q) → Fin d,
      (fun j : Fin L ↦ ν ⟨a + j.val, by omega⟩) =
        fun j : Fin L ↦ (fun i ↦ ν (Fin.natAdd p i)) ⟨a - p + j.val, by omega⟩ := by
    intro ν
    funext j
    exact congrArg ν (Fin.ext (by simp only [Fin.natAdd]; omega))
  by_cases h₁ : (fun i ↦ τ (Fin.castAdd q i)) = fun i ↦ σ (Fin.castAdd q i)
  · by_cases h₂ : ∀ k : Fin q, ¬ (a - p ≤ k.val ∧ k.val < a - p + L) →
        τ (Fin.natAdd p k) = σ (Fin.natAdd p k)
    · rw [ite_eq_left (hiff.2 ⟨h₁, h₂⟩), ite_eq_left h₁, ite_eq_left h₂, one_mul, hX τ, hX σ]
    · rw [ite_eq_right fun h ↦ h₂ (hiff.1 h).2, ite_eq_right h₂, mul_zero]
  · rw [ite_eq_right fun h ↦ h₁ (hiff.1 h).1, ite_eq_right h₁, zero_mul]

/-- A window covering the whole chain. This is used for the correlators of
arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem placeAlong_chainWindow_self {L : ℕ} (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow 0 (by omega : 0 + L ≤ L))
      X = X := by
  classical
  ext τ σ
  rw [placeAlong_chainWindow_apply]
  rw [ite_eq_left fun k hk ↦ absurd ⟨Nat.zero_le _, by simp⟩ hk]
  congr 1 <;> funext j <;> exact congrArg _ (Fin.ext (by simp))

/-- The window at the first `L` sites of a chain of `L + m + L + n` sites, written as a
tensor product over the four blocks. This is used for the correlators of
arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem placeAlong_chainWindow_zero_eq_appendObservable {L : ℕ} (m n : ℕ)
    (X : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d)
        (ManyBody.chainWindow 0 (by omega : 0 + L ≤ L + m + L + n)) X =
      appendObservable (appendObservable (appendObservable X 1) 1) 1 := by
  rw [placeAlong_chainWindow_add_left (by omega : 0 + L ≤ L + m + L),
    placeAlong_chainWindow_add_left (by omega : 0 + L ≤ L + m),
    placeAlong_chainWindow_add_left (by omega : 0 + L ≤ L), placeAlong_chainWindow_self]

/-- The window at the sites `L + m + 1, …, 2L + m` of a chain of `L + m + L + n` sites,
written as a tensor product over the four blocks. This is used for the correlators of
arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem placeAlong_chainWindow_add_eq_appendObservable {L : ℕ} (m n : ℕ)
    (Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d)
        (ManyBody.chainWindow (L + m) (by omega : L + m + L ≤ L + m + L + n)) Y =
      appendObservable (appendObservable (appendObservable 1 1) Y) 1 := by
  rw [placeAlong_chainWindow_add_left (by omega : L + m + L ≤ L + m + L),
    placeAlong_chainWindow_add_right le_rfl (by omega : L + m + L ≤ L + m + L)]
  simp only [Nat.sub_self]
  rw [placeAlong_chainWindow_self, appendObservable_one_one]

/-- The two-window trace formula: on a chain of `N = L + m + L + n` sites, with `X`
on the sites `1, …, L` and `Y` on the sites `L + m + 1, …, 2L + m`,
`⟨φ_N|X_1 Y_{L+m+1}|φ_N⟩ = tr(E_X E_A^m E_Y E_A^n)`.

This is the step "Expanding the traces in (eq:ldp_ti_mps)" of the chapter's proof of
`thm:ldp_decaying_correlations`. It makes precise the trace expansion of the
connected correlator in arXiv:2307.01696, Supplemental Material, proof of Lemma 2,
where the source writes `Tr(E_1^{N-s-1} E_O E_1^{s-1} E_{O'})` for one-site
observables at the sites `1` and `s`; the number of transfer maps between the two
sites is `s - 2`, which is `m` here for `L = 1`. -/
theorem inner_mpvState_placeAlong_chainWindow_mul (A : MPSTensor d D) {L : ℕ} (m n : ℕ)
    (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪mpvState A (L + m + L + n), Matrix.toEuclideanLin
        (ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow 0 (by omega : 0 + L ≤ L + m + L + n)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (L + m) (by omega : L + m + L ≤ L + m + L + n)) Y)
        (mpvState A (L + m + L + n))⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (physicalObservableTransfer A L X * Kraus.mapLM A ^ m *
          physicalObservableTransfer A L Y * Kraus.mapLM A ^ n) := by
  rw [placeAlong_chainWindow_zero_eq_appendObservable,
    placeAlong_chainWindow_add_eq_appendObservable, appendObservable_mul, appendObservable_mul,
    appendObservable_mul, mul_one, mul_one, one_mul, mul_one, inner_mpvState_toEuclideanLin,
    physicalObservableTransfer_appendObservable,
    physicalObservableTransfer_appendObservable, physicalObservableTransfer_appendObservable,
    physicalObservableTransfer_one, physicalObservableTransfer_one]

/-- The two-window expectation is the two-observable transfer trace
`physicalTwoPointExpectation` of arXiv:1606.00608, lines 490--496, with the gaps `m`
after the first window and `n` after the second. -/
theorem inner_mpvState_placeAlong_chainWindow_mul_eq_physicalTwoPointExpectation
    (A : MPSTensor d D) {L : ℕ} (m n : ℕ)
    (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ⟪mpvState A (L + m + L + n), Matrix.toEuclideanLin
        (ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow 0 (by omega : 0 + L ≤ L + m + L + n)) X *
          ManyBody.placeAlong (X := fun _ ↦ Fin d)
            (ManyBody.chainWindow (L + m) (by omega : L + m + L ≤ L + m + L + n)) Y)
        (mpvState A (L + m + L + n))⟫_ℂ =
      physicalTwoPointExpectation A L L X Y m n := by
  rw [inner_mpvState_placeAlong_chainWindow_mul A, physicalTwoPointExpectation,
    mul_assoc _ _ (Kraus.mapLM A ^ n), LinearMap.trace_mul_comm]
  rfl

/-! ### Normalized expectations and the connected correlator -/

/-- The expectation `⟨φ_N|O|φ_N⟩` of an operator on the chain in the normalized
vector `φ_N/‖φ_N‖` of arXiv:2307.01696, Supplemental Material, eq. (TI-MPS2)
(chapter display `eq:ldp_ti_mps`). It is `0` when `φ_N = 0`. -/
noncomputable def mpvExpectation (A : MPSTensor d D) (N : ℕ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) : ℂ :=
  ⟪((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N,
    Matrix.toEuclideanLin O (((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N)⟫_ℂ

/-- The normalized expectation is the ratio `⟨φ_N|O|φ_N⟩ / ⟨φ_N|φ_N⟩`. This is used for
the correlators of arXiv:2307.01696, Supplemental Material, proof of Lemma 2. -/
theorem mpvExpectation_eq_div (A : MPSTensor d D) (N : ℕ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N O =
      ⟪mpvState A N, Matrix.toEuclideanLin O (mpvState A N)⟫_ℂ /
        ⟪mpvState A N, mpvState A N⟫_ℂ := by
  rw [mpvExpectation, map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [map_inv₀, Complex.conj_ofReal]
  field_simp
  rfl

/-- Normalized expectations are additive in the operator. -/
theorem mpvExpectation_sub (A : MPSTensor d D) (N : ℕ) (O O' : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N (O - O') = mpvExpectation A N O - mpvExpectation A N O' := by
  simp only [mpvExpectation, map_sub, LinearMap.sub_apply, inner_sub_right]

/-- Normalized expectations are homogeneous in the operator. -/
theorem mpvExpectation_smul (A : MPSTensor d D) (N : ℕ) (c : ℂ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N (c • O) = c * mpvExpectation A N O := by
  simp only [mpvExpectation, map_smul, LinearMap.smul_apply, inner_smul_right]
  ring

/-- The normalized expectation of the identity is `1` when `φ_N(A) ≠ 0`. -/
theorem mpvExpectation_one (A : MPSTensor d D) {N : ℕ} (h : mpvState A N ≠ 0) :
    mpvExpectation A N 1 = 1 := by
  have hχ : ‖((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N‖ = 1 := norm_normalizedMPVState h
  simp only [mpvExpectation, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [inner_self_eq_norm_sq_to_K, hχ]
  norm_num

/-- The connected correlator
`G_N(X,Y) = ⟨X_{a+1} Y_{b+1}⟩ - ⟨X_{a+1}⟩⟨Y_{b+1}⟩` in the normalized vector `φ_N`, with
`X` placed on the window of sites `a+1, …, a+L` and `Y` on the window of sites
`b+1, …, b+L`, windows that do not wrap around the ring. With `a = 0` and `b = s - 1` this
is `G_N(X,Y;s)` of the chapter display `eq:ldp_connected_correlator`, the quantity bounded in
arXiv:2307.01696, Supplemental Material, Lemma 2, eq. (auxform2). -/
noncomputable def mpvConnectedCorrelator (A : MPSTensor d D) (N : ℕ) {L : ℕ} (a b : ℕ)
    (X Y : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) (ha : a + L ≤ N := by omega)
    (hb : b + L ≤ N := by omega) : ℂ :=
  mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a ha) X *
      ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow b hb) Y) -
    mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow a ha) X) *
      mpvExpectation A N (ManyBody.placeAlong (X := fun _ ↦ Fin d) (ManyBody.chainWindow b hb) Y)

end MPSTensor
