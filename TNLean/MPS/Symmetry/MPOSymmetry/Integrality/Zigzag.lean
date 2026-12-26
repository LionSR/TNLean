/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Tightness
import QICLean.Kraus.Transfer

/-!
# The zigzag identity of an operator string

Let `A` be an operator tensor with bounded open operators, and let `X, Y > 0` be fixed points,
`∑_p A^p X (A^p)† = d X` and `∑_p (A^p)† Y A^p = d Y`. If the strings of `A A†` and `A† A` are
tight, `A⁽ⁿ⁾ X A⁽ⁿ⁾†` is localized at the left end of the chain and `A⁽ⁿ⁾† Y A⁽ⁿ⁾` at the right
end. The operator `Z⁽ⁿ⁾ = A⁽ⁿ⁾ X A⁽ⁿ⁾† Y A⁽ⁿ⁾` can therefore be opened at either end:
`Z^u A^v = A^u Z^v` for long words `u, v`. For an irreducible tensor, Schur's lemma gives a scalar
`κ` with

`A⁽ⁿ⁾ X A⁽ⁿ⁾† Y A⁽ⁿ⁾ = κ A⁽ⁿ⁾` for all large `n`.

This is the zigzag identity. Then `κ⁻¹ A⁽ⁿ⁾ X A⁽ⁿ⁾† Y` is an idempotent onto the image of `A⁽ⁿ⁾`,
and its trace is the rank: `κ rank A⁽ⁿ⁾ = d ^ n tr (X Y)`, so that `κ ρ(A) = tr (X Y)`.

## Main definitions

* `MPOTensor.IsZigzag`.

## Main results

* `MPOTensor.exists_isZigzag`: the zigzag identity of an irreducible tensor.
* `MPOTensor.IsZigzag.mul_rankDensity`: `κ ρ(A) = tr (X Y)`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker

namespace MPOTensor

variable {d D : ℕ}

/-! ### The operators at the right end -/

/-- `A⁽ⁿ⁾† (Y ⊗ 1) A⁽ⁿ⁾`. -/
noncomputable def openCogram (A : MPOTensor d D) (Y : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    Matrix (Fin D × (Fin n → Fin d)) (Fin D × (Fin n → Fin d)) ℂ :=
  (openOp A n)ᴴ * (Y ⊗ₖ 1) * openOp A n

/-- **Localization at the right end.** The operator `A⁽ⁿ⁾† (Y ⊗ 1) A⁽ⁿ⁾` acts on the bond and on a
fixed number of sites at the right end. -/
def IsRightLocalized (A : MPOTensor d D) (Y : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ k, ∀ n m, k ≤ m →
    (openCogram A Y (n + m)).submatrix (joinSites (Fin D) d n m) (joinSites (Fin D) d n m) =
      ampliate (bondSnd _ _ _) (openCogram A Y m)

/-- The tensor with letters `(A^{ji})†`; its operators are the adjoints of those of `A` on the
reflected chain. -/
def daggerTensor (A : MPOTensor d D) : MPOTensor d D := bondTranspose (physicalAdjointTensor A)

/-- Reflection of the sites. -/
def reflectSites (D d n : ℕ) : Fin D × (Fin n → Fin d) ≃ Fin D × (Fin n → Fin d) :=
  Equiv.prodCongrRight fun _ => Fin.revPerm.arrowCongr (Equiv.refl _)

theorem ofFn_comp_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn fun k => f (Fin.rev k)) = (List.ofFn f).reverse := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp [Fin.val_rev]
  lia

theorem openOp_daggerTensor (A : MPOTensor d D) (n : ℕ) : openOp (daggerTensor A) n =
    (openOp A n)ᴴ.submatrix (reflectSites D d n) (reflectSites D d n) := by
  ext ⟨a, σ⟩ ⟨b, τ⟩
  change Kraus.evalWord (bondTranspose (physicalAdjointTensor A)) (List.ofFn fun k => (σ k, τ k))
    a b = star (Kraus.evalWord A (List.ofFn fun k => (τ (Fin.rev k), σ (Fin.rev k))) b a)
  rw [evalWord_bondTranspose, ← ofFn_comp_rev fun k => (σ k, τ k), kraus_evalWord_ofFn_pair,
    kraus_evalWord_ofFn_pair, evalWord_physicalAdjointTensor A _ _ (by simp)]
  rfl

theorem openGram_daggerTensor (A : MPOTensor d D) (Y : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    openGram (daggerTensor A) Y n =
      (openCogram A Y n).submatrix (reflectSites D d n) (reflectSites D d n) := by
  have h : (Y ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) =
      (Y ⊗ₖ 1).submatrix (reflectSites D d n) (reflectSites D d n) := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    simp [reflectSites, Matrix.one_apply]
  conv_lhs => rw [openGram, openOp_daggerTensor, h]
  rw [openCogram, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_conjTranspose, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

open scoped Matrix.Norms.L2Operator in
theorem norm_openOp_daggerTensor (A : MPOTensor d D) (n : ℕ) :
    ‖openOp (daggerTensor A) n‖ ≤ ‖openOp A n‖ := by
  rw [openOp_daggerTensor, ← Matrix.l2_opNorm_conjTranspose (openOp A n)]
  exact Matrix.l2_opNorm_submatrix_le_of_injective _ (Equiv.injective _) (Equiv.injective _)

theorem sum_daggerTensor_mul_mul (A : MPOTensor d D) (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∑ p, daggerTensor A p * Y * (daggerTensor A p)ᴴ = ∑ p, (A p)ᴴ * Y * A p := by
  rw [← (Equiv.prodComm (Fin d) (Fin d)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : daggerTensor A (Equiv.prodComm (Fin d) (Fin d) p) = (A p)ᴴ := rfl
  rw [h, Matrix.conjTranspose_conjTranspose]

/-- The entries of `A⁽ⁿ⁾† (Y ⊗ 1) A⁽ⁿ⁾` in terms of words, read from the right end. -/
theorem openCogram_eq_wordMap (A : MPOTensor d D) (Y : Matrix (Fin D) (Fin D) ℂ) {n : ℕ}
    (a b : Fin D) (σ τ : Fin n → Fin d) : openCogram A Y n (a, σ) (b, τ) =
      wordMap (gramEnd (daggerTensor A)) (List.ofFn fun k => (σ k, τ k)).reverse Y a b := by
  rw [← ofFn_comp_rev fun k => (σ k, τ k), ← openGram_eq_wordMap (daggerTensor A) Y a b
    (fun k => σ (Fin.rev k)) (fun k => τ (Fin.rev k)), openGram_daggerTensor,
    Matrix.submatrix_apply]
  congr 2 <;> · ext; simp [Equiv.arrowCongr]

/-- The right end of the string of `A` is the left end of the string of the reflected adjoint. -/
theorem IsLeftLocalized.isRightLocalized {A : MPOTensor d D} {Y : Matrix (Fin D) (Fin D) ℂ}
    (h : IsLeftLocalized (daggerTensor A) Y) : IsRightLocalized A Y := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun n m hm => ?_⟩
  ext ⟨a, σ, σ'⟩ ⟨b, τ, τ'⟩
  change openCogram A Y (n + m) (a, Fin.append σ σ') (b, Fin.append τ τ') = _
  rw [openCogram_eq_wordMap, ofFn_append_pair, List.reverse_append, hk _ _ (by simpa using hm),
    ampliate_apply]
  simp only [bondSnd, Equiv.coe_fn_mk, openCogram_eq_wordMap]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h0 => h (funext fun l =>
      h0 _ (List.mem_reverse.2 (List.mem_ofFn.2 ⟨l, rfl⟩)))]
    rfl

/-! ### Schur's lemma for two-sided strings -/

/-- If `f_i A_j = A_i f_j` for all `i, j` and the matrices `A_i` span, then `f = κ A`. -/
theorem exists_forall_eq_smul_of_mul_eq_mul {ι : Type*} {A f : ι → Matrix (Fin D) (Fin D) ℂ}
    (h : ∀ i j, f i * A j = A i * f j) (hA : Submodule.span ℂ (Set.range A) = ⊤) :
    ∃ κ : ℂ, ∀ i, f i = κ • A i := by
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (x := (1 : Matrix _ _ ℂ))).1
    (hA ▸ Submodule.mem_top)
  set Q : Matrix (Fin D) (Fin D) ℂ := c.sum fun j r => r • f j
  have h1 : ∀ i, f i = A i * Q := fun i => by
    conv_lhs => rw [← Matrix.mul_one (f i), ← hc]
    simp only [Q, Finsupp.sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.mul_smul, h]
  have h2 : ∀ i, f i = Q * A i := fun i => by
    conv_lhs => rw [← Matrix.one_mul (f i), ← hc]
    simp only [Q, Finsupp.sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_mul, Matrix.smul_mul, h]
  have hcomm : ∀ M : Matrix (Fin D) (Fin D) ℂ, Commute M Q := fun M => by
    have hM : M ∈ Submodule.span ℂ (Set.range A) := hA ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact (h1 i).symm.trans (h2 i)
    | zero => exact Commute.zero_left _
    | add _ _ _ _ hx hy => exact hx.add_left hy
    | smul r _ _ hx => exact hx.smul_left r
  obtain ⟨κ, hκ⟩ := Matrix.mem_range_scalar_of_commute_single fun i j _ => hcomm _
  refine ⟨κ, fun i => ?_⟩
  rw [h1, ← hκ, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
    Matrix.mul_one]

/-- The long words of an admissible tensor span the full matrix algebra. -/
theorem span_evalWord_eq_top {α : Type*} {A : MPTensor α (Fin D)} (hA : A.IsAdmissible) (k : ℕ) :
    Submodule.span ℂ (Set.range fun w : {w : List α // k ≤ w.length} =>
      Kraus.evalWord A w.val) = ⊤ := by
  have := hA.isSimpleModule
  set J := Submodule.span ℂ (Set.range fun w : {w : List α // k ≤ w.length} =>
    Kraus.evalWord A w.val)
  have hJ : ∀ Y Z M, M ∈ J → Y * M * Z ∈ J := by
    have hl : ∀ Y M, M ∈ J → Y * M ∈ J := fun Y M hM => by
      obtain ⟨b, rfl⟩ := exists_wordEval_eq_of_isSimpleModule A Y
      induction b using MonoidAlgebra.induction_on with
      | of m =>
        rw [show A.wordEval (MonoidAlgebra.of ℂ _ m) = Kraus.evalWord A m.toList from
          wordEval_ofWord A _]
        induction hM using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨w, rfl⟩ := hx
          exact Submodule.subset_span ⟨⟨m.toList ++ w.val, by
            rw [List.length_append]; exact w.property.trans (Nat.le_add_left _ _)⟩,
            Kraus.evalWord_append _ _ _⟩
        | zero => rw [Matrix.mul_zero]; exact J.zero_mem
        | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact J.add_mem hx hy
        | smul r _ _ hx => rw [Matrix.mul_smul]; exact J.smul_mem r hx
      | add x y hx hy => rw [map_add, Matrix.add_mul]; exact J.add_mem hx hy
      | smul r x hx => rw [map_smul, Matrix.smul_mul]; exact J.smul_mem r hx
    have hr : ∀ Z M, M ∈ J → M * Z ∈ J := fun Z M hM => by
      obtain ⟨b, rfl⟩ := exists_wordEval_eq_of_isSimpleModule A Z
      induction b using MonoidAlgebra.induction_on with
      | of m =>
        rw [show A.wordEval (MonoidAlgebra.of ℂ _ m) = Kraus.evalWord A m.toList from
          wordEval_ofWord A _]
        induction hM using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨w, rfl⟩ := hx
          exact Submodule.subset_span ⟨⟨w.val ++ m.toList, by
            rw [List.length_append]; exact w.property.trans (Nat.le_add_right _ _)⟩,
            Kraus.evalWord_append _ _ _⟩
        | zero => rw [Matrix.zero_mul]; exact J.zero_mem
        | add _ _ _ _ hx hy => rw [Matrix.add_mul]; exact J.add_mem hx hy
        | smul r _ _ hx => rw [Matrix.smul_mul]; exact J.smul_mem r hx
      | add x y hx hy => rw [map_add, Matrix.mul_add]; exact J.add_mem hx hy
      | smul r x hx => rw [map_smul, Matrix.mul_smul]; exact J.smul_mem r hx
    exact fun Y Z M hM => hr Z _ (hl Y M hM)
  obtain ⟨w, hw, hne⟩ := exists_length_eq_and_evalWord_ne_zero hA k
  obtain ⟨i, j, hij⟩ : ∃ i j, Kraus.evalWord A w i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  have h := J.smul_mem (M a b * (Kraus.evalWord A w i j)⁻¹)
    (hJ (Matrix.single a i 1) (Matrix.single j b 1) _ (Submodule.subset_span ⟨⟨w, hw.ge⟩, rfl⟩))
  rw [Matrix.single_mul_mul_single, Matrix.smul_single] at h
  simpa [hij] using h

/-! ### The zigzag identity -/

/-- **The zigzag identity** `A⁽ⁿ⁾ X A⁽ⁿ⁾† Y A⁽ⁿ⁾ = κ A⁽ⁿ⁾` for all large `n`. -/
def IsZigzag (A : MPOTensor d D) (X Y : Matrix (Fin D) (Fin D) ℂ) (κ : ℂ) : Prop :=
  ∃ k, ∀ n, k ≤ n → openGram A X n * (Y ⊗ₖ 1) * openOp A n = κ • openOp A n

theorem ampliate_bondFst_kronecker_one (Y : Matrix (Fin D) (Fin D) ℂ) (n m : ℕ) :
    ((Y ⊗ₖ (1 : Matrix (Fin (n + m) → Fin d) (Fin (n + m) → Fin d) ℂ)).submatrix
      (joinSites (Fin D) d n m) (joinSites (Fin D) d n m)) =
        ampliate (bondFst (Fin D) (Fin n → Fin d) (Fin m → Fin d)) (Y ⊗ₖ 1) := by
  ext ⟨a, σ, σ'⟩ ⟨b, τ, τ'⟩
  have h : Fin.append σ σ' = Fin.append τ τ' ↔ σ = τ ∧ σ' = τ' :=
    (Fin.appendEquiv n m).injective.eq_iff (a := (σ, σ')) (b := (τ, τ')) |>.trans Prod.ext_iff
  change Y a b * (1 : Matrix _ _ ℂ) (Fin.append σ σ') (Fin.append τ τ') = _
  simp only [ampliate_apply, bondFst, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, h]
  by_cases h1 : σ = τ <;> by_cases h2 : σ' = τ' <;> simp [h1, h2]

theorem ampliate_bondSnd_kronecker_one (Y : Matrix (Fin D) (Fin D) ℂ) (n m : ℕ) :
    ((Y ⊗ₖ (1 : Matrix (Fin (n + m) → Fin d) (Fin (n + m) → Fin d) ℂ)).submatrix
      (joinSites (Fin D) d n m) (joinSites (Fin D) d n m)) =
        ampliate (bondSnd (Fin D) (Fin n → Fin d) (Fin m → Fin d)) (Y ⊗ₖ 1) := by
  rw [ampliate_bondFst_kronecker_one]
  ext ⟨a, σ, σ'⟩ ⟨b, τ, τ'⟩
  simp only [ampliate_apply, bondFst, bondSnd, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : σ = τ <;> by_cases h2 : σ' = τ' <;> simp [h1, h2]

theorem openGram_mul_eq (A : MPOTensor d D) (X Y : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    openGram A X n * (Y ⊗ₖ 1) * openOp A n = openOp A n * (X ⊗ₖ 1) * openCogram A Y n := by
  simp only [openGram, openCogram, Matrix.mul_assoc]

/-- **The zigzag identity of an irreducible tensor.** -/
theorem exists_isZigzag {A : MPOTensor d D} (hA : A.IsAdmissible)
    {X Y : Matrix (Fin D) (Fin D) ℂ}
    (hX : IsLeftLocalized A X) (hY : IsRightLocalized A Y) : ∃ κ, IsZigzag A X Y κ := by
  obtain ⟨k₁, h₁⟩ := hX.exists_forall_openGram_add
  obtain ⟨k₂, h₂⟩ := hY
  let k := max k₁ k₂
  let Z : ∀ n, Matrix (Fin D × (Fin n → Fin d)) (Fin D × (Fin n → Fin d)) ℂ := fun n =>
    openGram A X n * (Y ⊗ₖ 1) * openOp A n
  have hZ : ∀ n, Z n = openOp A n * (X ⊗ₖ 1) * openCogram A Y n := openGram_mul_eq A X Y
  -- the operator can be opened at either end
  have hopen : ∀ n m, k ≤ n → k ≤ m →
      ampliate (bondFst (Fin D) (Fin n → Fin d) (Fin m → Fin d)) (Z n) *
          ampliate (bondSnd _ _ _) (openOp A m) =
        ampliate (bondFst _ _ _) (openOp A n) * ampliate (bondSnd _ _ _) (Z m) := by
    intro n m hn hm
    have hl : (Z (n + m)).submatrix (joinSites (Fin D) d n m) (joinSites (Fin D) d n m) =
        ampliate (bondFst (Fin D) (Fin n → Fin d) (Fin m → Fin d)) (Z n) *
          ampliate (bondSnd _ _ _) (openOp A m) := by
      simp only [Z]
      rw [← Matrix.submatrix_mul_equiv _ _ _ (joinSites (Fin D) d n m),
        ← Matrix.submatrix_mul_equiv _ _ _ (joinSites (Fin D) d n m), openOp_add,
        h₁ n m ((le_max_left _ _).trans hn), ampliate_bondFst_kronecker_one, ← Matrix.mul_assoc,
        ← ampliate_mul, ← ampliate_mul]
    have hr : (Z (n + m)).submatrix (joinSites (Fin D) d n m) (joinSites (Fin D) d n m) =
        ampliate (bondFst _ _ _) (openOp A n) * ampliate (bondSnd _ _ _) (Z m) := by
      rw [hZ, hZ, ← Matrix.submatrix_mul_equiv _ _ _ (joinSites (Fin D) d n m),
        ← Matrix.submatrix_mul_equiv _ _ _ (joinSites (Fin D) d n m), openOp_add,
        h₂ n m ((le_max_right _ _).trans hm), ampliate_bondSnd_kronecker_one, ampliate_mul,
        ampliate_mul]
      simp only [Matrix.mul_assoc]
    exact hl.symm.trans hr
  -- in terms of words
  let ι := (n : {n // k ≤ n}) × ((Fin n → Fin d) × (Fin n → Fin d))
  let W : ι → Matrix (Fin D) (Fin D) ℂ := fun i =>
    Matrix.of fun a b => openOp A i.1 (a, i.2.1) (b, i.2.2)
  let f : ι → Matrix (Fin D) (Fin D) ℂ := fun i => Matrix.of fun a b => Z i.1 (a, i.2.1) (b, i.2.2)
  have hspan : Submodule.span ℂ (Set.range W) = ⊤ := by
    refine top_le_iff.1 ((span_evalWord_eq_top hA k).symm.trans_le (Submodule.span_mono ?_))
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨⟨w.val.length, w.property⟩, fun l => (w.val.get l).1, fun l => (w.val.get l).2⟩, ?_⟩
    ext a b
    simp [W, openOp]
  obtain ⟨κ, hκ⟩ := exists_forall_eq_smul_of_mul_eq_mul (A := W) (f := f) (fun u v => by
    ext a b
    have h := congrFun₂ (hopen _ _ u.1.property v.1.property) (a, u.2.1, v.2.1) (b, u.2.2, v.2.2)
    rw [ampliate_bondFst_mul_ampliate_bondSnd_apply,
      ampliate_bondFst_mul_ampliate_bondSnd_apply] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact h) hspan
  refine ⟨κ, k, fun n hn => ?_⟩
  ext ⟨a, σ⟩ ⟨b, τ⟩
  exact congrFun₂ (hκ ⟨⟨n, hn⟩, σ, τ⟩) a b

theorem trace_openGram_mul (A : MPOTensor d D) {X Y : Matrix (Fin D) (Fin D) ℂ}
    (hX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) (n : ℕ) :
    (openGram A X n * (Y ⊗ₖ 1)).trace = (d : ℂ) ^ n * (X * Y).trace := by
  have hpow : ((Kraus.mapLM A) ^ n) X = (d : ℂ) ^ n • X := by
    have h1 : Kraus.mapLM A X = (d : ℂ) • X := hX
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h1, smul_smul, pow_succ]
  rw [Kraus.mapLM_pow_apply] at hpow
  have hr : (d : ℂ) ^ n * (X * Y).trace = ∑ w : Fin n → Fin d × Fin d,
      (Kraus.evalWord A (List.ofFn w) * X * (Kraus.evalWord A (List.ofFn w))ᴴ * Y).trace := by
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, hpow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hr, ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin d) fun _ => Fin d).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [openGram, openOp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin D)) (t := Finset.univ (α := Fin n → Fin d))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → Fin d))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → Fin d))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → Fin d))]
  rfl

/-- **The rank density from the zigzag identity**: `κ ρ(A) = tr (X Y)`. -/
theorem IsZigzag.mul_rankDensity [NeZero d] {A : MPOTensor d D}
    {X Y : Matrix (Fin D) (Fin D) ℂ} {κ : ℂ} (h : IsZigzag A X Y κ) (hκ : κ ≠ 0)
    (hX : ∑ p, A p * X * (A p)ᴴ = (d : ℂ) • X) :
    κ * rankDensity A = (X * Y).trace := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  obtain ⟨k, hk⟩ := h
  -- the rank is the trace of an idempotent with the same image
  have hrank : ∀ n, k ≤ n → κ * (openOp A n).rank = (d : ℂ) ^ n * (X * Y).trace := by
    intro n hn
    set e := κ⁻¹ • (openGram A X n * (Y ⊗ₖ 1))
    have he : e * openOp A n = openOp A n := by
      rw [Matrix.smul_mul, hk n hn, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    have hfac : e = openOp A n * (κ⁻¹ • ((X ⊗ₖ 1) * (openOp A n)ᴴ * (Y ⊗ₖ 1))) := by
      simp only [e, openGram, Matrix.mul_smul, Matrix.mul_assoc]
    have hidem : e * e = e := by
      conv_lhs => rw [hfac, ← Matrix.mul_assoc, ← hfac, he]
      exact hfac.symm
    have h1 : e.rank = (openOp A n).rank :=
      le_antisymm (hfac ▸ Matrix.rank_mul_le_left _ _) (by
        conv_lhs => rw [← he]
        exact Matrix.rank_mul_le_left _ _)
    have h2 : (openGram A X n * (Y ⊗ₖ 1)).trace = (d : ℂ) ^ n * (X * Y).trace :=
      trace_openGram_mul A hX n
    have h3 : e.trace = e.rank := by
      have hLin : IsIdempotentElem e.mulVecLin := by
        change e.mulVecLin.comp e.mulVecLin = e.mulVecLin
        rw [← Matrix.mulVecLin_mul, hidem]
      have htr := (LinearMap.IsIdempotentElem.isProj_range _ hLin).trace
      rwa [Matrix.trace_mulVecLin_eq, Matrix.finrank_range_mulVecLin] at htr
    rw [← h1, ← h3, Matrix.trace_smul, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  refine tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_openRank_div A) |>.const_mul κ) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  have := hrank n hn
  simp only [Function.comp_apply]
  push_cast
  rw [← mul_div_assoc, this, mul_div_cancel_left₀ _ (pow_ne_zero n hd)]

end MPOTensor
