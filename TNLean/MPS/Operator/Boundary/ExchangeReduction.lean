/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleBialgebra

/-!
# Solvable tensor equations and their minimal bialgebra

Wang, arXiv:2409.17215, Theorem 1 and note [84], asks whether every
solution of (1) comes from (2). The answer for the physical crossing
follows from the two endpoint conditions. Read all words of the first
family on the left. The exchange identity makes each operator in the
second family act on these readings by right multiplication by a
stacked letter. Thus the simultaneous bialgebra has dimension at most
that of any solution. At equality the readings give a change of basis
on the original auxiliary space.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor.Rectangle

open Unital

variable {d D : ℕ} (M : MPOTensor d D) (E : Type) [AddCommGroup E] [Module ℂ E]

/-- The local exchange equation with both endpoints, written with the
index order of Wang (A17)–(A19). -/
structure Exchange where
  /-- Append one site on the right. -/
  V : Fin d → Fin d → End ℂ E
  /-- Read the last layer. -/
  R : Fin D → Fin D → End ℂ E
  /-- Empty site word. -/
  r : E
  /-- Empty stack reading. -/
  l : Dual ℂ E
  exchange : ∀ a b i j x, R a b (V i j x) =
    ∑ k, ∑ c, M (k, j) c b • V i k (R a c x)
  left : ∀ i j x, l (V i j x) = (if i = j then 1 else 0) * l x
  right : ∀ a b, R a b r = if a = b then r else 0
  pairing : l r = 1

namespace Exchange

variable {M E} (s : Exchange M E)

/-- Append the last bond index of a stack. -/
def appendIndex (D n : ℕ) : Fin (D ^ n) × Fin D ≃ Fin (D ^ (n + 1)) := finProdFinEquiv

/-- A scalar reading for a specified stack entry. -/
def component : (n : ℕ) → Fin (D ^ n) → Fin (D ^ n) → Dual ℂ E
  | 0, _, _ => s.l
  | n + 1, i, j =>
    let a := (appendIndex D n).symm i
    let b := (appendIndex D n).symm j
    (component n a.1 b.1).comp (s.R a.2 b.2)

/-- The complete list of open readings of an auxiliary vector. -/
def readings : E →ₗ[ℂ] Levels D where
  toFun x n := Matrix.of fun a b ↦ s.component n a b x
  map_add' x y := by ext n a b; exact map_add (s.component n a b) x y
  map_smul' r x := by ext n a b; exact map_smul (s.component n a b) r x

theorem readings_zero (x : E) (a b : Fin (D ^ 0)) : s.readings x 0 a b = s.l x := rfl

theorem readings_succ (x : E) (n : ℕ) (a b : Fin (D ^ n)) (c e : Fin D) :
    s.readings x (n + 1) (appendIndex D n (a, c)) (appendIndex D n (b, e)) =
      s.readings (s.R c e x) n a b := by
  simp only [readings, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, component,
    Equiv.symm_apply_apply, LinearMap.comp_apply]

theorem readings_right : s.readings s.r = 1 := by
  funext n
  ext a b
  change s.readings s.r n a b = (1 : Matrix _ _ ℂ) a b
  induction n with
  | zero =>
    rw [readings_zero, s.pairing, Matrix.one_apply,
      ite_eq_left (show a = b from Subsingleton.elim (α := Fin 1) a b)]
  | succ n ih =>
    obtain ⟨⟨a, c⟩, rfl⟩ := (appendIndex D n).surjective a
    obtain ⟨⟨b, e⟩, rfl⟩ := (appendIndex D n).surjective b
    rw [readings_succ, s.right]
    by_cases h : c = e
    · simp [h, ih, Matrix.one_apply]
    · simp [h]

private theorem letter_succ (i j : Fin d) (n : ℕ) (a b : Fin (D ^ n)) (c e : Fin D) :
    stackedTensor M (n + 1) (i, j) (appendIndex D n (a, c)) (appendIndex D n (b, e)) =
      ∑ k, stackedTensor M n (i, k) a b * M (k, j) c e := by
  change mulTensor (stackedTensor M n) M (i, j)
    (finProdFinEquiv (a, c)) (finProdFinEquiv (b, e)) = _
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]

theorem readings_site (i j : Fin d) (x : E) :
    s.readings (s.V i j x) = s.readings x * (letter M i j).val := by
  funext n
  rw [Pi.mul_apply, letter_apply]
  ext a b
  induction n generalizing i j x with
  | zero =>
    have h (A B : Matrix (Fin 1) (Fin 1) ℂ) (u v : Fin 1) :
        (A * B) u v = A u 0 * B 0 v := by rw [Matrix.mul_apply, Fin.sum_univ_one]
    rw [readings_zero, s.left]
    refine Eq.trans ?_ (h _ _ a b).symm
    change _ = s.l x * idTensor d (i, j) 0 b
    have hid (v : Fin 1) : (if i = j then 1 else 0) * s.l x = s.l x * idTensor d (i, j) 0 v := by
      rw [Subsingleton.elim v 0]
      by_cases he : i = j <;> simp [idTensor, he]
    exact hid b
  | succ n ih =>
    obtain ⟨⟨a, c⟩, rfl⟩ := (appendIndex D n).surjective a
    obtain ⟨⟨b, e⟩, rfl⟩ := (appendIndex D n).surjective b
    rw [readings_succ, s.exchange, Matrix.mul_apply,
      ← (appendIndex D n).sum_comp, Fintype.sum_prod_type]
    simp only [map_sum, map_smul, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, ih, Matrix.mul_apply, readings_succ, letter_succ, Finset.mul_sum,
      Finset.sum_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    ac_rfl

private theorem readings_mul_word (x : E) (i : ℕ) (σ τ : Fin i → Fin d) :
    s.readings x * Unital.row M i σ τ ∈ LinearMap.range s.readings := by
  induction i generalizing x with
  | zero =>
    rw [row_zero, mul_one]
    exact ⟨x, rfl⟩
  | succ i ih =>
    have he := ih (s.V (σ 0) (τ 0) x) (fun k ↦ σ k.succ) (fun k ↦ τ k.succ)
    rw [readings_site, mul_assoc] at he
    have hr : (letter M (σ 0) (τ 0)).val *
        Unital.row M i (fun k ↦ σ k.succ) (fun k ↦ τ k.succ) = Unital.row M (i + 1) σ τ := by
      funext n
      rw [Pi.mul_apply, letter_apply]
      simp only [Unital.row, List.ofFn_succ, evalWord_cons]
    rwa [hr] at he

/-- Every open row occurs as the complete readings of an auxiliary vector. -/
theorem model_le_range : (model M).toSubmodule ≤ LinearMap.range s.readings := by
  apply span_le.mpr
  rintro _ ⟨⟨i, σ, τ⟩, rfl⟩
  simpa only [readings_right, one_mul] using! s.readings_mul_word s.r i σ τ

private theorem exists_section :
    ∃ u : model M →ₗ[ℂ] E, Function.Injective u ∧ ∀ a, s.readings (u a) = a.val := by
  obtain ⟨i, hi⟩ := s.readings.rangeRestrict.exists_rightInverse_of_surjective
    s.readings.range_rangeRestrict
  let u := i ∘ₗ Submodule.inclusion s.model_le_range
  have hu (a : model M) : s.readings (u a) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hi (Submodule.inclusion s.model_le_range a))
  refine ⟨u, ?_, hu⟩
  intro a b h
  exact Subtype.ext (by rw [← hu, ← hu, h])

include s in
/-- Every finite solution of Wang (1) gives a finite-dimensional
bialgebra realization of its physical gate of at most the same dimension. -/
theorem finite_model [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (model M) ∧ finrank ℂ (model M) ≤ finrank ℂ E := by
  obtain ⟨u, hu, _⟩ := s.exists_section
  exact ⟨FiniteDimensional.of_injective u hu, LinearMap.finrank_le_finrank_of_injective hu⟩

/-- At the minimum the full readings identify the original vector space
with the word bialgebra. -/
theorem exists_equiv [FiniteDimensional ℂ E] (h : finrank ℂ (model M) = finrank ℂ E) :
    ∃ q : E ≃ₗ[ℂ] model M, ∀ x, (q x).val = s.readings x := by
  obtain ⟨u, hu, he⟩ := s.exists_section
  let : FiniteDimensional ℂ (model M) := s.finite_model.1
  let e := LinearEquiv.ofBijective u
    ⟨hu, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hu⟩
  refine ⟨e.symm, fun x ↦ ?_⟩
  rw [← he]
  exact congrArg s.readings (e.apply_symm_apply x)

variable (M)

/-- A matrix entry of the one-layer representation. -/
def entryForm (a b : Fin D) : Dual ℂ (model M) where
  toFun x := readout M x a b
  map_add' x y := by rw [map_add, Matrix.add_apply]
  map_smul' c x := by rw [map_smul, Matrix.smul_apply]; rfl

/-- The layer map of Wang (2), obtained by evaluating the second
leg of the reconstructed coproduct. -/
def layer (a b : Fin D) : End ℂ (model M) :=
  (TensorProduct.rid ℂ _).toLinearMap ∘ₗ
    (entryForm M a b).lTensor _ ∘ₗ Coalgebra.comul

private theorem entryForm_word (a b : Fin D) (i : ℕ) (σ τ : Fin i → Fin d) :
    entryForm M a b (word M i σ τ) = evalWord M (List.ofFn σ) (List.ofFn τ) a b := by
  simpa only [empty_stack, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] using! stack_entry_succ M i 0 σ τ 0 0 a b

theorem layer_apply (c e : Fin D) (x : model M) (n : ℕ) (a b : Fin (D ^ n)) :
    (layer M c e x).val n a b =
      x.val (n + 1) (appendIndex D n (a, c)) (appendIndex D n (b, e)) := by
  let f (j : ℕ) (u v : Fin (D ^ j)) : Dual ℂ (model M) :=
    coord M ⟨j, u, v⟩
  suffices h : f n a b ∘ₗ layer M c e =
      f (n + 1) (appendIndex D n (a, c)) (appendIndex D n (b, e)) from
    LinearMap.congr_fun h x
  apply LinearMap.ext_on_range (word_span M)
  rintro ⟨i, σ, τ⟩
  change f n a b (layer M c e (word M i σ τ)) = _
  simp only [layer, LinearMap.comp_apply, comul_word, map_sum, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, entryForm_word, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun ρ _ ↦ mul_comm _ _)]
  exact (stack_entry_succ M i n σ τ a b c e).symm

theorem layer_letter (a b : Fin D) (i j : Fin d) (x : model M) :
    layer M a b (x * letter M i j) =
      ∑ k, ∑ c, M (k, j) c b • (layer M a c x * letter M i k) := by
  simp only [layer, LinearMap.comp_apply, Bialgebra.comul_mul, comul_letter]
  induction Coalgebra.comul (R := ℂ) x using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [add_mul, map_add, hu, hv, smul_add, Finset.sum_add_distrib]
  | tmul u v =>
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
      entryForm, LinearMap.coe_mk, AddHom.coe_mk, map_mul, readout_letter, Matrix.mul_apply,
      Finset.sum_smul, smul_mul_assoc, smul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]

/-- The solution of (1) furnished by the simultaneous bialgebra via (2). -/
def regular : Exchange M (model M) where
  V i j := LinearMap.mulRight ℂ (letter M i j)
  R := layer M
  r := 1
  l := Coalgebra.counit
  exchange := layer_letter M
  left i j x := by
    change Coalgebra.counit (R := ℂ) (x * letter M i j) = _
    rw [Bialgebra.counit_mul, counit_letter, mul_comm]
  right a b := by
    simp [layer, Bialgebra.comul_one, Algebra.TensorProduct.one_def, entryForm, Matrix.one_apply,
      ite_smul]
  pairing := Bialgebra.counit_one

variable {M}

/-- The converse to Wang's Theorem 1 for the crossing, with a dimension
bound. The auxiliary solution may change. -/
theorem exists_exchange_iff (k : ℕ) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V),
      Nonempty (Exchange M V) ∧ finrank ℂ V ≤ k) ↔
    FiniteDimensional ℂ (model M) ∧ finrank ℂ (model M) ≤ k := by
  constructor
  · rintro ⟨V, hV, hM, hF, ⟨t⟩, h⟩
    exact ⟨t.finite_model.1, t.finite_model.2.trans h⟩
  · rintro ⟨h, hk⟩
    exact ⟨model M, inferInstance, inferInstance, h, ⟨regular M⟩, hk⟩

/-- At the minimum all the original operators and both endpoints are
carried to Wang (2) by the same linear equivalence. -/
theorem regular_of_minimal [FiniteDimensional ℂ E] (h : finrank ℂ (model M) = finrank ℂ E) :
    ∃ q : E ≃ₗ[ℂ] model M, q s.r = 1 ∧ (∀ x, s.l x = Coalgebra.counit (R := ℂ) (q x)) ∧
      (∀ i j x, q (s.V i j x) = q x * letter M i j) ∧
      (∀ a b x, q (s.R a b x) = layer M a b (q x)) := by
  obtain ⟨q, hq⟩ := s.exists_equiv h
  refine ⟨q, Subtype.ext ((hq s.r).trans s.readings_right), ?_, ?_, ?_⟩
  · intro x
    change s.l x = (q x).val 0 0 0
    rw [hq, readings_zero]
  · intro i j x
    apply Subtype.ext
    change (q _).val = (q x).val * _
    rw [hq, hq, readings_site]
  · intro a b x
    apply Subtype.ext
    ext n c e
    rw [layer_apply, hq, hq, readings_succ]

/-! ### The obstruction to retaining an arbitrary auxiliary solution -/

/-- A cyclic two-dimensional solution of (1) with scalar gate one. -/
def jordan : Exchange (idTensor 1) (ℂ × ℂ) where
  V _ _ := LinearMap.prod (LinearMap.fst ℂ ℂ ℂ)
    (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
  R _ _ := LinearMap.id
  r := (1, 0)
  l := LinearMap.fst ℂ ℂ ℂ
  exchange a b i j x := by
    simp [idTensor, Subsingleton.elim j 0, Subsingleton.elim b 0]
  left i j x := by rw [ite_eq_left (Subsingleton.elim i j), one_mul]; rfl
  right a b := by rw [ite_eq_left (Subsingleton.elim a b)]; rfl
  pairing := rfl

/-- Counterexample to the literal auxiliary-space converse in note [84]
of Wang. Even the unit, the right multiplication and the corepresentation
identity in (2) are incompatible for this solution. -/
theorem jordan_not_regular {A : Type} [Ring A] [Bialgebra ℂ A]
    (q : (ℂ × ℂ) ≃ₗ[ℂ] A) (v : A) (hunit : q jordan.r = 1)
    (hmul : ∀ x, q (jordan.V 0 0 x) = q x * v)
    (hv : Coalgebra.comul (R := ℂ) v = v ⊗ₜ[ℂ] v) : False := by
  let f := LinearMap.snd ℂ ℂ ℂ ∘ₗ q.symm.toLinearMap
  let g := TensorProduct.dualDistrib ℂ A A (f ⊗ₜ[ℂ] f) ∘ₗ Coalgebra.comul (R := ℂ) ∘ₗ
    q.toLinearMap
  let V := jordan.V 0 0
  let r := jordan.r
  have h1 : q (V r) = v := by rw [hmul, hunit, one_mul]
  have h2 : q (V (V r)) = v * v := by rw [hmul, h1]
  have read (x : ℂ × ℂ) (hx : Coalgebra.comul (R := ℂ) (q x) = q x ⊗ₜ[ℂ] q x) :
      g x = x.2 * x.2 := by
    simp only [g, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx,
      TensorProduct.dualDistrib_apply, q.symm_apply_apply, LinearMap.snd_apply]
  have h0 := read r (by rw [hunit, Bialgebra.comul_one, Algebra.TensorProduct.one_def])
  have h3 := read (V r) (by rw [h1, hv])
  have h4 := read (V (V r)) (by rw [h2, Bialgebra.comul_mul, hv,
    Algebra.TensorProduct.tmul_mul_tmul])
  have hr : V (V r) = V r + V r - r := by ext <;> simp [V, r, jordan]
  rw [hr, map_sub, map_add, h0, h3] at h4
  norm_num [r, V, jordan] at h4

end Exchange

end MPOTensor.Rectangle
