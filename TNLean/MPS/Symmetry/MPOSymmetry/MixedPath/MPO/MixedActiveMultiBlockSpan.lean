/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Zipper.CompleteZipperFusionBlocked
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPO

/-!
# Multi-block spanning and obstruction for the active mixed endpoint MPO

Analyzes simultaneous spanning of a multi-block (`r > 1`) family of active mixed
endpoint MPOs `mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)`:

1. **Exact one-site dimension obstruction:** Whenever
   `D₀ ^ 2 * D₁ ^ 2 < ∑ a : Fin r, χ₀ a * χ₁ a` -- in particular for `r = 2`,
   `D₀ = D₁ = χ₀ = χ₁ = 1` -- simultaneous one-site spanning (`WordTupleSpanTop M 1`)
   is impossible, because only the `D₀ ^ 2 * D₁ ^ 2` physical letters in the
   `(inl, inr)` sector populate the off-diagonal corner of dimension
   `∑ a, χ₀ a * χ₁ a`.
2. **Normality from endpoint normality:** `isNormal_mixedEndpointMPO_of_isNormal`
   proves `Kraus.IsNormal (mixedEndpointMPO ...)` from `Kraus.IsNormal T₀`,
   `Kraus.IsNormal T₁`, positive endpoint dimensions/multiplicity, and
   biorthogonal action maps.
3. **Pairwise gauge-phase separation from a single endpoint:**
   `blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_left` (and `..._of_right`)
   derives `BlocksNotGaugePhaseEquiv` for the mixed family from endpoint
   normality and pairwise separation of either endpoint family alone, with zero
   cross-sector assumptions.
4. **Automatic finite-length simultaneous spanning:**
   `exists_positive_wordTupleSpanTop_mixedEndpointMPO` (and `..._of_left`)
   derives a common positive simultaneous word-spanning length `L > 0` with zero
   one-site simultaneous spanning or slice-span hypotheses.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5,
  `REsubmission.tex`, lines 1584--1692.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, lines 317--345.
-/

open scoped Matrix BigOperators

open MPTensor

noncomputable section

namespace MPSTensor.MPOSymmetry

/-! ### Exact dimension obstruction for one-site simultaneous spanning -/

section OneSiteObstruction

/-- Whenever the total off-diagonal bond dimension `∑ a, χ₀ a * χ₁ a` exceeds
the number `D₀ ^ 2 * D₁ ^ 2` of `(inl, inr)` physical letters, simultaneous
one-site spanning of `mixedEndpointMPO` is impossible (for any dependent
multiplicities `m : Fin r → ℕ`). -/
theorem not_wordTupleSpanTop_one_mixedEndpointMPO_of_lt {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hlt : D₀ ^ 2 * D₁ ^ 2 < ∑ a : Fin r, χ₀ a * χ₁ a) :
    ¬ MPSTensor.WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1 := by
  classical
  intro hSpan
  let M : ∀ a : Fin r, MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (χ₀ a + χ₁ a) :=
    fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
  let V := ∀ a : Fin r, Matrix (Fin (χ₀ a)) (Fin (χ₁ a)) ℂ
  let π : (∀ a : Fin r, Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) →ₗ[ℂ] V :=
    { toFun := fun X a α β ↦ X a (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inr β))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ (X) (a : Fin r) (α : Fin (χ₀ a)) (β : Fin (χ₁ a)) :
      π X a α β = X a (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inr β)) := rfl
  have hπ_surj : Function.Surjective π := fun Y ↦
    ⟨fun a ↦ (Matrix.fromBlocks (0 : Matrix (Fin (χ₀ a)) (Fin (χ₀ a)) ℂ) (Y a)
        (0 : Matrix (Fin (χ₁ a)) (Fin (χ₀ a)) ℂ) 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm,
      funext fun a ↦ Matrix.ext fun α β ↦ by simp [hπ]⟩
  let P := Fin D₀ × Fin D₁ × Fin D₀ × Fin D₁
  let g : P → V := fun ⟨r₀, s₁, k₀, l₁⟩ ↦
    π (fun a ↦ M a (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r₀, .inr s₁),
      mixedEndpointPhysicalEquiv D₀ D₁ (.inl k₀, .inr l₁)))
  have hspan_g : Submodule.span ℂ (Set.range g) = ⊤ := by
    have htop : Submodule.map π (Submodule.span ℂ (Set.range (MPSTensor.wordTuple M 1))) = ⊤ := by
      rw [hSpan, Submodule.map_top, LinearMap.range_eq_top.2 hπ_surj]
    rw [Submodule.map_span] at htop
    refine top_unique ?_
    rw [← htop, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨⟨r', s⟩, hr⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective (w 0).1
    obtain ⟨⟨k, l⟩, hk⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective (w 0).2
    have hw : π (MPSTensor.wordTuple M 1 w) =
        π (fun a ↦ M a (mixedEndpointPhysicalEquiv D₀ D₁ (r', s),
          mixedEndpointPhysicalEquiv D₀ D₁ (k, l))) := by
      funext a; ext α β
      simp [hπ, MPSTensor.wordTuple, List.ofFn_succ, hr, hk]
    rw [hw]
    have hz_mem {x : V} (hx : ∀ a α β, x a α β = 0) : x ∈ Submodule.span ℂ (Set.range g) := by
      rw [show x = 0 from funext fun a ↦ Matrix.ext fun α β ↦ hx a α β]
      exact Submodule.zero_mem _
    rcases r' with r₀ | r₁ <;> rcases s with s₀ | s₁ <;>
      rcases k with k₀ | k₁ <;> rcases l with l₀ | l₁
    all_goals first
      | exact Submodule.subset_span ⟨(r₀, s₁, k₀, l₁), rfl⟩
      | exact hz_mem fun a α β ↦ by simp [hπ, M, mixedEndpointMPOLetter]
  have hsurj : Function.Surjective (Fintype.linearCombination ℂ g) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan_g]
  have hle : Module.finrank ℂ V ≤ Module.finrank ℂ (P → ℂ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hfinV : Module.finrank ℂ V = ∑ a : Fin r, χ₀ a * χ₁ a := by
    simp [V, Module.finrank_pi_fintype, Module.finrank_matrix]
  have hfinP : Module.finrank ℂ (P → ℂ) = D₀ ^ 2 * D₁ ^ 2 := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ, P, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hfinV, hfinP] at hle
  omega

/-- Concrete two-block obstruction (`r = 2`, `D₀ = D₁ = 1`, `χ₀ = χ₁ = 1`, `m = 1`):
simultaneous one-site spanning of `mixedEndpointMPO` fails because `1 < 2`. -/
theorem not_wordTupleSpanTop_one_mixedEndpointMPO_two_blocks
    (T₀ : ∀ _ : Fin 2, MPOTensor (1 * 1) 1)
    (T₁ : ∀ _ : Fin 2, MPOTensor (1 * 1) 1)
    (VA₀ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin 1) (Fin (1 * 1)) ℂ)
    (VA₁ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin 1) (Fin (1 * 1)) ℂ)
    (WA₀ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin (1 * 1)) (Fin 1) ℂ)
    (WA₁ : ∀ _ : Fin 2, Fin 1 → Matrix (Fin (1 * 1)) (Fin 1) ℂ) :
    ¬ MPSTensor.WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1 :=
  not_wordTupleSpanTop_one_mixedEndpointMPO_of_lt T₀ T₁ VA₀ VA₁ WA₀ WA₁ (by decide)

end OneSiteObstruction

/-! ### Normality, pairwise inequivalence, and finite-length spanning -/

section NormalityAndSpan

private def blockLeft {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks M 0 0 0

private def blockRight {n m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 0 0 M

private theorem blockLeft_mul {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (blockLeft A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * blockLeft B =
      blockLeft (A * B) := by
  simp [blockLeft, Matrix.fromBlocks_multiply]

private theorem blockRight_mul {n m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    (blockRight A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) * blockRight B =
      blockRight (A * B) := by
  simp [blockRight, Matrix.fromBlocks_multiply]

private theorem cast_mpTensor_apply {α : Type*} {n m : ℕ} (h : n = m)
    (A : MPTensor α (Fin n)) (i : α) :
    cast (congr_arg (fun k ↦ MPTensor α (Fin k)) h) A i =
      (A i).submatrix (finCongr h).symm (finCongr h).symm := by
  subst h; rfl

private theorem blockLeft_mem_wordSpan_mixedEndpointMPO {D₀ D₁ χ₀ χ₁ m : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    {L : ℕ} (hL : 0 < L) {M : Matrix (Fin χ₀) (Fin χ₀) ℂ} (hM : M ∈ Kraus.wordSpan T₀ L) :
    (blockLeft (m := χ₁) M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∈
      Kraus.wordSpan (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) L := by
  classical
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  have h1 (p : Fin (D₀ * D₀) × Fin (D₀ * D₀)) :
      (blockLeft (m := χ₁) (T₀ p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∈
        Kraus.wordSpan T 1 := by
    obtain ⟨⟨r, s⟩, hr⟩ := finProdFinEquiv.surjective p.1
    obtain ⟨⟨k, l⟩, hk⟩ := finProdFinEquiv.surjective p.2
    have heq : (blockLeft (m := χ₁) (T₀ p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        T (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r, .inl s),
          mixedEndpointPhysicalEquiv D₀ D₁ (.inl k, .inl l)) := by
      ext a b
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      cases a <;> cases b <;> simp [T, blockLeft, mixedEndpointMPOLetter, hr, hk]
    rw [heq, Kraus.wordSpan_one]; exact Submodule.subset_span ⟨_, rfl⟩
  have hword : ∀ (n : ℕ) (w : Fin (n + 1) → Fin (D₀ * D₀) × Fin (D₀ * D₀)),
      (blockLeft (m := χ₁) (Kraus.evalWord T₀ (List.ofFn w))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm ∈ Kraus.wordSpan T (n + 1) := by
    intro n; induction n with
    | zero => intro w; simpa [List.ofFn_succ] using h1 (w 0)
    | succ n ih =>
      intro w
      have hprod :
          (blockLeft (m := χ₁) (T₀ (w 0))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
            (blockLeft (m := χ₁) (Kraus.evalWord T₀ (List.ofFn (w ∘ Fin.succ)))).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm =
            (blockLeft (m := χ₁) (Kraus.evalWord T₀ (List.ofFn w))).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm := by
        rw [Matrix.submatrix_mul_equiv, blockLeft_mul]
        simp [List.ofFn_succ, Function.comp_def]
      have hmem := Submodule.mul_mem_mul (h1 (w 0)) (ih (w ∘ Fin.succ))
      rw [← Kraus.wordSpan_add, show 1 + (n + 1) = n + 1 + 1 by omega] at hmem
      rwa [← hprod]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  induction hM using Submodule.span_induction with
  | mem _ hX => obtain ⟨w, rfl⟩ := hX; exact hword n w
  | zero => simp [blockLeft]
  | add A B _ _ hA hB =>
    have hadd : (blockLeft (m := χ₁) (A + B)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (blockLeft (m := χ₁) A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm +
          (blockLeft (m := χ₁) B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext u v; obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v; cases u <;> cases v <;> simp [blockLeft]
    rw [hadd]; exact (Kraus.wordSpan T (n + 1)).add_mem hA hB
  | smul c A _ hA =>
    have hsm : (blockLeft (m := χ₁) (c • A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        c • (blockLeft (m := χ₁) A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext u v; obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v; cases u <;> cases v <;> simp [blockLeft]
    rw [hsm]; exact (Kraus.wordSpan T (n + 1)).smul_mem c hA

private theorem blockRight_mem_wordSpan_mixedEndpointMPO {D₀ D₁ χ₀ χ₁ m : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    {L : ℕ} (hL : 0 < L) {M : Matrix (Fin χ₁) (Fin χ₁) ℂ} (hM : M ∈ Kraus.wordSpan T₁ L) :
    (blockRight (n := χ₀) M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∈
      Kraus.wordSpan (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) L := by
  classical
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  have h1 (p : Fin (D₁ * D₁) × Fin (D₁ * D₁)) :
      (blockRight (n := χ₀) (T₁ p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∈
        Kraus.wordSpan T 1 := by
    obtain ⟨⟨r, s⟩, hr⟩ := finProdFinEquiv.surjective p.1
    obtain ⟨⟨k, l⟩, hk⟩ := finProdFinEquiv.surjective p.2
    have heq : (blockRight (n := χ₀) (T₁ p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        T (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r, .inr s),
          mixedEndpointPhysicalEquiv D₀ D₁ (.inr k, .inr l)) := by
      ext a b
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      cases a <;> cases b <;> simp [T, blockRight, mixedEndpointMPOLetter, hr, hk]
    rw [heq, Kraus.wordSpan_one]; exact Submodule.subset_span ⟨_, rfl⟩
  have hword : ∀ (n : ℕ) (w : Fin (n + 1) → Fin (D₁ * D₁) × Fin (D₁ * D₁)),
      (blockRight (n := χ₀) (Kraus.evalWord T₁ (List.ofFn w))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm ∈ Kraus.wordSpan T (n + 1) := by
    intro n; induction n with
    | zero => intro w; simpa [List.ofFn_succ] using h1 (w 0)
    | succ n ih =>
      intro w
      have hprod :
          (blockRight (n := χ₀) (T₁ (w 0))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
            (blockRight (n := χ₀) (Kraus.evalWord T₁ (List.ofFn (w ∘ Fin.succ)))).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm =
            (blockRight (n := χ₀) (Kraus.evalWord T₁ (List.ofFn w))).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm := by
        rw [Matrix.submatrix_mul_equiv, blockRight_mul]
        simp [List.ofFn_succ, Function.comp_def]
      have hmem := Submodule.mul_mem_mul (h1 (w 0)) (ih (w ∘ Fin.succ))
      rw [← Kraus.wordSpan_add, show 1 + (n + 1) = n + 1 + 1 by omega] at hmem
      rwa [← hprod]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  induction hM using Submodule.span_induction with
  | mem _ hX => obtain ⟨w, rfl⟩ := hX; exact hword n w
  | zero => simp [blockRight]
  | add A B _ _ hA hB =>
    have hadd : (blockRight (n := χ₀) (A + B)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (blockRight (n := χ₀) A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm +
          (blockRight (n := χ₀) B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext u v; obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v; cases u <;> cases v <;> simp [blockRight]
    rw [hadd]; exact (Kraus.wordSpan T (n + 1)).add_mem hA hB
  | smul c A _ hA =>
    have hsm : (blockRight (n := χ₀) (c • A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        c • (blockRight (n := χ₀) A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext u v; obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v; cases u <;> cases v <;> simp [blockRight]
    rw [hsm]; exact (Kraus.wordSpan T (n + 1)).smul_mem c hA

private theorem exists_cross_entry_ne_zero' {D₀ D₁ χ₀ χ₁ m : ℕ}
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : 0 < m)
    (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1) (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0) :
    ∃ (r : Fin D₀) (s : Fin D₁) (α : Fin χ₀) (k : Fin D₀) (β : Fin χ₁) (l : Fin D₁),
      (∑ μ, W₀ μ (finProdFinEquiv (α, k)) r * V₁ μ s (finProdFinEquiv (β, l))) ≠ 0 := by
  classical
  let r : Fin D₀ := ⟨0, hD₀⟩; let s : Fin D₁ := ⟨0, hD₁⟩; let ν : Fin m := ⟨0, hm⟩
  let B : Matrix (Fin (χ₀ * D₀)) (Fin (χ₁ * D₁)) ℂ :=
    ∑ μ, W₀ μ * Matrix.single r s (1 : ℂ) * V₁ μ
  have hB : B ≠ 0 := fun hzero ↦ by
    have hret : V₀ ν * B * W₁ ν = Matrix.single r s (1 : ℂ) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have ht (μ : Fin m) :
          V₀ ν * (W₀ μ * Matrix.single r s (1 : ℂ) * V₁ μ) * W₁ ν =
            (V₀ ν * W₀ μ) * Matrix.single r s (1 : ℂ) * (V₁ μ * W₁ ν) := by
        simp only [Matrix.mul_assoc]
      simp_rw [ht]
      rw [Finset.sum_eq_single ν]
      · simp [hret₀, hret₁]
      · intro μ _ hμ; simp [horth₀ ν μ hμ.symm]
      · simp
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at hret
    simpa using congrArg (fun M ↦ M r s) hret
  obtain ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
    by_contra h; push Not at h; exact hB (Matrix.ext h)
  obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨r, s, α, k, β, l, by
    simpa [B, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
      Finset.sum_mul, ite_and] using hab⟩

/-- **Normality of `mixedEndpointMPO` from endpoint normality.** If both endpoint
MPOs are normal (`Kraus.IsNormal`), the state dimensions and multiplicity are
positive, and the action maps are biorthogonal, then `mixedEndpointMPO` is
normal at length `2 * max L₀ L₁ + 1`. -/
theorem isNormal_mixedEndpointMPO_of_isNormal {D₀ D₁ χ₀ χ₁ m : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : 0 < m)
    (hT₀ : Kraus.IsNormal T₀) (hT₁ : Kraus.IsNormal T₁)
    (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1) (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0)
    (horth₁ : ∀ μ ν, μ ≠ ν → V₁ μ * W₁ ν = 0) :
    Kraus.IsNormal (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) := by
  classical
  obtain ⟨L₀, hL₀, hInj₀⟩ := hT₀
  obtain ⟨L₁, hL₁, hInj₁⟩ := hT₁
  let L := max L₀ L₁
  have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left L₀ L₁)
  have hL_0 : Kraus.IsNBlkInjective T₀ L := Kraus.isNBlkInjective_of_le hL₀ hInj₀ (le_max_left _ _)
  have hL_1 : Kraus.IsNBlkInjective T₁ L := Kraus.isNBlkInjective_of_le hL₁ hInj₁ (le_max_right _ _)
  have h2L1_0 : Kraus.IsNBlkInjective T₀ (L + 1 + L) :=
    Kraus.isNBlkInjective_of_le hL hL_0 (by omega)
  have h2L1_1 : Kraus.IsNBlkInjective T₁ (L + 1 + L) :=
    Kraus.isNBlkInjective_of_le hL hL_1 (by omega)
  let T := mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁
  let e : (Fin χ₀ ⊕ Fin χ₁) ≃ Fin (χ₀ + χ₁) := finSumFinEquiv
  have hdiag00 (N : ℕ) (hN : 0 < N) (hIN : Kraus.IsNBlkInjective T₀ N) (a b : Fin χ₀) :
      Matrix.single (e (.inl a)) (e (.inl b)) 1 ∈ Kraus.wordSpan T N := by
    have hmem : Matrix.single a b (1 : ℂ) ∈ Kraus.wordSpan T₀ N := by
      rw [hIN]; exact Submodule.mem_top
    convert blockLeft_mem_wordSpan_mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ hN hmem using 1
    ext i j; obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    have he : ∀ x : Fin χ₀ ⊕ Fin χ₁, finSumFinEquiv.symm (e x) = x := Equiv.symm_apply_apply _
    cases i <;> cases j <;> simp [he, blockLeft, Matrix.single_apply, Matrix.fromBlocks]
  have hdiag11 (N : ℕ) (hN : 0 < N) (hIN : Kraus.IsNBlkInjective T₁ N) (a b : Fin χ₁) :
      Matrix.single (e (.inr a)) (e (.inr b)) 1 ∈ Kraus.wordSpan T N := by
    have hmem : Matrix.single a b (1 : ℂ) ∈ Kraus.wordSpan T₁ N := by
      rw [hIN]; exact Submodule.mem_top
    convert blockRight_mem_wordSpan_mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ hN hmem using 1
    ext i j; obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    have he : ∀ x : Fin χ₀ ⊕ Fin χ₁, finSumFinEquiv.symm (e x) = x := Equiv.symm_apply_apply _
    cases i <;> cases j <;> simp [he, blockRight, Matrix.single_apply, Matrix.fromBlocks]
  have hsandwich {C : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ}
      {a u v b : Fin (χ₀ + χ₁)} (hC : C ∈ Kraus.wordSpan T 1) (hne : C u v ≠ 0)
      (ha : Matrix.single a u 1 ∈ Kraus.wordSpan T L)
      (hb : Matrix.single v b 1 ∈ Kraus.wordSpan T L) :
      Matrix.single a b 1 ∈ Kraus.wordSpan T (L + 1 + L) := by
    have hmul : Matrix.single a u 1 * C * Matrix.single v b 1 ∈ Kraus.wordSpan T (L + 1 + L) := by
      rw [Kraus.wordSpan_add, Kraus.wordSpan_add]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hC) hb
    simpa [Matrix.single_mul_mul_single, Matrix.smul_single, hne] using
      (Kraus.wordSpan T (L + 1 + L)).smul_mem (C u v)⁻¹ hmul
  obtain ⟨r₀, s₁, α₀, k₀, β₁, l₁, h₀₁⟩ :=
    exists_cross_entry_ne_zero' V₀ V₁ W₀ W₁ hD₀ hD₁ hm hret₀ hret₁ horth₀
  obtain ⟨r₁, s₀, α₁, k₁, β₀, l₀, h₁₀⟩ :=
    exists_cross_entry_ne_zero' V₁ V₀ W₁ W₀ hD₁ hD₀ hm hret₁ hret₀ horth₁
  let C₀₁ := T (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r₀, .inr s₁),
    mixedEndpointPhysicalEquiv D₀ D₁ (.inl k₀, .inr l₁))
  let C₁₀ := T (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r₁, .inl s₀),
    mixedEndpointPhysicalEquiv D₀ D₁ (.inr k₁, .inl l₀))
  have hC₀₁_mem : C₀₁ ∈ Kraus.wordSpan T 1 := by
    rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨_, rfl⟩
  have hC₁₀_mem : C₁₀ ∈ Kraus.wordSpan T 1 := by
    rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨_, rfl⟩
  have hC₀₁ : C₀₁ (e (.inl α₀)) (e (.inr β₁)) ≠ 0 := by
    simpa [C₀₁, T, e, mixedEndpointMPOLetter] using h₀₁
  have hC₁₀ : C₁₀ (e (.inr α₁)) (e (.inl β₀)) ≠ 0 := by
    simpa [C₁₀, T, e, mixedEndpointMPOLetter] using h₁₀
  refine ⟨L + 1 + L, by omega, ?_⟩
  apply Submodule.eq_top_of_forall_single_mem
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a; obtain ⟨b, rfl⟩ := e.surjective b
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hdiag00 (L + 1 + L) (by omega) h2L1_0 a b
    | inr b => exact hsandwich hC₀₁_mem hC₀₁ (hdiag00 L hL hL_0 a α₀) (hdiag11 L hL hL_1 β₁ b)
  | inr a =>
    cases b with
    | inl b => exact hsandwich hC₁₀_mem hC₁₀ (hdiag11 L hL hL_1 a α₁) (hdiag00 L hL hL_0 β₀ b)
    | inr b => exact hdiag11 (L + 1 + L) (by omega) h2L1_1 a b

private theorem blockLeft_offDiag_zero_of_isNormal {α : Type} [Finite α] {n₁ m₁ n₂ m₂ : ℕ}
    {P : Matrix (Fin n₂ ⊕ Fin m₂) (Fin n₁ ⊕ Fin m₁) ℂ}
    {Q : Matrix (Fin n₁ ⊕ Fin m₁) (Fin n₂ ⊕ Fin m₂) ℂ}
    {c : ℂ} (hc : c ≠ 0) (hQP : Q * P = 1)
    {A : MPTensor α (Fin n₁)} {B : MPTensor α (Fin n₂)} (hA : Kraus.IsNormal A)
    (hstep : ∀ i, blockLeft (m := m₂) (B i) = c • (P * blockLeft (m := m₁) (A i) * Q))
    (β : Fin m₂) (α' : Fin n₁) : P (.inr β) (.inl α') = 0 := by
  have := Fintype.ofFinite α
  classical
  obtain ⟨L, hLpos, hInjL⟩ := hA
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLpos.ne'
  have hword : ∀ (k : ℕ) (w : Fin (k + 1) → α),
      blockLeft (m := m₂) (Kraus.evalWord B (List.ofFn w)) =
        c ^ (k + 1) • (P * blockLeft (m := m₁) (Kraus.evalWord A (List.ofFn w)) * Q) := by
    intro k; induction k with
    | zero => intro w; simpa [List.ofFn_succ] using hstep (w 0)
    | succ k ih =>
      intro w
      have hLmul : blockLeft (m := m₂) (Kraus.evalWord B (List.ofFn w)) =
          blockLeft (m := m₂) (B (w 0)) *
            blockLeft (m := m₂) (Kraus.evalWord B (List.ofFn (w ∘ Fin.succ))) := by
        rw [blockLeft_mul]; simp [List.ofFn_succ, Function.comp_def]
      have hRmul : blockLeft (m := m₁) (Kraus.evalWord A (List.ofFn w)) =
          blockLeft (m := m₁) (A (w 0)) *
            blockLeft (m := m₁) (Kraus.evalWord A (List.ofFn (w ∘ Fin.succ))) := by
        rw [blockLeft_mul]; simp [List.ofFn_succ, Function.comp_def]
      rw [hLmul, hstep (w 0), ih (w ∘ Fin.succ), hRmul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, ← pow_succ]
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (by rw [hInjL]; exact Submodule.mem_top :
      (1 : Matrix (Fin n₁) (Fin n₁) ℂ) ∈ Kraus.wordSpan A (n + 1))
  let Bsum : Matrix (Fin n₂) (Fin n₂) ℂ := ∑ w, f w • Kraus.evalWord B (List.ofFn w)
  let I₁ : Matrix (Fin n₁ ⊕ Fin m₁) (Fin n₁ ⊕ Fin m₁) ℂ :=
    blockLeft (m := m₁) (1 : Matrix (Fin n₁) (Fin n₁) ℂ)
  have hsum : blockLeft (m := m₂) Bsum = c ^ (n + 1) • (P * I₁ * Q) := by
    have hLHS : blockLeft (m := m₂) Bsum =
        ∑ w, f w • blockLeft (m := m₂) (Kraus.evalWord B (List.ofFn w)) := by
      ext u v; cases u <;> cases v <;> simp [blockLeft, Bsum, Matrix.sum_apply]
    rw [hLHS]
    have hsum_eq :
        (∑ w, f w • blockLeft (m := m₂) (Kraus.evalWord B (List.ofFn w))) =
          c ^ (n + 1) • (P * (∑ w, f w • blockLeft (m := m₁)
            (Kraus.evalWord A (List.ofFn w))) * Q) := by
      calc (∑ w, f w • blockLeft (m := m₂) (Kraus.evalWord B (List.ofFn w)))
          = ∑ w, c ^ (n + 1) • (P * (f w • blockLeft (m := m₁)
              (Kraus.evalWord A (List.ofFn w))) * Q) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [hword n w, smul_comm (f w)]
            simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = c ^ (n + 1) • (P * (∑ w, f w • blockLeft (m := m₁)
              (Kraus.evalWord A (List.ofFn w))) * Q) := by
            rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [hsum_eq]
    have hRHS : (∑ w, f w • blockLeft (m := m₁) (Kraus.evalWord A (List.ofFn w))) = I₁ := by
      ext u v
      cases u with
      | inl u =>
        cases v with
        | inl v =>
          have h1 := congrFun (congrFun hf u) v
          simpa [I₁, blockLeft, Matrix.sum_apply] using h1
        | inr v => simp [I₁, blockLeft, Matrix.sum_apply]
      | inr u =>
        cases v <;> simp [I₁, blockLeft, Matrix.sum_apply]
    rw [hRHS]
  have hmulP := congrArg (fun M ↦ (c ^ (n + 1))⁻¹ • (M * P)) hsum
  simp only [Matrix.smul_mul, Matrix.mul_assoc, hQP, Matrix.mul_one, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero (n + 1) hc), one_smul] at hmulP
  have hL0 : (blockLeft (m := m₂) Bsum * P) (.inr β) (.inl α') = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [blockLeft]
  have hR1 : (P * I₁) (.inr β) (.inl α') = P (.inr β) (.inl α') := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [I₁, blockLeft, Matrix.one_apply]
  simpa [hL0, hR1] using (congrArg (fun M ↦ M (.inr β) (.inl α')) hmulP).symm

private theorem blockRight_offDiag_zero_of_isNormal {α : Type} [Finite α] {n₁ m₁ n₂ m₂ : ℕ}
    {P : Matrix (Fin n₂ ⊕ Fin m₂) (Fin n₁ ⊕ Fin m₁) ℂ}
    {Q : Matrix (Fin n₁ ⊕ Fin m₁) (Fin n₂ ⊕ Fin m₂) ℂ}
    {c : ℂ} (hc : c ≠ 0) (hQP : Q * P = 1)
    {A : MPTensor α (Fin m₁)} {B : MPTensor α (Fin m₂)} (hA : Kraus.IsNormal A)
    (hstep : ∀ i, blockRight (n := n₂) (B i) = c • (P * blockRight (n := n₁) (A i) * Q))
    (α' : Fin n₂) (β : Fin m₁) : P (.inl α') (.inr β) = 0 := by
  let sw₁ : Fin m₁ ⊕ Fin n₁ ≃ Fin n₁ ⊕ Fin m₁ := Equiv.sumComm _ _
  let sw₂ : Fin m₂ ⊕ Fin n₂ ≃ Fin n₂ ⊕ Fin m₂ := Equiv.sumComm _ _
  have h := blockLeft_offDiag_zero_of_isNormal (P := P.submatrix sw₂ sw₁)
    (Q := Q.submatrix sw₁ sw₂) hc
    (by rw [Matrix.submatrix_mul_equiv, hQP, Matrix.submatrix_one_equiv]) hA
    (fun i ↦ by
      have hi : (blockRight (n := n₂) (B i)).submatrix sw₂ sw₂ =
          c • ((P * blockRight (n := n₁) (A i) * Q).submatrix sw₂ sw₂) :=
        congrArg (fun M ↦ M.submatrix sw₂ sw₂) (hstep i)
      have hL : (blockRight (n := n₂) (B i)).submatrix sw₂ sw₂ = blockLeft (m := n₂) (B i) := by
        ext u v; cases u <;> cases v <;> simp [blockLeft, blockRight, sw₂]
      have hR : (blockRight (n := n₁) (A i)).submatrix sw₁ sw₁ = blockLeft (m := n₁) (A i) := by
        ext u v; cases u <;> cases v <;> simp [blockLeft, blockRight, sw₁]
      rw [← hL, hi, ← hR, Matrix.submatrix_mul_equiv _ _ sw₂ sw₁ sw₁,
        Matrix.submatrix_mul_equiv _ _ sw₂ sw₁ sw₂]) α' β
  simpa [sw₁, sw₂] using h

private theorem mixedEndpointMPO_gaugePhaseEquiv_splits
    {D₀ D₁ ma mb χ₀a χ₁a χ₀b χ₁b : ℕ}
    {T₀a : MPOTensor (D₀ * D₀) χ₀a} {T₁a : MPOTensor (D₁ * D₁) χ₁a}
    {T₀b : MPOTensor (D₀ * D₀) χ₀b} {T₁b : MPOTensor (D₁ * D₁) χ₁b}
    {VA₀a : Fin ma → Matrix (Fin D₀) (Fin (χ₀a * D₀)) ℂ}
    {VA₁a : Fin ma → Matrix (Fin D₁) (Fin (χ₁a * D₁)) ℂ}
    {WA₀a : Fin ma → Matrix (Fin (χ₀a * D₀)) (Fin D₀) ℂ}
    {WA₁a : Fin ma → Matrix (Fin (χ₁a * D₁)) (Fin D₁) ℂ}
    {VA₀b : Fin mb → Matrix (Fin D₀) (Fin (χ₀b * D₀)) ℂ}
    {VA₁b : Fin mb → Matrix (Fin D₁) (Fin (χ₁b * D₁)) ℂ}
    {WA₀b : Fin mb → Matrix (Fin (χ₀b * D₀)) (Fin D₀) ℂ}
    {WA₁b : Fin mb → Matrix (Fin (χ₁b * D₁)) (Fin D₁) ℂ}
    (hT₀a : Kraus.IsNormal T₀a) (hT₁a : Kraus.IsNormal T₁a)
    (hT₀b : Kraus.IsNormal T₀b) (hT₁b : Kraus.IsNormal T₁b)
    (hdim : χ₀a + χ₁a = χ₀b + χ₁b)
    (hGPE : GaugePhaseEquiv
      (cast (congr_arg (fun n ↦ MPTensor _ (Fin n)) hdim)
        (mixedEndpointMPO T₀a T₁a VA₀a VA₁a WA₀a WA₁a))
      (mixedEndpointMPO T₀b T₁b VA₀b VA₁b WA₀b WA₁b)) :
    (∃ h0 : χ₀a = χ₀b,
        GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor _ (Fin n)) h0) T₀a) T₀b) ∧
    (∃ h1 : χ₁a = χ₁b,
        GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor _ (Fin n)) h1) T₁a) T₁b) := by
  classical
  obtain ⟨X, ζ, hζ, hX⟩ := hGPE
  let eA : Fin χ₀a ⊕ Fin χ₁a ≃ Fin (χ₀a + χ₁a) := finSumFinEquiv
  let eB : Fin χ₀b ⊕ Fin χ₁b ≃ Fin (χ₀b + χ₁b) := finSumFinEquiv
  let eAB : Fin χ₀a ⊕ Fin χ₁a ≃ Fin (χ₀b + χ₁b) := eA.trans (finCongr hdim)
  let Y : Matrix (Fin χ₀b ⊕ Fin χ₁b) (Fin χ₀a ⊕ Fin χ₁a) ℂ :=
    (X : Matrix _ _ ℂ).submatrix eB eAB
  let Z : Matrix (Fin χ₀a ⊕ Fin χ₁a) (Fin χ₀b ⊕ Fin χ₁b) ℂ :=
    ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ).submatrix eAB eB
  have hXX : (X : Matrix (Fin (χ₀b + χ₁b)) (Fin (χ₀b + χ₁b)) ℂ) *
      ((X⁻¹ : GL (Fin (χ₀b + χ₁b)) ℂ) : Matrix (Fin (χ₀b + χ₁b)) (Fin (χ₀b + χ₁b)) ℂ) = 1 :=
    X.val_inv
  have hX'X : ((X⁻¹ : GL (Fin (χ₀b + χ₁b)) ℂ) : Matrix (Fin (χ₀b + χ₁b)) (Fin (χ₀b + χ₁b)) ℂ) *
      (X : Matrix (Fin (χ₀b + χ₁b)) (Fin (χ₀b + χ₁b)) ℂ) = 1 :=
    X.inv_val
  have hYZ : Y * Z = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ eB eAB eB, hXX, Matrix.submatrix_one_equiv]
  have hZY : Z * Y = 1 := by
    rw [Matrix.submatrix_mul_equiv _ _ eAB eB eAB, hX'X, Matrix.submatrix_one_equiv]
  have hletter : ∀ r s k l,
      mixedEndpointMPOLetter T₀b T₁b VA₀b VA₁b WA₀b WA₁b r s k l =
        ζ • (Y * mixedEndpointMPOLetter T₀a T₁a VA₀a VA₁a WA₀a WA₁a r s k l * Z) := by
    intro r s k l
    have h := congrArg (fun M ↦ M.submatrix eB eB)
      (hX (mixedEndpointPhysicalEquiv D₀ D₁ (r, s), mixedEndpointPhysicalEquiv D₀ D₁ (k, l)))
    rw [cast_mpTensor_apply hdim] at h
    have hL : (mixedEndpointMPO T₀b T₁b VA₀b VA₁b WA₀b WA₁b
        (mixedEndpointPhysicalEquiv D₀ D₁ (r, s),
          mixedEndpointPhysicalEquiv D₀ D₁ (k, l))).submatrix eB eB =
        mixedEndpointMPOLetter T₀b T₁b VA₀b VA₁b WA₀b WA₁b r s k l := by ext u v; simp [eB]
    have hR : ((mixedEndpointMPO T₀a T₁a VA₀a VA₁a WA₀a WA₁a
        (mixedEndpointPhysicalEquiv D₀ D₁ (r, s),
          mixedEndpointPhysicalEquiv D₀ D₁ (k, l))).submatrix
        (finCongr hdim).symm (finCongr hdim).symm).submatrix eAB eAB =
        mixedEndpointMPOLetter T₀a T₁a VA₀a VA₁a WA₀a WA₁a r s k l := by ext u v; simp [eAB, eA]
    rw [hL] at h
    rw [h, ← hR]
    dsimp only [Y, Z]
    rw [Matrix.submatrix_mul_equiv _ _ eB eAB eAB, Matrix.submatrix_mul_equiv _ _ eB eAB eB]
    rfl
  have h0_step (ik : Fin (D₀ * D₀) × Fin (D₀ * D₀)) :
      blockLeft (m := χ₁b) (T₀b ik) = ζ • (Y * blockLeft (m := χ₁a) (T₀a ik) * Z) := by
    obtain ⟨⟨r, s⟩, hr⟩ := finProdFinEquiv.surjective ik.1
    obtain ⟨⟨k, l⟩, hk⟩ := finProdFinEquiv.surjective ik.2
    have h := hletter (.inl r) (.inl s) (.inl k) (.inl l)
    have hL : mixedEndpointMPOLetter T₀b T₁b VA₀b VA₁b WA₀b WA₁b (.inl r) (.inl s) (.inl k)
        (.inl l) = blockLeft (m := χ₁b) (T₀b ik) := by
      ext u v; cases u <;> cases v <;> simp [blockLeft, mixedEndpointMPOLetter, hr, hk]
    have hR : mixedEndpointMPOLetter T₀a T₁a VA₀a VA₁a WA₀a WA₁a (.inl r) (.inl s) (.inl k)
        (.inl l) = blockLeft (m := χ₁a) (T₀a ik) := by
      ext u v; cases u <;> cases v <;> simp [blockLeft, mixedEndpointMPOLetter, hr, hk]
    rwa [hL, hR] at h
  have h1_step (ik : Fin (D₁ * D₁) × Fin (D₁ * D₁)) :
      blockRight (n := χ₀b) (T₁b ik) = ζ • (Y * blockRight (n := χ₀a) (T₁a ik) * Z) := by
    obtain ⟨⟨r, s⟩, hr⟩ := finProdFinEquiv.surjective ik.1
    obtain ⟨⟨k, l⟩, hk⟩ := finProdFinEquiv.surjective ik.2
    have h := hletter (.inr r) (.inr s) (.inr k) (.inr l)
    have hL : mixedEndpointMPOLetter T₀b T₁b VA₀b VA₁b WA₀b WA₁b (.inr r) (.inr s) (.inr k)
        (.inr l) = blockRight (n := χ₀b) (T₁b ik) := by
      ext u v; cases u <;> cases v <;> simp [blockRight, mixedEndpointMPOLetter, hr, hk]
    have hR : mixedEndpointMPOLetter T₀a T₁a VA₀a VA₁a WA₀a WA₁a (.inr r) (.inr s) (.inr k)
        (.inr l) = blockRight (n := χ₀a) (T₁a ik) := by
      ext u v; cases u <;> cases v <;> simp [blockRight, mixedEndpointMPOLetter, hr, hk]
    rwa [hL, hR] at h
  have hinv_conj {M₁ : Matrix (Fin χ₀a ⊕ Fin χ₁a) (Fin χ₀a ⊕ Fin χ₁a) ℂ}
      {M₂ : Matrix (Fin χ₀b ⊕ Fin χ₁b) (Fin χ₀b ⊕ Fin χ₁b) ℂ} (h : M₂ = ζ • (Y * M₁ * Z)) :
      M₁ = ζ⁻¹ • (Z * M₂ * Y) := by
    have h' := congrArg (fun M ↦ ζ⁻¹ • (Z * M * Y)) h
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hZY,
      smul_smul, inv_mul_cancel₀ hζ, one_smul] at h'
    rw [Matrix.mul_one, ← Matrix.mul_assoc Z Y, hZY, Matrix.one_mul, ← Matrix.mul_assoc Z M₂] at h'
    exact h'.symm
  have hY10 := blockLeft_offDiag_zero_of_isNormal hζ hZY hT₀a h0_step
  have hY01 := blockRight_offDiag_zero_of_isNormal hζ hZY hT₁a h1_step
  have hZ10 := blockLeft_offDiag_zero_of_isNormal (inv_ne_zero hζ) hYZ hT₀b
    fun ik ↦ hinv_conj (h0_step ik)
  have hZ01 := blockRight_offDiag_zero_of_isNormal (inv_ne_zero hζ) hYZ hT₁b
    fun ik ↦ hinv_conj (h1_step ik)
  let Y₀ : Matrix (Fin χ₀b) (Fin χ₀a) ℂ := fun i j ↦ Y (.inl i) (.inl j)
  let Z₀ : Matrix (Fin χ₀a) (Fin χ₀b) ℂ := fun i j ↦ Z (.inl i) (.inl j)
  let Y₁ : Matrix (Fin χ₁b) (Fin χ₁a) ℂ := fun i j ↦ Y (.inr i) (.inr j)
  let Z₁ : Matrix (Fin χ₁a) (Fin χ₁b) ℂ := fun i j ↦ Z (.inr i) (.inr j)
  have hYZ₀ : Y₀ * Z₀ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simpa [Y₀, Z₀, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hY01] using
      congrArg (fun M ↦ M (.inl i) (.inl j)) hYZ
  have hZY₀ : Z₀ * Y₀ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simpa [Y₀, Z₀, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hZ01] using
      congrArg (fun M ↦ M (.inl i) (.inl j)) hZY
  have hYZ₁ : Y₁ * Z₁ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simpa [Y₁, Z₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hY10] using
      congrArg (fun M ↦ M (.inr i) (.inr j)) hYZ
  have hZY₁ : Z₁ * Y₁ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simpa [Y₁, Z₁, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hZ10] using
      congrArg (fun M ↦ M (.inr i) (.inr j)) hZY
  have hχ₀ : χ₀a = χ₀b := Nat.cast_injective (R := ℂ) <| by
    calc ((χ₀a : ℕ) : ℂ) = (1 : Matrix (Fin χ₀a) (Fin χ₀a) ℂ).trace := by simp [Matrix.trace]
      _ = (Z₀ * Y₀).trace := by rw [hZY₀]
      _ = (Y₀ * Z₀).trace := Matrix.trace_mul_comm Z₀ Y₀
      _ = (1 : Matrix (Fin χ₀b) (Fin χ₀b) ℂ).trace := by rw [hYZ₀]
      _ = ((χ₀b : ℕ) : ℂ) := by simp [Matrix.trace]
  have hχ₁ : χ₁a = χ₁b := by omega
  refine ⟨⟨hχ₀, ?_⟩, ⟨hχ₁, ?_⟩⟩
  · let e0 := (finCongr hχ₀).symm
    let U₀ : GL (Fin χ₀b) ℂ :=
      { val := Y₀.submatrix (Equiv.refl _) e0
        inv := Z₀.submatrix e0 (Equiv.refl _)
        val_inv := by
          rw [Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) e0 (Equiv.refl _), hYZ₀]; rfl
        inv_val := by
          rw [Matrix.submatrix_mul_equiv _ _ e0 (Equiv.refl _) e0, hZY₀,
            Matrix.submatrix_one_equiv] }
    refine ⟨U₀, ζ, hζ, fun ik ↦ ?_⟩
    rw [cast_mpTensor_apply hχ₀]; ext i j
    have h := congrArg (fun M ↦ M (.inl i) (.inl j)) (h0_step ik)
    simp only [blockLeft, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, hY01, hZ10, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
    rw [h]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, U₀, Matrix.submatrix_apply, Y₀, Z₀]
    congr 1
    rw [← e0.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact (e0.sum_comp _).symm
  · let e1 := (finCongr hχ₁).symm
    let U₁ : GL (Fin χ₁b) ℂ :=
      { val := Y₁.submatrix (Equiv.refl _) e1
        inv := Z₁.submatrix e1 (Equiv.refl _)
        val_inv := by
          rw [Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) e1 (Equiv.refl _), hYZ₁]; rfl
        inv_val := by
          rw [Matrix.submatrix_mul_equiv _ _ e1 (Equiv.refl _) e1, hZY₁,
            Matrix.submatrix_one_equiv] }
    refine ⟨U₁, ζ, hζ, fun ik ↦ ?_⟩
    rw [cast_mpTensor_apply hχ₁]; ext i j
    have h := congrArg (fun M ↦ M (.inr i) (.inr j)) (h1_step ik)
    simp only [blockRight, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, hY10, hZ01, zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at h
    rw [h]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, U₁, Matrix.submatrix_apply, Y₁, Z₁]
    congr 1
    rw [← e1.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact (e1.sum_comp _).symm

/-- **Left-endpoint separation criterion.** If both compressed endpoint families
are normal and the left endpoint family is pairwise gauge-phase inequivalent,
then the mixed endpoint MPO family is pairwise gauge-phase inequivalent (for
arbitrary dependent multiplicities `m : Fin r → ℕ` and with zero cross-sector
assumptions). -/
theorem blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_left {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hT₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hT₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hDistinct₀ : MPSTensor.BlocksNotGaugePhaseEquiv T₀) :
    MPSTensor.BlocksNotGaugePhaseEquiv
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) := by
  intro a b hab hdim hGPE
  obtain ⟨⟨h0, hG0⟩, _⟩ := mixedEndpointMPO_gaugePhaseEquiv_splits
    (hT₀ a) (hT₁ a) (hT₀ b) (hT₁ b) hdim hGPE
  exact hDistinct₀ a b hab h0 hG0

/-- **Right-endpoint separation criterion.** Symmetric companion to
`blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_left`. -/
theorem blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_right {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hT₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hT₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hDistinct₁ : MPSTensor.BlocksNotGaugePhaseEquiv T₁) :
    MPSTensor.BlocksNotGaugePhaseEquiv
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) := by
  intro a b hab hdim hGPE
  obtain ⟨_, ⟨h1, hG1⟩⟩ := mixedEndpointMPO_gaugePhaseEquiv_splits
    (hT₀ a) (hT₁ a) (hT₀ b) (hT₁ b) hdim hGPE
  exact hDistinct₁ a b hab h1 hG1

/-- **Automatic finite-length simultaneous spanning for multi-block `mixedEndpointMPO`.**
No simultaneous one-site spanning or slice-span assumption is needed: endpoint
normality, biorthogonal action maps with arbitrary positive dependent
multiplicities `m : Fin r → ℕ`, and pairwise gauge-phase inequivalence
yield a common positive length `L > 0` with `WordTupleSpanTop M L`.
Source: arXiv:1606.00608, lines 317--345; GLM23 Section 5. -/
theorem exists_positive_wordTupleSpanTop_mixedEndpointMPO {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : ∀ a, 0 < m a)
    (hDim₀ : ∀ a, 0 < χ₀ a)
    (hT₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hT₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hret₀ : ∀ a μ, VA₀ a μ * WA₀ a μ = 1) (hret₁ : ∀ a μ, VA₁ a μ * WA₁ a μ = 1)
    (horth₀ : ∀ a μ ν, μ ≠ ν → VA₀ a μ * WA₀ a ν = 0)
    (horth₁ : ∀ a μ ν, μ ≠ ν → VA₁ a μ * WA₁ a ν = 0)
    (hDistinct : MPSTensor.BlocksNotGaugePhaseEquiv
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))) :
    ∃ L : ℕ, 0 < L ∧ MPSTensor.WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) L := by
  let M : ∀ a : Fin r, MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (χ₀ a + χ₁ a) :=
    fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
  have hNorm : ∀ a, Kraus.IsNormal (M a) := fun a ↦
    isNormal_mixedEndpointMPO_of_isNormal (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
      hD₀ hD₁ (hm a) (hT₀ a) (hT₁ a) (hret₀ a) (hret₁ a) (horth₀ a) (horth₁ a)
  have hDim : ∀ a, 0 < χ₀ a + χ₁ a := fun a ↦ Nat.add_pos_left (hDim₀ a) _
  have hScaled : ∀ a, ∃ ζ : ℂ, ζ ≠ 0 ∧ MPTensor.IsNormalTensor (ζ • M a) := fun a ↦ by
    have : NeZero (χ₀ a + χ₁ a) := ⟨(hDim a).ne'⟩
    obtain ⟨B, ζ, hζ, hGauge, -, -, hB⟩ :=
      MPSTensor.exists_leftCanonical_normalTensor_scale_of_isNormal (hNorm a)
    exact ⟨ζ, hζ, MPTensor.IsNormalTensor.of_gaugeEquiv hB hGauge⟩
  choose scale hscale hNormal using hScaled
  obtain ⟨L, hL, hSpan⟩ := MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal hNormal hDim
    (fun j k hjk hdim hGPE ↦ hDistinct j k hjk hdim
      (MPSTensor.gaugePhaseEquiv_of_smul_smul_cast hdim (hscale j) (hscale k) hGPE))
  exact ⟨L, hL, MPSTensor.wordTupleSpanTop_of_smul hscale hSpan⟩

/-- Finite-length simultaneous spanning derived solely from left-endpoint
pairwise gauge-phase inequivalence (for arbitrary positive dependent
multiplicities `m : Fin r → ℕ`). -/
theorem exists_positive_wordTupleSpanTop_mixedEndpointMPO_of_left {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : ∀ a, 0 < m a)
    (hDim₀ : ∀ a, 0 < χ₀ a)
    (hT₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hT₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hret₀ : ∀ a μ, VA₀ a μ * WA₀ a μ = 1) (hret₁ : ∀ a μ, VA₁ a μ * WA₁ a μ = 1)
    (horth₀ : ∀ a μ ν, μ ≠ ν → VA₀ a μ * WA₀ a ν = 0)
    (horth₁ : ∀ a μ ν, μ ≠ ν → VA₁ a μ * WA₁ a ν = 0)
    (hDistinct₀ : MPSTensor.BlocksNotGaugePhaseEquiv T₀) :
    ∃ L : ℕ, 0 < L ∧ MPSTensor.WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) L :=
  exists_positive_wordTupleSpanTop_mixedEndpointMPO T₀ T₁ VA₀ VA₁ WA₀ WA₁
    hD₀ hD₁ hm hDim₀ hT₀ hT₁ hret₀ hret₁ horth₀ horth₁
    (blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_left T₀ T₁ VA₀ VA₁ WA₀ WA₁ hT₀ hT₁ hDistinct₀)

end NormalityAndSpan

end MPSTensor.MPOSymmetry
