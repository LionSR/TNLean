/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixSingleSpan
public import TNLean.MPS.Examples.Weyl.WeylWords
public import QICLean.Kraus.Injectivity
public import TNLean.MPS.Examples.Weyl.LetterRelations
public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty

/-!
# The degree-eight span and the degree-seven trace obstruction

The three-letter fifth-root Weyl tensor is normal, with a concrete
injectivity witness at degree eight. Every word of degree seven is
traceless, whereas every degree at least eight contains a word with
nonzero trace. These are properties of the matrix products;
no all-volume Hamiltonian kernel claim is made here.

Source context: SPWC10, arXiv:0909.5347, Theorem 5, main.tex lines 850--880.
See `docs/audits/2026-10-29_weyl_short_volume_candidate.md`.

## Long-window intersections for the fifth-root Weyl tensor

When the shared interior has at least eight sites, its word span
is full. Existing trace-pairing reconstruction therefore gives the
one-step intersection, using the inverse of the first physical
letter. No intersection property is supplied as a hypothesis.

The exceptional overlaps producing eight and nine sites are not covered
here. Source context: SPWC10, arXiv:0909.5347, Theorem 5, main.tex lines
850--880; see `docs/audits/2026-10-29_weyl_short_volume_candidate.md`.
-/

@[expose] public section

section

open Matrix
open scoped BigOperators

namespace MPSTensor.ShortMomentum

/-- Every value of the character is itself a fifth root. -/
theorem rootCharacter_pow_five {ζ : ℂ} (hζ : ζ ^ 5 = 1) (a : ZMod 5) :
    rootCharacter ζ a ^ 5 = 1 := by
  unfold rootCharacter
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ, one_pow]

/-- The exact finite character sum used to reconstruct matrix units. -/
theorem sum_rootCharacter_mul {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (a : ZMod 5) :
    ∑ u : ZMod 5, rootCharacter ζ (u * a) = if a = 0 then 5 else 0 := by
  simp_rw [mul_comm _ a, rootCharacter_mul hζ.pow_eq_one]
  rw [Matrix.sum_pow_val_eq_ite (rootCharacter_pow_five hζ.pow_eq_one a)]
  simp only [rootCharacter_eq_one_iff hζ, Nat.cast_ofNat]

/-- A finite Fourier sum of charged matrices is a matrix unit. -/
theorem sum_rootCharacter_smul_chargedWeyl {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    (i j : ZMod 5) :
    ∑ u : ZMod 5, rootCharacter ζ (-u * i) • chargedWeyl ζ u (i - j) =
      (5 : ℂ) • Matrix.single i j 1 := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst k
    have hindex : i - (i - j) = j := by ring
    by_cases hl : l = j
    · subst l
      simp only [chargedWeyl, hindex, ite_true, ← rootCharacter_add hζ.pow_eq_one,
        show ∀ u : ZMod 5, -u * i + u * i = 0 by intro u; ring,
        rootCharacter_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Matrix.single_apply_same, Nat.cast_ofNat]
    · simp [chargedWeyl, hindex, hl, Ne.symm hl]
  · have hki : k - i ≠ 0 := sub_ne_zero.mpr hk
    have hsingle : Matrix.single i j (1 : ℂ) k l = 0 :=
      Matrix.single_apply_of_row_ne (Ne.symm hk) _ _ _
    rw [hsingle, mul_zero]
    by_cases hl : l = k - (i - j)
    · simp only [chargedWeyl, hl, ite_true, ← rootCharacter_add hζ.pow_eq_one]
      have hexp : ∀ u : ZMod 5, -u * i + u * k = u * (k - i) := by
        intro u
        ring
      simp_rw [hexp]
      rw [sum_rootCharacter_mul hζ, ite_eq_right hki]
    · simp [chargedWeyl, hl]

/-- The charged matrices span the entire matrix algebra. -/
theorem span_chargedWeyl_eq_top {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    Submodule.span ℂ (Set.range fun p : ZMod 5 × ZMod 5 ↦ chargedWeyl ζ p.1 p.2) = ⊤ := by
  let S := Submodule.span ℂ
    (Set.range fun p : ZMod 5 × ZMod 5 ↦ chargedWeyl ζ p.1 p.2)
  apply Submodule.eq_top_of_forall_single_mem
  intro i j
  have hmem : (5 : ℂ) • Matrix.single i j 1 ∈ S := by
    rw [← sum_rootCharacter_smul_chargedWeyl hζ i j]
    apply S.sum_mem
    intro u _
    exact S.smul_mem _ (Submodule.subset_span ⟨(u, i - j), rfl⟩)
  have hscaled := S.smul_mem ((5 : ℂ)⁻¹) hmem
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (5 : ℂ) ≠ 0), one_smul] using hscaled

/-- Every charged matrix belongs to the word span at every degree
at least eight. -/
theorem chargedWeyl_mem_wordSpan {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    (n : ℕ) (hn : 8 ≤ n) (u v : ZMod 5) :
    chargedWeyl ζ u v ∈ Kraus.wordSpan (threeLetterTensor ζ) n := by
  obtain ⟨w, hw, hcharge⟩ := exists_word_of_eight_le_of_charge n hn u v
  have hmem := Kraus.evalWord_mem_wordSpan (threeLetterTensor ζ) w
  rw [hw, evalWord_threeLetterTensor hζ.pow_eq_one, hcharge] at hmem
  have heq : chargedWeyl ζ u v = (rootCharacter ζ (wordPhase w))⁻¹ •
      (rootCharacter ζ (wordPhase w) • chargedWeyl ζ u v) := by
    rw [smul_smul, inv_mul_cancel₀ (rootCharacter_ne_zero hζ _), one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ hmem

/-- Every degree at least eight has the full matrix word span. -/
theorem isNBlkInjective_threeLetterTensor_of_eight_le {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 5) (n : ℕ) (hn : 8 ≤ n) :
    Kraus.IsNBlkInjective (threeLetterTensor ζ) n := by
  apply top_unique
  refine (span_chargedWeyl_eq_top hζ).symm.le.trans ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, v⟩, rfl⟩
  exact chargedWeyl_mem_wordSpan hζ n hn u v

/-- Degree eight is an injectivity witness for the three-letter tensor. -/
theorem isNBlkInjective_threeLetterTensor_eight {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    Kraus.IsNBlkInjective (threeLetterTensor ζ) 8 :=
  isNBlkInjective_threeLetterTensor_of_eight_le hζ 8 (by omega)

/-- The tensor is genuinely normal despite its exceptional short trace vector. -/
theorem isNormal_threeLetterTensor {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    Kraus.IsNormal (threeLetterTensor ζ) :=
  ⟨8, by norm_num, isNBlkInjective_threeLetterTensor_eight hζ⟩

/-- The degree-seven trace obstruction excludes injectivity at that degree. -/
theorem not_isNBlkInjective_threeLetterTensor_seven {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    ¬ Kraus.IsNBlkInjective (threeLetterTensor ζ) 7 := by
  refine Kraus.not_isNBlkInjective_of_linearMap (Matrix.traceLinearMap (Fin 5) ℂ ℂ) (fun σ ↦ ?_)
    (1 : Matrix (Fin 5) (Fin 5) ℂ) ?_
  · exact trace_evalWord_threeLetterTensor_seven hζ _ List.length_ofFn
  · norm_num [Matrix.trace_one]

/-- Every degree at least eight contains a word with nonzero trace. -/
theorem exists_trace_evalWord_ne_zero_of_eight_le {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    (n : ℕ) (hn : 8 ≤ n) :
    ∃ w : List (Fin 3), w.length = n ∧
      (Kraus.evalWord (threeLetterTensor ζ) w).trace ≠ 0 := by
  obtain ⟨a, b, c, hdegree, hab, hbc⟩ := exists_central_counts_of_eight_le n hn
  refine ⟨sortedWord a b c, by simpa using hdegree, ?_⟩
  have hcharge : wordCharge (sortedWord a b c) = 0 := by
    rw [wordCharge_sortedWord]
    exact (countCharge_eq_zero_iff a b c).mpr ⟨hab, hbc⟩
  rw [evalWord_threeLetterTensor hζ.pow_eq_one, hcharge, Prod.fst_zero, Prod.snd_zero,
    chargedWeyl_zero]
  change (rootCharacter ζ (wordPhase (sortedWord a b c)) •
    (1 : Matrix (ZMod 5) (ZMod 5) ℂ)).trace ≠ 0
  rw [Matrix.trace_smul, Matrix.trace_one, ZMod.card, smul_eq_mul]
  exact mul_ne_zero (rootCharacter_ne_zero hζ _) (by norm_num)

end MPSTensor.ShortMomentum

end

section

open scoped BigOperators

namespace MPSTensor.ShortMomentum

/-- The one-step intersection once the common interior has at
least eight sites. -/
theorem groundSpace_intersection_threeLetterTensor_of_eight_le {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 5) {K : ℕ} (hK : 8 ≤ K)
    {ψ : NSiteSpace (Fin 3) (K + 2)}
    (hLeft : InLeftGround (threeLetterTensor ζ) (K + 1) ψ)
    (hRight : InRightGround (threeLetterTensor ζ) (K + 1) ψ) :
    ψ ∈ groundSpace (threeLetterTensor ζ) (K + 2) := by
  classical
  choose Y hY using fun i ↦ LinearMap.mem_range.mp (hRight i)
  choose Z hZ using fun j ↦ LinearMap.mem_range.mp (hLeft j)
  refine mem_groundSpace_succ_of_intertwine (Z := Z)
    (fun j : Fin 3 ↦ if j = 0 then threeLetterTensor ζ 0 ^ 4 else 0) ?_
    (fun i ↦ (hY i).symm) ?_
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← pow_succ]
    exact threeLetterTensor_pow_five hζ.pow_eq_one 0
  · intro i j
    apply groundSpaceMap_injective_of_wordSpan_eq_top
      (isNBlkInjective_threeLetterTensor_of_eight_le hζ K hK)
    exact groundSpaceMap_mul_eq_of_restrict (fun i ↦ (hY i).symm)
      (fun j ↦ (hZ j).symm) i j

end MPSTensor.ShortMomentum

end
