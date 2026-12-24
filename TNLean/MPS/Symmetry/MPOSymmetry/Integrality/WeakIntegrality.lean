/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.FusionSubring
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.HomogeneousIndex
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.SquareIntegrality
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.StrictMPO

/-!
# Weak integrality of symmetries that mix with lattice translations

Let the operators `O_a` of finitely many admissible tensors on a chain of tensor product sites
close under multiplication up to lattice translations, with fusion ring `N`. Then the global
dimension `∑_a d_a²` is an integer and every `d_a²` is an integer: the fusion ring is weakly
integral. In particular no family of matrix product operators satisfies the Fibonacci fusion rule,
not even up to translations.

The operators `T^{-ind c} O_c` of the labels of integral index fuse without translations. Their
global dimension is an integer because the ranks of the spectral projections of the Casimir element
are integers at every length. Every channel of a product `O_a O_a†` has integral index, so this
integer divides the global dimension of the whole ring.

**Scope restriction (translations).** The weak integrality conjecture recorded in arXiv:2602.12053
(introduction) allows arbitrary quantum cellular automata in the fusion rules. The theorems here
treat matrix product operators whose fusion involves lattice translations only. The restriction is
described in `docs/paper-gaps/inamura26_translation_scope.tex`.

## Main results

* `MPOTensor.IsMPOFusionUpToTranslation.exists_shift_mpo_mul_conjTranspose`: after one translation
  of every label, the products `O_a O_a†` contain no translations.
* `MPOTensor.IsMPOFusionUpToTranslation.exists_nat_eq_sum_sq_perronFrobeniusDim`: weak integrality.
* `MPOTensor.IsMPOFusionUpToTranslation.exists_nat_eq_sq_perronFrobeniusDim`: every `d_a²` is an
  integer.
* `MPOTensor.IsMPOFusionUpToTranslation.eq_zero_of_sq_eq_unit_add`: no label satisfies
  `a × a = e + n a` with `n ≥ 1`; the Fibonacci rule is the case `n = 1`.
-/

@[expose] public section

open MPTensor MPSTensor

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

namespace IsMPOFusionUpToTranslation

/-- **The products `O_a O_a†` contain no relative translations.** The labels can be translated once
and for all, `O_c ↦ T^{k_c} O_c`, so that every product `O_a O_a†` is the sum of the translated
operators with the fusion multiplicities. -/
theorem exists_shift_mpo_mul_conjTranspose (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) : ∃ k : ι → ℤ, ∀ a L, 0 < L → mpo (O a) L * (mpo (O a) L)ᴴ =
      ∑ c, (N a (dual a) c : ℂ) • (translation d L (k c) * mpo (O c) L) := by
  obtain ⟨ind, hind, -⟩ := h.existsUnique_index hd
  have hk : ∀ a c (j : Fin (N a (dual a) c)), r a + s a (dual a) c j = ⌊-ind c⌋ := fun a c j => by
    rw [eq_comm, Int.floor_eq_iff]
    have h1 := hind a (dual a) c j
    have h2 := hind.add_dual h hd a
    push_cast
    constructor <;> linarith
  refine ⟨fun c => ⌊-ind c⌋, fun a L hL => ?_⟩
  rw [h.conjTranspose_mpo a L hL, ← Matrix.mul_assoc, ← translation_mul_mpo_comm,
    Matrix.mul_assoc, h.mpo_mul_mpo a _ L hL]
  simp only [Finset.mul_sum, ← Matrix.mul_assoc, ← translation_add, hk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **Weak integrality with translations.** Let the operators `O_a` of finitely many admissible
tensors with on-site dimension `d ≥ 2` satisfy `O_a O_b = ∑_c ∑_j T^{s_{ab}^c(j)} O_c` at every
positive length, where `N` is a fusion ring, `O_e = 1`, `O_a† = T^{r_a} O_{a*}`, and no `O_a` with
`a ≠ e` is a translation up to phases. Then the global dimension `∑_a d_a²` is an integer. -/
theorem exists_nat_eq_sum_sq_perronFrobeniusDim (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) : ∃ m : ℕ, ∑ a, perronFrobeniusDim N a ^ 2 = m := by
  classical
  have : NeZero d := ⟨by lia⟩
  obtain ⟨ind, hind, -⟩ := h.existsUnique_index hd
  -- the labels of integral index form a fusion subring
  have hunit := hind.unit h hd
  have hP : IsFusionSubring N e dual fun c => ∃ k : ℤ, ind c = k :=
    { unit := ⟨0, by simp [hunit]⟩
      dual := fun {a} ⟨k, hk⟩ => ⟨-r a - k, by
        push_cast; linarith [hind.add_dual h hd a]⟩
      mul := fun {a b c} ⟨k, hk⟩ ⟨l, hl⟩ hc => ⟨k + l - s a b c ⟨0, Nat.pos_of_ne_zero hc⟩, by
        push_cast; linarith [hind a b c ⟨0, Nat.pos_of_ne_zero hc⟩]⟩ }
  have hadj : ∀ a c, N a (dual a) c ≠ 0 → ∃ k : ℤ, ind c = k := fun a c hc =>
    ⟨-r a - s a (dual a) c ⟨0, Nat.pos_of_ne_zero hc⟩, by
      push_cast
      linarith [hind a (dual a) c ⟨0, Nat.pos_of_ne_zero hc⟩, hind.add_dual h hd a]⟩
  have hN := hP.isFusionRing h.isFusionRing
  -- translated by minus their index, they fuse without translations
  choose k hk using fun c : {c // ∃ k : ℤ, ind c = k} => c.property
  choose D C hC hCmpo using fun c : {c // ∃ k : ℤ, ind c = k} =>
    exists_isAdmissible_mpo_eq_translation_mul (h.isAdmissible c) (-k c)
  have hfus : IsMPOFusionAlgebra C (restrictFusion N _) := fun a b L hL => by
    have h1 : ∀ c, (∑ j, translation d L (-k a + -k b + s a b c j) * mpo (O c) L) ≠ 0 →
        ∃ k : ℤ, ind c = k := fun c hc => by
      obtain ⟨j, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      exact hP.mul a.property b.property (Nat.pos_iff_ne_zero.1 (Fin.pos j))
    have h2 : ∀ (c : {c // ∃ k : ℤ, ind c = k}) (j : Fin (N a b c)),
        -k a + -k b + s a b c j = -k c := fun c j => by
      have h3 := hind a b c j
      rw [hk, hk, hk] at h3
      have h4 : k a + k b = s a b c j + k c := by exact_mod_cast h3
      lia
    calc mpo (C a) L * mpo (C b) L
        = translation d L (-k a + -k b) * (mpo (O a) L * mpo (O b) L) := by
          rw [hCmpo a L hL, hCmpo b L hL, translation_add, Matrix.mul_assoc,
            ← Matrix.mul_assoc (mpo _ L), ← translation_mul_mpo_comm]
          simp only [Matrix.mul_assoc]
      _ = ∑ c, ∑ j, translation d L (-k a + -k b + s a b c j) * mpo (O c) L := by
          simp only [h.mpo_mul_mpo a b L hL, Finset.mul_sum, ← Matrix.mul_assoc,
            ← translation_add]
      _ = _ := by
          rw [← sum_subtype_eq_sum h1]
          simp only [h2, ← hCmpo _ L hL]
          simp [restrictFusion, Nat.cast_smul_eq_nsmul]
  obtain ⟨m, hm⟩ := hfus.exists_nat_eq_sum_sq_perronFrobeniusDim hN hC
    (fun L hL => by
      have h1 : k ⟨e, hP.unit⟩ = 0 := by exact_mod_cast (hk ⟨e, hP.unit⟩).symm.trans hunit
      rw [hCmpo _ L hL, h1, neg_zero, translation_zero, Matrix.one_mul, h.mpo_unit L hL])
    (fun a L hL => by
      have h1 : r a + - -k a = -k ⟨dual a, hP.dual a.property⟩ := by
        have h2 := hind.add_dual h hd a
        rw [hk a, hk ⟨dual a, hP.dual a.property⟩] at h2
        have h3 : k a + k ⟨dual a, hP.dual a.property⟩ = -r a := by exact_mod_cast h2
        lia
      rw [hCmpo a L hL, hCmpo _ L hL, Matrix.conjTranspose_mul, conjTranspose_translation,
        h.conjTranspose_mpo a L hL, Matrix.mul_assoc, ← translation_mul_mpo_comm,
        ← Matrix.mul_assoc, ← translation_add, h1]
      rfl)
    (fun a ha => by
      by_contra! hall
      refine ha (Subtype.ext (h.eq_unit_of_scalar a (-k a) 1 fun L hL => ?_))
      rw [← hCmpo a L hL, hall L hL, one_pow, one_smul])
  obtain ⟨n, hn⟩ := hP.exists_nat_sum_sq_eq_mul h.isFusionRing hadj
  refine ⟨n * m, ?_⟩
  rw [hn, Nat.cast_mul, ← hm]
  simp only [hP.perronFrobeniusDim_restrictFusion h.isFusionRing]

/-- **Quantum dimensions are square roots of integers.** Every label of a matrix product operator
symmetry with fusion up to translations has an integral square `d_a²`. -/
theorem exists_nat_eq_sq_perronFrobeniusDim (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) (a : ι) : ∃ n : ℕ, perronFrobeniusDim N a ^ 2 = n := by
  obtain ⟨m, hm⟩ := h.exists_nat_eq_sum_sq_perronFrobeniusDim hd
  exact h.isFusionRing.exists_nat_eq_sq_perronFrobeniusDim_of_sum_sq hm a

/-- **No Fibonacci symmetry, even up to translations.** If a label of a matrix product operator
symmetry satisfies `a × a = e + n a` up to translations of the channels, then `n = 0`. -/
theorem eq_zero_of_sq_eq_unit_add (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {a : ι} {n : ℕ}
    (ha : ∀ c, N a a c = (if c = e then 1 else 0) + if c = a then n else 0) : n = 0 := by
  obtain ⟨m, hm⟩ := h.exists_nat_eq_sum_sq_perronFrobeniusDim hd
  exact h.isFusionRing.eq_zero_of_sq_eq_unit_add hm ha

end IsMPOFusionUpToTranslation

end MPOTensor
