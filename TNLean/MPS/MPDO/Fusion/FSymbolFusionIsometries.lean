/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.FusionIsometryChannels
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum

/-!
# Fusion isometries from multiplicity-free F-symbols

Let `N_{ab}^c ∈ {0, 1}` be fusion multiplicities and let `F^{aby}_{x,cw}` be a family of complex
numbers which vanishes off the admissible labels, has orthonormal columns and satisfies the
pentagon equation

`F^{awr}_{u,xw'} F^{byr}_{w',wv} = ∑_c F^{aby}_{x,cw} F^{cyr}_{u,xv} conj(F^{abv}_{u,cw'})`.

The string-net operator tensor `M_a` has as bond letters the pairs `(x, w)` with `N_{aw}^x ≠ 0`,
as physical letters the triples `(x, r, u)` of an upper-left object, a register and an upper-right
object, and as entries the F-symbols. The same F-symbols are isometries `V_{ab}^c` from the bond
space of `M_c` to that of `M_a ⊗ M_b`, and the pentagon equation is the exact fusion decomposition

`∑_j M_a^{hj} ⊗ M_b^{jk} = ∑_c N_{ab}^c V_{ab}^c M_c^{hk} (V_{ab}^c)†`.

In the source each physical letter carries only a plaquette and an edge label, the pair `(x, r)`.
The periodic operators of that tensor are the restrictions of those of `M_a` to the
configurations in which the right object of a letter is the left object of the next one, so they
obey the same fusion rules. Its stacked letters are not an exact direct sum: the decomposition
holds only up to a remainder with no trace.

**Source.** arXiv:1511.08090, section "Associativity and the pentagon equation", lines 237--300,
for the zipper form of the pentagon equation, and lines 1262--1268 for the string-net tensors.

## Main definitions

* `MPOTensor.IsMultiplicityFreeFSymbol`: the hypotheses above.
* `MPOTensor.fSymbolTensor`: the operator tensor `M_a` on triples.
* `MPOTensor.fSymbolPairTensor`: the operator tensor on pairs `(x, r)`.
* `MPOTensor.IsMultiplicityFreeFSymbol.fusionIsometries`: the exact fusion decomposition.

## Main results

* `MPOTensor.IsMultiplicityFreeFSymbol.mpo_mul_mpo`: the fusion rules of the periodic operators on
  triples.
* `MPOTensor.mpo_fSymbolPairTensor`: the periodic operators on pairs are restrictions of those on
  triples.
* `MPOTensor.IsMultiplicityFreeFSymbol.mpo_fSymbolPairTensor_mul`: the fusion rules of the periodic
  operators on pairs.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker

namespace MPOTensor

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **Multiplicity-free F-symbols.** The multiplicities `N a b c = N_{ab}^c` are at most one, and
`F a b y x c w = F^{aby}_{x,cw}` vanishes unless `c` occurs in `a ⊗ b`, `x` in `c ⊗ y` and in
`a ⊗ w`, and `w` in `b ⊗ y`; its columns are orthonormal, and it satisfies the pentagon equation.

Source: arXiv:1511.08090, lines 237--300. -/
structure IsMultiplicityFreeFSymbol (N : Λ → Λ → Λ → ℕ) (F : Λ → Λ → Λ → Λ → Λ → Λ → ℂ) :
    Prop where
  le_one : ∀ a b c, N a b c ≤ 1
  admissible : ∀ {a b y x c w}, F a b y x c w ≠ 0 →
    N a b c ≠ 0 ∧ N c y x ≠ 0 ∧ N a w x ≠ 0 ∧ N b y w ≠ 0
  orthonormal : ∀ {a b y x c c'}, N a b c ≠ 0 → N c y x ≠ 0 → N a b c' ≠ 0 → N c' y x ≠ 0 →
    ∑ w, star (F a b y x c w) * F a b y x c' w = if c = c' then 1 else 0
  pentagon : ∀ a b x u v y w w' r, F a w r u x w' * F b y r w' w v =
    ∑ c, F a b y x c w * F c y r u x v * star (F a b v u c w')

variable {N : Λ → Λ → Λ → ℕ} {F : Λ → Λ → Λ → Λ → Λ → Λ → ℂ} {P : Λ → Type*}
  (e : ∀ a, P a ≃ {p : Λ × Λ // N a p.2 p.1 ≠ 0}) {H : Type*} (t : H → Λ × Λ × Λ)

omit [Fintype Λ] in
variable (F) in
/-- The string-net operator tensor with F-symbol entries. The bond letters `e a p = (x, w)` of the
label `a` are the pairs with `N_{aw}^x ≠ 0`; a physical letter `h` carries the triple
`t h = (x, r, u)` of its upper-left object, its register and its upper-right object.

Source: arXiv:1511.08090, lines 1262--1268. -/
def fSymbolTensor (a : Λ) : MPTensor (H × H) (P a) := fun v ↦ Matrix.of fun p p' ↦
  if (t v.1).2.1 = (t v.2).2.1 ∧ (e a p).val = ((t v.1).1, (t v.2).1) ∧
      (e a p').val = ((t v.1).2.2, (t v.2).2.2) then
    F a (t v.2).1 (t v.1).2.1 (t v.1).2.2 (t v.1).1 (t v.2).2.2
  else 0

/-- A sum over an index determined by a condition is the summand, if the summand vanishes whenever
the condition does not determine the index. -/
private theorem sum_ite_of_existsUnique {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (x : ℂ) (h : x ≠ 0 → ∃! i, p i) : ∑ i, (if p i then x else 0) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨i, hi, huniq⟩ := h hx
    rw [Fintype.sum_eq_single i fun j hj ↦ ite_eq_right fun hp ↦ hj (huniq j hp)]
    exact ite_eq_left hi

omit [Fintype Λ] [DecidableEq Λ] in
private theorem existsUnique_letter {a x w : Λ} (h : N a w x ≠ 0) : ∃! p, (e a p).val = (x, w) :=
  ⟨(e a).symm ⟨(x, w), h⟩, by simp, fun p hp ↦ by
    rw [Equiv.eq_symm_apply]; exact Subtype.ext hp⟩

variable (F) in
/-- The fusion isometry `V_{ab}^c`: at the bond letters `p = (x, w)`, `q = (w, y)` and `z = (x, y)`
its entry is `F^{aby}_{x,cw}`. -/
def fSymbolIso (a b c : Λ) : Matrix (P a × P b) (P c) ℂ := Matrix.of fun p z ↦
  if (e a p.1).val.2 = (e b p.2).val.1 ∧ (e c z).val = ((e a p.1).val.1, (e b p.2).val.2) then
    F a b (e b p.2).val.2 (e a p.1).val.1 c (e a p.1).val.2
  else 0

namespace IsMultiplicityFreeFSymbol

variable (hF : IsMultiplicityFreeFSymbol N F) [∀ a, Fintype (P a)]
include hF

private theorem iso_conjTranspose_mul_apply {a b c c' : Λ} (hc : N a b c ≠ 0) (hc' : N a b c' ≠ 0)
    (z : P c) (z' : P c') : ((fSymbolIso F e a b c)ᴴ * fSymbolIso F e a b c') z z' =
      if c = c' ∧ (e c z).val = (e c' z').val then 1 else 0 := by
  have hterm : ∀ p q, (fSymbolIso F e a b c)ᴴ z (p, q) * fSymbolIso F e a b c' (p, q) z' =
      if (e c z).val = (e c' z').val then
        ∑ w, (if (e a p).val = ((e c z).val.1, w) then (if (e b q).val = (w, (e c z).val.2) then
          star (F a b (e c z).val.2 (e c z).val.1 c w) * F a b (e c z).val.2 (e c z).val.1 c' w
        else 0) else 0) else 0 := fun p q ↦ by
    rw [Matrix.conjTranspose_apply, fSymbolIso, fSymbolIso, Matrix.of_apply, Matrix.of_apply,
      Fintype.sum_eq_single (e a p).val.2 fun w hw ↦ ite_eq_right fun h ↦
        hw (congrArg Prod.snd h).symm]
    simp only [Prod.ext_iff]
    split_ifs <;> grind [star_zero]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hterm]
  by_cases h : (e c z).val = (e c' z').val
  · simp only [h, ite_true, and_true]
    have hz' := (e c' z').property
    have hz : N c (e c' z').val.2 (e c' z').val.1 ≠ 0 := h ▸ (e c z).property
    rw [← hF.orthonormal hc hz hc' hz', Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    set g := star (F a b (e c' z').val.2 (e c' z').val.1 c w) *
      F a b (e c' z').val.2 (e c' z').val.1 c' w with hg
    have hadm := fun hne : g ≠ 0 ↦ hF.admissible (right_ne_zero_of_mul (hg ▸ hne))
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
      (sum_ite_of_existsUnique (fun p ↦ (e a p).val = ((e c' z').val.1, w)) g fun hne ↦
        existsUnique_letter e (hadm hne).2.2.1)
    split_ifs
    · exact sum_ite_of_existsUnique _ g fun hne ↦ existsUnique_letter e (hadm hne).2.2.2
    · exact Finset.sum_const_zero
  · simp [h]

/-- The bond letters and physical letters at which a stacked letter can be nonzero. -/
private def Compatible {a b : Λ} (h k : H) (p p' : P a) (q q' : P b) : Prop :=
  (t h).2.1 = (t k).2.1 ∧
    ((t h).1 = (e a p).val.1 ∧ (t k).1 = (e b q).val.2 ∧ (e a p).val.2 = (e b q).val.1) ∧
    ((t h).2.2 = (e a p').val.1 ∧ (t k).2.2 = (e b q').val.2 ∧ (e a p').val.2 = (e b q').val.1)

omit [∀ a, Fintype (P a)] in
private theorem sum_fSymbolTensor [Fintype H] (ht : Function.Injective t)
    (ht' : ∀ x r u, N x r u ≠ 0 → ∃ h, t h = (x, r, u)) (a b : Λ) (h k : H)
    (p p' : P a) (q q' : P b) [Decidable (Compatible e t h k p p' q q')] :
    ∑ j, fSymbolTensor F e t a (h, j) p p' * fSymbolTensor F e t b (j, k) q q' =
      if Compatible e t h k p p' q q' then
        F a (e a p).val.2 (t h).2.1 (t h).2.2 (t h).1 (e a p').val.2 *
          F b (t k).1 (t h).2.1 (e a p').val.2 (e a p).val.2 (t k).2.2
      else 0 := by
  have hterm : ∀ j, fSymbolTensor F e t a (h, j) p p' * fSymbolTensor F e t b (j, k) q q' =
      if Compatible e t h k p p' q q' then
        (if t j = ((e a p).val.2, (t h).2.1, (e a p').val.2) then
          F a (e a p).val.2 (t h).2.1 (t h).2.2 (t h).1 (e a p').val.2 *
            F b (t k).1 (t h).2.1 (e a p').val.2 (e a p).val.2 (t k).2.2
        else 0)
      else 0 := fun j ↦ by
    simp only [fSymbolTensor, Matrix.of_apply, Compatible, Prod.ext_iff]
    split_ifs <;> grind
  simp only [hterm]
  split_ifs with hc
  · refine sum_ite_of_existsUnique _ _ fun hne ↦ ?_
    obtain ⟨j, hj⟩ := ht' _ _ _ (hF.admissible (right_ne_zero_of_mul hne)).2.1
    exact ⟨j, hj, fun j' hj' ↦ ht (hj'.trans hj.symm)⟩
  · exact Finset.sum_const_zero

private theorem iso_conj_apply (a b c : Λ) (h k : H) (p p' : P a) (q q' : P b)
    [Decidable (Compatible e t h k p p' q q')] :
    (fSymbolIso F e a b c * fSymbolTensor F e t c (h, k) * (fSymbolIso F e a b c)ᴴ)
        (p, q) (p', q') =
      if Compatible e t h k p p' q q' then
        F a b (t k).1 (t h).1 c (e a p).val.2 *
            F c (t k).1 (t h).2.1 (t h).2.2 (t h).1 (t k).2.2 *
          star (F a b (t k).2.2 (t h).2.2 c (e a p').val.2)
      else 0 := by
  have hterm : ∀ z z', fSymbolIso F e a b c (p, q) z * fSymbolTensor F e t c (h, k) z z' *
      star (fSymbolIso F e a b c (p', q') z') =
      if (e c z).val = ((t h).1, (t k).1) then
        (if (e c z').val = ((t h).2.2, (t k).2.2) then
          (if Compatible e t h k p p' q q' then
            F a b (t k).1 (t h).1 c (e a p).val.2 *
                F c (t k).1 (t h).2.1 (t h).2.2 (t h).1 (t k).2.2 *
              star (F a b (t k).2.2 (t h).2.2 c (e a p').val.2)
          else 0)
        else 0)
      else 0 := fun z z' ↦ by
    simp only [fSymbolIso, fSymbolTensor, Matrix.of_apply, Compatible, Prod.ext_iff]
    split_ifs <;> grind [star_zero]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, hterm]
  by_cases hc : Compatible e t h k p p' q q'
  · simp only [hc, ite_true]
    rw [Finset.sum_comm]
    set x := F a b (t k).1 (t h).1 c (e a p).val.2 *
      F c (t k).1 (t h).2.1 (t h).2.2 (t h).1 (t k).2.2 *
        star (F a b (t k).2.2 (t h).2.2 c (e a p').val.2) with hx
    refine Eq.trans (Finset.sum_congr rfl fun z _ ↦ ?_) (sum_ite_of_existsUnique
      (fun z ↦ (e c z).val = ((t h).1, (t k).1)) x fun hne ↦ existsUnique_letter e
        (hF.admissible (left_ne_zero_of_mul (left_ne_zero_of_mul (hx ▸ hne)))).2.1)
    split_ifs
    · exact sum_ite_of_existsUnique _ _ fun hne ↦ existsUnique_letter e
        (hF.admissible (star_ne_zero.1 (right_ne_zero_of_mul (hx ▸ hne)))).2.1
    · exact Finset.sum_const_zero
  · simp [hc]

/-- **The string-net tensors have an exact fusion decomposition**, with the F-symbols as
isometries and unit weights: the pentagon equation read on the stacked letters. The tensors `M a`
are given together with their F-symbol entries, and their physical letters are distinct triples,
among them all `(x, r, u)` with `N_{xr}^u ≠ 0`.

Source: arXiv:1511.08090, lines 237--300. -/
def fusionIsometries [∀ a, DecidableEq (P a)] [Fintype H] (ht : Function.Injective t)
    (ht' : ∀ x r u, N x r u ≠ 0 → ∃ h, t h = (x, r, u)) {M : ∀ a, MPTensor (H × H) (P a)}
    (hM : ∀ a, M a = fSymbolTensor F e t a) :
    FusionIsometries M fun a b c ↦ Fin (N a b c) where
  weight _ := 1
  weight_pos _ := one_pos
  iso {a b c} _ := fSymbolIso F e a b c
  iso_conjTranspose_mul_self {a b c} x := by
    ext z z'
    rw [hF.iso_conjTranspose_mul_apply e x.pos.ne' x.pos.ne']
    simp only [true_and, Matrix.one_apply, ← Subtype.ext_iff, (e c).injective.eq_iff]
  iso_conjTranspose_mul_of_ne {a b} := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ hne
    ext z z'
    rw [hF.iso_conjTranspose_mul_apply e x.pos.ne' x'.pos.ne', Matrix.zero_apply, ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hne (by rw [show x = x' from Fin.ext (by have := hF.le_one a b c; omega)])
  sum_kronecker a b h k := by
    classical
    simp only [hM]
    ext ⟨p, q⟩ ⟨p', q'⟩
    have hsum : ∀ c, ∑ x : Fin (N a b c), ((1 : ℝ) : ℂ) •
        (fSymbolIso F e a b c * fSymbolTensor F e t c (h, k) * (fSymbolIso F e a b c)ᴴ) =
        fSymbolIso F e a b c * fSymbolTensor F e t c (h, k) * (fSymbolIso F e a b c)ᴴ :=
      fun c ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_one, one_smul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hF.le_one a b c) with h0 | h0
      · have hV : fSymbolIso F e a b c = 0 := by
          ext x z
          rw [fSymbolIso, Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff]
          exact fun _ ↦ by_contra fun hne ↦ (hF.admissible hne).1 h0
        simp [hV]
      · rw [h0, one_smul]
    simp only [hsum, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      hF.sum_fSymbolTensor e t ht ht', fun c ↦ hF.iso_conj_apply e t a b c h k p p' q q']
    split_ifs with hc
    · exact hF.pentagon _ _ _ _ _ _ _ _ _
    · exact Finset.sum_const_zero.symm

/-- **Fusion rules of the operators on triples.** The periodic operators of tensors with F-symbol
entries obey `O_a O_b = ∑_c N_{ab}^c O_c` at every positive length.

Source: arXiv:1511.08090, lines 237--300. -/
theorem mpo_mul_mpo {D : Λ → ℕ} (e : ∀ a, Fin (D a) ≃ {p : Λ × Λ // N a p.2 p.1 ≠ 0})
    {H : Type*} [Fintype H] {t : H → Λ × Λ × Λ} (ht : Function.Injective t)
    (ht' : ∀ x r u, N x r u ≠ 0 → ∃ h, t h = (x, r, u)) {M : ∀ a, MPTensor (H × H) (Fin (D a))}
    (hM : ∀ a, M a = fSymbolTensor F e t a) (a b : Λ) {L : ℕ} (hL : 0 < L) :
    mpo (M a) L * mpo (M b) L = ∑ c, (N a b c : ℂ) • mpo (M c) L := by
  rw [(hF.fusionIsometries e t ht ht' hM).mpo_mul_mpo hL a b]
  simp [fusionIsometries]

end IsMultiplicityFreeFSymbol

/-! ### Physical letters without the right object -/

section Pair

variable {I : Type*} (s : I ≃ Λ × Λ)

omit [Fintype Λ] in
variable (F) in
/-- The string-net operator tensor as printed in the source: a physical letter `i` carries only
the pair `s i = (x, r)` of its upper-left object and its register, and the row of the bond letter
`(x, w)` is `F^{awr}_{u,xw'}` at the outgoing bond letter `(u, w')`.

Source: arXiv:1511.08090, lines 1262--1268. -/
def fSymbolPairTensor (a : Λ) : MPTensor (I × I) (P a) := fun v ↦ Matrix.of fun p p' ↦
  if (s v.1).2 = (s v.2).2 ∧ (e a p).val = ((s v.1).1, (s v.2).1) then
    F a (s v.2).1 (s v.1).2 (e a p').val.1 (s v.1).1 (e a p').val.2
  else 0

/-- The configuration of triples in which the right object of a letter is the left object of the
next letter of the ring. -/
def tripleConfig {L : ℕ} [NeZero L] (σ : Fin L → I) : Fin L → Λ × Λ × Λ :=
  fun l ↦ ((s (σ l)).1, (s (σ l)).2, (s (σ (l + 1))).1)

variable {D : Λ → ℕ} (e : ∀ a, Fin (D a) ≃ {p : Λ × Λ // N a p.2 p.1 ≠ 0})

omit [Fintype Λ] in
/-- The periodic operators on pairs are the restrictions of the periodic operators on triples to
the configurations `tripleConfig`. -/
theorem mpo_fSymbolPairTensor (a : Λ) {L : ℕ} [NeZero L] (σ τ : Fin L → I) :
    mpo (fSymbolPairTensor F e s a) L σ τ =
      mpo (fSymbolTensor F e id a) L (tripleConfig s σ) (tripleConfig s τ) := by
  rw [mpo_apply_eq_sum_cyclic, mpo_apply_eq_sum_cyclic]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : ∀ l, (e a (g l)).val = ((s (σ l)).1, (s (τ l)).1)
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp [fSymbolPairTensor, fSymbolTensor, tripleConfig, hg]
  · obtain ⟨l, hl⟩ := not_forall.1 hg
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [fSymbolPairTensor, hl]),
      Finset.prod_eq_zero (Finset.mem_univ l) (by simp [fSymbolTensor, tripleConfig, hl])]

omit [Fintype Λ] in
/-- The periodic operators on triples have nonzero matrix elements only between configurations
`tripleConfig`. -/
private theorem exists_tripleConfig_of_mpo_ne_zero (a : Λ) {L : ℕ} [NeZero L]
    (σ : Fin L → I) (η : Fin L → Λ × Λ × Λ)
    (h : mpo (fSymbolTensor F e id a) L (tripleConfig s σ) η ≠ 0) :
    ∃ τ, tripleConfig s τ = η := by
  rw [mpo_apply_eq_sum_cyclic] at h
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hl : ∀ l, (e a (g l)).val.2 = (η l).1 ∧ (e a (g (l + 1))).val.2 = (η l).2.2 := fun l ↦ by
    have := Finset.prod_ne_zero_iff.1 hg l (Finset.mem_univ l)
    rw [fSymbolTensor, Matrix.of_apply, ite_ne_right_iff] at this
    exact ⟨(Prod.ext_iff.1 this.1.2.1).2, (Prod.ext_iff.1 this.1.2.2).2⟩
  refine ⟨fun l ↦ s.symm ((η l).1, (η l).2.1), funext fun l ↦ ?_⟩
  simp only [tripleConfig, Equiv.apply_symm_apply]
  rw [← (hl (l + 1)).1, (hl l).2]

/-- **Fusion rules of the string-net operators.** The periodic operators of the string-net tensors
on pairs of a plaquette and an edge label obey `O_a O_b = ∑_c N_{ab}^c O_c` at every positive
length.

Source: arXiv:1511.08090, lines 237--300 and 1262--1268. -/
theorem IsMultiplicityFreeFSymbol.mpo_fSymbolPairTensor_mul [Fintype I]
    (hF : IsMultiplicityFreeFSymbol N F) (a b : Λ) {L : ℕ} (hL : 0 < L) :
    mpo (fSymbolPairTensor F e s a) L * mpo (fSymbolPairTensor F e s b) L =
      ∑ c, (N a b c : ℂ) • mpo (fSymbolPairTensor F e s c) L := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  have hinj : Function.Injective (tripleConfig s (L := L)) := fun σ τ h ↦ funext fun l ↦
    s.injective (Prod.ext (congrArg (fun x : Λ × Λ × Λ ↦ x.1) (congrFun h l))
      (congrArg (fun x : Λ × Λ × Λ ↦ x.2.1) (congrFun h l)))
  have hmul := hF.mpo_mul_mpo e (t := id) Function.injective_id (fun x r u _ ↦
    ⟨(x, r, u), rfl⟩) (fun _ ↦ rfl) a b hL
  ext σ τ
  have h := congrFun (congrFun hmul (tripleConfig s σ)) (tripleConfig s τ)
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, mpo_fSymbolPairTensor] at h ⊢
  refine Eq.trans (Fintype.sum_of_injective _ hinj _ _ (fun η hη ↦ ?_) fun _ ↦ rfl) h
  by_contra hne
  exact hη (exists_tripleConfig_of_mpo_ne_zero s e a σ η (left_ne_zero_of_mul hne))

end Pair

end MPOTensor
