/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Ising.IsingGSymbol
public import TNLean.MPS.MPDO.Fusion.FusionIsometryChannels

/-!
# The Ising F-symbols as fusion isometries

The letters of the Ising operator tensors `A_1, A_ψ, A_σ` are F-symbols
(`IsingTwist.isingBlock_apply_eq_fSymbol`), and so are the isometries which decompose their
products: with bond letters `p = (x, w)`, `q = (w, y)` and `z = (x, y)`,

`(V_{ab}^c)_{(p,q),z} = F^{aby}_{x,cw}`.

The columns are orthonormal by the unitarity of the F-symbols, and the pentagon equation says that
the stacked letters are the sum of the conjugated letters of the fusion products,

`∑_j A_a^{hj} ⊗ A_b^{jk} = ∑_c N_{ab}^c V_{ab}^c A_c^{hk} (V_{ab}^c)†`,

with no remainder. Both identities are decided over `ℤ[√2]`.

**Source.** The F-symbols are those of arXiv:1511.08090, Appendix D.2, lines 1305--1323; the zipper
form of the pentagon equation is in the section "Associativity and the pentagon equation",
lines 237--300, of the same paper.

## Main definitions

* `IsingTwist.isingFusionIso`: the isometry `V_{ab}^c`.
* `IsingTwist.isingFusionIsometries`: the exact fusion decomposition of the Ising tensors.

## Main results

* `IsingTwist.isingFSymbolZ_pentagon`: the pentagon equation of the Ising F-symbols.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker

namespace IsingTwist

open MPOTensor Zsqrtd

/-! ### The pentagon equation -/

private theorem isingFusion_swap : ∀ a b c : Fin 3, isingFusion a b c = isingFusion a c b := by
  decide +kernel

private theorem fusion_pos_of_fSymbol_ne_zero {a b c d e f : Fin 3}
    (h : isingFSymbolZ a b c d e f ≠ 0) :
    0 < isingFusion a b e ∧ 0 < isingFusion c d e ∧ 0 < isingFusion a d f ∧
      0 < isingFusion b c f :=
  not_imp_comm.1 (fun h' ↦ ite_eq_right h') h

private theorem pentagon_of_admissible : ∀ a w x : Fin 3, 0 < isingFusion a w x →
    ∀ b y, 0 < isingFusion b y w → ∀ r u, 0 < isingFusion r u x →
    ∀ w', 0 < isingFusion a u w' → ∀ v, 0 < isingFusion b v w' → 0 < isingFusion y r v →
    sqrtd * (isingFSymbolZ a w r u x w' * isingFSymbolZ b y r w' w v) =
      ∑ c, isingFSymbolZ a b y x c w * isingFSymbolZ c y r u x v *
        isingFSymbolZ a b v u c w' := by
  decide +kernel

/-- **The pentagon equation of the Ising F-symbols**, for the symbols scaled by `√2`:
`F^{awr}_{u,xw'} F^{byr}_{w',wv} = ∑_c F^{aby}_{x,cw} F^{cyr}_{u,xv} F^{abv}_{u,cw'}`.

Source: arXiv:1511.08090, section "Associativity and the pentagon equation", lines 237--300, with
the F-symbols of lines 1314--1321. -/
theorem isingFSymbolZ_pentagon (a b x u v y w w' r : Fin 3) :
    sqrtd * (isingFSymbolZ a w r u x w' * isingFSymbolZ b y r w' w v) =
      ∑ c, isingFSymbolZ a b y x c w * isingFSymbolZ c y r u x v *
        isingFSymbolZ a b v u c w' := by
  by_cases h : 0 < isingFusion a w x ∧ 0 < isingFusion b y w ∧ 0 < isingFusion r u x ∧
      0 < isingFusion a u w' ∧ 0 < isingFusion b v w' ∧ 0 < isingFusion y r v
  · exact pentagon_of_admissible a w x h.1 b y h.2.1 r u h.2.2.1 w' h.2.2.2.1 v h.2.2.2.2.1
      h.2.2.2.2.2
  · have hl : isingFSymbolZ a w r u x w' * isingFSymbolZ b y r w' w v = 0 := by
      by_contra hne
      have h1 := fusion_pos_of_fSymbol_ne_zero (left_ne_zero_of_mul hne)
      have h2 := fusion_pos_of_fSymbol_ne_zero (right_ne_zero_of_mul hne)
      exact h ⟨h1.1, h2.1, h1.2.1, h1.2.2.1, isingFusion_swap b w' v ▸ h2.2.2.1, h2.2.2.2⟩
    rw [hl, mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_contra hne
    have h1 := fusion_pos_of_fSymbol_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have h2 := fusion_pos_of_fSymbol_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have h3 := fusion_pos_of_fSymbol_ne_zero (right_ne_zero_of_mul hne)
    exact h ⟨isingFusion_swap a x w ▸ h1.2.2.1, h1.2.2.2, h2.2.1, h3.2.2.1, h3.2.2.2, h2.2.2.2⟩

theorem isingFSymbol_pentagon (a b x u v y w w' r : Fin 3) :
    isingFSymbol a w r u x w' * isingFSymbol b y r w' w v =
      ∑ c, isingFSymbol a b y x c w * isingFSymbol c y r u x v * isingFSymbol a b v u c w' := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have h := congrArg zsqrt2ToComplex (isingFSymbolZ_pentagon a b x u v y w w' r)
  simp only [map_mul, map_sum, zsqrt2ToComplex_sqrtd] at h
  calc _ = (Real.sqrt 2 : ℂ)⁻¹ ^ 3 * ((Real.sqrt 2 : ℂ) *
        (zsqrt2ToComplex (isingFSymbolZ a w r u x w') *
          zsqrt2ToComplex (isingFSymbolZ b y r w' w v))) := by
        simp only [isingFSymbol]; field_simp
    _ = _ := by
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by simp only [isingFSymbol]; ring

/-! ### The fusion isometries -/

/-- The fusion isometry `V_{ab}^c`: at bond letters `p = (x, w)`, `q = (w, y)`, `z = (x, y)` its
entry is the F-symbol `F^{aby}_{x,cw}`. -/
def isingFusionIso (a b c : Fin 3) :
    Matrix (Fin (isingDim a) × Fin (isingDim b)) (Fin (isingDim c)) ℂ :=
  Matrix.of fun p z ↦
    if (isingBondLetter a p.1).2 = (isingBondLetter b p.2).1 ∧
        isingBondLetter c z = ((isingBondLetter a p.1).1, (isingBondLetter b p.2).2) then
      isingFSymbol a b (isingBondLetter b p.2).2 (isingBondLetter a p.1).1 c
        (isingBondLetter a p.1).2
    else 0

/-- The fusion isometry scaled by `√2`, over `ℤ[√2]`. -/
private def fusionIsoZ (a b c : Fin 3) (p : Fin (isingDim a)) (q : Fin (isingDim b))
    (z : Fin (isingDim c)) : ℤ√2 :=
  if (isingBondLetter a p).2 = (isingBondLetter b q).1 ∧
      isingBondLetter c z = ((isingBondLetter a p).1, (isingBondLetter b q).2) then
    isingFSymbolZ a b (isingBondLetter b q).2 (isingBondLetter a p).1 c (isingBondLetter a p).2
  else 0

private theorem fusionIsoZ_orthogonal : ∀ (a b c c' : Fin 3) (z : Fin (isingDim c))
    (z' : Fin (isingDim c')), ∑ p, ∑ q, fusionIsoZ a b c p q z * fusionIsoZ a b c' p q z' =
      if 0 < isingFusion a b c ∧ c = c' ∧ z.val = z'.val then 2 else 0 := by
  decide +kernel

private theorem isingFusionIso_apply (a b c : Fin 3) (p : Fin (isingDim a) × Fin (isingDim b))
    (z : Fin (isingDim c)) : isingFusionIso a b c p z =
      (Real.sqrt 2 : ℂ)⁻¹ * zsqrt2ToComplex (fusionIsoZ a b c p.1 p.2 z) := by
  simp only [isingFusionIso, fusionIsoZ, Matrix.of_apply, isingFSymbol]
  split_ifs <;> simp

private theorem star_isingFSymbol (a b c d e f : Fin 3) :
    star (isingFSymbol a b c d e f) = isingFSymbol a b c d e f := by
  simp [isingFSymbol, zsqrt2ToComplex]

private theorem star_isingFusionIso (a b c : Fin 3) (p : Fin (isingDim a) × Fin (isingDim b))
    (z : Fin (isingDim c)) : star (isingFusionIso a b c p z) = isingFusionIso a b c p z := by
  simp only [isingFusionIso, Matrix.of_apply]
  split_ifs
  · exact star_isingFSymbol _ _ _ _ _ _
  · exact star_zero _

private theorem isingFusionIso_conjTranspose_mul_apply (a b c c' : Fin 3) (z : Fin (isingDim c))
    (z' : Fin (isingDim c')) : ((isingFusionIso a b c)ᴴ * isingFusionIso a b c') z z' =
      if 0 < isingFusion a b c ∧ c = c' ∧ z.val = z'.val then 1 else 0 := by
  have hs : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h := congrArg zsqrt2ToComplex (fusionIsoZ_orthogonal a b c c' z z')
  simp only [map_mul, map_sum] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc _ = ∑ p, ∑ q, (1 / 2 : ℂ) * (zsqrt2ToComplex (fusionIsoZ a b c p q z) *
        zsqrt2ToComplex (fusionIsoZ a b c' p q z')) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Matrix.conjTranspose_apply, star_isingFusionIso, isingFusionIso_apply,
          isingFusionIso_apply, ← hs]
        ring
    _ = _ := by
        simp only [← Finset.mul_sum, h]
        split_ifs <;> simp [map_ofNat]

private theorem existsUnique_bondLetter : ∀ a b c u l m : Fin 3,
    isingFSymbolZ a b l u c m ≠ 0 → ∃! z, isingBondLetter c z = (u, l) := by
  unfold ExistsUnique
  decide +kernel

private theorem existsUnique_label : ∀ b y r w w' v : Fin 3, isingFSymbolZ b y r w' w v ≠ 0 →
    ∃! j, isingLeft j = w ∧ isingRho j = r ∧ isingRight j = w' := by
  unfold ExistsUnique
  decide +kernel

private theorem fSymbolZ_ne_zero {a b c d e f : Fin 3} (h : isingFSymbol a b c d e f ≠ 0) :
    isingFSymbolZ a b c d e f ≠ 0 := fun h' ↦ h (by simp [isingFSymbol, h'])

/-- A sum over an index determined by a condition is the summand, if the summand vanishes whenever
the condition does not determine the index. -/
private theorem sum_ite_of_existsUnique {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (x : ℂ) (h : x ≠ 0 → ∃! i, p i) : ∑ i, (if p i then x else 0) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨i, hi, huniq⟩ := h hx
    rw [Fintype.sum_eq_single i fun j hj ↦ ite_eq_right fun hp ↦ hj (huniq j hp)]
    exact ite_eq_left hi

/-- The bond letters and labels at which a stacked letter of the Ising tensors can be nonzero. -/
private def Compatible {a b : Fin 3} (h k : Fin 10) (p p' : Fin (isingDim a))
    (q q' : Fin (isingDim b)) : Prop :=
  isingRho h = isingRho k ∧
    (isingLeft h = (isingBondLetter a p).1 ∧ isingLeft k = (isingBondLetter b q).2 ∧
      (isingBondLetter a p).2 = (isingBondLetter b q).1) ∧
    (isingRight h = (isingBondLetter a p').1 ∧ isingRight k = (isingBondLetter b q').2 ∧
      (isingBondLetter a p').2 = (isingBondLetter b q').1)

private instance {a b : Fin 3} (h k : Fin 10) (p p' : Fin (isingDim a)) (q q' : Fin (isingDim b)) :
    Decidable (Compatible h k p p' q q') :=
  inferInstanceAs (Decidable (_ ∧ (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _)))

private theorem sum_isingBlock (a b : Fin 3) (h k : Fin 10) (p p' : Fin (isingDim a))
    (q q' : Fin (isingDim b)) :
    ∑ j, isingBlock a (h, j) p p' * isingBlock b (j, k) q q' =
      if Compatible h k p p' q q' then
        isingFSymbol a (isingBondLetter a p).2 (isingRho h) (isingRight h) (isingLeft h)
            (isingBondLetter a p').2 *
          isingFSymbol b (isingLeft k) (isingRho h) (isingBondLetter a p').2
            (isingBondLetter a p).2 (isingRight k)
      else 0 := by
  have hterm : ∀ j, isingBlock a (h, j) p p' * isingBlock b (j, k) q q' =
      if Compatible h k p p' q q' then
        (if isingLeft j = (isingBondLetter a p).2 ∧ isingRho j = isingRho h ∧
            isingRight j = (isingBondLetter a p').2 then
          isingFSymbol a (isingBondLetter a p).2 (isingRho h) (isingRight h) (isingLeft h)
              (isingBondLetter a p').2 *
            isingFSymbol b (isingLeft k) (isingRho h) (isingBondLetter a p').2
              (isingBondLetter a p).2 (isingRight k)
        else 0)
      else 0 := fun j ↦ by
    rw [isingBlock_apply_eq_fSymbol, isingBlock_apply_eq_fSymbol, ite_zero_mul_ite_zero]
    simp only [Prod.ext_iff]
    by_cases hj : isingLeft j = (isingBondLetter a p).2 ∧ isingRho j = isingRho h ∧
        isingRight j = (isingBondLetter a p').2
    · obtain ⟨h₁, h₂, h₃⟩ := hj
      rw [h₁, h₂, h₃]
      simp only [true_and, and_true, ite_true]
      refine ite_congr (propext ⟨?_, ?_⟩) (fun _ ↦ rfl) fun _ ↦ rfl <;> grind [Compatible]
    · rw [ite_eq_right hj, ite_self]
      exact ite_eq_right (by grind)
  simp only [hterm]
  split_ifs with hc
  · exact sum_ite_of_existsUnique _ _ fun hne ↦
      existsUnique_label _ _ _ _ _ _ (fSymbolZ_ne_zero (right_ne_zero_of_mul hne))
  · exact Finset.sum_const_zero

private theorem isingFusionIso_conj_apply (a b c : Fin 3) (h k : Fin 10) (p p' : Fin (isingDim a))
    (q q' : Fin (isingDim b)) :
    (isingFusionIso a b c * isingBlock c (h, k) * (isingFusionIso a b c)ᴴ) (p, q) (p', q') =
      if Compatible h k p p' q q' then
        isingFSymbol a b (isingLeft k) (isingLeft h) c (isingBondLetter a p).2 *
            isingFSymbol c (isingLeft k) (isingRho h) (isingRight h) (isingLeft h) (isingRight k) *
          isingFSymbol a b (isingRight k) (isingRight h) c (isingBondLetter a p').2
      else 0 := by
  have hterm : ∀ z z', isingFusionIso a b c (p, q) z * isingBlock c (h, k) z z' *
      star (isingFusionIso a b c (p', q') z') =
      if isingBondLetter c z = (isingLeft h, isingLeft k) then
        (if isingBondLetter c z' = (isingRight h, isingRight k) then
          (if Compatible h k p p' q q' then
            isingFSymbol a b (isingLeft k) (isingLeft h) c (isingBondLetter a p).2 *
                isingFSymbol c (isingLeft k) (isingRho h) (isingRight h) (isingLeft h)
                  (isingRight k) *
              isingFSymbol a b (isingRight k) (isingRight h) c (isingBondLetter a p').2
          else 0)
        else 0)
      else 0 := fun z z' ↦ by
    rw [star_isingFusionIso, isingBlock_apply_eq_fSymbol]
    simp only [isingFusionIso, Matrix.of_apply, Prod.ext_iff]
    split_ifs <;> grind [Compatible]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, hterm]
  by_cases hc : Compatible h k p p' q q'
  · simp only [hc, ite_true]
    rw [Finset.sum_comm]
    set x := isingFSymbol a b (isingLeft k) (isingLeft h) c (isingBondLetter a p).2 *
      isingFSymbol c (isingLeft k) (isingRho h) (isingRight h) (isingLeft h) (isingRight k) *
        isingFSymbol a b (isingRight k) (isingRight h) c (isingBondLetter a p').2 with hx
    have h₂ : ∑ z', (if isingBondLetter c z' = (isingRight h, isingRight k) then x else 0) = x :=
      sum_ite_of_existsUnique _ _ fun hne ↦ existsUnique_bondLetter _ _ _ _ _ _
        (fSymbolZ_ne_zero (right_ne_zero_of_mul (hx ▸ hne)))
    have h₁ : ∑ z, (if isingBondLetter c z = (isingLeft h, isingLeft k) then x else 0) = x :=
      sum_ite_of_existsUnique _ _ fun hne ↦ existsUnique_bondLetter _ _ _ _ _ _
        (fSymbolZ_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul (hx ▸ hne))))
    refine Eq.trans (Finset.sum_congr rfl fun z _ ↦ ?_) h₁
    split_ifs
    · exact h₂
    · exact Finset.sum_const_zero
  · simp [hc]

/-- **The Ising tensors have an exact fusion decomposition**, with the F-symbols as isometries and
unit weights. -/
def isingFusionIsometries :
    FusionIsometries isingBlock fun a b c ↦ Fin (isingFusion a b c) where
  weight _ := 1
  weight_pos _ := one_pos
  iso {a b c} _ := isingFusionIso a b c
  iso_conjTranspose_mul_self {a b c} x := by
    ext z z'
    rw [isingFusionIso_conjTranspose_mul_apply]
    simp [x.pos, Matrix.one_apply, Fin.ext_iff]
  iso_conjTranspose_mul_of_ne {a b} := by
    rintro ⟨c, x⟩ ⟨c', x'⟩ hne
    ext z z'
    rw [isingFusionIso_conjTranspose_mul_apply, Matrix.zero_apply, ite_eq_right]
    rintro ⟨-, rfl, -⟩
    have h : ∀ a b c : Fin 3, isingFusion a b c ≤ 1 := by decide +kernel
    exact hne (by rw [show x = x' from Fin.ext (by have := h a b c; omega)])
  sum_kronecker a b h k := by
    ext ⟨p, q⟩ ⟨p', q'⟩
    have hsum : ∀ c, ∑ x : Fin (isingFusion a b c), ((1 : ℝ) : ℂ) •
        (isingFusionIso a b c * isingBlock c (h, k) * (isingFusionIso a b c)ᴴ) =
        isingFusionIso a b c * isingBlock c (h, k) * (isingFusionIso a b c)ᴴ := fun c ↦ by
      have hle : ∀ a b c : Fin 3, isingFusion a b c ≤ 1 := by decide +kernel
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_one, one_smul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hle a b c) with h0 | h0
      · have hV : isingFusionIso a b c = 0 := by
          ext x z
          simp [isingFusionIso, isingFSymbol, isingFSymbolZ, h0]
        simp [hV]
      · rw [h0, one_smul]
    simp only [hsum]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, isingFusionIso_conj_apply,
      sum_isingBlock]
    split_ifs with hc
    · exact isingFSymbol_pentagon _ _ _ _ _ _ _ _ _
    · exact Finset.sum_const_zero.symm

end IsingTwist
