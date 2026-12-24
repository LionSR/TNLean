/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Ising.IsingFSymbol
public import TNLean.MPS.MPDO.Fusion.FSymbolFusionIsometries

/-!
# The Ising F-symbols as fusion isometries

The letters of the Ising operator tensors `A_1, A_ψ, A_σ` are F-symbols
(`IsingTwist.isingBlock_apply_eq_fSymbol`), and so are the isometries which decompose their
products: with bond letters `p = (x, w)`, `q = (w, y)` and `z = (x, y)`,

`(V_{ab}^c)_{(p,q),z} = F^{aby}_{x,cw}`.

The columns are orthonormal by the unitarity of the F-symbols, and the pentagon equation says that
the stacked letters are the sum of the conjugated letters of the fusion products,

`∑_j A_a^{hj} ⊗ A_b^{jk} = ∑_c N_{ab}^c V_{ab}^c A_c^{hk} (V_{ab}^c)†`,

with no remainder (`MPOTensor.IsMultiplicityFreeFSymbol.fusionIsometries`). Both identities of the
F-symbols are decided over `ℤ[√2]`.

**Source.** The F-symbols are those of arXiv:1511.08090, Appendix D.2, lines 1305--1323; the zipper
form of the pentagon equation is in the section "Associativity and the pentagon equation",
lines 237--300, of the same paper.

## Main definitions

* `IsingTwist.isingFusionIsometries`: the exact fusion decomposition of the Ising tensors.

## Main results

* `IsingTwist.isingFSymbolZ_pentagon`: the pentagon equation of the Ising F-symbols.
* `IsingTwist.isMultiplicityFreeFSymbol_ising`: they are unitary and multiplicity-free.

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

private theorem isingFusion_rotate : ∀ a b c : Fin 3,
    isingFusion a b c = isingFusion c a b := by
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

private theorem isingFSymbolZ_orthogonal : ∀ a b y x c c' : Fin 3, isingFusion a b c ≠ 0 →
    isingFusion c y x ≠ 0 → isingFusion a b c' ≠ 0 → isingFusion c' y x ≠ 0 →
    ∑ w, isingFSymbolZ a b y x c w * isingFSymbolZ a b y x c' w = if c = c' then 2 else 0 := by
  decide +kernel

private theorem star_isingFSymbol (a b c d e f : Fin 3) :
    star (isingFSymbol a b c d e f) = isingFSymbol a b c d e f := by
  simp [isingFSymbol, zsqrt2ToComplex]

/-- **The Ising F-symbols are unitary solutions of the pentagon equation**, without
multiplicities.

Source: arXiv:1511.08090, Appendix D.2, lines 1305--1323. -/
theorem isMultiplicityFreeFSymbol_ising : IsMultiplicityFreeFSymbol isingFusion isingFSymbol where
  le_one := by decide +kernel
  admissible {a b y x c w} hne := by
    have h := fusion_pos_of_fSymbol_ne_zero (a := a) (b := b) (c := y) (d := x) (e := c) (f := w)
      fun h' ↦ hne (by simp [isingFSymbol, h'])
    exact ⟨h.1.ne', isingFusion_rotate y x c ▸ h.2.1.ne', isingFusion_swap a x w ▸ h.2.2.1.ne',
      h.2.2.2.ne'⟩
  orthonormal {a b y x c c'} h₁ h₂ h₃ h₄ := by
    have hs : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h := congrArg zsqrt2ToComplex (isingFSymbolZ_orthogonal a b y x c c' h₁ h₂ h₃ h₄)
    simp only [map_mul, map_sum] at h
    calc _ = ∑ w, (1 / 2 : ℂ) * (zsqrt2ToComplex (isingFSymbolZ a b y x c w) *
          zsqrt2ToComplex (isingFSymbolZ a b y x c' w)) := Finset.sum_congr rfl fun w _ ↦ by
            rw [star_isingFSymbol, isingFSymbol, isingFSymbol, ← hs]
            ring
      _ = _ := by
          rw [← Finset.mul_sum, h]
          split_ifs <;> simp [map_ofNat]
  pentagon a b x u v y w w' r := by
    simp only [star_isingFSymbol, isingFSymbol_pentagon]

/-- The bond letters of the block `a` are the pairs `(x, w)` with `N_{aw}^x ≠ 0`. -/
def isingBondEquiv (a : Fin 3) :
    Fin (isingDim a) ≃ {p : Fin 3 × Fin 3 // isingFusion a p.2 p.1 ≠ 0} :=
  Equiv.ofBijective (fun p ↦ ⟨isingBondLetter a p, by revert a; decide +kernel⟩) ⟨
    fun p q h ↦ by
      have hinj : ∀ a, Function.Injective (isingBondLetter a) := by
        unfold Function.Injective
        decide +kernel
      exact hinj a (congrArg Subtype.val h),
    fun ⟨p, hp⟩ ↦ by
      have hsurj : ∀ a p, isingFusion a p.2 p.1 ≠ 0 → ∃ z, isingBondLetter a z = p := by
        decide +kernel
      obtain ⟨z, hz⟩ := hsurj a p hp
      exact ⟨z, Subtype.ext hz⟩⟩

/-- **The Ising tensors have an exact fusion decomposition**, with the F-symbols as isometries and
unit weights. The ten physical letters are the admissible triples. -/
def isingFusionIsometries :
    FusionIsometries isingBlock fun a b c ↦ Fin (isingFusion a b c) :=
  isMultiplicityFreeFSymbol_ising.fusionIsometries isingBondEquiv
    (fun h ↦ (isingLeft h, isingRho h, isingRight h))
    (by unfold Function.Injective; decide +kernel) (by decide +kernel)
    fun a ↦ by ext v p q; exact isingBlock_apply_eq_fSymbol a v.1 v.2 p q

end IsingTwist
