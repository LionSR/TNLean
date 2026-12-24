/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.SU24.SU24RegularLSymbols
public import TNLean.MPS.Examples.SU24.SU24TYLSymbols
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBlockPermutation
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockLSymbolTable
import TNLean.MPS.Examples.SU24.SU24RegularPentagon
import TNLean.MPS.Examples.SU24.SU24TYPentagon
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.SU24PhaseClassification

/-!
# The two solutions of the coupled pentagon equation over `su(2)₄`

Both indecomposable modules of the `su(2)₄` fusion ring, the regular one with five blocks and
`𝓜_TY` with four, carry `L`-symbols over the same `F`-symbols. Together with uniqueness on each
module this gives exactly two solutions up to gauge transformations and relabelling of the blocks.

## Main results

* `MPSTensor.MPOSymmetry.su24RegularLSymbols_mem_coupledPentagonLocus`
* `MPSTensor.MPOSymmetry.su24TYLSymbols_mem_coupledPentagonLocus`
* `MPSTensor.MPOSymmetry.exists_permGaugeEquiv_su24_of_isIndecomposable`

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (lines 1890–1931).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

/-- The embedding of `ℤ[√3]` in the complex numbers with `√3 > 0`. -/
def sqrtThreeToComplex : ℤ√3 →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt 3 : ℂ), by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num⟩

private theorem sqrtThreeToComplex_natCast_ne_zero (n : ℕ) [n.AtLeastTwo] :
    sqrtThreeToComplex (OfNat.ofNat n) ≠ 0 := by
  rw [map_ofNat]; exact OfNat.ofNat_ne_zero n

/-- `F`-symbols of `su(2)₄` (arXiv:2203.12563, lines 1890–1904). -/
def su24FSymbols : FusionFSymbols su24Fusion :=
  fusionFSymbolsOfTable su24Fusion sqrtThreeToComplex
    (fun a b c e v f ↦ su24FInt a b c e v f) 12

/-- `L`-symbols of the regular module of `su(2)₄` (arXiv:2203.12563, lines 1906–1910). -/
def su24RegularLSymbols : MultiBlockLSymbols su24Fusion su24Fusion :=
  multiBlockLSymbolsOfTable su24Fusion su24Fusion sqrtThreeToComplex
    (fun a b x y z i j c k ↦ su24RegInt a b x y z i j c k) 768

/-- `L`-symbols of `𝓜_TY` (arXiv:2203.12563, lines 1911–1925). -/
def su24TYLSymbols : MultiBlockLSymbols su24Fusion su24TY :=
  multiBlockLSymbolsOfTable su24Fusion su24TY sqrtThreeToComplex
    (fun a b x y z i j c k ↦ su24TYInt a b x y z i j c k) 6

/-- The regular module of `su(2)₄` carries a solution of the coupled pentagon equation. -/
theorem su24RegularLSymbols_mem_coupledPentagonLocus :
    su24RegularLSymbols ∈ MultiBlockCoupledPentagonLocus su24FSymbols :=
  mem_multiBlockCoupledPentagonLocus_of_table (N := 589824) sqrtThreeToComplex
    (TK := fun a b x y z _ _ c _ ↦ 64 * su24FInt a b x y c z)
    (sqrtThreeToComplex_natCast_ne_zero _) (sqrtThreeToComplex_natCast_ne_zero _)
    (sqrtThreeToComplex_natCast_ne_zero _) (by decide +kernel)
    (fun a b x y z i j z' i' j' ↦ by
      have h := congrArg (· * (64 : ℤ√3)) (su24RegInt_mul_inv a b x y z i j z' i' j')
      simp only [Finset.sum_mul, ite_mul, zero_mul,
        show (9216 * 64 : ℤ√3) = 589824 by norm_num] at h
      rw [← h]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun a b c e f x y z w i j k l' μ ν ↦
      su24RegInt_pentagon a z y i b w j c x k e l' f μ ν)

/-- The module `𝓜_TY` of `su(2)₄` carries a solution of the coupled pentagon equation. -/
theorem su24TYLSymbols_mem_coupledPentagonLocus :
    su24TYLSymbols ∈ MultiBlockCoupledPentagonLocus su24FSymbols :=
  mem_multiBlockCoupledPentagonLocus_of_table (N := 2304) sqrtThreeToComplex
    (TK := fun a b x y z i j c k ↦ su24TYInvInt a b x y z i j c k)
    (sqrtThreeToComplex_natCast_ne_zero _) (sqrtThreeToComplex_natCast_ne_zero _)
    (sqrtThreeToComplex_natCast_ne_zero _) (by decide +kernel) su24TYInt_mul_inv
    (fun a b c e f x y z w i j k l' μ ν ↦
      su24TYInt_pentagon a z y i b w j c x k e l' f μ ν)

/-- **The two phases with `su(2)₄` symmetry.** A solution of the coupled pentagon equation for
`su24FSymbols` whose unit fixes every block and whose label `1/2` acts indecomposably is
equivalent to the one on the regular module or to the one on `𝓜_TY`, up to a change of basis of
the multiplicity spaces and a permutation of the blocks. The two have different numbers of blocks.
Source: arXiv:2203.12563, lines 1906–1925. -/
theorem exists_permGaugeEquiv_su24_of_isIndecomposable {s : ℕ} [NeZero s]
    {M : Fin 5 → Fin s → Fin s → ℕ} (hunit : ∀ x y, M 0 x y = if x = y then 1 else 0)
    (hind : Matrix.IsIndecomposable (M 1)) {L : MultiBlockLSymbols su24Fusion M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus su24FSymbols) :
    (∃ hs : s = 5, MultiBlockLSymbolPermGaugeEquiv (M₀ := cast (by subst hs; rfl) M)
        (M₁ := su24Fusion) (cast (by subst hs; rfl) L) su24RegularLSymbols) ∨
      (∃ hs : s = 4, MultiBlockLSymbolPermGaugeEquiv (M₀ := cast (by subst hs; rfl) M)
        (M₁ := su24TY) (cast (by subst hs; rfl) L) su24TYLSymbols) := by
  rcases exists_equiv_of_mem_locus_su24 hunit hL hind with ⟨e, he⟩ | ⟨e, he⟩
  · obtain rfl : s = 5 := by simpa using Fintype.card_congr e
    exact .inl ⟨rfl, multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ ↦ multiBlockLSymbolGaugeEquiv_regular isFusionRing_su24Fusion) e (Equiv.refl _)
      (funext₃ he) rfl hL su24RegularLSymbols_mem_coupledPentagonLocus⟩
  · obtain rfl : s = 4 := by simpa using Fintype.card_congr e
    exact .inr ⟨rfl, multiBlockLSymbolPermGaugeEquiv_of_unique
      (fun _ _ ↦ isOrderTwoBaseBlock_su24TY.gaugeEquiv) e (Equiv.refl _)
      (funext₃ he) rfl hL su24TYLSymbols_mem_coupledPentagonLocus⟩

end MPSTensor.MPOSymmetry
