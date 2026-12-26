/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finitely many cohomology classes for a finite group

Let a finite group `G` act on a commutative group `M` in which every element has a root of order
`|G|` and there are finitely many elements `m` with `m ^ |G| = 1`. Then `H¹(G, M)` and `H²(G, M)`
are finite: the power `|G|` of a cocycle is a coboundary, so every class has a representative with
values in the finite group of the elements with `m ^ |G| = 1`. This applies to the phases `U(1)`
with any action, in particular with the complex conjugation of time reversal and reflection.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, lines 1109 and 1128.
-/

public section

open groupCohomology

namespace TNLean

variable {G M : Type} [Group G] [Finite G] [CommGroup M] [MulDistribMulAction G M]

/-- The power `|G|` of a 1-cocycle is a coboundary: `f(g)^{|G|} = g • x / x` with
`x = (∏ k, f k)⁻¹`. -/
theorem isMulCoboundary₁_pow_card {f : G → M} (hf : IsMulCocycle₁ f) :
    IsMulCoboundary₁ (f ^ Nat.card G) := by
  have := Fintype.ofFinite G
  refine ⟨(∏ k, f k)⁻¹, fun g => ?_⟩
  have h : ∏ k, f k = g • (∏ k, f k) * f g ^ Nat.card G := by
    conv_lhs => rw [← Equiv.prod_comp (Equiv.mulLeft g) f]
    simp [hf g, Finset.prod_mul_distrib, Finset.smul_prod', Nat.card_eq_fintype_card]
  rw [smul_inv', Pi.pow_apply, div_inv_eq_mul]
  nth_rw 2 [h]
  rw [inv_mul_cancel_left]

/-- The power `|G|` of a 2-cocycle is a coboundary: `ω^{|G|} = dφ` with
`φ(g) = ∏ k, ω(g, k)`. -/
theorem isMulCoboundary₂_pow_card {ω : G × G → M} (hω : IsMulCocycle₂ ω) :
    IsMulCoboundary₂ (ω ^ Nat.card G) := by
  have := Fintype.ofFinite G
  refine ⟨fun g => ∏ k, ω (g, k), fun g h => ?_⟩
  have h1 : (∏ k, ω (g * h, k)) * ω (g, h) ^ Nat.card G =
      g • (∏ k, ω (h, k)) * ∏ k, ω (g, k) := by
    rw [← Equiv.prod_comp (Equiv.mulLeft h) fun k => ω (g, k), Finset.smul_prod',
      ← Finset.prod_mul_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hω g h k
  rw [Pi.pow_apply, div_mul_eq_mul_div, ← h1, mul_div_cancel_left]

/-- If elements of `M` have roots of order `|G|`, every 1-cocycle differs by a coboundary from a
1-cocycle whose values have `|G|`-th power one. -/
theorem exists_torsion_isMulCocycle₁ (hroot : ∀ m : M, ∃ l : M, l ^ Nat.card G = m) {f : G → M}
    (hf : IsMulCocycle₁ f) :
    ∃ c : G → M, IsMulCocycle₁ c ∧ (∀ g, c g ^ Nat.card G = 1) ∧
      IsMulCoboundary₁ fun g => f g / c g := by
  obtain ⟨m, hm⟩ := isMulCoboundary₁_pow_card hf
  obtain ⟨l, rfl⟩ := hroot m
  refine ⟨fun g => f g / (g • l / l), fun g h => ?_, fun g => ?_,
    l, fun g => (div_div_cancel _ _).symm⟩
  · have h1 : (g * h) • l / l = g • (h • l / l) * (g • l / l) :=
      isMulCocycle₁_of_mem_cocycles₁ _ (coboundaries₁_le_cocycles₁ _
        (coboundariesOfIsMulCoboundary₁ (f := fun g : G => g • l / l)
          ⟨l, fun _ => rfl⟩).property) g h
    beta_reduce
    rw [hf g h, h1, mul_div_mul_comm, smul_div' g (f h)]
  · rw [div_pow, div_pow, ← smul_pow', hm g, Pi.pow_apply, div_self']

/-- If elements of `M` have roots of order `|G|`, every 2-cocycle differs by a coboundary from a
2-cocycle whose values have `|G|`-th power one. -/
theorem exists_torsion_isMulCocycle₂ (hroot : ∀ m : M, ∃ l : M, l ^ Nat.card G = m)
    {ω : G × G → M} (hω : IsMulCocycle₂ ω) :
    ∃ c : G × G → M, IsMulCocycle₂ c ∧ (∀ p, c p ^ Nat.card G = 1) ∧
      IsMulCoboundary₂ fun p => ω p / c p := by
  obtain ⟨φ, hφ⟩ := isMulCoboundary₂_pow_card hω
  choose l hl using fun g => hroot (φ g)
  refine ⟨fun p => ω p / (p.1 • l p.2 / l (p.1 * p.2) * l p.1), fun g h k => ?_, fun p => ?_,
    l, fun g h => (div_div_cancel _ _).symm⟩
  · have h1 := isMulCocycle₂_of_mem_cocycles₂ _ (coboundaries₂_le_cocycles₂ _
      (coboundariesOfIsMulCoboundary₂ (f := fun p : G × G => p.1 • l p.2 / l (p.1 * p.2) * l p.1)
        ⟨l, fun _ _ => rfl⟩).property) g h k
    exact (div_mul_div_comm _ _ _ _).trans <| (congrArg₂ (· / ·) (hω g h k) h1).trans <|
      (mul_div_mul_comm _ _ _ _).trans (congrArg (· * _) (smul_div' _ _ _).symm)
  · rw [div_pow, mul_pow, div_pow, ← smul_pow', hl, hl, hl, hφ, Pi.pow_apply, div_self']

/-- **`H¹(G, M)` is finite** for a finite group `G`, if elements of `M` have roots of order `|G|`
and finitely many elements have `|G|`-th power one. -/
theorem finite_H1_of_finite_torsion (hroot : ∀ m : M, ∃ l : M, l ^ Nat.card G = m)
    (hfin : {m : M | m ^ Nat.card G = 1}.Finite) :
    Finite (H1 (Rep.ofMulDistribMulAction G M)) := by
  have := hfin.to_subtype
  let R := {c : G → {m : M | m ^ Nat.card G = 1} // IsMulCocycle₁ fun g => (c g : M)}
  refine Finite.of_surjective
    (fun c : R => H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ c.property))
    fun x => ?_
  induction x using H1_induction_on with | h x =>
  obtain ⟨c, hc, hc1, hb⟩ := exists_torsion_isMulCocycle₁ hroot
    (isMulCocycle₁_of_mem_cocycles₁ (G := G) (M := M) _ x.property)
  exact ⟨⟨fun g => ⟨c g, hc1 g⟩, hc⟩,
    ((H1π_eq_iff _ _).2 (coboundariesOfIsMulCoboundary₁ hb).property).symm⟩

/-- **`H²(G, M)` is finite** for a finite group `G`, if elements of `M` have roots of order `|G|`
and finitely many elements have `|G|`-th power one. -/
theorem finite_H2_of_finite_torsion (hroot : ∀ m : M, ∃ l : M, l ^ Nat.card G = m)
    (hfin : {m : M | m ^ Nat.card G = 1}.Finite) :
    Finite (H2 (Rep.ofMulDistribMulAction G M)) := by
  have := hfin.to_subtype
  let R := {c : G × G → {m : M | m ^ Nat.card G = 1} // IsMulCocycle₂ fun p => (c p : M)}
  refine Finite.of_surjective
    (fun c : R => H2π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₂ c.property))
    fun x => ?_
  induction x using H2_induction_on with | h x =>
  obtain ⟨c, hc, hc1, hb⟩ := exists_torsion_isMulCocycle₂ hroot
    (isMulCocycle₂_of_mem_cocycles₂ (G := G) (M := M) _ x.property)
  exact ⟨⟨fun p => ⟨c p, hc1 p⟩, hc⟩,
    ((H2π_eq_iff _ _).2 (coboundariesOfIsMulCoboundary₂ hb).property).symm⟩

private theorem exists_circle_pow_eq (m : Circle) : ∃ l : Circle, l ^ Nat.card G = m := by
  refine ⟨Circle.exp (Complex.arg m / Nat.card G), ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'),
    Circle.exp_arg]

private theorem finite_circle_pow_eq_one : {m : Circle | m ^ Nat.card G = 1}.Finite := by
  refine Set.Finite.of_finite_image (f := ((↑) : Circle → ℂ)) ?_ Circle.coe_injective.injOn
  refine (Polynomial.nthRootsFinset (Nat.card G) (1 : ℂ)).finite_toSet.subset ?_
  rintro _ ⟨m, hm, rfl⟩
  rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset Nat.card_pos]
  exact_mod_cast congrArg ((↑) : Circle → ℂ) hm

/-- **Finitely many classes of characters.** For every action of a finite group on the phases,
`H¹(G, U(1))` is finite. Source: arXiv:2011.12127, line 1128. -/
theorem finite_H1_circle [MulDistribMulAction G Circle] :
    Finite (H1 (Rep.ofMulDistribMulAction G Circle)) :=
  finite_H1_of_finite_torsion exists_circle_pow_eq finite_circle_pow_eq_one

/-- **Finitely many classes of projective representations.** For every action of a finite group on
the phases, `H²(G, U(1))` is finite. The action may include complex conjugation, as for time
reversal and reflection. Source: arXiv:2011.12127, lines 1109 and 1128. -/
theorem finite_H2_circle [MulDistribMulAction G Circle] :
    Finite (H2 (Rep.ofMulDistribMulAction G Circle)) :=
  finite_H2_of_finite_torsion exists_circle_pow_eq finite_circle_pow_eq_one

end TNLean
