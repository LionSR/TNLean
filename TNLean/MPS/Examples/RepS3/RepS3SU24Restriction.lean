/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.RepS3.RepS3SubgroupLSymbols
public import TNLean.MPS.Examples.SU24.SU24Phases
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockRestriction
import TNLean.MPS.Examples.RepS3.RepS3CoupledPentagonClassification
import TNLean.MPS.Examples.RepS3.RepS3Z2Uniqueness

/-!
# The `Rep(S₃)` phases as restrictions of the `su(2)₄` phases

The integer spins `0, 1, 2` of `su(2)₄` form a copy of `Rep(S₃)`. The `F`-symbols of `su(2)₄` with
integer labels are those of `Rep(S₃)` after an explicit rescaling of the fusion vertices, and in
the rescaled bases the `L`-symbols of `su(2)₄` restrict to those of three of the four phases of
`Rep(S₃)`:

* `MPSTensor.MPOSymmetry.multiBlockLSymbolGaugeEquiv_repS3Z1_restrict_su24TY`: the phase of the
  trivial subgroup is `𝓜_TY` restricted to the block `s`;
* `MPSTensor.MPOSymmetry.multiBlockLSymbolGaugeEquiv_repS3Z2_restrict_su24Regular`: the phase of
  `ℤ₂` is the five-block phase restricted to the blocks `1/2, 3/2`;
* `MPSTensor.MPOSymmetry.multiBlockLSymbolGaugeEquiv_repS3Z3_restrict_su24TY`: the phase of `ℤ₃`
  is `𝓜_TY` restricted to the blocks `x, y, z`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (lines 1927, 1934, 1940, 1957 and
1972).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

/-! ### The `F`-symbols -/

/-- The scales of the vertices `a × b → c` of `Rep(S₃)` relative to those of the integer spins of
`su(2)₄`: `2` for `π × π → 1`, `ψ × π → π` and `ψ × ψ → 1`, `-2` for `π × ψ → π`, and `1`
otherwise. -/
def repS3VertexInt (a b c : Fin 3) : ℤ :=
  match a.val, b.val, c.val with
  | 1, 1, 0 | 2, 1, 1 | 2, 2, 0 => 2
  | 1, 2, 1 => -2
  | _, _, _ => 1

theorem repS3VertexInt_ne_zero : ∀ a b c, repS3VertexInt a b c ≠ 0 := by decide

/-- The rescaling of the fusion vertices by `repS3VertexInt`. -/
def repS3VertexBasis (a b c : Fin 3) : GL (Fin (repS3Fusion a b c)) ℂ :=
  Units.map (Matrix.scalar _).toMonoidHom
    (Units.mk0 (repS3VertexInt a b c : ℂ) (Int.cast_ne_zero.2 (repS3VertexInt_ne_zero a b c)))

private theorem repS3VertexBasis_apply (a b c : Fin 3) (μ ν : Fin (repS3Fusion a b c)) :
    (repS3VertexBasis a b c).val μ ν = if μ = ν then (repS3VertexInt a b c : ℂ) else 0 := by
  change Matrix.scalar _ (repS3VertexInt a b c : ℂ) μ ν = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]

private theorem su24FInt_repS3ToSU24 : ∀ (a b c e v f : Fin 3) (_ : Fin (repS3Fusion a b v))
    (_ : Fin (repS3Fusion v c e)) (_ : Fin (repS3Fusion b c f)) (_ : Fin (repS3Fusion a f e)),
    12 * ((repS3VertexInt a b v : ℤ√3) * repS3VertexInt v c e * repS3FInt a b c e v f) =
      2 * (su24FInt (repS3ToSU24 a) (repS3ToSU24 b) (repS3ToSU24 c) (repS3ToSU24 e)
        (repS3ToSU24 v) (repS3ToSU24 f) * (repS3VertexInt b c f * repS3VertexInt a f e)) := by
  decide +kernel

/-- **The `F`-symbols of `Rep(S₃)` are those of the integer spins of `su(2)₄`**, after the vertices
are rescaled by `repS3VertexBasis`. Source: arXiv:2203.12563, line 1934. -/
theorem changeFusionBasisF_restrict_su24FSymbols :
    changeFusionBasisF repS3VertexBasis
      (restrictFSymbols repS3ToSU24 (fun a b c ↦ (su24Fusion_repS3ToSU24 a b c).symm)
        su24FSymbols) = repS3FSymbols := by
  refine (changeFusionBasisF_eq_iff _ _ _).2 fun a b c e ↦ ?_
  ext ⟨v, η, χ⟩ ⟨f, μ, ν⟩
  have h := congrArg sqrtThreeToComplex (su24FInt_repS3ToSU24 a b c e v f η χ μ ν)
  simp only [map_mul, map_intCast, map_ofNat] at h
  refine (fusionLeftBasis_mul_apply _ a b c e _ v η χ _).trans
    (Eq.trans ?_ (mul_fusionRightBasis_apply _ a b c e _ f μ ν _).symm)
  simp only [repS3VertexBasis_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, repS3FSymbols, restrictFSymbols, su24FSymbols,
    fusionFSymbolsOfTable, map_ofNat]
  linear_combination h / 24

/-! ### The `L`-symbols -/

private theorem repS3ToSU24_injective : Function.Injective repS3ToSU24 := by decide

private theorem su24Fusion_repS3ToSU24_eq_zero : ∀ a b, ∀ c ∉ Set.range repS3ToSU24,
    su24Fusion (repS3ToSU24 a) (repS3ToSU24 b) c = 0 := by
  simp only [Set.mem_range]; decide

/-- The `L`-symbols of a phase of `su(2)₄` with integer labels and with blocks in a set invariant
under these labels, in the rescaled bases of the fusion vertices, solve the coupled pentagon
equation of `Rep(S₃)`. Source: arXiv:2203.12563, lines 1927 and 1934. -/
theorem restrict_su24_mem_multiBlockCoupledPentagonLocus {s s' : ℕ}
    {M : Fin 5 → Fin s → Fin s → ℕ} {M' : Fin 3 → Fin s' → Fin s' → ℕ} {κ : Fin s' → Fin s}
    (hκ : Function.Injective κ) (hM : ∀ a x y, M' a x y = M (repS3ToSU24 a) (κ x) (κ y))
    (hMκ : ∀ a x, ∀ y ∉ Set.range κ, M (repS3ToSU24 a) (κ x) y = 0)
    {L : MultiBlockLSymbols su24Fusion M} (hL : L ∈ MultiBlockCoupledPentagonLocus su24FSymbols) :
    changeFusionBasisL repS3VertexBasis
      (restrictLSymbols repS3ToSU24 κ (fun a b c ↦ (su24Fusion_repS3ToSU24 a b c).symm) hM L) ∈
        MultiBlockCoupledPentagonLocus repS3FSymbols := by
  rw [← changeFusionBasisF_restrict_su24FSymbols]
  exact changeFusionBasis_mem_multiBlockCoupledPentagonLocus _
    (restrict_mem_multiBlockCoupledPentagonLocus repS3ToSU24_injective hκ _ hM
      su24Fusion_repS3ToSU24_eq_zero hMκ hL)

/-- **The phase of the trivial subgroup**: the `L`-symbols of `𝓜_TY` restricted to the block `s`
are gauge equivalent to those of the one-block phase of `Rep(S₃)`.
Source: arXiv:2203.12563, line 1940. -/
theorem multiBlockLSymbolGaugeEquiv_repS3Z1_restrict_su24TY :
    MultiBlockLSymbolGaugeEquiv repS3Z1LSymbol (changeFusionBasisL repS3VertexBasis
      (restrictLSymbols repS3ToSU24 (fun _ : Fin 1 ↦ Fin.last 3)
        (fun a b c ↦ (su24Fusion_repS3ToSU24 a b c).symm)
        (fun a x y ↦ by
          rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
          exact (su24TY_repS3ToSU24_last a).symm) su24TYLSymbols)) :=
  exists_multiBlockLSymbolGaugeEquiv_repS3Z1
    (restrict_su24_mem_multiBlockCoupledPentagonLocus (by decide) _
      (by simp only [Set.mem_range]; decide) su24TYLSymbols_mem_coupledPentagonLocus)

/-- **The phase of `ℤ₂`**: the `L`-symbols of the five-block phase of `su(2)₄` restricted to the
blocks `1/2, 3/2` are gauge equivalent to those of the two-block phase of `Rep(S₃)`.
Source: arXiv:2203.12563, line 1957. -/
theorem multiBlockLSymbolGaugeEquiv_repS3Z2_restrict_su24Regular :
    MultiBlockLSymbolGaugeEquiv repS3Z2LSymbol (changeFusionBasisL repS3VertexBasis
      (restrictLSymbols repS3ToSU24 ![1, 3] (fun a b c ↦ (su24Fusion_repS3ToSU24 a b c).symm)
        (fun a x y ↦ (su24Fusion_repS3ToSU24_half a x y).symm) su24RegularLSymbols)) :=
  exists_multiBlockLSymbolGaugeEquiv_repS3Z2
    (restrict_su24_mem_multiBlockCoupledPentagonLocus (by decide) _
      (by simp only [Set.mem_range]; decide) su24RegularLSymbols_mem_coupledPentagonLocus)

/-- **The phase of `ℤ₃`**: the `L`-symbols of `𝓜_TY` restricted to the blocks `x, y, z` are gauge
equivalent to those of the phase of `Rep(S₃)` on three blocks fixed by `ψ`.
Source: arXiv:2203.12563, line 1972. -/
theorem multiBlockLSymbolGaugeEquiv_repS3Z3_restrict_su24TY :
    MultiBlockLSymbolGaugeEquiv repS3Z3LSymbol (changeFusionBasisL repS3VertexBasis
      (restrictLSymbols repS3ToSU24 Fin.castSucc (fun a b c ↦ (su24Fusion_repS3ToSU24 a b c).symm)
        (fun a x y ↦ (su24TY_repS3ToSU24_castSucc a x y).symm) su24TYLSymbols)) :=
  exists_multiBlockLSymbolGaugeEquiv_repS3Z3
    (restrict_su24_mem_multiBlockCoupledPentagonLocus (Fin.castSucc_injective 3) _
      (by simp only [Set.mem_range]; decide) su24TYLSymbols_mem_coupledPentagonLocus)

end MPSTensor.MPOSymmetry
