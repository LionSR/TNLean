/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ViableSet.BondTrimming
public import TNLean.MPS.AreaLaw.Approximation.MPSApproximation

/-!
# Polynomial growth of the bond-trimming radius

The reference bond is the chain approximation bound at length `48 L`. Multiplication by
`(48 L)²` increases its polynomial exponent by two. The resulting integer exponent and
coefficient depend only on the local dimension and gap parameter, before the chain length
or any ground vector is supplied.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, Lemma `l:mpsapprox`,
lines 325–328, and Claim `c:trim`, lines 549–559. The retained radius uses the quadratic
correction recorded at <https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.

It also contains the following results.

* `TNLean.MPS.AreaLaw.lvvReferenceBond`, `TNLean.MPS.AreaLaw.exists_bond_trimming_reference`: a
  polynomial-rank reference for bond trimming.
-/

@[expose] public section

section BondTrimmingReference

/-!
## A polynomial-rank reference for bond trimming

The bond-trimming proof of Landau, Vazirani and Vidick uses a unit matrix product state with
overlap at least `47 / 48` with the ground vector. Its bond bound is fixed independently of the
ground vector. The existing chain approximation theorem supplies such a reference with bond
bound `chainBondDimension q 1 1 Δ (48 L)`, which is polynomial in `L`.

The reference enters only the error estimate for the independently trimmed family. It does
not replace the successive viable-set construction.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, Lemma `l:mpsapprox`,
lines 325–328, and Claim `c:trim`, lines 549–559. The source explicitly permits a polynomial
rank bound for this use, in place of the sharper sub-polynomial estimate.
-/

open scoped Matrix.Norms.L2Operator

open scoped InnerProductSpace

open ManyBody (IsGapped groundSpace ChainInteraction)

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ} {Δ : ℝ}

/-- A ground-vector-independent polynomial bond budget for the reference used in LVV13,
`algo53.tex`, Claim `c:trim`, lines 549–559, from Lemma `l:mpsapprox`, lines 325–328. -/
noncomputable def lvvReferenceBond (q : ℕ) (Δ : ℝ) (L : ℕ) : ℕ :=
  chainBondDimension q 1 1 Δ (48 * L)

/-- A unit matrix product state of overlap at least `47 / 48` supplies the reference in
LVV13, `algo53.tex`, Claim `c:trim`, lines 549–559. Its polynomial bond bound is chosen before
the ground vector; the construction reuses the chain approximation theorem. -/
theorem exists_bond_trimming_reference (hq : 1 ≤ q) (hΔ : 0 < Δ) (hL : 1 ≤ L)
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian)
        (hhJ : ∀ X, ‖h.term X‖ ≤ 1) {E₀ : ℝ}
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ}) :
    ∃ v : EuclideanSpace ℂ (Fin L → Fin q), ‖v‖ = 1 ∧
      IsOpenMPS L q (lvvReferenceBond q Δ L) (fun x ↦ v x) ∧
      1 - 1 / 48 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  let ε : ℝ := 1 / ((48 : ℝ) ^ 2 * L)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one (by positivity)).mpr
    linarith
  obtain ⟨v, hv, hvMPS, hvdist⟩ :=
    exists_isOpenMPS_norm_sub_le_of_error hq (by norm_num) hΔ hL h hh hhJ hΩ hgap hspan hε hε1
  have heq : 2 * (L : ℝ) * tailPrefactorRoot / ε =
      2 * ((48 * L : ℕ) : ℝ) ^ 2 * tailPrefactorRoot := by
    dsimp only [ε]
    push_cast
    field_simp [hL0]
  have hMPS : IsOpenMPS L q (lvvReferenceBond q Δ L) (fun x ↦ v x) := by
    simpa only [lvvReferenceBond, chainBondDimension, chainTruncationWidth, heq] using hvMPS
  have hε48 : ε ≤ 1 / 48 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hin : ‖⟪Γ, v - Γ⟫_ℂ‖ ≤ ε := by
    refine (norm_inner_le_norm (𝕜 := ℂ) Γ (v - Γ)).trans ?_
    rw [hΩ, one_mul]
    exact hvdist
  have hΓΓ : ⟪Γ, Γ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    norm_num
  have he : ⟪Γ, v⟫_ℂ - ⟪Γ, v - Γ⟫_ℂ = 1 := by
    rw [inner_sub_right, hΓΓ]
    ring
  have htri := norm_sub_le ⟪Γ, v⟫_ℂ ⟪Γ, v - Γ⟫_ℂ
  rw [he, norm_one] at htri
  exact ⟨v, hv, hMPS, by linarith⟩

end TNLean.MPS.AreaLaw

end BondTrimmingReference

section BondTrimmingBound

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ} {Δ : ℝ}

/-- The existing polynomial chain bond bound at the rescaled length.
Source: LVV13, `algo53.tex`, Lemma `l:mpsapprox`, lines 325–328. -/
theorem lvvReferenceBond_le_mul_rpow (hL : 1 ≤ L) :
    (lvvReferenceBond q Δ L : ℝ) ≤
      Real.exp (chainIntervalEntropyBound q 1 1 Δ) *
        (2 * tailPrefactorRoot) ^ (64 * Real.sqrt ((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1)) *
        (48 * (L : ℝ)) ^ (128 * Real.sqrt ((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1)) := by
  simpa only [lvvReferenceBond, Nat.cast_mul, Nat.cast_ofNat] using
    (chainBondDimension_le_mul_rpow (q := q) (R := 1) (J := 1) (Δ := Δ)
      (L := 48 * L) (by omega))

/-- The corrected trimming radius has polynomial growth, with its exponent increased by two.
Source: LVV13, `algo53.tex`, Claim `c:trim`, lines 549–559, with the documented radius. -/
theorem bondTrimmingRadius_lvvReferenceBond_le_mul_rpow (hL : 1 ≤ L) :
    (bondTrimmingRadius L (lvvReferenceBond q Δ L) : ℝ) ≤
      Real.exp (chainIntervalEntropyBound q 1 1 Δ) *
        (2 * tailPrefactorRoot) ^ (64 * Real.sqrt ((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1)) *
        (48 * (L : ℝ)) ^ (128 * Real.sqrt ((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1) + 2) := by
  let s := Real.sqrt ((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1)
  let C := Real.exp (chainIntervalEntropyBound q 1 1 Δ) * (2 * tailPrefactorRoot) ^ (64 * s)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have href : (lvvReferenceBond q Δ L : ℝ) ≤ C * (48 * (L : ℝ)) ^ (128 * s) :=
    lvvReferenceBond_le_mul_rpow hL
  calc
    _ = (48 * (L : ℝ)) ^ 2 * (lvvReferenceBond q Δ L : ℝ) := by
      simp only [bondTrimmingRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (48 * (L : ℝ)) ^ 2 * (C * (48 * (L : ℝ)) ^ (128 * s)) :=
      mul_le_mul_of_nonneg_left href (sq_nonneg _)
    _ = C * (48 * (L : ℝ)) ^ (128 * s + 2) := by
      rw [Real.rpow_add (by positivity), Real.rpow_two]
      ring

/-- A polynomial with natural degree bounds the corrected radius uniformly in the chain length.
Its coefficient and degree are fixed before the chain length or a ground vector is supplied.
Source: LVV13, `algo53.tex`, Claim `c:trim`, lines 549–559, with the documented radius. -/
theorem exists_bondTrimmingRadius_lvvReferenceBond_polynomial (q : ℕ) (Δ : ℝ) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      (bondTrimmingRadius L (lvvReferenceBond q Δ L) : ℝ) ≤ C * (L : ℝ) ^ p := by
  let s := Real.sqrt ((1 + 1 / Δ) * ManyBody.chainBudgetConst q 1)
  let K := Real.exp (chainIntervalEntropyBound q 1 1 Δ) *
    (2 * tailPrefactorRoot) ^ (64 * s)
  let p : ℕ := ⌈128 * s + 2⌉₊
  have hK : 0 ≤ K := mul_nonneg (le_of_lt (Real.exp_pos _))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) tailPrefactorRoot_pos.le) _)
  refine ⟨K * 48 ^ p, p, mul_nonneg hK (pow_nonneg (by norm_num) _), ?_⟩
  intro L hL
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  calc
    _ ≤ K * (48 * (L : ℝ)) ^ (128 * s + 2) :=
      bondTrimmingRadius_lvvReferenceBond_le_mul_rpow hL
    _ ≤ K * (48 * (L : ℝ)) ^ (p : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)) hK
    _ = (K * 48 ^ p) * (L : ℝ) ^ p := by
      rw [Real.rpow_natCast, mul_pow]
      ring

/-- The corrected radius, or one if it is smaller, is at most `M L ^ u` with natural numbers
`M ≥ 1` and `u` fixed before the chain length.
Source: LVV13, `algo53.tex`, Claim `c:trim`, lines 549–559, with the documented radius. -/
theorem exists_max_one_bondTrimmingRadius_lvvReferenceBond_le (q : ℕ) (Δ : ℝ) :
    ∃ M u : ℕ, 1 ≤ M ∧ ∀ L : ℕ, 1 ≤ L →
      max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ≤ M * L ^ u := by
  obtain ⟨C, u, -, hC⟩ := exists_bondTrimmingRadius_lvvReferenceBond_polynomial q Δ
  refine ⟨max 1 ⌈C⌉₊, u, le_max_left _ _, fun L hL ↦ max_le ?_ ?_⟩
  · exact Nat.mul_le_mul (le_max_left 1 ⌈C⌉₊) (one_le_pow₀ hL)
  · have h := (hC L hL).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
    exact (by exact_mod_cast h : _ ≤ ⌈C⌉₊ * L ^ u).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))

end TNLean.MPS.AreaLaw

end BondTrimmingBound
