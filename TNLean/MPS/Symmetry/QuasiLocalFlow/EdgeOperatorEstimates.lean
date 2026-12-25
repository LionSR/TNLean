/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TNLean.MPS.Symmetry.QuasiLocalFlow.ApproximateProductVectors
import TNLean.MPS.Symmetry.QuasiLocalFlow.EdgeFamilyTransport

/-!
# Edge operators of one state, with explicit errors

Let `φ` be a unit vector whose correlations between two commuting algebras `S₁` and `S₂` are at
most `δ`, and let unitaries `u g` that represent a group act on `φ`, up to an error `ε`, as
products `L g R g` of contractions of the two algebras. Then the operators `L g` multiply on `φ`
with a factor system `ω` of modulus one, up to an error of order `√(δ + ε)`; the factor system is
unique up to a coboundary and an error of the same order; and it does not change when unitaries
that are products of a symmetric quasi-local unitary and of unitaries of the two algebras carry `φ`
to another vector.

All constants are absolute. The errors can therefore be added along a chain of states whose length
grows with the system, which the limit statements for `IsApproxEdgeFamily` do not allow.

## Main definitions

* `HasCorrelations`: a unit vector with small correlations between two commuting algebras.
* `IsEdgeFamily`: contractions at the two ends, with a factor system and explicit errors.
* `FactorClose`: two factor systems that differ by a coboundary up to an error.

## Main results

* `HasCorrelations.exists_factor`: the factor system of edge operators.
* `IsEdgeFamily.factorClose`: its uniqueness.
* `IsEdgeFamily.transport`: its invariance under symmetric quasi-local unitaries.
-/

@[expose] public section

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {G : Type*}

/-- **Factor systems that differ by a coboundary up to an error.** There are scalars `c g` of
modulus one with `|c g c h ω g h - ω' g h c (g h)| ≤ e`. -/
def FactorClose [Mul G] (e : ℝ) (ω ω' : G → G → ℂ) : Prop :=
  ∃ c : G → ℂ, (∀ g, ‖c g‖ = 1) ∧ ∀ g h, ‖c g * c h * ω g h - ω' g h * c (g * h)‖ ≤ e

namespace FactorClose

variable [Mul G] {e e' : ℝ} {ω ω' ω'' : G → G → ℂ}

theorem refl (ω : G → G → ℂ) : FactorClose 0 ω ω :=
  ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun g h ↦ by simp⟩

theorem mono (h : FactorClose e ω ω') (he : e ≤ e') : FactorClose e' ω ω' :=
  let ⟨c, hc, h⟩ := h
  ⟨c, hc, fun g k ↦ (h g k).trans he⟩

theorem symm (h : FactorClose e ω ω') : FactorClose e ω' ω := by
  obtain ⟨c, hc, h⟩ := h
  have hc0 : ∀ g, c g ≠ 0 := fun g ↦ norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  refine ⟨fun g ↦ (c g)⁻¹, fun g ↦ by rw [norm_inv, hc, inv_one], fun g k ↦ ?_⟩
  have h1 : (c g)⁻¹ * (c k)⁻¹ * ω' g k - ω g k * (c (g * k))⁻¹ =
      -((c g)⁻¹ * (c k)⁻¹ * (c (g * k))⁻¹ * (c g * c k * ω g k - ω' g k * c (g * k))) := by
    have := hc0 g; have := hc0 k; have := hc0 (g * k)
    field_simp
    ring
  rw [h1, norm_neg, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv, hc, hc, hc]
  simpa using h g k

theorem trans (h : FactorClose e ω ω') (h' : FactorClose e' ω' ω'') :
    FactorClose (e + e') ω ω'' := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun g ↦ c g * c' g, fun g ↦ by rw [norm_mul, hc, hc', one_mul], fun g k ↦ ?_⟩
  calc _ = ‖c' g * c' k * (c g * c k * ω g k - ω' g k * c (g * k)) +
        c (g * k) * (c' g * c' k * ω' g k - ω'' g k * c' (g * k))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ e + e' := by
        rw [norm_mul, norm_mul, norm_mul, hc', hc', hc, one_mul, one_mul, one_mul]
        exact add_le_add (h g k) (h' g k)

end FactorClose

variable [CompleteSpace H]

/-- A unit vector `φ` whose correlations between two commuting algebras of operators are at most
`δ`. -/
structure HasCorrelations (φ : H) (S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)) (δ : ℝ) : Prop where
  norm_eq_one : ‖φ‖ = 1
  commute : ∀ P ∈ S₁, ∀ Q ∈ S₂, Commute P Q
  nonneg : 0 ≤ δ
  le : ∀ P ∈ S₁, ∀ Q ∈ S₂,
    ‖⟪φ, (P * Q) φ⟫_ℂ - ⟪φ, P φ⟫_ℂ * ⟪φ, Q φ⟫_ℂ‖ ≤ δ * ‖P‖ * ‖Q‖

/-- **Edge operators of the vector `φ`.** The contractions `L g` and `R g` belong to the algebras
`S₁` and `S₂`, their product acts on `φ` as `u g` up to the error `ε`, and the operators `L g`
multiply on `φ` with the factor system `ω` up to the error `μ`. -/
structure IsEdgeFamily [Mul G] (φ : H) (S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)) (u : G → H →L[ℂ] H)
    (ω : G → G → ℂ) (ε μ : ℝ) (L R : G → H →L[ℂ] H) : Prop where
  left_mem : ∀ g, L g ∈ S₁
  right_mem : ∀ g, R g ∈ S₂
  norm_left_le : ∀ g, ‖L g‖ ≤ 1
  norm_right_le : ∀ g, ‖R g‖ ≤ 1
  norm_factor : ∀ g h, ‖ω g h‖ = 1
  apply_le : ∀ g, ‖u g φ - L g (R g φ)‖ ≤ ε
  mul_le : ∀ g h, ‖(u g * L h * star (u g)) (L g φ) - ω g h • L (g * h) φ‖ ≤ μ

section Dressing

variable {M : Type*} [Monoid M] [StarMul M]

private theorem dress_apply_aux {u k₁ k₂ L R : M} (hu : star u * u = 1) (h₁ : star k₁ * k₁ = 1)
    (h₂ : star k₂ * k₂ = 1) (c₁ : Commute (star k₂) k₁) (c₂ : Commute (star k₁) (u * k₂ * star u))
    (c₃ : Commute (star k₁) R) (c₄ : Commute L (u * k₂ * star u)) :
    u * k₁ * star u * L * star k₁ * (u * k₂ * star u * R * star k₂) * (k₁ * k₂) =
        u * k₁ * star u * (u * k₂ * star u) * (L * R) ∧
      u * (k₁ * k₂) = u * k₁ * star u * (u * k₂ * star u) * u := by
  constructor
  · set p₁ := u * k₁ * star u
    set p₂ := u * k₂ * star u
    calc p₁ * L * star k₁ * (p₂ * R * star k₂) * (k₁ * k₂)
        = p₁ * L * (star k₁ * p₂) * R * (star k₂ * k₁) * k₂ := by simp only [mul_assoc]
      _ = p₁ * L * p₂ * (star k₁ * R) * k₁ * (star k₂ * k₂) := by
          rw [c₂.eq, c₁.eq]; simp only [mul_assoc]
      _ = p₁ * (L * p₂) * R * (star k₁ * k₁) := by
          rw [c₃.eq, h₂]; simp only [mul_assoc, mul_one]
      _ = p₁ * p₂ * (L * R) := by rw [c₄.eq, h₁]; simp only [mul_assoc, mul_one]
  · calc u * (k₁ * k₂) = u * k₁ * 1 * k₂ * 1 := by simp only [mul_assoc, mul_one]
      _ = _ := by rw [← hu]; simp only [mul_assoc]

private theorem dress_mul_aux {u v k₁ k₂ L L' L'' : M} (hu : star u * u = 1)
    (h₁ : star k₁ * k₁ = 1) (c₁ : Commute k₂ (u * L' * star u * L)) (c₂ : Commute k₂ L'') :
    u * (v * k₁ * star v * L' * star k₁) * star u * (u * k₁ * star u * L * star k₁) * (k₁ * k₂) =
        u * v * k₁ * star (u * v) * k₂ * (u * L' * star u * L) ∧
      u * v * k₁ * star (u * v) * L'' * star k₁ * (k₁ * k₂) =
        u * v * k₁ * star (u * v) * k₂ * L'' := by
  constructor
  · calc _ = u * v * k₁ * star v * L' * (star k₁ * (star u * u) * k₁) * star u * L *
          (star k₁ * k₁) * k₂ := by simp only [mul_assoc]
      _ = u * v * k₁ * star v * 1 * L' * star u * L * k₂ := by
          rw [hu, mul_one, h₁, mul_one, mul_one, mul_one]
      _ = u * v * k₁ * star (u * v) * (u * L' * star u * L * k₂) := by
          rw [← hu, star_mul]; simp only [mul_assoc]
      _ = _ := by rw [← c₁.eq]; simp only [mul_assoc]
  · calc _ = u * v * k₁ * star (u * v) * L'' * (star k₁ * k₁) * k₂ := by simp only [mul_assoc]
      _ = u * v * k₁ * star (u * v) * (L'' * k₂) := by
          rw [h₁]; simp only [mul_assoc, one_mul]
      _ = _ := by rw [← c₂.eq]; simp only [mul_assoc]

end Dressing

section Contraction

omit [CompleteSpace H] in
private theorem norm_apply_le_of_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (v : H) : ‖T v‖ ≤ ‖v‖ :=
  (T.le_of_opNorm_le hT v).trans_eq (one_mul _)

omit [CompleteSpace H] in
private theorem norm_mul_le_one {S T : H →L[ℂ] H} (hS : ‖S‖ ≤ 1) (hT : ‖T‖ ≤ 1) : ‖S * T‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hT)

omit [CompleteSpace H] in
/-- A contraction does not increase the distance of two vectors. -/
private theorem norm_map_sub_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {v w : H} {e : ℝ}
    (h : ‖v - w‖ ≤ e) : ‖T v - T w‖ ≤ e := by
  rw [← map_sub]
  exact (norm_apply_le_of_le hT _).trans h

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem dist_trans {v w x : H} {e e' : ℝ} (h : ‖v - w‖ ≤ e) (h' : ‖w - x‖ ≤ e') :
    ‖v - x‖ ≤ e + e' :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h h')

omit [CompleteSpace H] in
private theorem norm_smul_sub_le {c : ℂ} (hc : ‖c‖ = 1) {v w : H} {e : ℝ} (h : ‖v - w‖ ≤ e) :
    ‖c • v - c • w‖ ≤ e := by
  rw [← smul_sub, norm_smul, hc, one_mul]
  exact h

omit [CompleteSpace H] in
private theorem norm_op_sub_le {S T : H →L[ℂ] H} {β : ℝ} (h : ‖S - T‖ ≤ β) {v : H} (hv : ‖v‖ ≤ 1) :
    ‖S v - T v‖ ≤ β := by
  rw [← sub_apply]
  exact ((S - T).le_of_opNorm_le h v).trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans h) hv)

private theorem norm_conj_le {u T : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) (hT : ‖T‖ ≤ 1) :
    ‖u * T * star u‖ ≤ 1 :=
  norm_mul_le_one (norm_mul_le_one (ContinuousLinearMap.norm_le_one_of_mem_unitary hu) hT)
    (ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem hu))

private theorem conj_apply {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) (v : H) :
    (u * T * star u) (u v) = u (T v) := by
  have := congrArg (fun S : H →L[ℂ] H ↦ u (T (S v))) (Unitary.mem_iff.mp hu).1
  simpa using this

end Contraction

namespace HasCorrelations

variable {φ : H} {S₁ S₂ : StarSubalgebra ℂ (H →L[ℂ] H)} {δ : ℝ}

/-- **Uniqueness of edge operators, with an explicit error.** If the contractions `L R` and `L' R'`
of the two algebras both carry `φ` to within `ε` of a unit vector `w`, then `L' φ` is within
`9 √(δ + 2 ε)` of a multiple of `L φ` by a scalar of modulus one. -/
theorem exists_norm_sub_smul_le (h : HasCorrelations φ S₁ S₂ δ) {w : H} (hw : ‖w‖ = 1)
    {L R L' R' : H →L[ℂ] H} (hL : L ∈ S₁) (hR : R ∈ S₂) (hL' : L' ∈ S₁) (hR' : R' ∈ S₂)
    (nL : ‖L‖ ≤ 1) (nR : ‖R‖ ≤ 1) (nL' : ‖L'‖ ≤ 1) (nR' : ‖R'‖ ≤ 1) {ε : ℝ}
    (hLR : ‖w - L (R φ)‖ ≤ ε) (hLR' : ‖w - L' (R' φ)‖ ≤ ε) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖L' φ - c • L φ‖ ≤ 9 * √(δ + 2 * ε) := by
  have hδ := h.nonneg
  have hε : 0 ≤ ε := (norm_nonneg _).trans hLR
  have hφ1 : ∀ {T : H →L[ℂ] H}, ‖T‖ ≤ 1 → ‖T φ‖ ≤ 1 := fun hT ↦
    (norm_apply_le_of_le hT φ).trans h.norm_eq_one.le
  set η := δ + 2 * ε with hη
  have hη0 : 0 ≤ η := by positivity
  rcases lt_or_ge (1 / 4) η with hbig | hsmall
  · refine ⟨1, norm_one, ?_⟩
    have h1 : 1 / 2 ≤ √η := Real.le_sqrt_of_sq_le (by linarith)
    calc _ ≤ ‖L' φ‖ + ‖(1 : ℂ) • L φ‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [one_smul]; exact add_le_add (hφ1 nL') (hφ1 nL)
      _ ≤ _ := by linarith
  -- the norms of the vectors with one of the operators
  have hlow : ∀ {X Y : H →L[ℂ] H}, X ∈ S₁ → Y ∈ S₂ → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      ‖w - X (Y φ)‖ ≤ ε → 1 - ε ≤ ‖X φ‖ ∧ 1 - ε ≤ ‖Y φ‖ := by
    intro X Y hX hY nX nY hXY
    have h1 : 1 - ε ≤ ‖X (Y φ)‖ := by
      have := norm_sub_norm_le w (X (Y φ))
      linarith
    have e : X (Y φ) = Y (X φ) := congrArg (· φ) (h.commute _ hX _ hY).eq
    exact ⟨h1.trans (e ▸ norm_apply_le_of_le nY _), h1.trans (norm_apply_le_of_le nX _)⟩
  obtain ⟨h1, h2⟩ := hlow hL hR nL nR hLR
  obtain ⟨h3, h4⟩ := hlow hL' hR' nL' nR' hLR'
  have hdiff : ‖L (R φ) - L' (R' φ)‖ ≤ η * 1 ^ 4 := by
    rw [norm_sub_rev] at hLR
    linarith [dist_trans hLR hLR']
  have key := norm_sub_smul_apply_sq_mul_le_of_clustering h.norm_eq_one h.commute hη0
    (fun P hP Q hQ ↦ (h.le P hP Q hQ).trans (by gcongr; linarith)) hL hL' hR hR' nL nL' nR nR'
    hdiff
  set c₀ : ℂ := ⟪L φ, L' φ⟫_ℂ / (‖L φ‖ : ℂ) ^ 2
  set t := ‖L' φ - c₀ • L φ‖
  have hε8 : 7 / 8 ≤ 1 - ε := by linarith
  have ht : t ≤ 4 * √η := by
    have h5 : (7 / 8 : ℝ) ^ 2 * (7 / 8) ^ 2 * (7 / 8) ^ 2 * t ^ 2 ≤ 5 * η := by
      calc _ ≤ ‖L φ‖ ^ 2 * ‖R φ‖ ^ 2 * ‖R' φ‖ ^ 2 * t ^ 2 := by
            gcongr <;> linarith
        _ ≤ _ := key
        _ ≤ 5 * η := by nlinarith
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hη0]
    nlinarith [sq_nonneg t]
  -- the scalar of modulus one closest to `c₀`
  obtain ⟨c, hc, hcc⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c₀ - c‖ = |‖c₀‖ - 1| := by
    rcases eq_or_ne c₀ 0 with h0 | h0
    · exact ⟨1, norm_one, by rw [h0]; simp⟩
    · have h0' : (‖c₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      refine ⟨c₀ / ‖c₀‖, by rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr h0)], ?_⟩
      have h6 : c₀ - c₀ / ‖c₀‖ = c₀ / ‖c₀‖ * ((‖c₀‖ - 1 : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [h6, norm_mul, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr h0), one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨c, hc, ?_⟩
  have h7 : ‖c₀ • L φ - c • L φ‖ ≤ t + ε := by
    rw [← sub_smul, norm_smul, hcc, ← abs_of_nonneg (norm_nonneg (L φ)), ← abs_mul, sub_mul,
      one_mul, ← norm_smul]
    have h8 : |‖L' φ‖ - ‖c₀ • L φ‖| ≤ t := abs_norm_sub_norm_le _ _
    have h9 := hφ1 nL
    have h10 := hφ1 nL'
    rw [abs_le] at h8 ⊢
    constructor <;> linarith [h8.1, h8.2]
  have h11 : ε ≤ √η := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  calc _ ≤ t + (t + ε) := dist_trans le_rfl h7
    _ ≤ 9 * √η := by linarith

variable [Mul G] {u : G → H →L[ℂ] H} {L R : G → H →L[ℂ] H} {ε : ℝ}

/-- **The factor system of edge operators.** Unitaries `u g` that represent a group, preserve the
two algebras under conjugation, and act on `φ` as products `L g R g` of contractions of the
algebras up to the error `ε` determine a factor system of modulus one with which the operators
`L g` multiply on `φ` up to the error `9 √(δ + 4 ε)`. -/
theorem exists_factor (h : HasCorrelations φ S₁ S₂ δ) (hu : ∀ g, u g ∈ unitary (H →L[ℂ] H))
    (humul : ∀ g k, u (g * k) = u g * u k) (huS₁ : ∀ g, ∀ P ∈ S₁, u g * P * star (u g) ∈ S₁)
    (huS₂ : ∀ g, ∀ P ∈ S₂, u g * P * star (u g) ∈ S₂) (hL : ∀ g, L g ∈ S₁) (hR : ∀ g, R g ∈ S₂)
    (nL : ∀ g, ‖L g‖ ≤ 1) (nR : ∀ g, ‖R g‖ ≤ 1) (hLR : ∀ g, ‖u g φ - L g (R g φ)‖ ≤ ε) :
    ∃ ω : G → G → ℂ, IsEdgeFamily φ S₁ S₂ u ω ε (9 * √(δ + 4 * ε)) L R := by
  have key : ∀ g k, ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖(u g * L k * star (u g)) (L g φ) - c • L (g * k) φ‖ ≤ 9 * √(δ + 4 * ε) := by
    intro g k
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hLR g)
    have nu := ContinuousLinearMap.norm_le_one_of_mem_unitary (hu g)
    have h1 : ‖u (g * k) φ - ((u g * L k * star (u g)) * L g)
        (((u g * R k * star (u g)) * R g) φ)‖ ≤ 2 * ε := by
      have a1 := norm_map_sub_le nu (hLR k)
      have a2 := norm_map_sub_le (norm_conj_le (hu g) (nL k))
        (norm_map_sub_le (norm_conj_le (hu g) (nR k)) (hLR g))
      rw [conj_apply (hu g), conj_apply (hu g)] at a2
      have e1 : u (g * k) φ = u g (u k φ) := by rw [humul]; rfl
      have e2 : ((u g * L k * star (u g)) * L g) (((u g * R k * star (u g)) * R g) φ) =
          (u g * L k * star (u g)) ((u g * R k * star (u g)) (L g (R g φ))) :=
        congrArg (fun T : H →L[ℂ] H ↦ (u g * L k * star (u g)) (T (R g φ)))
          (h.commute _ (hL g) _ (huS₂ g _ (hR k))).eq
      rw [e1, e2, two_mul]
      exact dist_trans a1 a2
    have h2 := h.exists_norm_sub_smul_le (w := u (g * k) φ)
      ((ContinuousLinearMap.norm_map_of_mem_unitary (hu _) φ).trans h.norm_eq_one)
      (hL (g * k)) (hR (g * k)) (mul_mem (huS₁ g _ (hL k)) (hL g))
      (mul_mem (huS₂ g _ (hR k)) (hR g)) (nL _) (nR _)
      (norm_mul_le_one (norm_conj_le (hu g) (nL k)) (nL g))
      (norm_mul_le_one (norm_conj_le (hu g) (nR k)) (nR g)) ((hLR (g * k)).trans (by linarith)) h1
    rwa [show 2 * (2 * ε) = 4 * ε by ring] at h2
  choose ω hω1 hω using key
  exact ⟨ω, hL, hR, nL, nR, hω1, hLR, hω⟩

end HasCorrelations

namespace IsEdgeFamily

variable [Mul G] {φ ψ : H} {S₁ S₂ T₁ T₂ : StarSubalgebra ℂ (H →L[ℂ] H)} {u : G → H →L[ℂ] H}
  {ω ω' : G → G → ℂ} {L R L' R' : G → H →L[ℂ] H} {δ ε μ β : ℝ}

/-- Edge operators for smaller algebras and smaller errors. -/
theorem mono (h : IsEdgeFamily φ S₁ S₂ u ω ε μ L R) (h₁ : S₁ ≤ T₁) (h₂ : S₂ ≤ T₂) {ε' μ' : ℝ}
    (hε : ε ≤ ε') (hμ : μ ≤ μ') : IsEdgeFamily φ T₁ T₂ u ω ε' μ' L R :=
  ⟨fun g ↦ h₁ (h.left_mem g), fun g ↦ h₂ (h.right_mem g), h.norm_left_le, h.norm_right_le,
    h.norm_factor, fun g ↦ (h.apply_le g).trans hε, fun g k ↦ (h.mul_le g k).trans hμ⟩

private theorem factorClose_aux (hφ : HasCorrelations φ S₁ S₂ δ)
    (hu : ∀ g, u g ∈ unitary (H →L[ℂ] H))
    (huS : ∀ g, ∀ P ∈ S₁, u g * P * star (u g) ∈ S₁) (h : IsEdgeFamily φ S₁ S₂ u ω ε μ L R)
    (h' : IsEdgeFamily φ S₁ S₂ u ω' ε μ L' R') :
    FactorClose (4 * μ + 4 * ε + 54 * √(δ + 2 * ε)) ω ω' := by
  have hw : ∀ g, ‖u g φ‖ = 1 := fun g ↦
    (ContinuousLinearMap.norm_map_of_mem_unitary (hu g) φ).trans hφ.norm_eq_one
  choose c hc hcL using fun g ↦ hφ.exists_norm_sub_smul_le (hw g) (h.left_mem g) (h.right_mem g)
    (h'.left_mem g) (h'.right_mem g) (h.norm_left_le g) (h.norm_right_le g) (h'.norm_left_le g)
    (h'.norm_right_le g) (h.apply_le g) (h'.apply_le g)
  refine ⟨c, hc, fun g k ↦ ?_⟩
  have hδ := hφ.nonneg
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h.apply_le g)
  have hμ : 0 ≤ μ := (norm_nonneg _).trans (h.mul_le g k)
  set τ := 9 * √(δ + 2 * ε)
  have hτ : 54 * √(δ + 2 * ε) = 6 * τ := by simp only [τ]; ring
  rw [hτ]
  rcases lt_or_ge (1 / 4) (δ + 2 * ε) with hbig | hsmall
  · have h1 : 1 / 2 ≤ √(δ + 2 * ε) := Real.le_sqrt_of_sq_le (by linarith)
    calc _ ≤ ‖c g * c k * ω g k‖ + ‖ω' g k * c (g * k)‖ := norm_sub_le _ _
      _ = 2 := by
          simp only [norm_mul, hc, h.norm_factor, h'.norm_factor]
          norm_num
      _ ≤ _ := by simp only [τ]; linarith
  have nu := ContinuousLinearMap.norm_le_one_of_mem_unitary (hu g)
  -- moving `R g` past the operators of the first algebra
  have comm : ∀ {X : H →L[ℂ] H}, X ∈ S₁ →
      R g ((u g * X * star (u g)) (L g φ)) = (u g * X * star (u g)) (L g (R g φ)) :=
    fun {X} hX ↦ (congrArg (fun T : H →L[ℂ] H ↦ T φ)
      (hφ.commute _ (mul_mem (huS g _ hX) (h.left_mem g)) _ (h.right_mem g)).eq).symm
  have s0 : ∀ {X : H →L[ℂ] H}, X ∈ S₁ → ‖X‖ ≤ 1 →
      ‖u g (X φ) - R g ((u g * X * star (u g)) (L g φ))‖ ≤ ε := fun {X} hX nX ↦ by
    have := norm_map_sub_le (norm_conj_le (hu g) nX) (h.apply_le g)
    rwa [conj_apply (hu g), ← comm hX] at this
  have s1 : ‖R g ((u g * L' k * star (u g)) (L g φ)) -
      c k • R g ((u g * L k * star (u g)) (L g φ))‖ ≤ ε + τ + ε := by
    have a1 := s0 (h'.left_mem k) (h'.norm_left_le k)
    have a2 := norm_smul_sub_le (hc k) (s0 (h.left_mem k) (h.norm_left_le k))
    have a3 := norm_map_sub_le nu (hcL k)
    rw [norm_sub_rev] at a1
    rw [map_smul] at a3
    exact dist_trans (dist_trans a1 a3) a2
  have nR := h.norm_right_le g
  have s2 := norm_smul_sub_le (c := c g * c k) (by rw [norm_mul, hc, hc, one_mul])
    (norm_map_sub_le nR (h.mul_le g k))
  have s3 := norm_smul_sub_le (hc g) s1
  have s4 := norm_map_sub_le nR (norm_map_sub_le
    (norm_conj_le (hu g) (h'.norm_left_le k)) (hcL g))
  have s5 := norm_map_sub_le nR (h'.mul_le g k)
  have s6 := norm_smul_sub_le (h'.norm_factor g k) (norm_map_sub_le nR (hcL (g * k)))
  simp only [map_smul, smul_smul] at s2 s3 s4 s5 s6
  rw [norm_sub_rev] at s2 s3 s4
  have s7 := dist_trans (dist_trans (dist_trans (dist_trans s2 s3) s4) s5) s6
  -- the vector on which the two scalars act is not small
  have hlow : 1 / 2 ≤ ‖R g (L (g * k) φ)‖ := by
    have hε8 : ε ≤ 1 / 8 := by linarith
    have b1 : 7 / 8 ≤ ‖R g φ‖ := by
      have b2 := norm_sub_norm_le (u g φ) (L g (R g φ))
      have b3 := norm_apply_le_of_le (h.norm_left_le g) (R g φ)
      linarith [h.apply_le g, hw g]
    have b4 : 7 / 8 ≤ ‖L (g * k) φ‖ := by
      have b2 := norm_sub_norm_le (u (g * k) φ) (L (g * k) (R (g * k) φ))
      have e : L (g * k) (R (g * k) φ) = R (g * k) (L (g * k) φ) :=
        congrArg (· φ) (hφ.commute _ (h.left_mem _) _ (h.right_mem _)).eq
      have b3 := norm_apply_le_of_le (h.norm_right_le (g * k)) (L (g * k) φ)
      rw [← e] at b3
      linarith [h.apply_le (g * k), hw (g * k)]
    have key := norm_inner_mul_apply_sub_le_of_clustering hφ.commute hφ.le hδ
      (h.left_mem (g * k)) (h.left_mem (g * k)) (h.right_mem g) (h.right_mem g)
    have e : L (g * k) (R g φ) = R g (L (g * k) φ) :=
      congrArg (· φ) (hφ.commute _ (h.left_mem _) _ (h.right_mem _)).eq
    simp only [e, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at key
    have key2 : ‖((‖R g (L (g * k) φ)‖ ^ 2 - ‖L (g * k) φ‖ ^ 2 * ‖R g φ‖ ^ 2 : ℝ) : ℂ)‖ ≤ δ := by
      push_cast
      refine key.trans ?_
      calc _ ≤ δ * (1 * 1) * (1 * 1) := by
            have := h.norm_left_le (g * k)
            gcongr
        _ = δ := by ring
    rw [Complex.norm_real, Real.norm_eq_abs] at key2
    have b5 : (7 / 8 : ℝ) ^ 2 * (7 / 8) ^ 2 ≤ ‖L (g * k) φ‖ ^ 2 * ‖R g φ‖ ^ 2 := by gcongr
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith [neg_le_of_abs_le key2]
  have s8 : ‖c g * c k * ω g k - ω' g k * c (g * k)‖ * ‖R g (L (g * k) φ)‖ ≤
      2 * μ + 2 * ε + 3 * τ := by
    rw [← norm_smul, sub_smul]
    exact s7.trans (by linarith)
  have h9 : 0 ≤ ‖c g * c k * ω g k - ω' g k * c (g * k)‖ := norm_nonneg _
  nlinarith

/-- **The factor system of edge operators is unique up to a coboundary**, with an explicit error. -/
theorem factorClose (hφ : HasCorrelations φ S₁ S₂ δ) (hu : ∀ g, u g ∈ unitary (H →L[ℂ] H))
    (huS : ∀ g, ∀ P ∈ S₁, u g * P * star (u g) ∈ S₁) (h : IsEdgeFamily φ S₁ S₂ u ω ε ε L R)
    (h' : IsEdgeFamily φ S₁ S₂ u ω' ε ε L' R') : FactorClose (58 * √(δ + 2 * ε)) ω ω' := by
  have hδ := hφ.nonneg
  rcases isEmpty_or_nonempty G with hG | ⟨⟨g⟩⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun g ↦ (hG.false g).elim⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h.apply_le g)
  rcases le_total (δ + 2 * ε) 1 with h1 | h1
  · refine (factorClose_aux hφ hu huS h h').mono ?_
    have h2 : δ + 2 * ε ≤ √(δ + 2 * ε) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun g k ↦ ?_⟩
    have h2 : 1 ≤ √(δ + 2 * ε) := Real.one_le_sqrt.mpr h1
    calc _ ≤ ‖1 * 1 * ω g k‖ + ‖ω' g k * 1‖ := norm_sub_le _ _
      _ = 2 := by
          rw [one_mul, one_mul, mul_one, h.norm_factor, h'.norm_factor]
          norm_num
      _ ≤ _ := by linarith

/-- **Transport of edge operators.** Let `K₁` and `K₂` be unitaries of the algebras `T₁` and `T₂`,
and let `W` be a unitary that commutes with the symmetries `u g`, such that `W K₁ K₂` carries `ψ`
to within `β` of a multiple of `φ` by a phase. If conjugation by `W` carries every contraction of
`T₁` to within `β` of a contraction of `S₁`, and likewise for `T₂` and `S₂`, then edge operators of
`ψ` give edge operators of `φ` with the same factor system. -/
theorem transport (h : IsEdgeFamily ψ T₁ T₂ u ω ε μ L R)
    (hcomm : ∀ P ∈ T₁, ∀ Q ∈ T₂, Commute P Q) (hu : ∀ g, u g ∈ unitary (H →L[ℂ] H))
    (humul : ∀ g k, u (g * k) = u g * u k) (huT₁ : ∀ g, ∀ P ∈ T₁, u g * P * star (u g) ∈ T₁)
    (huT₂ : ∀ g, ∀ P ∈ T₂, u g * P * star (u g) ∈ T₂) {K₁ K₂ W : H →L[ℂ] H} (hK₁ : K₁ ∈ T₁)
    (hK₂ : K₂ ∈ T₂) (hK₁' : K₁ ∈ unitary (H →L[ℂ] H)) (hK₂' : K₂ ∈ unitary (H →L[ℂ] H))
    (hW : W ∈ unitary (H →L[ℂ] H)) (hWu : ∀ g, Commute (u g) W)
    (hWS₁ : ∀ X ∈ T₁, ‖X‖ ≤ 1 → ∃ X' ∈ S₁, ‖X'‖ ≤ 1 ∧ ‖W * X * star W - X'‖ ≤ β)
    (hWS₂ : ∀ X ∈ T₂, ‖X‖ ≤ 1 → ∃ X' ∈ S₂, ‖X'‖ ≤ 1 ∧ ‖W * X * star W - X'‖ ≤ β)
    (hψ : ‖ψ‖ ≤ 1) {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hWψ : ‖W ((K₁ * K₂) ψ) - θ • φ‖ ≤ β) :
    ∃ L' R' : G → H →L[ℂ] H, IsEdgeFamily φ S₁ S₂ u ω (ε + 4 * β) (μ + 5 * β) L' R' := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans hWψ
  have uu : ∀ g, star (u g) * u g = 1 := fun g ↦ (Unitary.mem_iff.mp (hu g)).1
  have k₁ : star K₁ * K₁ = 1 := (Unitary.mem_iff.mp hK₁').1
  have k₂ : star K₂ * K₂ = 1 := (Unitary.mem_iff.mp hK₂').1
  have nK₁ := ContinuousLinearMap.norm_le_one_of_mem_unitary hK₁'
  have nK₂ := ContinuousLinearMap.norm_le_one_of_mem_unitary hK₂'
  have nW := ContinuousLinearMap.norm_le_one_of_mem_unitary hW
  -- the operators dressed by `K₁` and `K₂`
  set A : G → H →L[ℂ] H := fun g ↦ u g * K₁ * star (u g) * L g * star K₁
  set B : G → H →L[ℂ] H := fun g ↦ u g * K₂ * star (u g) * R g * star K₂
  set χ : H := (K₁ * K₂) ψ
  have hA : ∀ g, A g ∈ T₁ := fun g ↦
    mul_mem (mul_mem (huT₁ g _ hK₁) (h.left_mem g)) (star_mem hK₁)
  have hB : ∀ g, B g ∈ T₂ := fun g ↦
    mul_mem (mul_mem (huT₂ g _ hK₂) (h.right_mem g)) (star_mem hK₂)
  have nA : ∀ g, ‖A g‖ ≤ 1 := fun g ↦
    norm_mul_le_one (norm_mul_le_one (norm_conj_le (hu g) nK₁) (h.norm_left_le g))
      (ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem hK₁'))
  have nB : ∀ g, ‖B g‖ ≤ 1 := fun g ↦
    norm_mul_le_one (norm_mul_le_one (norm_conj_le (hu g) nK₂) (h.norm_right_le g))
      (ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem hK₂'))
  have hAB : ∀ g, ‖u g χ - A g (B g χ)‖ ≤ ε := fun g ↦ by
    obtain ⟨e1, e2⟩ := dress_apply_aux (uu g) k₁ k₂ (hcomm _ hK₁ _ (star_mem hK₂)).symm
      (hcomm _ (star_mem hK₁) _ (huT₂ g _ hK₂)) (hcomm _ (star_mem hK₁) _ (h.right_mem g))
      (hcomm _ (h.left_mem g) _ (huT₂ g _ hK₂))
    have e1' := congrArg (fun T : H →L[ℂ] H ↦ T ψ) e1
    have e2' := congrArg (fun T : H →L[ℂ] H ↦ T ψ) e2
    have := norm_map_sub_le (norm_mul_le_one (norm_conj_le (hu g) nK₁) (norm_conj_le (hu g) nK₂))
      (h.apply_le g)
    exact (congrArg norm (congrArg₂ (· - ·) e2' e1')).trans_le this
  have hAA : ∀ g k, ‖(u g * A k * star (u g)) (A g χ) - ω g k • A (g * k) χ‖ ≤ μ := fun g k ↦ by
    obtain ⟨e1, e2⟩ := dress_mul_aux (v := u k) (L'' := L (g * k)) (uu g) k₁
      (hcomm _ (mul_mem (huT₁ g _ (h.left_mem k)) (h.left_mem g)) _ hK₂).symm
      (hcomm _ (h.left_mem (g * k)) _ hK₂).symm
    rw [← humul] at e1 e2
    have e1' := congrArg (fun T : H →L[ℂ] H ↦ T ψ) e1
    have e2' := congrArg (fun T : H →L[ℂ] H ↦ ω g k • T ψ) e2
    have := norm_map_sub_le (norm_mul_le_one (norm_conj_le (hu (g * k)) nK₁) nK₂) (h.mul_le g k)
    rw [map_smul] at this
    exact (congrArg norm (congrArg₂ (· - ·) e1' e2')).trans_le this
  choose L' hL' nL' hAL' using fun g ↦ hWS₁ _ (hA g) (nA g)
  choose R' hR' nR' hBR' using fun g ↦ hWS₂ _ (hB g) (nB g)
  -- the vector `W χ`
  have hχ1 : ‖W χ‖ ≤ 1 := (norm_apply_le_of_le nW _).trans
    ((norm_apply_le_of_le (norm_mul_le_one nK₁ nK₂) ψ).trans hψ)
  have uW : ∀ g (v : H), u g (W v) = W (u g v) := fun g v ↦
    congrArg (fun S : H →L[ℂ] H ↦ S v) (hWu g).eq
  have phase : ∀ {v w : H} {e : ℝ}, ‖θ • v - θ • w‖ ≤ e → ‖v - w‖ ≤ e := fun {v w e} hvw ↦ by
    rwa [← smul_sub, norm_smul, hθ, one_mul] at hvw
  have hWψ' : ‖θ • φ - W χ‖ ≤ β := by rwa [norm_sub_rev]
  refine ⟨L', R', hL', hR', nL', nR', h.norm_factor, fun g ↦ phase ?_, fun g k ↦ phase ?_⟩
  · have nu := ContinuousLinearMap.norm_le_one_of_mem_unitary (hu g)
    have a1 := norm_map_sub_le nu hWψ'
    have a2 := norm_map_sub_le nW (hAB g)
    have a3 : ‖W (A g (B g χ)) - L' g (W (B g χ))‖ ≤ β := by
      have := norm_op_sub_le (hAL' g) (v := W (B g χ)) ((norm_apply_le_of_le nW _).trans
        ((norm_apply_le_of_le (nB g) _).trans
          ((norm_apply_le_of_le (norm_mul_le_one nK₁ nK₂) ψ).trans hψ)))
      rwa [conj_apply hW] at this
    have a4 : ‖L' g (W (B g χ)) - L' g (R' g (W χ))‖ ≤ β := by
      have := norm_op_sub_le (hBR' g) hχ1
      rw [conj_apply hW] at this
      exact norm_map_sub_le (nL' g) this
    have a5 := norm_map_sub_le (nL' g) (norm_map_sub_le (nR' g) hWψ)
    rw [uW] at a1
    simp only [map_smul] at a1 a5
    exact (dist_trans (dist_trans (dist_trans (dist_trans a1 a2) a3) a4) a5).trans
      (by linarith)
  · have nT := norm_conj_le (hu g) (nL' k)
    have a1 := norm_map_sub_le nT (norm_map_sub_le (nL' g) hWψ')
    have b1 := norm_op_sub_le (hAL' g) hχ1
    rw [conj_apply hW, norm_sub_rev] at b1
    have a2 := norm_map_sub_le nT b1
    -- conjugation by `W` commutes with conjugation by the symmetry
    have b2 : ‖u g * L' k * star (u g) - W * (u g * A k * star (u g)) * star W‖ ≤ β := by
      have hs : star (u g) * star W = star W * star (u g) := by
        rw [← star_mul, ← star_mul, (hWu g).eq]
      have e : u g * L' k * star (u g) - W * (u g * A k * star (u g)) * star W =
          u g * (L' k - W * A k * star W) * star (u g) := by
        rw [mul_sub, sub_mul]
        congr 1
        calc _ = W * u g * A k * (star (u g) * star W) := by simp only [mul_assoc]
          _ = _ := by rw [hs, ← (hWu g).eq]; simp only [mul_assoc]
      rw [e]
      have nu := ContinuousLinearMap.norm_le_one_of_mem_unitary (hu g)
      have nu' := ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem (hu g))
      calc _ ≤ ‖u g‖ * ‖L' k - W * A k * star W‖ * ‖star (u g)‖ :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * β * 1 := by have := hAL' k; rw [norm_sub_rev] at this; gcongr
        _ = β := by ring
    have a3 := norm_op_sub_le b2 (v := W (A g χ)) ((norm_apply_le_of_le nW _).trans
      ((norm_apply_le_of_le (nA g) _).trans
        ((norm_apply_le_of_le (norm_mul_le_one nK₁ nK₂) ψ).trans hψ)))
    rw [conj_apply hW] at a3
    have a4 := norm_map_sub_le nW (hAA g k)
    have a5 := norm_op_sub_le (hAL' (g * k)) hχ1
    rw [conj_apply hW] at a5
    have a6 := norm_smul_sub_le (h.norm_factor g k)
      (dist_trans a5 (norm_map_sub_le (nL' (g * k)) hWψ))
    simp only [map_smul] at a1 a4 a6
    rw [smul_comm (ω g k) θ] at a6
    exact (dist_trans (dist_trans (dist_trans (dist_trans a1 a2) a3) a4) a6).trans (by linarith)

end IsEdgeFamily
