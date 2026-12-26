/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledProjector
import TNLean.Algebra.PolyGrowth

/-!
# Polynomial bounds for the sampled power projector

For fixed local dimension, positive gap and positive inverse-polynomial precision, the
sample count and simultaneous cut ranks have polynomial bounds whenever the ratio
of ground energy to gap is bounded. The constants are chosen before the chain length
and ground energy.

**Scope restriction (ground energy):** The theorems assume a fixed bound `B` on
`E₀ / Δ`, and the polynomial degree depends on `B`. The printed corollary states the
bound without this ratio; the retained ground-energy dependence is recorded in
`docs/paper-gaps/lvv13_runtime_ground_energy.tex`.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, Corollary
`c:agsp`, lines 626–649. The normalization dependence is retained explicitly.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw

/-- Polynomial degree of the sampled-word count under the bound `E₀ / Δ ≤ B`.
The dependence on the ground energy is affine in `⌈B⌉₊`. -/
noncomputable def sampledProjectorWordDegree (s : ℕ) (B : ℝ) : ℕ :=
  2 * (s * ⌈B⌉₊ + 1) + (2 * s + 1)

/-- Coefficient of `log L` in the simultaneous bound for the number of
occurrences of every letter in every sampled word. -/
noncomputable def sampledProjectorLetterSlope (s : ℕ) (Δ B : ℝ) : ℝ :=
  2 * (s : ℝ) / Δ + 2 * ((sampledProjectorWordDegree s B : ℝ) + 4)

/-- Polynomial degree contributed by the simultaneous operator Schmidt rank. -/
noncomputable def sampledProjectorRankDegree (q s : ℕ) (Δ B : ℝ) : ℕ :=
  ⌈2 * sampledProjectorLetterSlope s Δ B * Real.log q⌉₊

/-- Polynomial degree of the number of sampled cut factors, including their
simultaneous operator Schmidt ranks. -/
noncomputable def sampledProjectorTotalDegree (q s : ℕ) (Δ B : ℝ) : ℕ :=
  sampledProjectorWordDegree s B + sampledProjectorRankDegree q s Δ B

/-- Linear coefficient of the ground-energy bound in the total sampled-factor
degree. -/
noncomputable def sampledProjectorEnergyDegreeSlope (q s : ℕ) : ℕ :=
  2 * s + ⌈8 * (s : ℝ) * Real.log q⌉₊

/-- Ground-energy-independent part of the total sampled-factor degree. -/
noncomputable def sampledProjectorEnergyDegreeIntercept (q s : ℕ) (Δ : ℝ) : ℕ :=
  2 * s + 3 + ⌈(4 * (s : ℝ) / Δ + 8 * s + 28) * Real.log q⌉₊

/-- The total sampled-factor degree grows at most linearly in the ceiling of
the ground-energy-to-gap bound. -/
theorem sampledProjectorTotalDegree_le_affine {q : ℕ} (hq : 1 ≤ q) (s : ℕ)
    {Δ B : ℝ} (hΔ : 0 < Δ) :
    sampledProjectorTotalDegree q s Δ B ≤
      sampledProjectorEnergyDegreeIntercept q s Δ +
        sampledProjectorEnergyDegreeSlope q s * ⌈B⌉₊ := by
  let r := ⌈B⌉₊
  let α := 8 * (s : ℝ) * Real.log q
  let β := (4 * (s : ℝ) / Δ + 8 * s + 28) * Real.log q
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have harg : 2 * sampledProjectorLetterSlope s Δ B * Real.log q =
      α * (r : ℝ) + β := by
    dsimp only [sampledProjectorLetterSlope, sampledProjectorWordDegree, α, β, r]
    push_cast
    ring
  have hreal : α * (r : ℝ) + β ≤
      (⌈α⌉₊ : ℝ) * r + (⌈β⌉₊ : ℝ) := by
    have hαceil : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
    have hβceil : β ≤ (⌈β⌉₊ : ℝ) := Nat.le_ceil β
    exact add_le_add (mul_le_mul_of_nonneg_right hαceil (Nat.cast_nonneg r)) hβceil
  have hceil : ⌈α * (r : ℝ) + β⌉₊ ≤ ⌈α⌉₊ * r + ⌈β⌉₊ := by
    refine (Nat.ceil_mono hreal).trans_eq ?_
    convert Nat.ceil_natCast (R := ℝ) (⌈α⌉₊ * r + ⌈β⌉₊) using 1
    push_cast
    ring
  unfold sampledProjectorTotalDegree sampledProjectorRankDegree
  rw [harg]
  unfold sampledProjectorWordDegree sampledProjectorEnergyDegreeIntercept
    sampledProjectorEnergyDegreeSlope
  dsimp only [α, β, r] at hceil ⊢
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- The degree appearing in the final MPS theorem inherits the same linear
ground-energy dependence. -/
theorem sampledGroundStateDegree_le_affine {q : ℕ} (hq : 1 ≤ q) (s p₀ : ℕ)
    {Δ B : ℝ} (hΔ : 0 < Δ) :
    2 * sampledProjectorTotalDegree q s Δ B + p₀ ≤
      (2 * sampledProjectorEnergyDegreeIntercept q s Δ + p₀) +
        (2 * sampledProjectorEnergyDegreeSlope q s) * ⌈B⌉₊ := by
  have h := Nat.mul_le_mul_left 2
    (sampledProjectorTotalDegree_le_affine (B := B) hq s hΔ)
  rw [Nat.mul_add, ← Nat.mul_assoc] at h
  omega

/-- A bound on the ground-energy-to-gap ratio gives a uniform polynomial bound for
the number of sampled words, with degree affine in `⌈B⌉₊`. This is the
ground-energy dependence retained in the published correction to LVV13,
Corollary `c:agsp`, lines 626–649. -/
theorem exists_sampledProjectorWordCount_polynomial_explicit_degree {q : ℕ}
    (hq : 1 ≤ q) (s : ℕ)
    {c Δ B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L →
      0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      (sampledProjectorWordCount q L E₀ (c / (L : ℝ) ^ s)
        ⌈((L - E₀) / Δ) * Real.log (1 / (c / (L : ℝ) ^ s))⌉₊ : ℝ) ≤
          C * (L : ℝ) ^ sampledProjectorWordDegree s B := by
  let r := ⌈B⌉₊
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  -- All growth degrees are taken in the length, uniformly over the admissible pairs `(L, E₀)`.
  let ι := {x : ℕ × ℝ // 1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 + 1 ≤ x.1 ∧ x.2 / Δ ≤ B}
  let X : ι → ℝ := fun x ↦ x.val.1
  let η : ι → ℝ := fun x ↦ c / X x ^ s
  let N : ι → ℝ := fun x ↦
    powerNormalization x.val.1 x.val.2 ^ ⌈((X x - x.val.2) / Δ) * Real.log (1 / η x)⌉₊
  have hne (x : ι) : NeZero x.val.1 := ⟨by have := x.property.1; omega⟩
  have hX : ∀ x, 1 ≤ X x := fun x ↦ Nat.one_le_cast.mpr x.property.1
  have hX0 : ∀ x, 0 < X x := fun x ↦ zero_lt_one.trans_le (hX x)
  have hη : ∀ x, 0 < η x := fun x ↦ div_pos hc (pow_pos (hX0 x) s)
  have hη1 : ∀ x, η x ≤ 1 := fun x ↦
    (div_le_one (pow_pos (hX0 x) s)).mpr (hc1.trans (one_le_pow₀ (hX x)))
  have hηinv : IsPolyBigO X s fun x ↦ 1 / η x :=
    .of_le hX (1 / c) (fun x ↦ (one_div_pos.mpr (hη x)).le) fun x ↦ le_of_eq (by
      simp only [η, one_div_div]; ring)
  have hN : IsPolyBigO X (s * r + 1) N :=
    .of_le hX ((1 / c) ^ r)
      (fun x ↦ pow_nonneg (zero_le_one.trans (one_le_powerNormalization x.property.2.1
        (by linarith [x.property.2.2.1]))) _) fun x ↦ by
      calc
        _ ≤ X x * (1 / η x) ^ (x.val.2 / Δ) :=
          powerNormalization_pow_ceil_le x.property.2.1 x.property.2.2.1 hΔ (hη x) (hη1 x)
        _ ≤ X x * (1 / η x) ^ (r : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_one_div (hη x) (hη1 x))
            (x.property.2.2.2.trans (Nat.le_ceil B))) (hX0 x).le
        _ = _ := by
          rw [Real.rpow_natCast, one_div_div, _root_.div_pow, ← pow_mul, pow_succ]; ring
  have hlog : IsPolyBigO X 1 fun x ↦ Real.log (8 * (q : ℝ) ^ x.val.1 * X x ^ 3) :=
    .of_le hX (Real.log 8 + Real.log q + 3) (fun x ↦ Real.log_nonneg (by
        have := one_le_pow₀ (n := x.val.1) hq'
        have := one_le_pow₀ (n := 3) (hX x)
        nlinarith)) fun x ↦ by
      have h0 := hX0 x
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow]
      have h8 := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)) (hX x)
      have hlogX := Real.log_le_self h0.le
      norm_num only [Nat.cast_ofNat, pow_one]
      linarith only [h8, hlogX]
  have hη0 : IsPolyBigO X 0 η :=
    (IsPolyBigO.const 1).of_abs_le fun x ↦ by simpa [abs_of_pos (hη x)] using hη1 x
  have hcount : IsPolyBigO X (sampledProjectorWordDegree s B) fun x ↦
      (⌈(2 * (N x + 1) ^ 2 + 2 * (N x + 1) * η x / 3) / η x ^ 2 *
        Real.log (8 * (q : ℝ) ^ x.val.1 * X x ^ 3)⌉₊ : ℝ) + 1 := by
    simp only [div_eq_mul_inv _ (3 : ℝ)]
    change IsPolyBigO X (2 * (s * r + 1) + (2 * s + 1)) _
    poly_growth
  obtain ⟨C, hC, hbound⟩ := hcount.exists_le hX
  refine ⟨C, hC, fun L E₀ hL hE₀ hE₀L hEB ↦ ?_⟩
  exact (Nat.cast_succ _).trans_le (hbound ⟨(L, E₀), hL, hE₀, hE₀L, hEB⟩)

/-- The simultaneous letter bound grows logarithmically in the length with
the explicit slope `sampledProjectorLetterSlope s Δ B`. LVV13, Corollary
`c:agsp`, lines 626–649. -/
theorem exists_sampledProjectorLetterBound_logarithmic_explicit_slope {q : ℕ}
    (hq : 1 ≤ q) (s : ℕ)
    {c Δ B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΔ : 0 < Δ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L →
      0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      let m := ⌈((L - E₀) / Δ) * Real.log (1 / (c / (L : ℝ) ^ s))⌉₊
      let ℓ := sampledProjectorWordCount q L E₀ (c / (L : ℝ) ^ s) m
      (sampledProjectorLetterBound L ℓ m : ℝ) ≤
        sampledProjectorLetterSlope s Δ B * Real.log L + b := by
  obtain ⟨C, hC, hcount⟩ :=
    exists_sampledProjectorWordCount_polynomial_explicit_degree (B := B) hq s hc hc1 hΔ
  let p := sampledProjectorWordDegree s B
  let Q := Real.log (1 / c)
  have hQ : 0 ≤ Q := Real.log_nonneg (one_le_one_div hc hc1)
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  let A := sampledProjectorLetterSlope s Δ B
  let b := 2 * Q / Δ + 3 + 2 * Real.log (4 * C)
  have h4C : 0 < 4 * C := by positivity
  have hlog4C : 0 ≤ Real.log (4 * C) := Real.log_nonneg (by linarith)
  refine ⟨b, by dsimp only [b]; positivity, ?_⟩
  intro L E₀ hL hE₀ hE₀L hEB m ℓ
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL'
  have hη : 0 < c / (L : ℝ) ^ s := div_pos hc (pow_pos hLp s)
  have hη1 : c / (L : ℝ) ^ s ≤ 1 := (div_le_one (pow_pos hLp s)).mpr (hc1.trans (one_le_pow₀ hL'))
  have hlog : Real.log (1 / (c / (L : ℝ) ^ s)) = Q + s * Real.log L := by
    rw [one_div_div, Real.log_div (pow_pos hLp s).ne' hc.ne', Real.log_pow]
    dsimp only [Q]
    rw [Real.log_div (by norm_num) hc.ne', Real.log_one]
    ring
  have hx : 0 ≤ ((L - E₀) / Δ) * Real.log (1 / (c / (L : ℝ) ^ s)) := by
    rw [hlog]
    exact mul_nonneg (div_nonneg (by linarith) hΔ.le)
      (add_nonneg hQ (mul_nonneg (Nat.cast_nonneg s) hlogL))
  have hm : (m : ℝ) ≤ (L / Δ) * (Q + s * Real.log L) + 1 := by
    refine (Nat.ceil_lt_add_one hx).le.trans ?_
    rw [hlog]
    gcongr
    linarith
  have hmdiv : (m : ℝ) / L ≤ (Q + s * Real.log L) / Δ + 1 := by
    apply (div_le_iff₀ hLp).mpr
    calc
      _ ≤ (L / Δ) * (Q + s * Real.log L) + 1 := hm
      _ ≤ (L / Δ) * (Q + s * Real.log L) + L := add_le_add_right hL' _
      _ = _ := by ring
  have hℓ : (ℓ : ℝ) ≤ C * (L : ℝ) ^ p := hcount L E₀ hL hE₀ hE₀L hEB
  have hℓ1 : (1 : ℝ) ≤ ℓ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  have hlogℓ : Real.log ℓ ≤ Real.log C + (p : ℝ) * Real.log L := by
    calc
      _ ≤ Real.log (C * (L : ℝ) ^ p) := Real.log_le_log (by linarith) hℓ
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlogprod : Real.log (4 * (ℓ : ℝ) * L ^ 4) ≤
      Real.log (4 * C) + ((p : ℝ) + 4) * Real.log L := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by positivity : C ≠ 0)]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hlogℓ]
  have hlogprod0 : 0 ≤ Real.log (4 * (ℓ : ℝ) * L ^ 4) :=
    Real.log_nonneg (by
      have hpow : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL'
      nlinarith only [hℓ1, hpow])
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 2 * (m : ℝ) / L + 2 * Real.log (4 * (ℓ : ℝ) * L ^ 4) by positivity)
  change (⌈2 * (m : ℝ) / L + 2 * Real.log (4 * (ℓ : ℝ) * L ^ 4)⌉₊ : ℝ) ≤ _
  dsimp only [A, sampledProjectorLetterSlope, b]
  have hmdiv' : 2 * (m : ℝ) / L ≤ 2 * Q / Δ + (2 * s / Δ) * Real.log L + 2 := by
    calc
      _ = 2 * ((m : ℝ) / L) := by ring
      _ ≤ 2 * ((Q + s * Real.log L) / Δ + 1) := mul_le_mul_of_nonneg_left hmdiv (by norm_num)
      _ = _ := by ring
  linarith only [hceil, hmdiv', hlogprod]

/-- Existential-slope form of
`exists_sampledProjectorLetterBound_logarithmic_explicit_slope`. -/
theorem exists_sampledProjectorLetterBound_logarithmic {q : ℕ} (hq : 1 ≤ q) (s : ℕ)
    {c Δ B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΔ : 0 < Δ) :
    ∃ A b : ℝ, 0 ≤ A ∧ 0 ≤ b ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L →
      0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      let m := ⌈((L - E₀) / Δ) * Real.log (1 / (c / (L : ℝ) ^ s))⌉₊
      let ℓ := sampledProjectorWordCount q L E₀ (c / (L : ℝ) ^ s) m
      (sampledProjectorLetterBound L ℓ m : ℝ) ≤ A * Real.log L + b := by
  obtain ⟨b, hb, hletters⟩ :=
    exists_sampledProjectorLetterBound_logarithmic_explicit_slope hq s hc hc1 hΔ
  refine ⟨sampledProjectorLetterSlope s Δ B, b, ?_, hb, hletters⟩
  unfold sampledProjectorLetterSlope
  positivity


/-- One polynomial of explicit degree bounds the number of sampled factors and
their simultaneous operator Schmidt ranks. LVV13, Claim `c:errorreduction`,
lines 584–591, and Corollary `c:agsp`, lines 626–649. -/
theorem exists_sampledProjector_uniform_polynomial_explicit_degree {q : ℕ}
    (hq : 1 ≤ q) (s : ℕ)
    {c Δ B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΔ : 0 < Δ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L →
      0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      let m := ⌈((L - E₀) / Δ) * Real.log (1 / (c / (L : ℝ) ^ s))⌉₊
      let ℓ := sampledProjectorWordCount q L E₀ (c / (L : ℝ) ^ s) m
      let D := q ^ (2 * sampledProjectorLetterBound L ℓ m)
      ℓ * D ≤ C * L ^ sampledProjectorTotalDegree q s Δ B ∧
        D ≤ C * L ^ sampledProjectorTotalDegree q s Δ B := by
  obtain ⟨C, hC, hcount⟩ :=
    exists_sampledProjectorWordCount_polynomial_explicit_degree (B := B) hq s hc hc1 hΔ
  obtain ⟨b, hb, hletters⟩ :=
    exists_sampledProjectorLetterBound_logarithmic_explicit_slope (B := B) hq s hc hc1 hΔ
  let p := sampledProjectorWordDegree s B
  let A := sampledProjectorLetterSlope s Δ B
  let d := sampledProjectorRankDegree q s Δ B
  let K := Real.exp (2 * b * Real.log q)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq'
  have hK : 1 ≤ K := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨⌈C * K⌉₊, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ (⌈C * K⌉₊ : ℝ) from
      (one_le_mul_of_one_le_of_one_le hC hK).trans (Nat.le_ceil _))
  · intro L E₀ hL hE₀ hE₀L hEB m ℓ D
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hLp : (0 : ℝ) < L := by linarith
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL'
    have hκ : (sampledProjectorLetterBound L ℓ m : ℝ) ≤ A * Real.log L + b :=
      hletters L E₀ hL hE₀ hE₀L hEB
    have hexponent : (2 * (sampledProjectorLetterBound L ℓ m : ℝ)) * Real.log q ≤
        (d : ℝ) * Real.log L + 2 * b * Real.log q := by
      have hfirst := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ 2 * Real.log q)
      have hd : 2 * A * Real.log q ≤ (d : ℝ) := Nat.le_ceil _
      have hsecond := mul_le_mul_of_nonneg_right hd hlogL
      linarith only [hfirst, hsecond]
    have hD : (D : ℝ) ≤ K * (L : ℝ) ^ d := by
      calc
        _ = Real.exp ((2 * (sampledProjectorLetterBound L ℓ m : ℝ)) * Real.log q) := by
          have he : Real.exp (((2 * sampledProjectorLetterBound L ℓ m : ℕ) : ℝ) *
              Real.log q) = (q : ℝ) ^ (2 * sampledProjectorLetterBound L ℓ m) := by
            rw [Real.exp_natCast_mul, Real.exp_log hqp]
          simpa only [D, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using he.symm
        _ ≤ Real.exp ((d : ℝ) * Real.log L + 2 * b * Real.log q) :=
          Real.exp_le_exp.mpr hexponent
        _ = K * (L : ℝ) ^ d := by
          rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hLp]
          exact mul_comm _ _
    have hboth : ℓ * D ≤ ⌈C * K⌉₊ * L ^ (p + d) := by
      have hreal := mul_le_mul (hcount L E₀ hL hE₀ hE₀L hEB) hD
        (Nat.cast_nonneg D) (by positivity : 0 ≤ C * (L : ℝ) ^ p)
      have hreal' : (ℓ : ℝ) * D ≤ (⌈C * K⌉₊ : ℝ) * (L : ℝ) ^ (p + d) := by
        calc
          _ ≤ (C * (L : ℝ) ^ p) * (K * (L : ℝ) ^ d) := hreal
          _ = (C * K) * (L : ℝ) ^ (p + d) := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      exact_mod_cast hreal'
    exact ⟨hboth, (Nat.le_mul_of_pos_left D (Nat.pos_of_neZero ℓ)).trans hboth⟩

/-- Existential-degree form of
`exists_sampledProjector_uniform_polynomial_explicit_degree`. -/
theorem exists_sampledProjector_uniform_polynomial {q : ℕ} (hq : 1 ≤ q) (s : ℕ)
    {c Δ B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hΔ : 0 < Δ) :
    ∃ C p : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L →
      0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      let m := ⌈((L - E₀) / Δ) * Real.log (1 / (c / (L : ℝ) ^ s))⌉₊
      let ℓ := sampledProjectorWordCount q L E₀ (c / (L : ℝ) ^ s) m
      let D := q ^ (2 * sampledProjectorLetterBound L ℓ m)
      ℓ * D ≤ C * L ^ p ∧ D ≤ C * L ^ p := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_sampledProjector_uniform_polynomial_explicit_degree hq s hc hc1 hΔ
  exact ⟨C, sampledProjectorTotalDegree q s Δ B, hC, hbound⟩

end TNLean.MPS.AreaLaw
