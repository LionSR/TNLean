/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.IndexLattice
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TranslationFusion

/-!
# Which dimensions can whole-site translations support?

When every correction index is an integer power of the site dimension `d = b ^ g`,
with `b` primitive, every squared index is an integer power of `b`.
Thus the irrational dimensions have a common squarefree part. A self-dual label
satisfies the stronger restriction with `d` itself in place of `b`.

## References

Wen, Inamura and Schäfer-Nameki, arXiv:2605.15194v1, §2.4, Theorem 2.1 (2.20).
The extra condition here concerns the allowed correction indices.
-/

@[expose] public section

open MPTensor MPSTensor

namespace MPOTensor

/-- Prime exponents of a site dimension. -/
noncomputable def primeExponents (b : ℕ) (p : Nat.Primes) : ℤ :=
  multiplicity p.val b

/-- A positive rational with all prime exponents zero equals one. -/
private theorem rat_eq_one {q : ℚ} (hq : 0 < q)
    (h : ∀ p : Nat.Primes, padicValRat p.val q = 0) : q = 1 := by
  let n := q.num.toNat
  have hn : (n : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le
  have hn0 : n ≠ 0 := by have := Rat.num_pos.mpr hq; lia
  have he : (n : ℚ) / q.den = q := by
    exact (congrArg (· / (q.den : ℚ)) (show (n : ℚ) = (q.num : ℚ) by exact_mod_cast hn)).trans
      q.num_div_den
  have eq : n = q.den := by
    refine Nat.eq_of_factorization_eq' hn0 q.den_ne_zero ?_
    ext p
    by_cases hp : Nat.Prime p
    · have : Fact p.Prime := ⟨hp⟩
      have hv : padicValRat p q = 0 := h ⟨p, hp⟩
      rw [← he, padicValRat.div (by exact_mod_cast hn0) (by exact_mod_cast q.den_ne_zero),
        padicValRat.of_nat, padicValRat.of_nat, sub_eq_zero] at hv
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      exact_mod_cast hv
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [← he, eq, div_self (by exact_mod_cast q.den_ne_zero)]

/-- Prime valuations determine the entire positive rational squared index. -/
theorem IsRegular.ratio_eq_zpow {d D b : ℕ} [NeZero d] {A : MPOTensor d D}
    (h : IsRegular A) (hb : 0 < b) {k : ℤ} (he : indexValuation A = k • primeExponents b) :
    rankDensity A / rankDensity (MPOTensor.physicalAdjointTensor A) = (b : ℝ) ^ k := by
  have hr : 0 < rationalDensity A := by
    exact_mod_cast (h.cast_rationalDensity.symm ▸ h.rankDensity_pos :
      0 < (rationalDensity A : ℝ))
  have hl := h.physicalAdjointTensor
  have ht : 0 < rationalDensity (MPOTensor.physicalAdjointTensor A) := by
    exact_mod_cast (hl.cast_rationalDensity.symm ▸ hl.rankDensity_pos :
      0 < (rationalDensity (MPOTensor.physicalAdjointTensor A) : ℝ))
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hpow := zpow_pos hb' k
  have hv : rationalDensity A / rationalDensity (MPOTensor.physicalAdjointTensor A) =
      (b : ℚ) ^ k := by
    apply (div_eq_one_iff_eq hpow.ne').mp
    refine rat_eq_one (div_pos (div_pos hr ht) hpow) fun p => ?_
    have : Fact p.val.Prime := ⟨p.property⟩
    rw [padicValRat.div (div_pos hr ht).ne' hpow.ne', padicValRat.div hr.ne' ht.ne',
      padicValRat.zpow, padicValRat.of_nat, sub_eq_zero]
    exact congrFun he p
  rw [← h.cast_rationalDensity, ← hl.cast_rationalDensity]
  simpa only [Rat.cast_div, Rat.cast_zpow, Rat.cast_natCast] using
    congrArg (Rat.cast (K := ℝ)) hv

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
  {d : ℕ} [NeZero d] {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {χU : ∀ a b c, Fin (N a b c) → ℕ} {U : ∀ a b c j, MPOTensor d (χU a b c j)}
  {χV : ι → ℕ} {V : ∀ a, MPOTensor d (χV a)}

omit [NeZero d] in
/-- An integer power gives a multiple of the prime-exponent vector. -/
theorem densityValuation_eq_zsmul {D b : ℕ} {A : MPOTensor d D} {m : ℤ}
    (h : rankDensity A = (b : ℝ) ^ m) :
    densityValuation A = m • primeExponents b := by
  have hq : rankDensity A = (((b : ℚ) ^ m : ℚ) : ℝ) := by simpa using h
  ext p
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [densityValuation, rationalDensity_eq hq, padicValRat.zpow, padicValRat.of_nat]
  rfl

/-- When every correction index is a power of `b` and its exponent vector
is primitive (the Bézout hypothesis `hφ`), the squared index of each label is
a power of `b`. The displayed multiplicities specify the square class exactly. -/
theorem IsMPOFusionUpToQCA.exists_zpow_of_cyclic_indices
    (h : IsMPOFusionUpToQCA O N e dual U V) {b : ℕ} (hb : 0 < b)
    (φ : (Nat.Primes → ℤ) →+ ℤ) (hφ : φ (primeExponents b) = 1)
    (hU : ∀ a c t j, ∃ m : ℤ, rankDensity (U a c t j) = (b : ℝ) ^ m)
    (a : ι) :
    ∃ k : ℤ, indexValuation (O a) = k • primeExponents b ∧
      rankDensity (O a) / rankDensity (physicalAdjointTensor (O a)) = (b : ℝ) ^ k ∧
      ∀ n : ℕ, perronFrobeniusDim N a ^ 2 = n → ∀ p : Nat.Primes,
        (multiplicity p.val n : ℤ) = k * primeExponents b p +
          2 * densityValuation (physicalAdjointTensor (O a)) p := by
  let Λ := (Submodule.span ℤ {primeExponents b}).toAddSubgroup
  have hu : ∀ i l c j, densityValuation (U i l c j) ∈ Λ := by
    intro i l c j
    obtain ⟨m, hm⟩ := hU i l c j
    exact Submodule.mem_span_singleton.mpr ⟨m, (densityValuation_eq_zsmul hm).symm⟩
  obtain ⟨n, hn, -, y, hy, he⟩ := h.indexValuation_saturation hu a
  obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hy
  let k := φ (indexValuation (O a))
  have hk : (n : ℤ) * k = m + m := by
    have ha := congrArg φ he
    rw [map_nsmul, map_add, map_zsmul, hφ, zsmul_eq_mul, mul_one, nsmul_eq_mul] at ha
    exact ha
  have hx : indexValuation (O a) = k • primeExponents b := by
    apply smul_right_injective (M := Nat.Primes → ℤ) (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
    dsimp only
    rw [← mul_smul, hk, add_smul, Nat.cast_smul_eq_nsmul, he]
  refine ⟨k, hx, (h.isRegular a).ratio_eq_zpow hb hx, fun n hn p => ?_⟩
  rw [h.multiplicity_eq_indexValuation_add hn, hx]
  rfl

/-- In a parity formula `v(n) = k v(b) + 2t`, a nonsquare forces `k` odd. -/
private theorem odd_of_nonsquare {n b : ℕ} {k : ℤ} (t : Nat.Primes → ℤ)
    (hv : ∀ p : Nat.Primes, (multiplicity p.val n : ℤ) = k * primeExponents b p + 2 * t p)
    (hn : ¬ IsSquare n) : Odd k := by
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ho
  · refine False.elim (hn (Nat.isSquare_iff_even_factorization.mpr fun p hp => ?_))
    rw [Nat.factorization_def _ hp, ← Int.even_natCast]
    have he := hv ⟨p, hp⟩
    rw [hm] at he
    refine ⟨m * primeExponents b ⟨p, hp⟩ + t ⟨p, hp⟩, ?_⟩
    linear_combination he
  · exact ho

namespace IsMPOFusionUpToTranslation

variable {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

/-- For a site dimension `d = b ^ g`, primitive base `b`, the possible
squared indices are powers of `b`. -/
theorem exists_zpow (h : IsMPOFusionUpToTranslation O N e dual s r)
    {b g : ℕ} (hd : d = b ^ g) (hb : 0 < b)
    (φ : (Nat.Primes → ℤ) →+ ℤ) (hφ : φ (primeExponents b) = 1) (a : ι) :
    ∃ k : ℤ, indexValuation (O a) = k • primeExponents b ∧
      rankDensity (O a) / rankDensity (physicalAdjointTensor (O a)) = (b : ℝ) ^ k ∧
      ∀ n : ℕ, perronFrobeniusDim N a ^ 2 = n → ∀ p : Nat.Primes,
        (multiplicity p.val n : ℤ) = k * primeExponents b p +
          2 * densityValuation (physicalAdjointTensor (O a)) p := by
  obtain ⟨_, _, _, _, hQ, hS⟩ := h.exists_isMPOFusionUpToQCA
  refine hQ.exists_zpow_of_cyclic_indices hb φ hφ (fun u v c j => ?_) a
  refine ⟨(g : ℤ) * (-s u v c j), ?_⟩
  rw [rankDensity_of_mpo_eq_translation (hS u v c j), zpow_mul, zpow_natCast, ← Nat.cast_pow,
    ← hd]

/-- If the unit occurs in `a × a`, then the squared index is already a
power of the whole site dimension. Its exponent is fixed by that channel. -/
theorem ratio_eq_unit_shift (h : IsMPOFusionUpToTranslation O N e dual s r)
    {a : ι} (j : Fin (N a a e)) :
    rankDensity (O a) / rankDensity (physicalAdjointTensor (O a)) = (d : ℝ) ^ (-s a a e j) ∧
      ∀ n : ℕ, perronFrobeniusDim N a ^ 2 = n → ∀ p : Nat.Primes,
        (multiplicity p.val n : ℤ) = -s a a e j * primeExponents d p +
          2 * densityValuation (physicalAdjointTensor (O a)) p := by
  obtain ⟨_, _, _, _, hQ, hS⟩ := h.exists_isMPOFusionUpToQCA
  have he := (hQ.indexValuation_selfDual j).trans
    (densityValuation_eq_zsmul (rankDensity_of_mpo_eq_translation (hS a a e j)))
  refine ⟨(hQ.isRegular a).ratio_eq_zpow (Nat.pos_of_ne_zero (NeZero.ne d)) he, fun n hn p => ?_⟩
  rw [hQ.multiplicity_eq_indexValuation_add hn, he]
  rfl

/-- For a self-dual label, a nonsquare dimension square `n` forces the
product `n * d` to be a square. Even the perfect-power part of `d` matters
here, since the squared index lies in the original correction subgroup. -/
theorem isSquare_or_mul_isSquare (h : IsMPOFusionUpToTranslation O N e dual s r)
    {a : ι} (j : Fin (N a a e)) {n : ℕ} (hn : perronFrobeniusDim N a ^ 2 = n) :
    IsSquare n ∨ IsSquare (n * d) := by
  have hv := (h.ratio_eq_unit_shift j).2 n hn
  refine or_iff_not_imp_left.mpr fun hns => ?_
  obtain ⟨m, hm⟩ := odd_of_nonsquare _ hv hns
  have hn0 : n ≠ 0 := fun h0 => hns ⟨0, by simp [h0]⟩
  refine Nat.isSquare_iff_even_factorization.mpr fun p hp => ?_
  rw [Nat.factorization_mul hn0 (NeZero.ne d), add_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp, ← Int.even_natCast, Nat.cast_add]
  have he := hv ⟨p, hp⟩
  rw [hm] at he
  refine ⟨(m + 1) * primeExponents d ⟨p, hp⟩ + densityValuation (physicalAdjointTensor (O a))
    ⟨p, hp⟩, ?_⟩
  change (_ : ℤ) + primeExponents d ⟨p, hp⟩ = _
  linear_combination he

/-- Whole-site translations alone permit at most one independent square
class, regardless of the on-site dimension or the translation powers. -/
theorem squareClass_rank_le_one (h : IsMPOFusionUpToTranslation O N e dual s r)
    {κ : Type*} [Fintype κ] (a : κ → ι) (n : κ → ℕ)
    (hn : ∀ i, perronFrobeniusDim N (a i) ^ 2 = n i)
    (hi : LinearIndependent (ZMod 2)
      (fun (i : κ) (p : Nat.Primes) => (multiplicity p.val (n i) : ZMod 2))) :
    Fintype.card κ ≤ 1 := by
  obtain ⟨_, U, _, _, hQ, hS⟩ := h.exists_isMPOFusionUpToQCA
  let Λ := (Submodule.span ℤ {primeExponents d}).toAddSubgroup
  have : Module.Finite ℤ Λ := Module.Finite.span_singleton ℤ _
  have hU : ∀ u v c j, densityValuation (U u v c j) ∈ Λ :=
    fun u v c j => Submodule.mem_span_singleton.mpr
      ⟨_, (densityValuation_eq_zsmul (rankDensity_of_mpo_eq_translation (hS u v c j))).symm⟩
  refine (hQ.squareClass_rank_le hU a n hn hi).trans ?_
  exact (finrank_span_le_card (R := ℤ) ({primeExponents d} : Set (Nat.Primes → ℤ))).trans (by simp)

/-- Every nonintegral dimension has the square class of the primitive base.
The conclusion gives equality of all prime parities, so it includes the
squarefree part without a choice of squarefree representative. -/
theorem nonintegral_parity (h : IsMPOFusionUpToTranslation O N e dual s r)
    {b g : ℕ} (hd : d = b ^ g) (hb : 0 < b)
    (φ : (Nat.Primes → ℤ) →+ ℤ) (hφ : φ (primeExponents b) = 1)
    {a : ι} (ha : ¬ ∃ m : ℕ, perronFrobeniusDim N a = m)
    {n : ℕ} (hn : perronFrobeniusDim N a ^ 2 = n) (p : Nat.Primes) :
    ∃ l : ℤ, (multiplicity p.val n : ℤ) = primeExponents b p + 2 * l := by
  obtain ⟨k, -, -, hv⟩ := h.exists_zpow hd hb φ hφ a
  have hns : ¬ IsSquare n := by
    rintro ⟨m, rfl⟩
    refine ha ⟨m, (sq_eq_sq₀ (h.isFusionRing.perronFrobeniusDim_pos a).le (by positivity)).mp ?_⟩
    rw [hn, Nat.cast_mul, sq]
  obtain ⟨m, hm⟩ := odd_of_nonsquare _ (hv n hn) hns
  refine ⟨m * primeExponents b p + densityValuation (physicalAdjointTensor (O a)) p, ?_⟩
  rw [hv n hn p, hm]
  ring

/-- An Ising dimension on a six-state site is incompatible with
whole-site translations, even without assuming the label self-dual. -/
theorem six_sq_ne_two {χ : ι → ℕ} {A : ∀ i, MPOTensor 6 (χ i)}
    (h : IsMPOFusionUpToTranslation A N e dual s r) (a : ι) :
    perronFrobeniusDim N a ^ 2 ≠ 2 := by
  intro he
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  let φ : (Nat.Primes → ℤ) →+ ℤ := ⟨⟨fun v => v p, rfl⟩, fun _ _ => rfl⟩
  have hp : primeExponents 6 p = 1 := by
    change (multiplicity 2 6 : ℤ) = 1
    rw [show multiplicity 2 6 = 1 from multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)]
    rfl
  have hq : primeExponents 6 q = 1 := by
    change (multiplicity 3 6 : ℤ) = 1
    rw [show multiplicity 3 6 = 1 from multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)]
    rfl
  obtain ⟨k, -, -, hk⟩ := h.exists_zpow (b := 6) (g := 1) (by simp) (by decide) φ hp a
  have hv := hk 2 (by simpa using he)
  have h₁ := hv p
  have h₂ := hv q
  rw [hp, show multiplicity p.val 2 = 1 from
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)] at h₁
  rw [hq, multiplicity_eq_zero_of_not_dvd (by decide : ¬q.val ∣ 2)] at h₂
  lia

end IsMPOFusionUpToTranslation
end MPOTensor
