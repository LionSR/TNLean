/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.QCAFusion
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Weak integrality of matrix product operator symmetries

A noninvertible symmetry that is realized by matrix product operators on a tensor-product Hilbert
space, with fusion up to quantum cellular automata, is weakly integral: every `d_a²` is an integer.
This is the weak integrality conjecture for matrix product operator symmetries. The proof is short:
`d_a² = ρ_a λ_a` is rational, since the rank densities are, and it is an algebraic integer.

Two refinements restrict the on-site dimension `d` and the automata.

* A prime that divides `d_a²` to an odd power divides `d`. A symmetry with `d_a = √2`, such as the
  Kramers–Wannier duality, therefore exists only for even `d`, whatever automata are admitted.
* If no automaton of the fusion channels transports a net amount of information, that is, if all of
  them have index one, then every `d_a` is an integer.

## Main results

* `MPOTensor.IsMPOFusionUpToQCA.exists_nat_eq_sq_perronFrobeniusDim`: weak integrality.
* `MPOTensor.IsMPOFusionUpToQCA.dvd_of_odd_multiplicity`: the constraint on the on-site dimension.
* `MPOTensor.IsMPOFusionUpToQCA.exists_nat_eq_perronFrobeniusDim`: integrality without transport.
* `MPOTensor.IsMPOFusionAlgebra.exists_nat_eq_perronFrobeniusDim`: integrality without automata.
* `MPOTensor.IsMPOFusionUpToQCA.nearGroup`: near-group rules.
* `MPOTensor.IsMPOFusionUpToQCA.eq_zero_of_sq_eq_unit_add`: no Fibonacci symmetry.
-/

@[expose] public section

open MPTensor MPSTensor Polynomial

open scoped Matrix

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}

/-- The Perron–Frobenius dimension of a label is an algebraic integer. -/
theorem isIntegral_perronFrobeniusDim (N : ι → ι → ι → ℕ) (a : ι) :
    IsIntegral ℤ (perronFrobeniusDim N a) := by
  set A : Matrix ι ι ℤ := (fusionMatrix N a).map (Nat.cast : ℕ → ℤ)
  have hA : (fusionMatrix N a).map (Nat.cast : ℕ → ℂ) = A.map (algebraMap ℤ ℂ) := by
    ext; simp [A]
  have h := perronFrobeniusDim_mem_spectrum N a
  rw [hA, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_map] at h
  have hint : IsIntegral ℤ (perronFrobeniusDim N a : ℂ) :=
    ⟨A.charpoly, A.charpoly_monic, by rwa [IsRoot, eval_map] at h⟩
  exact (isIntegral_algHom_iff (Complex.ofRealAm.restrictScalars ℤ) Complex.ofReal_injective).1 hint

/-- A nonnegative real number that is rational and an algebraic integer is a natural number. -/
theorem exists_nat_eq_of_isIntegral {x : ℝ} (hx : IsIntegral ℤ x) (h0 : 0 ≤ x)
    (h : ∃ r : ℚ, x = r) : ∃ m : ℕ, x = m := by
  obtain ⟨r, rfl⟩ := h
  have hr : IsIntegral ℤ r :=
    (isIntegral_algHom_iff (Algebra.ofId ℚ ℝ |>.restrictScalars ℤ) Rat.cast_injective).1 hx
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  lift m to ℕ using by simpa using h0
  exact ⟨m, by simp⟩

/-- An integer-valued function on the labels of a fusion ring that is additive over the fusion
channels vanishes. -/
theorem IsFusionRing.eq_zero_of_forall_channel (hN : IsFusionRing N e dual) {f : ι → ℤ}
    (hf : ∀ a b c, N a b c ≠ 0 → f a + f b = f c) (a : ι) : f a = 0 := by
  have hex : ∀ a, ∃ c, f a + f a = f c := fun a => by
    by_contra! h
    have h1 := hN.isFusionCharacter_perronFrobeniusDim.2 a a
    rw [Finset.sum_eq_zero fun c _ => by
      rw [show N a a c = 0 from not_not.1 fun h0 => h c (hf a a c h0), Nat.cast_zero,
        zero_mul]] at h1
    exact (mul_pos (hN.perronFrobeniusDim_pos a) (hN.perronFrobeniusDim_pos a)).ne' h1
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ f ⟨a, Finset.mem_univ a⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_min_image Finset.univ f ⟨a, Finset.mem_univ a⟩
  obtain ⟨x', hx'⟩ := hex x
  obtain ⟨y', hy'⟩ := hex y
  have := hx x' (Finset.mem_univ _)
  have := hy y' (Finset.mem_univ _)
  have := hx a (Finset.mem_univ _)
  have := hy a (Finset.mem_univ _)
  lia

/-- **Near-group rules.** Let `a × a = ∑_{g ∈ G} g + n a` for a set `G` of labels of dimension one,
and let `d_a²` be an integer. Then `n = 0`, or `d_a` is a divisor of `|G|` with
`d_a² = |G| + n d_a`. -/
theorem IsFusionRing.nearGroup (hN : IsFusionRing N e dual) {G : Finset ι} {a : ι} {n k : ℕ}
    (hG : ∀ g ∈ G, perronFrobeniusDim N g = 1) (hk : perronFrobeniusDim N a ^ 2 = k)
    (ha : ∀ c, N a a c = (if c ∈ G then 1 else 0) + if c = a then n else 0) :
    n = 0 ∨ ∃ x : ℕ, perronFrobeniusDim N a = x ∧ x ∣ G.card ∧ x * x = G.card + n * x := by
  have h1 := hN.isFusionCharacter_perronFrobeniusDim.2 a a
  simp only [ha, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_congr rfl hG, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h1
  refine or_iff_not_imp_left.2 fun hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨x, hx⟩ := exists_nat_eq_of_isIntegral (isIntegral_perronFrobeniusDim N a)
    (hN.perronFrobeniusDim_pos a).le
    ⟨(k - G.card) / n, by push_cast; rw [← hk, sq, h1]; field_simp; ring⟩
  rw [hx] at h1
  have h2 : x * x = G.card + n * x := by exact_mod_cast h1
  exact ⟨x, hx, (Nat.dvd_add_left (Dvd.intro_left n rfl)).1 (h2 ▸ Dvd.intro x rfl), h2⟩

namespace IsMPOFusionUpToQCA

variable {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {χU : ∀ a b c, Fin (N a b c) → ℕ} {U : ∀ a b c j, MPOTensor d (χU a b c j)}
  {χV : ι → ℕ} {V : ∀ a, MPOTensor d (χV a)} [NeZero d]

/-- **Weak integrality.** If a fusion ring is realized by matrix product operators on a
tensor-product Hilbert space, with fusion up to quantum cellular automata, then the square of every
quantum dimension is an integer. -/
theorem exists_nat_eq_sq_perronFrobeniusDim (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) :
    ∃ n : ℕ, perronFrobeniusDim N a ^ 2 = n := by
  obtain ⟨m, k, hm⟩ := (h.isRegular a).exists_rankDensity_eq_div
  obtain ⟨m', k', hm'⟩ := (h.isRegular a).physicalAdjointTensor.exists_rankDensity_eq_div
  exact exists_nat_eq_of_isIntegral ((isIntegral_perronFrobeniusDim N a).pow 2) (sq_nonneg _)
    ⟨(m / d ^ k) * (m' / d ^ k'), by rw [h.sq_perronFrobeniusDim_eq, hm, hm']; push_cast; rfl⟩

/-- The rank density of a matrix product unitary is a quotient of integers all of whose prime
divisors divide the on-site dimension. -/
theorem exists_rankDensity_channel (h : IsMPOFusionUpToQCA O N e dual U V) {D : ℕ}
    {W : MPOTensor d D} (hW : IsMPUPos W) :
    ∃ m k : ℕ, rankDensity W = (m : ℝ) / (d : ℝ) ^ k ∧
      rankDensity (physicalAdjointTensor W) = ((m : ℝ) / (d : ℝ) ^ k)⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d := by
  have h1 : ∀ {D : ℕ} {W : MPOTensor d D}, IsMPUPos W →
      ∃ m k : ℕ, rankDensity W = (m : ℝ) / (d : ℝ) ^ k := fun {D W} hW => by
    obtain ⟨D', C, hC, hCW⟩ := (h.isRegular e).exists_mpo_eq_mul_mul hW (V := idTensor d)
      fun L _ => by rw [mpo_idTensor]; exact one_mem _
    rw [rankDensity_eq_of_forall_mpo_eq (B := C) fun L hL => by
      rw [hCW L hL, h.mpo_unit L hL, mpo_idTensor, Matrix.mul_one, Matrix.mul_one]]
    exact hC.exists_rankDensity_eq_div
  obtain ⟨m, k, hm⟩ := h1 hW
  obtain ⟨m', k', hm'⟩ := h1 hW.physicalAdjointTensor
  have h2 := hW.rankDensity_mul_eq_one
  refine ⟨m, k, hm, by rw [← hm]; exact eq_inv_of_mul_eq_one_right h2, fun p hp hpm => ?_⟩
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [hm, hm'] at h2
  field_simp at h2
  have h3 : m * m' = d ^ k * d ^ k' := by exact_mod_cast h2
  rw [← pow_add] at h3
  exact hp.dvd_of_dvd_pow (h3 ▸ hpm.mul_right m')

/-- **The on-site dimension of a symmetry with irrational quantum dimensions.** A prime that divides
`d_a²` to an odd power divides the on-site dimension. -/
theorem dvd_of_odd_multiplicity (h : IsMPOFusionUpToQCA O N e dual U V) {a : ι} {n p : ℕ}
    (hn : perronFrobeniusDim N a ^ 2 = n) (hp : p.Prime) (hodd : Odd (multiplicity p n)) :
    p ∣ d := by
  by_contra hpd
  have : Fact p.Prime := ⟨hp⟩
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hdv : ∀ k : ℕ, padicValRat p ((d : ℚ) ^ k) = 0 := fun k => by
    rw [padicValRat.pow, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hpd]; simp
  choose m k hm using fun a => (h.isRegular a).exists_rankDensity_eq_div
  choose m' k' hm' using fun a => (h.isRegular a).physicalAdjointTensor.exists_rankDensity_eq_div
  let ρ : ι → ℚ := fun a => m a / d ^ k a
  let l : ι → ℚ := fun a => m' a / d ^ k' a
  have hρ : ∀ a, rankDensity (O a) = ρ a := fun a => by rw [hm]; simp [ρ]
  have hl : ∀ a, rankDensity (physicalAdjointTensor (O a)) = l a := fun a => by
    rw [hm']; simp [l]
  have hρ0 : ∀ a, ρ a ≠ 0 := fun a h0 => (h.isRegular a).rankDensity_pos.ne' (by simp [hρ, h0])
  have hl0 : ∀ a, l a ≠ 0 := fun a h0 =>
    (h.isRegular a).physicalAdjointTensor.rankDensity_pos.ne' (by simp [hl, h0])
  -- the valuation of the index is additive over the channels, hence zero
  have key := h.isFusionRing.eq_zero_of_forall_channel
    (f := fun a => padicValRat p (ρ a) - padicValRat p (l a)) (fun a b c hc => by
      obtain ⟨u, k, hu, hu', hud⟩ :=
        h.exists_rankDensity_channel (h.isMPUPos_channel a b c ⟨0, Nat.pos_of_ne_zero hc⟩)
      have h1 := h.index_mul (⟨0, Nat.pos_of_ne_zero hc⟩ : Fin (N a b c))
      rw [hu, hu', hρ, hρ, hρ, hl, hl, hl] at h1
      have h2 : (u / d ^ k : ℚ) * ρ c * (l a * l b) = (u / d ^ k : ℚ)⁻¹ * l c * (ρ a * ρ b) := by
        apply Rat.cast_injective (α := ℝ)
        push_cast
        exact h1
      have hu0 : (u : ℚ) ≠ 0 := fun h0 => by
        have h3 := (h.isMPUPos_channel a b c ⟨0, Nat.pos_of_ne_zero hc⟩).rankDensity_mul_eq_one
        rw [hu, show (u : ℝ) = 0 by exact_mod_cast h0, zero_div, zero_mul] at h3
        exact zero_ne_one h3
      have hq : (u / d ^ k : ℚ) ≠ 0 := div_ne_zero hu0 (pow_ne_zero k hd)
      have hqv : padicValRat p (u / d ^ k : ℚ) = 0 := by
        rw [padicValRat.div hu0 (pow_ne_zero k hd), hdv, padicValRat.of_nat,
          multiplicity_eq_zero_of_not_dvd fun hpu => hpd (hud p hp hpu)]
        simp
      have h3 := congrArg (padicValRat p) h2
      rw [padicValRat.mul (mul_ne_zero hq (hρ0 c)) (mul_ne_zero (hl0 a) (hl0 b)),
        padicValRat.mul hq (hρ0 c), padicValRat.mul (hl0 a) (hl0 b),
        padicValRat.mul (mul_ne_zero (inv_ne_zero hq) (hl0 c)) (mul_ne_zero (hρ0 a) (hρ0 b)),
        padicValRat.mul (inv_ne_zero hq) (hl0 c), padicValRat.mul (hρ0 a) (hρ0 b),
        padicValRat.inv, hqv] at h3
      lia) a
  have h1 : (n : ℚ) = ρ a * l a := by
    have := h.sq_perronFrobeniusDim_eq a
    rw [hn, hρ, hl] at this
    exact_mod_cast this
  have h2 := congrArg (padicValRat p) h1
  rw [padicValRat.mul (hρ0 a) (hl0 a), padicValRat.of_nat] at h2
  obtain ⟨t, ht⟩ := hodd
  beta_reduce at key
  lia

/-- **Integrality without transport.** If every quantum cellular automaton of the fusion channels
has index one, then every quantum dimension is an integer, the rank density of the symmetry
operator. -/
theorem exists_nat_eq_perronFrobeniusDim (h : IsMPOFusionUpToQCA O N e dual U V)
    (hU : ∀ a b c j, rankDensity (U a b c j) = 1) (a : ι) :
    ∃ n : ℕ, perronFrobeniusDim N a = n := by
  have h1 : perronFrobeniusDim N a = rankDensity (O a) :=
    perronFrobeniusDim_eq_of_isFusionCharacter (e := e)
      ⟨rankDensity_idTensor (d := d) ▸ rankDensity_eq_of_forall_mpo_eq fun L hL => by
        rw [h.mpo_unit L hL, mpo_idTensor], fun a b => by simp [h.rankDensity_mul, hU]⟩
      (fun b => (h.isRegular b).rankDensity_pos) a
  obtain ⟨m, k, hm⟩ := (h.isRegular a).exists_rankDensity_eq_div
  exact exists_nat_eq_of_isIntegral (isIntegral_perronFrobeniusDim N a)
    (h.isFusionRing.perronFrobeniusDim_pos a).le ⟨m / d ^ k, by rw [h1, hm]; push_cast; rfl⟩

/-- **Near-group symmetries.** Let `a × a = ∑_{g ∈ G} g + n a`, up to quantum cellular automata, for
a set `G` of labels of dimension one. Then `n = 0`, or `d_a` is a divisor of `|G|` with
`d_a² = |G| + n d_a`. -/
theorem nearGroup (h : IsMPOFusionUpToQCA O N e dual U V) {G : Finset ι} {a : ι} {n : ℕ}
    (hG : ∀ g ∈ G, perronFrobeniusDim N g = 1)
    (ha : ∀ c, N a a c = (if c ∈ G then 1 else 0) + if c = a then n else 0) :
    n = 0 ∨ ∃ x : ℕ, perronFrobeniusDim N a = x ∧ x ∣ G.card ∧ x * x = G.card + n * x := by
  obtain ⟨k, hk⟩ := h.exists_nat_eq_sq_perronFrobeniusDim a
  exact h.isFusionRing.nearGroup hG hk ha

/-- **No Fibonacci symmetry.** A label with `a × a = e + n a`, up to quantum cellular automata, has
`n = 0`. -/
theorem eq_zero_of_sq_eq_unit_add (h : IsMPOFusionUpToQCA O N e dual U V) {a : ι} {n : ℕ}
    (ha : ∀ c, N a a c = (if c = e then 1 else 0) + if c = a then n else 0) : n = 0 := by
  rcases h.nearGroup (G := {e}) (by simpa using h.isFusionRing.perronFrobeniusDim_unit)
    (by simpa using ha) with hn | ⟨x, -, hx, hx2⟩
  · exact hn
  · rw [Finset.card_singleton, Nat.dvd_one] at hx
    subst hx
    simpa using hx2

end IsMPOFusionUpToQCA

/-- **Integral quantum dimensions of a matrix product operator algebra.** Let finitely many
admissible tensors satisfy `O_a O_b = ∑_c N_{ab}^c O_c` at every positive length for a fusion ring
`N`, with `O_e = 1` and `O_a† = O_{a*}`. Then every quantum dimension is an integer. -/
theorem IsMPOFusionAlgebra.exists_nat_eq_perronFrobeniusDim {d : ℕ} [NeZero d] {χ : ι → ℕ}
    {O : ∀ a, MPOTensor d (χ a)} (hO : IsMPOFusionAlgebra O N) (hN : IsFusionRing N e dual)
    (hA : ∀ a, (O a).IsAdmissible) (hunit : ∀ L, 0 < L → mpo (O e) L = 1)
    (hadj : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = mpo (O (dual a)) L) (a : ι) :
    ∃ n : ℕ, perronFrobeniusDim N a = n := by
  have hid : IsMPUPos (idTensor d) := fun L _ => by rw [mpo_idTensor]; exact one_mem _
  have h : IsMPOFusionUpToQCA O N e dual (fun _ _ _ _ => idTensor d) fun _ => idTensor d :=
    { isFusionRing := hN
      isAdmissible := hA
      isMPUPos_channel := fun _ _ _ _ => hid
      isMPUPos_adjoint := fun _ => hid
      mpo_unit := hunit
      mpo_mul_mpo := fun a b L hL => by simp [hO a b L hL, mpo_idTensor, Nat.cast_smul_eq_nsmul]
      conjTranspose_mpo := fun a L hL => by rw [hadj a L hL, mpo_idTensor, Matrix.one_mul] }
  exact h.exists_nat_eq_perronFrobeniusDim (fun _ _ _ _ => rankDensity_idTensor) a

end MPOTensor
