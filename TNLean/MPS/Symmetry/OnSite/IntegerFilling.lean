/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Injectivity
public import TNLean.MPS.Tensor.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# A uniform normal MPS has integer filling

Let the basis states of a site carry integer charges `n i`, and let a uniform normal matrix product
state have total charge exactly `p M` on every ring of `q M` sites, so that its filling is `p / q`.
Then `q` divides `p`. In particular no uniform normal matrix product state has one charge per two
sites. This is the form that the Lieb–Schultz–Mattis theorem with a `U(1)` symmetry takes for matrix
product states.

The proof uses only the rotation by a primitive `q`-th root of unity `ζ`. Since the state has a
definite charge on infinitely many rings, `ζ ^ (n i) A i = c X A i X⁻¹` for some scalar `c` and
gauge `X`. Applying the rotation `q` times gives `A i = c ^ q X ^ q A i X ^ (-q)`, hence
`c ^ q = 1`. Comparing the coefficients on rings of `q M` and `q (M + 1)` sites then gives
`ζ ^ p = 1`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 1230 of `Papers/2011.12127/TN-Review-main.tex`]
  (https://arxiv.org/abs/2011.12127)
-/

public section

open Filter Matrix MPTensor

namespace MPSTensor

variable {α : Type*} {D : ℕ}

private theorem evalWord_zpow_smul (A : MPTensor α (Fin D)) (n : α → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (w : List α) :
    Kraus.evalWord (fun i => ζ ^ n i • A i) w = ζ ^ (w.map n).sum • Kraus.evalWord A w := by
  induction w with
  | nil => simp
  | cons i w ih => simp [Kraus.evalWord_cons, ih, zpow_add₀ hζ, smul_smul, mul_comm]

private theorem mpv_zpow_smul (A : MPTensor α (Fin D)) (n : α → ℤ) {ζ : ℂ} (hζ : ζ ≠ 0) {N : ℕ}
    (w : Fin N → α) :
    mpv (fun i => ζ ^ n i • A i) w = ζ ^ (∑ k, n (w k)) * mpv A w := by
  simp [mpv, coeff, evalWord_zpow_smul A n hζ, List.map_ofFn, List.sum_ofFn]

/-- The matrix product vector of a normal tensor is nonzero on all long rings. -/
theorem exists_mpv_ne_zero_of_isNormal [Finite α] [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) : ∃ N₀, ∀ N > N₀, ∃ w : Fin N → α, mpv A w ≠ 0 := by
  obtain ⟨N₀, h⟩ := exists_eventually_linearIndependent_of_isNormal
    (fun _ : Unit => A) (fun _ => hA) fun j k hjk => (hjk (Subsingleton.elim j k)).elim
  refine ⟨N₀, fun N hN => ?_⟩
  by_contra! h0
  exact (h N hN).ne_zero () (by ext w; exact h0 w)

/-- **Integer filling.** Let the letters carry integer charges, and let the matrix product vector of
a normal tensor have total charge `p M` on every ring of `q M` sites. Then `q ∣ p`.
Source: arXiv:2011.12127, line 1230. -/
theorem dvd_of_isNormal_of_charge [Finite α] [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsNormal A) (n : α → ℤ) {q : ℕ} (hq : 0 < q) {p : ℤ}
    (h : ∀ (M : ℕ) (w : Fin (q * M) → α), mpv A w ≠ 0 → ∑ k, n (w k) = p * M) :
    (q : ℤ) ∣ p := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q) with hζdef
  have hprim : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hζ : ζ ≠ 0 := hprim.ne_zero hq.ne'
  have hzero (i : α) : ζ ^ n i ≠ 0 := zpow_ne_zero _ hζ
  -- The rotated tensor is normal, and its vector is a multiple of the original one.
  have hB : Kraus.IsNormal fun i => ζ ^ n i • A i := by
    refine isNormal_of_forall_mem_span (fun i => ?_) hA
    have := Submodule.smul_mem (Submodule.span ℂ (Set.range fun i => ζ ^ n i • A i)) (ζ ^ n i)⁻¹
      (Submodule.subset_span ⟨i, rfl⟩)
    rwa [smul_smul, inv_mul_cancel₀ (hzero i), one_smul] at this
  have hrot (M : ℕ) (w : Fin (q * M) → α) :
      mpv (fun i => ζ ^ n i • A i) w = ζ ^ (p * M) * mpv A w := by
    rw [mpv_zpow_smul A n hζ]
    obtain h0 | h0 := eq_or_ne (mpv A w) 0
    · rw [h0, mul_zero, mul_zero]
    · rw [h M w h0]
  obtain ⟨hdim, X, c, hc, hX⟩ := exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul hA hB
    (frequently_atTop.mpr fun N => ⟨q * N, Nat.le_mul_of_pos_left N hq, _, hrot N⟩)
  simp only [cast_eq] at hX
  -- Rotating `q` times gives `c ^ q = 1`.
  have hpow (k : ℕ) (i : α) : (ζ ^ n i) ^ k • A i =
      c ^ k • (((X ^ k : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((X ^ k)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (ζ ^ n i) ^ k • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) =
            X * ((ζ ^ n i) ^ k • A i) * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [pow_succ, mul_smul, hX i, smul_comm, h1, ih, pow_succ' c, pow_succ' X, _root_.mul_inv_rev,
        Units.val_mul, Units.val_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have hcq : c ^ q = 1 := by
    refine (gauge_phase_unique_of_isNormal hA (X := 1) (Y := (X ^ q)⁻¹) (c := c ^ q)
      fun i => ?_).1
    rw [inv_inv, ← hpow q i, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
      zpow_natCast,
      hprim.pow_eq_one]
    simp
  -- Hence the vector is unchanged on rings of `q M` sites.
  have hone (M : ℕ) (hM : ∃ w : Fin (q * M) → α, mpv A w ≠ 0) : ζ ^ (p * M) = 1 := by
    obtain ⟨w, hw⟩ := hM
    refine mul_right_cancel₀ hw ?_
    rw [← hrot M w, one_mul]
    have hgauge : GaugeEquiv A (fun i => c⁻¹ • (ζ ^ n i • A i)) :=
      ⟨X, fun i => by beta_reduce; rw [hX i, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    have h1 := hgauge.sameMPV (q * M) w
    rw [mpv_smul, inv_pow, pow_mul, hcq, one_pow, inv_one, one_mul] at h1
    exact h1.symm
  obtain ⟨N₀, hN₀⟩ := exists_mpv_ne_zero_of_isNormal hA
  have hlt : N₀ < q * (N₀ + 1) := (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hq)
  have h1 := hone _ (hN₀ _ hlt)
  have h2 := hone _ (hN₀ _ (hlt.trans_le (Nat.mul_le_mul_left q (Nat.le_succ _))))
  rw [Nat.cast_succ, mul_add, mul_one, zpow_add₀ hζ, h1, one_mul] at h2
  exact (hprim.zpow_eq_one_iff_dvd p).mp h2

end MPSTensor
