/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Cycle.VaryingChainOverlapWindow
public import TNLean.PEPS.Injectivity.Region.CycleMPSChainArc
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.PEPS.FundamentalTheorem.Cycle.VaryingChainOverlapGauge

/-!
# Uniqueness of the closed-chain gauges and the translation-invariant corollaries

The two corollaries of arXiv:1804.04964, Section 3, for normal matrix product states on a closed
chain (lines 1585--1661 of `Papers/1804.04964/paper_normal.tex`), at the system size
`n ≥ 2L + 1` of Section `normal_alt`. The existence of the gauges for site-dependent chains is
`fundamentalTheorem_varyingNormalMPSChain_of_overlap`; this file adds:

* `fundamentalTheorem_varyingNormalMPSChain_gauge_unique`,
  `fundamentalTheorem_normalMPSChain_gauge_unique`: the gauges are unique up to one
  multiplicative constant (line 1621);
* `fundamentalTheorem_normalMPS_translationInvariant`: two translation-invariant normal tensors
  with the same state are related by `B^i = λ · Z⁻¹ A^i Z` with `λ^n = 1`;
* `fundamentalTheorem_normalMPS_translationInvariant_gauge_unique`: the gauge `Z` is unique up to
  a multiplicative constant.

Two gauge families that take `A` to the same chain differ by matrices `C_k` with
`C_k A_k^i = A_k^i C_{k+1}`. Read along a window, this says that `C_k` and `C_{k+m}` intertwine
every rectangular matrix, for every `m ≥ L`, so all of them are the same scalar
(`VaryingChainTensor.IsWindowInjective.exists_scalar_of_intertwine`). For a repeated tensor the
shifted family `Z_{k+1}` is a second gauge family; hence `Z_{k+1} = c · Z_k`, and going once around
the chain gives `c^n = 1`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3, lines 1585--1661, and Section
  `normal_alt`, lines 2256--2295 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open scoped Matrix
open scoped Fin.NatCast

namespace VaryingChainTensor

/-- Two square matrices that intertwine a spanning family of rectangular matrices are the same
scalar. -/
theorem exists_scalar_of_span_intertwine {ι : Sort*} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {F : ι → Matrix (Fin p) (Fin q) ℂ} (hF : Submodule.span ℂ (Set.range F) = ⊤)
    {X : Matrix (Fin p) (Fin p) ℂ} {Y : Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ i, X * F i = F i * Y) : ∃ c : ℂ, X = c • 1 ∧ Y = c • 1 := by
  have hall : ∀ M : Matrix (Fin p) (Fin q) ℂ, X * M = M * Y := fun M => by
    have hM : M ∈ Submodule.span ℂ (Set.range F) := hF ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem M hM => obtain ⟨i, rfl⟩ := hM; exact h i
    | zero => simp
    | add M N _ _ hM hN => rw [Matrix.mul_add, Matrix.add_mul, hM, hN]
    | smul a M _ hM => rw [Matrix.mul_smul, Matrix.smul_mul, hM]
  have key : ∀ (i a : Fin p) (b j : Fin q),
      (if b = j then X i a else 0) = if a = i then Y b j else 0 := fun i a b j => by
    simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using
      congrFun (congrFun (hall (Matrix.single a b 1)) i) j
  refine ⟨X ⟨0, hp⟩ ⟨0, hp⟩, ?_, ?_⟩
  · ext i a
    have h0 := key ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hq⟩ ⟨0, hq⟩
    have h1 := key i a ⟨0, hq⟩ ⟨0, hq⟩
    simp only [ite_true] at h0 h1
    simp [h1, h0, Matrix.one_apply, eq_comm]
  · ext b j
    have h1 := key ⟨0, hp⟩ ⟨0, hp⟩ b j
    simp only [ite_true] at h1
    simp [← h1, Matrix.one_apply]

variable {n : ℕ} [NeZero n]

/-- **Intertwiners of a window-injective chain are scalars.** If `C_k A_k^i = A_k^i C_{k+1}` at
every site of a window-injective closed chain, then all the `C_k` are the same scalar. -/
theorem IsWindowInjective.exists_scalar_of_intertwine {d D : Fin n → ℕ}
    {A : VaryingChainTensor d D} {L : ℕ} (hL : 0 < L) (hD : ∀ k, 0 < D k)
    (hA : IsWindowInjective A L) {C : (k : Fin n) → Matrix (Fin (D k)) (Fin (D k)) ℂ}
    (hC : ∀ (k : Fin n) (i : Fin (d k)), C k * A k i = A k i * C (finRotate n k)) :
    ∃ c : ℂ, ∀ k, C k = c • 1 := by
  have harc : ∀ (m : ℕ) (w : ArcWord d 0 m),
      C 0 * arcEval A 0 m w = arcEval A 0 m w * C (shiftSite 0 m) := fun m => by
    induction m with
    | zero => intro w; rw [arcEval_zero, Matrix.mul_one, Matrix.one_mul]
    | succ m ih =>
        intro w
        rw [arcEval_succ', ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hC, Matrix.mul_assoc]
  have hscal : ∀ m, L ≤ m → ∃ c : ℂ, C 0 = c • 1 ∧ C (shiftSite 0 m) = c • 1 := fun m hm =>
    exists_scalar_of_span_intertwine (hD _) (hD _) (hA.arc_span hL hD hm 0) (harc m)
  obtain ⟨c, hc, -⟩ := hscal L le_rfl
  refine ⟨c, fun k => ?_⟩
  have hk : shiftSite (0 : Fin n) (k.val + n * L) = k := by
    rw [shiftSite_eq_add]; simp
  obtain ⟨c', hc', hk'⟩ := hscal (k.val + n * L)
    ((Nat.le_mul_of_pos_left L (NeZero.pos n)).trans (Nat.le_add_left _ _))
  have hcc : c' = c := by
    simpa using congrFun (congrFun (hc'.symm.trans hc) ⟨0, hD 0⟩) ⟨0, hD 0⟩
  rw [hk, hcc] at hk'
  exact hk'

end VaryingChainTensor

namespace TNLean
namespace PEPS

open VaryingChainTensor

/-- **Uniqueness of the closed-chain gauges** (arXiv:1804.04964, Section 3, first corollary after
the theorem labelled `normal`, line 1621 of `Papers/1804.04964/paper_normal.tex`: "the gauges
`Z_i` are unique up to a multiplicative constant").

Two families of bond gauges that take a window-injective chain `A` to the same chain are
proportional by one constant. No system size is needed. -/
theorem fundamentalTheorem_varyingNormalMPSChain_gauge_unique {n L : ℕ} [NeZero n]
    {d D : Fin n → ℕ} (hL : 0 < L) (hD : ∀ k, 0 < D k) (A : VaryingChainTensor d D)
    (hA : VaryingChainTensor.IsWindowInjective A L) (Z Z' : (k : Fin n) → GL (Fin (D k)) ℂ)
    (hZ : ∀ (k : Fin n) (i : Fin (d k)),
      (Z k).val * A k i * (Z (finRotate n k))⁻¹.val =
        (Z' k).val * A k i * (Z' (finRotate n k))⁻¹.val) :
    ∃ c : ℂˣ, ∀ k, (Z' k : Matrix (Fin (D k)) (Fin (D k)) ℂ) =
      (c : ℂ) • (Z k : Matrix (Fin (D k)) (Fin (D k)) ℂ) := by
  obtain ⟨c, hc⟩ := hA.exists_scalar_of_intertwine hL hD
    (C := fun k => ((Z k)⁻¹ * Z' k).val) fun k i => by
      have h := congrArg (fun M => (Z k)⁻¹.val * M * (Z' (finRotate n k)).val) (hZ k i)
      simpa [Matrix.mul_assoc] using h.symm
  have hZc : ∀ k, (Z' k : Matrix (Fin (D k)) (Fin (D k)) ℂ) =
      c • (Z k : Matrix (Fin (D k)) (Fin (D k)) ℂ) := fun k => by
    have h := congrArg (fun M => (Z k).val * M) (hc k)
    simpa [← Matrix.mul_assoc] using h
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : Nonempty (Fin (D 0)) := ⟨⟨0, hD 0⟩⟩
    exact (Z' 0).ne_zero (by rw [hZc 0, zero_smul])
  exact ⟨Units.mk0 c hc0, hZc⟩

/-- **Uniqueness of the closed-chain gauges, uniform dimensions**: the case of
`fundamentalTheorem_varyingNormalMPSChain_gauge_unique` in which all physical dimensions and all
bond dimensions agree, stated for two gauge equivalences from `A` to `B`. -/
theorem fundamentalTheorem_normalMPSChain_gauge_unique {n L d D : ℕ} [NeZero n]
    (hL : 0 < L) (hD : 0 < D) (A B : MPSChainTensor (Fin d) (Fin D) n)
    (hA : MPSChainTensor.IsWindowInjective A L) (Z Z' : Fin n → GL (Fin D) ℂ)
    (hZ : ∀ (k : Fin n) (i : Fin d),
      B k i = (Z k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z (MPSChainTensor.cyclicSucc k))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (hZ' : ∀ (k : Fin n) (i : Fin d),
      B k i = (Z' k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z' (MPSChainTensor.cyclicSucc k))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    ∃ c : ℂˣ, ∀ k, (Z' k : Matrix (Fin D) (Fin D) ℂ) =
      (c : ℂ) • (Z k : Matrix (Fin D) (Fin D) ℂ) :=
  fundamentalTheorem_varyingNormalMPSChain_gauge_unique (d := fun _ => d) (D := fun _ => D)
    hL (fun _ => hD) A (isWindowInjective_of_mpsChain hA) Z Z'
    fun k i => (hZ k i).symm.trans (hZ' k i)

/-- **Fundamental Theorem for translation-invariant normal MPS on a closed chain**
(arXiv:1804.04964, Section 3, the corollary for TI MPS, lines 1624--1661 of
`Papers/1804.04964/paper_normal.tex`, at the system size of Section `normal_alt`, the corollary
after Lemma 5, lines 2256--2295).

Two matrix tensors `A` and `B` on `n ≥ 2L + 1` sites, each `L`-block injective, that generate the
same closed-chain state at the single size `n` are related by one invertible matrix `Z` and a
constant `λ` with `λ^n = 1` through `B^i = λ · Z⁻¹ A^i Z`. -/
theorem fundamentalTheorem_normalMPS_translationInvariant {n L d D : ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : 0 < D) (A B : MPSTensor d D)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNBlkInjective B L)
    (hAB : ∀ σ : Fin n → Fin d, MPTensor.mpv A σ = MPTensor.mpv B σ) :
    ∃ (Z : GL (Fin D) ℂ) (lam : ℂ), lam ^ n = 1 ∧
      ∀ i : Fin d, B i = lam • ((Z⁻¹ : GL (Fin D) ℂ) * A i * (Z : GL (Fin D) ℂ)) := by
  have : NeZero n := ⟨by omega⟩
  have hcoeff : ∀ (C : MPSTensor d D) (σ : Fin n → Fin d),
      MPSChainTensor.coeff (fun _ : Fin n => C) σ = MPTensor.mpv C σ := fun C σ => by
    rw [MPSChainTensor.coeff_eq_trace_arcEval, MPSChainTensor.arcEval_const]; simp
  have hAw := MPSChainTensor.isWindowInjective_const (n := n) hA
  obtain ⟨Z, hZ⟩ := fundamentalTheorem_normalMPSChain_of_overlap hL hn hD
    (fun _ : Fin n => A) (fun _ => B) hAw (MPSChainTensor.isWindowInjective_const hB)
    fun σ => by rw [hcoeff, hcoeff, hAB σ]
  -- The shifted family is a second gauge family, so consecutive gauges differ by one constant.
  obtain ⟨c, hc⟩ := fundamentalTheorem_normalMPSChain_gauge_unique hL hD
    (fun _ : Fin n => A) (fun _ => B) hAw Z (fun k => Z (MPSChainTensor.cyclicSucc k)) hZ
    fun k i => hZ (MPSChainTensor.cyclicSucc k) i
  have hpow : ∀ m : ℕ, (Z (m : Fin n) : Matrix (Fin D) (Fin D) ℂ) = (c : ℂ) ^ m • ↑(Z 0) :=
    fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.cast_succ, ← MPSChainTensor.cyclicSucc_eq_add_one, hc, ih, smul_smul, pow_succ']
  have hcn : (c : ℂ) ^ n = 1 := by
    have h := hpow n
    rw [Fin.natCast_self] at h
    have h1 := congrArg (fun M => M * (((Z 0)⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ)) h
    simpa using (congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩).symm
  refine ⟨(Z 0)⁻¹, ((c⁻¹ : ℂˣ) : ℂ), by rw [← Units.val_pow_eq_pow_val, inv_pow]; simp [hcn],
    fun i => ?_⟩
  have hinv : (((Z (MPSChainTensor.cyclicSucc 0))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      ((c⁻¹ : ℂˣ) : ℂ) • (((Z 0)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_eq_right_inv (B := ((c⁻¹ : ℂˣ) : ℂ) • _)]
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp
  have h0 := hZ 0 i
  rw [hinv, Matrix.mul_smul] at h0
  simpa using h0

/-- **Uniqueness of the translation-invariant gauge** (arXiv:1804.04964, Section 3, the corollary
for TI MPS, lines 1624--1661 of `Papers/1804.04964/paper_normal.tex`: "the gauge `Z` is unique up
to a multiplicative constant").

If `B^i = λ · Z⁻¹ A^i Z = λ' · Z'⁻¹ A^i Z'` for `L`-block injective tensors `A` and `B`, then `Z'`
is a nonzero multiple of `Z`. Neither a system size nor a root-of-unity condition on `λ` and `λ'`
is needed. -/
theorem fundamentalTheorem_normalMPS_translationInvariant_gauge_unique {L d D : ℕ}
    (hL : 0 < L) (hD : 0 < D) (A B : MPSTensor d D)
    (hA : Kraus.IsNBlkInjective A L)
    (hB : Kraus.IsNBlkInjective B L) (Z Z' : GL (Fin D) ℂ) (lam lam' : ℂ)
    (hZ : ∀ i : Fin d,
      B i = lam • ((Z⁻¹ : GL (Fin D) ℂ) * A i * (Z : GL (Fin D) ℂ)))
    (hZ' : ∀ i : Fin d,
      B i = lam' • ((Z'⁻¹ : GL (Fin D) ℂ) * A i * (Z' : GL (Fin D) ℂ))) :
    ∃ c : ℂˣ, (Z' : Matrix (Fin D) (Fin D) ℂ) =
      (c : ℂ) • (Z : Matrix (Fin D) (Fin D) ℂ) := by
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨i₀, hi₀⟩ := MPSTensor.exists_apply_ne_zero_of_isNormal ⟨L, hL, hB⟩
  have hlam' : lam' ≠ 0 := by
    rintro rfl
    exact hi₀ (by rw [hZ' i₀, zero_smul])
  refine (MPSTensor.gauge_phase_unique_of_isNormal (c := lam'⁻¹ * lam) ⟨L, hL, hA⟩
    fun i => ?_).2
  rw [← smul_smul, ← hZ i, hZ' i, smul_smul, inv_mul_cancel₀ hlam', one_smul]

end PEPS
end TNLean
