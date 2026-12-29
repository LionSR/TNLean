/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.OneMagnon
public import TNLean.Algebra.BalancedWindows

/-!
# Splitting a ring into blocks of unequal sizes

An interaction with a uniform one-magnon ground state on `n` sites
can be transferred to a longer ring of `N` sites without a loss of
gap or an increase in the number of terms. Windows of size `k` grow
to `⌈k*N/n⌉ + 2` when `2*n ≤ N` and to `k*N/n` if `n ∣ N`. The
intermediate state has a nonuniform profile. A final layer of
disjoint unitaries makes it uniform. These are project results.
-/

@[expose] public section

noncomputable section

open Fin.CommRing Matrix Finset SpinChain BalancedIntervals
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody.Interaction.RealizesGap

variable {N n k L : ℕ} [NeZero N] [NeZero n] {E Δ : ℝ}

private def amplitude (n : ℕ) (v : Fin N) : ℂ := Real.sqrt ((mass N n v.val : ℝ) / N)

omit [NeZero N] in
private theorem amplitude_sq (n : ℕ) (v : Fin N) :
    ‖amplitude n v‖ ^ 2 = (mass N n v.val : ℝ) / N := by
  rw [amplitude, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

private theorem sum_amplitude_block (h : n ≤ N) (i : Fin n) :
    ∑ v ∈ blockPreimage (block n : Fin N → Fin n) {i}, ‖amplitude n v‖ ^ 2 = 1 := by
  simp only [amplitude_sq, blockPreimage, mem_singleton, ← Finset.sum_div, ← Nat.cast_sum,
    sum_mass_block h]
  exact div_self (by exact_mod_cast NeZero.ne N : (N : ℝ) ≠ 0)

private theorem sum_amplitude_pair (h : Fits N n k L) (i : Fin N) :
    ∑ _v ∈ blockPreimage (pair n) {i}, ‖(Real.sqrt ((n : ℝ) / N) : ℂ)‖ ^ 2 =
      ∑ v ∈ blockPreimage (pair n) {i}, ‖amplitude n v‖ ^ 2 := by
  simp only [amplitude_sq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n / (N : ℝ)), blockPreimage, mem_singleton,
    ← Finset.sum_div, ← Nat.cast_sum, h.sum_pair i]

/-- **Preservation on a larger ring.** The strength and number of
positive contractions stay the same. Only the support sizes change. -/
theorem exists_balanced_ring {ι : Type*} [Fintype ι] {T : ι → Finset (Fin n)}
    {Φ : Interaction (fun _ : Fin n ↦ Fin 2) T}
    (hg : Φ.RealizesGap (oneMagnon fun _ ↦ 1) E Δ) (hΔ : 0 < Δ)
    (hw : ∀ t, ∃ i : Fin n, T t ⊆ (range k).image fun j : ℕ ↦ i + (j : Fin n))
    (h : Fits N n k L) :
    ∃ (S : ι → Finset (Fin N)) (Ψ : Interaction (fun _ : Fin N ↦ Fin 2) S),
      (∀ t, ∃ i : Fin N, S t ⊆ (range L).image fun j : ℕ ↦ i + (j : Fin N)) ∧
      Ψ.RealizesGap (oneMagnon fun _ ↦ 1) E Δ := by
  obtain ⟨Ψ, hΨ⟩ := hg.exists_split_magnon hΔ (block n) (sum_amplitude_block h.le)
  simp only [mul_one] at hΨ
  obtain ⟨Ξ, hΞ⟩ := hΨ.exists_redistribute_magnon hΔ (pair n)
    (b := fun _ ↦ (Real.sqrt ((n : ℝ) / N) : ℂ)) (sum_amplitude_pair h)
  refine ⟨_, Ξ, ?_, ?_⟩
  · intro t
    obtain ⟨i, hi⟩ := hw t
    obtain ⟨x, hx⟩ := h.window i
    refine ⟨x, fun v hv ↦ ?_⟩
    obtain ⟨u, hu, he⟩ := mem_image.mp (mem_filter.mp hv).2
    exact hx u v he (hi (mem_filter.mp hu).2)
  · let c : ℂ := Real.sqrt ((n : ℝ) / N)
    have hc : c ≠ 0 := by
      have := NeZero.pos n
      have := NeZero.pos N
      unfold c
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n / (N : ℝ))).ne'
    have he : c • oneMagnon (fun _ : Fin N ↦ 1) = oneMagnon (fun _ ↦ c) := by
      funext σ
      simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using
        (oneMagnon_smul c (fun _ : Fin N ↦ 1) σ).symm
    exact (smul_iff hc).mp (he.symm ▸ hΞ)

end ManyBody.Interaction.RealizesGap
