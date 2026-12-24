/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Weyl.CyclicPhases
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
import TNLean.MPS.Examples.Weyl.LocalSpace

/-!
# Cyclic closure of the Weyl boundary spaces

At every length at least seven, two boundary vectors of the three-letter tensor that agree across
a cyclic cut are the same multiple of the periodic trace vector. Moving the first letter to the
end multiplies the charge coefficient by the character of the pairing of that letter with the total
charge, and each nonzero charge is reached by two words whose first letters have different
pairings; hence only the zero charge survives. At seven sites no word has charge zero, and both
vectors vanish.

The hypothesis is membership in the boundary space of the whole chain; that it follows from the
seven-site constraints is proved in `TNLean.MPS.Examples.Weyl.PeriodicKernel`.

Source context: SPWC10, arXiv:0909.5347, Theorem 5, main.tex lines 850--880;
see `docs/audits/2026-10-29_weyl_short_volume_candidate.md`.
-/

@[expose] public section

open MPTensor

namespace MPSTensor.ShortMomentum

/-- At every length `n ≥ 6` of the remaining word, each nonzero charge is the total charge of two
words whose first letters have different pairings with it. The two first letters are chosen among
those whose removal leaves a charge reached by `n` letters. -/
theorem exists_distinct_cyclic_phases (n : ℕ) (hn : 6 ≤ n) (p : ZMod 5 × ZMod 5) (hp : p ≠ 0) :
    ∃ (i j : Fin 3) (σ τ : Cfg 3 n),
      wordCharge (i :: List.ofFn σ) = p ∧ wordCharge (j :: List.ofFn τ) = p ∧
      letterPairing i p ≠ letterPairing j p := by
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 3, letterPairing i p ≠ letterPairing j p ∧
      IsReached n (p - letterCharge i) ∧ IsReached n (p - letterCharge j) := by
    by_cases hn6 : n = 6
    · have h : ∀ p : ZMod 5 × ZMod 5, p ≠ 0 → ∃ i j, letterPairing i p ≠ letterPairing j p ∧
          p - letterCharge i ∉ ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5)) ∧
          p - letterCharge j ∉ ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5)) := by
        decide
      obtain ⟨i, j, hij, hi, hj⟩ := h p hp
      exact ⟨i, j, hij, ⟨fun _ ↦ hi, by omega⟩, fun _ ↦ hj, by omega⟩
    · have h : ∀ p : ZMod 5 × ZMod 5, p ≠ 0 → ∃ i j, letterPairing i p ≠ letterPairing j p ∧
          p - letterCharge i ≠ 0 ∧ p - letterCharge j ≠ 0 := by decide
      obtain ⟨i, j, hij, hi, hj⟩ := h p hp
      exact ⟨i, j, hij, ⟨by omega, fun _ ↦ hi⟩, by omega, fun _ ↦ hj⟩
  obtain ⟨σ, hσ⟩ := exists_config_of_isReached hn hi
  obtain ⟨τ, hτ⟩ := exists_config_of_isReached hn hj
  exact ⟨i, j, σ, τ, by rw [wordCharge_cons, hσ, add_sub_cancel],
    by rw [wordCharge_cons, hτ, add_sub_cancel], hij⟩

/-- Global boundary vectors with cyclic agreement close to the
periodic trace line at every degree at least seven. -/
theorem exists_smul_mpv_of_cyclic_agreement {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    {n : ℕ} (hn : 6 ≤ n) (f g : NSiteSpace (Fin 3) (n + 1))
    (hf : f ∈ groundSpace (threeLetterTensor ζ) (n + 1))
    (hg : g ∈ groundSpace (threeLetterTensor ζ) (n + 1))
    (hfg : ∀ (i : Fin 3) (σ : Cfg 3 n), f (Fin.cons i σ) = g (Fin.snoc σ i)) :
    ∃ c : ℂ, f = c • (mpv (threeLetterTensor ζ) : NSiteSpace (Fin 3) (n + 1)) := by
  obtain ⟨F, G, hF, _, hcmp⟩ :=
    exists_charge_comparison_of_cyclic_agreement hζ f g hf hg hfg
  have hFzero (p : ZMod 5 × ZMod 5) (hp : p ≠ 0) : F p = 0 := by
    obtain ⟨i, j, σ, τ, hi, hj, hij⟩ := exists_distinct_cyclic_phases n hn p hp
    have h₁ := hcmp i σ
    have h₂ := hcmp j τ
    rw [hi] at h₁
    rw [hj] at h₂
    by_contra hne
    apply hij
    apply rootCharacter_injective hζ
    exact mul_right_cancel₀ hne (h₁.symm.trans h₂)
  refine ⟨F 0 / 5, ?_⟩
  funext σ
  change f σ = (F 0 / 5) * (mpv (threeLetterTensor ζ) σ)
  rw [hF, mpv, coeff, evalWord_threeLetterTensor hζ.pow_eq_one]
  change _ = _ * Matrix.trace (_ : Matrix (ZMod 5) (ZMod 5) ℂ)
  rw [Matrix.trace_smul, smul_eq_mul, trace_chargedWeyl hζ]
  by_cases hcharge : wordCharge (List.ofFn σ) = 0
  · rw [hcharge, ite_eq_left rfl]
    ring
  · simp only [hFzero _ hcharge, ite_eq_right hcharge, mul_zero]

end MPSTensor.ShortMomentum
