/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Weyl.WeylWords
public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import QICLean.Algebra.Word.OrderedProduct
import TNLean.MPS.Examples.Weyl.LocalSpace
import TNLean.MPS.Examples.Weyl.CyclicPhases

/-!
# Intersections of the open Weyl boundary spaces

A vector on `n + 2 ≥ 8` sites whose restrictions at the first and at the last site lie in the
boundary space of the three-letter tensor on `n + 1` sites lies in the boundary space on `n + 2`
sites. In particular the seven-site constraints determine the boundary space of every longer open
chain, although the tensor is not injective at seven sites.

By the description of the boundary space by a function of the charge, the two conditions give one
charge function for each last letter and one for each first letter. A middle word equates two of
them at its total charge. Three such equalities join any two endpoints whose complementary charge
is reached by `n + 1` letters, and the first letter of a word is always such an endpoint.

Source context: SPWC10, arXiv:0909.5347, Theorem 5, main.tex lines 850--880;
see `docs/audits/2026-10-29_weyl_short_volume_candidate.md`.
-/

@[expose] public section

namespace MPSTensor.ShortMomentum

/-- Two endpoint letters whose complementary charges are reached by `n + 1` letters are joined by
three middle words of `n` letters. At `n = 6` the endpoints with complementary charge zero are
isolated; at larger `n` no endpoint is excluded by the argument. -/
theorem exists_overlap_charge_bridge {n : ℕ} (p : ZMod 5 × ZMod 5) (i j : Fin 3)
    (hi : IsReached (n + 1) (p - letterCharge i)) (hj : IsReached (n + 1) (p - letterCharge j)) :
    ∃ k l : Fin 3, IsReached n (p - letterCharge i - letterCharge k) ∧
      IsReached n (p - letterCharge l - letterCharge k) ∧
      IsReached n (p - letterCharge l - letterCharge j) := by
  by_cases hn6 : n = 6
  · have h : ∀ (p : ZMod 5 × ZMod 5) (i j : Fin 3),
        p - letterCharge i ≠ 0 → p - letterCharge j ≠ 0 → ∃ k l : Fin 3,
          (p - letterCharge i - letterCharge k ∉
            ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5))) ∧
          (p - letterCharge l - letterCharge k ∉
            ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5))) ∧
          (p - letterCharge l - letterCharge j ∉
            ({(0, 4), (1, 1), (4, 0)} : Finset (ZMod 5 × ZMod 5))) := by decide
    obtain ⟨k, l, h₁, h₂, h₃⟩ := h p i j (hi.2 (by omega)) (hj.2 (by omega))
    exact ⟨k, l, ⟨fun _ ↦ h₁, by omega⟩, ⟨fun _ ↦ h₂, by omega⟩, fun _ ↦ h₃, by omega⟩
  · have h : ∀ (p : ZMod 5 × ZMod 5) (i j : Fin 3), ∃ k l : Fin 3,
        p - letterCharge i - letterCharge k ≠ 0 ∧ p - letterCharge l - letterCharge k ≠ 0 ∧
          p - letterCharge l - letterCharge j ≠ 0 := by decide
    obtain ⟨k, l, h₁, h₂, h₃⟩ := h p i j
    exact ⟨k, l, ⟨by omega, fun _ ↦ h₁⟩, ⟨by omega, fun _ ↦ h₂⟩, by omega, fun _ ↦ h₃⟩

private theorem overlap_charge_edge {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    {n : ℕ} (ψ : NSiteSpace (Fin 3) (n + 2)) (H K : Fin 3 → (ZMod 5 × ZMod 5) → ℂ)
    (hH : ∀ j σ, ψ (Fin.snoc σ j) =
      rootCharacter ζ (wordPhase (List.ofFn (Fin.snoc σ j))) *
        H j (wordCharge (List.ofFn (Fin.snoc σ j))))
    (hK : ∀ i σ, ψ (Fin.cons i σ) =
      rootCharacter ζ (wordPhase (List.ofFn (Fin.cons i σ))) *
        K i (wordCharge (List.ofFn (Fin.cons i σ))))
    (p : ZMod 5 × ZMod 5) (i j : Fin 3) (σ : Cfg 3 n)
    (hσ : wordCharge (List.ofFn σ) = p - letterCharge i - letterCharge j) :
    H j p = K i p := by
  have hcharge : wordCharge (List.ofFn (Fin.snoc (Fin.cons i σ) j)) = p := by
    rw [List.ofFn_snoc, List.ofFn_cons, wordCharge_append, wordCharge_singleton,
      wordCharge_cons, hσ]
    abel
  have hL := hH j (Fin.cons i σ)
  have hR := hK i (Fin.snoc σ j)
  rw [Fin.cons_snoc_eq_snoc_cons] at hR
  rw [hcharge] at hL hR
  exact mul_left_cancel₀
    (rootCharacter_ne_zero hζ (wordPhase (List.ofFn (Fin.snoc (Fin.cons i σ) j))))
    (hL.symm.trans hR)

/-- The one-step intersection: the conditions at the two ends of a chain of `n + 2 ≥ 8` sites
give the boundary space of the whole chain. -/
theorem groundSpace_intersection_threeLetterTensor {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5)
    {n : ℕ} (hn : 6 ≤ n) {ψ : NSiteSpace (Fin 3) (n + 2)}
    (hLeft : InLeftGround (threeLetterTensor ζ) (n + 1) ψ)
    (hRight : InRightGround (threeLetterTensor ζ) (n + 1) ψ) :
    ψ ∈ groundSpace (threeLetterTensor ζ) (n + 2) := by
  obtain ⟨H, K, hH, hK⟩ := exists_overlap_charge_coefficients hζ ψ hLeft hRight
  have hedge (p : ZMod 5 × ZMod 5) (i j : Fin 3)
      (hij : IsReached n (p - letterCharge i - letterCharge j)) : H j p = K i p := by
    obtain ⟨σ, hσ⟩ := exists_config_of_isReached hn hij
    exact overlap_charge_edge hζ ψ H K hH hK p i j σ hσ
  have hpivot (p : ZMod 5 × ZMod 5) : ∃ j, IsReached (n + 1) (p - letterCharge j) := by
    have h : ∀ p : ZMod 5 × ZMod 5, ∃ j, p - letterCharge j ≠ 0 := by decide
    obtain ⟨j, hj⟩ := h p
    exact ⟨j, by omega, fun _ ↦ hj⟩
  choose pivot hpivot using hpivot
  refine (mem_groundSpace_threeLetterTensor_iff hζ (n + 2) ψ).mpr
    ⟨fun p ↦ H (pivot p) p, fun σ ↦ ?_⟩
  have hfirst : IsReached (n + 1) (wordCharge (List.ofFn σ) - letterCharge (σ 0)) := by
    refine ⟨by omega, fun h7 ↦ ?_⟩
    rw [← Fin.cons_self_tail σ, List.ofFn_cons, wordCharge_cons, Fin.cons_zero,
      add_sub_cancel_left]
    exact wordCharge_ne_zero_of_length_seven (by rw [List.length_ofFn, h7])
  obtain ⟨k, l, h₁, h₂, h₃⟩ := exists_overlap_charge_bridge _ _ _ hfirst
    (hpivot (wordCharge (List.ofFn σ)))
  have h := hK (σ 0) (Fin.tail σ)
  rw [Fin.cons_self_tail] at h
  exact h.trans (congrArg _
    ((hedge _ _ _ h₃).trans ((hedge _ _ _ h₂).symm.trans (hedge _ _ _ h₁))).symm)

end MPSTensor.ShortMomentum
