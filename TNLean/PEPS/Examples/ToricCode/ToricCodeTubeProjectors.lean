/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ToricCode.ToricCodePrimal
public import TNLean.PEPS.Injectivity.TorusSector.GroupTubeAlgebra
import QICLean.Representation.Character.Delta
import QICLean.Representation.Character.TensorProduct

/-!
# The four sector projectors of the toric code

For the group of order two the central idempotents of the quantum double are the operators
`(1 ± X^{⊗N})/2 ⊗ |h⟩⟨h|`, `h ∈ {0, 1}`.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, line 1637, where the factor `1/2` is
  left out.
-/

public section

open Representation

namespace TNLean.PEPS

local notation "Z(" h ")" => Subgroup.centralizer ({h} : Set ToricCodeGroup)

/-- A homomorphism to the complex numbers is an irreducible character. -/
theorem monoidHom_mem_irreducibleCharacters {G : Type*} [Group G] [Finite G] (χ : G →* ℂ) :
    ⇑χ ∈ irreducibleCharacters (leftRegular ℂ G) := by
  have := Fintype.ofFinite G
  let τ : Representation ℂ G ℂ := (Algebra.lmul ℂ ℂ).toMonoidHom.comp χ
  have : τ.IsIrreducible := isIrreducible_of_finrank_eq_one τ (by simp)
  obtain ⟨f, hf⟩ := exists_intertwiningMap_leftRegular_ne_zero τ
  convert character_mem_irreducibleCharacters_of_ne_zero _ τ f hf using 1
  funext g
  simp [τ, Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ), Matrix.trace,
    LinearMap.toMatrix_apply]

variable {A : Type*} [Ring A] [Algebra ℂ A] (ρ : ToricCodeGroup →* A) (h : ToricCodeGroup)

private theorem groupTubeProjector_groupOrderTwo (χ : ToricCodeGroup → ℂ) :
    groupTubeProjector ρ h (fun g => χ g) = Matrix.single h h
      ((χ 1 / 2) • (χ 1 • 1 + χ (Multiplicative.ofAdd 1) • ρ (Multiplicative.ofAdd 1))) := by
  classical
  have hZ : Z(h) = ⊤ := eq_top_iff.2 fun g _ =>
    Subgroup.mem_centralizer_singleton_iff.2 (mul_comm g h)
  have hcard : Nat.card Z(h) = 2 := by
    rw [hZ, Subgroup.card_top, Nat.card_eq_fintype_card]
    decide
  have hinv : ∀ g : ToricCodeGroup, g⁻¹ = g := by decide
  have h1 : ∀ k g : ToricCodeGroup, groupTube ρ (k⁻¹ * g * k) (k⁻¹ * h * k) =
      Matrix.single h h (ρ g) := by
    intro k g
    have h2 : ∀ x : ToricCodeGroup, k⁻¹ * x * k = x := fun x => by
      rw [mul_comm k⁻¹, inv_mul_cancel_right]
    rw [groupTube, h2, h2, mul_comm g h, mul_inv_cancel_right]
  have h3 : ∑ g : Z(h), χ (g⁻¹ : Z(h)) • Matrix.single h h (ρ g) =
      Matrix.single h h (χ 1 • 1 + χ (Multiplicative.ofAdd 1) • ρ (Multiplicative.ofAdd 1)) := by
    have h4 : ∑ g : Z(h), χ (g⁻¹ : Z(h)) • Matrix.single h h (ρ g) =
        ∑ g : ToricCodeGroup, χ g⁻¹ • Matrix.single h h (ρ g) :=
      Fintype.sum_bijective (fun g : Z(h) => (g : ToricCodeGroup))
        ⟨Subtype.val_injective, fun g => ⟨⟨g, hZ ▸ Subgroup.mem_top g⟩, rfl⟩⟩ _ _ fun _ => rfl
    have h5 : (Finset.univ : Finset ToricCodeGroup) = {1, Multiplicative.ofAdd 1} := by decide
    rw [h4, h5, Finset.sum_pair (by decide)]
    simp only [hinv, map_one, Matrix.smul_single, ← Matrix.single_add]
  simp only [groupTubeProjector, h1, h3, hcard, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card ToricCodeGroup = 2 by decide, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Matrix.smul_single]
  congr 2
  simp only [OneMemClass.coe_one]
  norm_num
  ring

/-- **The projectors of the toric code.** For the two characters of the group of order two the
central idempotents are `(1 ± X)/2 ⊗ |h⟩⟨h|`, where `X` is the image of the generator, on a ring of
`N` sites `X^{⊗N}`. Source: arXiv:2011.12127, line 1637. -/
theorem groupTubeProjector_toricCode :
    groupTubeProjector ρ h (fun _ => 1) =
        Matrix.single h h ((1 / 2 : ℂ) • (1 + ρ (Multiplicative.ofAdd 1))) ∧
      groupTubeProjector ρ h (fun g => signCharacter g) =
        Matrix.single h h ((1 / 2 : ℂ) • (1 - ρ (Multiplicative.ofAdd 1))) := by
  constructor
  · rw [groupTubeProjector_groupOrderTwo ρ h fun _ => 1, one_smul, one_smul]
  · have h1 : signCharacter (Multiplicative.ofAdd 1) = -1 := by
      change (-1 : ℂ) ^ (1 : ZMod 2).val = -1
      rw [ZMod.val_one, pow_one]
    rw [groupTubeProjector_groupOrderTwo ρ h signCharacter, h1, map_one, one_smul, neg_one_smul,
      sub_eq_add_neg]

end TNLean.PEPS
