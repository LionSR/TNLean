/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Hamiltonian
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The regional kernel

The colour assignments give independent zero-energy states.
Every vector in the kernel is antisymmetric in every internal rung,
so a product over the physical sites must vanish.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped ComplexOrder Kronecker

noncomputable section

namespace BellColumns

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The two terms act separately at fixed values of the split qutrits. -/
theorem regional_apply (v : Inside I n → ℂ) (x : Board I n) (y : Slow.State n) (z : I → Fin 3) :
    (regional I n *ᵥ v) ((x, y), z) = (bulk I n *ᵥ fun t ↦ v ((t, y), z)) x +
      (Slow.H n *ᵥ fun t ↦ v ((x, t), z)) y := by
  rw [regional, kronecker_one_mulVec_apply, core, add_mulVec, Pi.add_apply,
    kronecker_one_mulVec_apply]
  congr 1
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

/-- A regional ground vector solves both kernel equations on every slice. -/
theorem regional_slices {v : EuclideanSpace ℂ (Inside I n)}
    (hv : v ∈ groundSpace (regional I n) 0) (z : I → Fin 3) :
    (∀ y, bulk I n *ᵥ (fun t ↦ v ((t, y), z)) = 0) ∧
    (∀ x, Slow.H n *ᵥ (fun t ↦ v ((x, t), z)) = 0) := by
  let w : Board I n × Slow.State n → ℂ := fun p ↦ v (p, z)
  have h : regional I n *ᵥ v.ofLp = 0 := by simpa using mem_groundSpace_iff_mulVec.mp hv
  have hc : core I n *ᵥ w = 0 := by
    funext p
    simpa only [regional, kronecker_one_mulVec_apply, Pi.zero_apply, w] using congrFun h (p, z)
  have ha := ((bulk_pos I n).kronecker PosSemidef.one).mulVec_eq_zero_left
    (PosSemidef.one.kronecker (Slow.H_posSemidef n)) w hc
  have hfirst (y : Slow.State n) : bulk I n *ᵥ (fun t ↦ v ((t, y), z)) = 0 := by
    funext x
    simpa only [kronecker_one_mulVec_apply, Pi.zero_apply, w] using congrFun ha (x, y)
  refine ⟨hfirst, fun x ↦ ?_⟩
  funext y
  simpa only [regional_apply, hfirst, Pi.zero_apply, zero_add] using congrFun h ((x, y), z)

/-- If each slice off a fixed internal rung factors across its two qutrits
then the ground vector vanishes. This includes every site product. -/
theorem eq_zero_of_rung_product {v : EuclideanSpace ℂ (Inside I n)}
    (hv : v ∈ groundSpace (regional I n) 0) (a : Grid I n)
    (hprod : ∀ (x : Board I n) y z, ∃ f g : Fin 3 → ℂ, ∀ i j,
      (U *ᵥ fun s ↦ v ((Function.update x a s, y), z)) (i, j) = f i * g j) :
    v = 0 := by
  ext ⟨⟨x, y⟩, z⟩
  have h := (regional_slices hv z).1 y
  have ha := (posSemidef_sum _ fun _ _ ↦ guardTerm_pos _).mulVec_eq_zero_left
    (posSemidef_sum _ fun _ _ ↦ posSemidef_sum _ fun _ _ ↦ hop_posSemidef _ _ _) _ h
  have hg := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero guardTerm_pos ha a
  obtain ⟨f, g, hf⟩ := hprod x y z
  have hz := eq_zero_of_product (v := fun s ↦ v ((Function.update x a s, y), z))
    (fun s hs ↦ by
      simpa [guardTerm, mulVec_diagonal, hs] using congrFun hg (Function.update x a s)) hf
  simpa using congrFun hz (x a)

private def solid (c : Grid I n → Bool) : Board I n :=
  fun a ↦ if c a then (0, 2) else (1, 2)

private theorem solid_ground (c : Grid I n → Bool) (z : I → Fin 3) :
    (EuclideanSpace.basisFun (Inside I n) ℂ) ((solid c, fun _ ↦ false), z) ∈
      groundSpace (regional I n) 0 := by
  have h := bulk_mulVec_zero (solid c)
    (fun a ↦ by unfold solid; split <;> decide)
    (fun a b ↦ by unfold solid; split_ifs <;> decide)
  have h' := Slow.H_mulVec_vacuum n
  rw [mulVec_single_one] at h h'
  rw [mem_groundSpace_iff_mulVec, EuclideanSpace.basisFun_apply, Complex.ofReal_zero, zero_smul]
  change regional I n *ᵥ Pi.single ((solid c, fun _ ↦ false), z) 1 = 0
  rw [mulVec_single_one]
  funext ⟨⟨x, y⟩, w⟩
  simp only [col_apply, regional, core, kroneckerMap_apply, Matrix.add_apply,
    show bulk I n x (solid c) = 0 from congrFun h x,
    show Slow.H n y (fun _ ↦ false) = 0 from congrFun h' y,
    zero_mul, mul_zero, add_zero, Pi.zero_apply]

/-- The number of zero modes grows exponentially in the internal volume. -/
theorem regional_dimension (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    2 ^ (Fintype.card I * (n + 1)) ≤ Module.finrank ℂ (groundSpace (regional I n) 0) := by
  let b := EuclideanSpace.basisFun (Inside I n) ℂ
  let label (c : Grid I n → Bool) : Inside I n := ((solid c, fun _ ↦ false), fun _ ↦ 0)
  have hi : Function.Injective label := by
    intro c d h
    funext a
    have he : solid c a = solid d a := congrFun (congrArg (fun p : Inside I n ↦ p.1.1) h) a
    unfold solid at he
    split_ifs at he <;> simp_all
  let v (c : Grid I n → Bool) : groundSpace (regional I n) 0 := ⟨b (label c), solid_ground c _⟩
  have hl : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (groundSpace (regional I n) 0).subtype
      (b.orthonormal.linearIndependent.comp _ hi)
  simpa [Grid, Fintype.card_fun] using hl.fintype_card_le_finrank

end BellColumns
