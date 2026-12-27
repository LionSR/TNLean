/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryPencilCurve
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryPencilIsomorphism

/-!
# Even the full noise curve and all permutation traces together can coincide

Use slopes infinity, zero, one and either two or three over the field of
seven elements. An isomorphism would put the images of two coordinate
vectors, their sum and twice the first plus the second on the target
lines. Normalizing the first vector leaves just two indices and one
field element to check.

## References

* Brooksbank, Maglione and Wilson, arXiv:1508.03033 (pairs of alternating forms).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.RegularBoundary.Pencil

open PermutationRepresentation TensorPower

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The four lines of slopes infinity, zero, one and `t`. -/
def four (t : ZMod 7) : Fin 4 → ZMod 7 × ZMod 7 := ![(1, 0), (0, 1), (1, 1), (t, 1)]

theorem distinct_two : Distinct (four 2) := by unfold Distinct; decide
theorem distinct_three : Distinct (four 3) := by unfold Distinct; decide

private def onTarget (z : ZMod 7 × ZMod 7) : Prop :=
  z.2 = 0 ∨ z.1 = 0 ∨ z.1 = z.2 ∨ z.1 = 3 * z.2

private theorem target_smul {z : ZMod 7 × ZMod 7} (h : cone (four 3) z) (c : ZMod 7) :
    onTarget (c • z) := by
  obtain ⟨i, a, rfl⟩ := h
  fin_cases i <;> simp [onTarget, four, mul_comm, mul_assoc]

private theorem incidence :
    ∀ i j : Fin 4, ∀ c : ZMod 7, i ≠ j → c ≠ 0 →
      onTarget (four 3 i + c • four 3 j) →
      ¬ onTarget (four 3 i + four 3 i + c • four 3 j) := by
  unfold onTarget
  decide

private theorem plane_map {w w' : Fin 4 → ZMod 7 × ZMod 7}
    (f : Extension w ≃* Extension w') (x y : ZMod 7 × ZMod 7)
    (h : f (plane w x) = plane w' y) (a : ZMod 7) :
    f (plane w (a • x)) = plane w' (a • y) := by
  have he (z : ZMod 7 × ZMod 7) : a • z = a.val • z := by
    ext <;> simp [nsmul_eq_mul]
  rw [he x, he y, plane_nsmul, plane_nsmul, map_pow, h]

/-- The second configuration admits no images of the four distinguished lines of the first. -/
theorem nonisomorphic : IsEmpty (Extension (four 2) ≃* Extension (four 3)) := by
  constructor
  intro f
  obtain ⟨_, ⟨i, a, rfl⟩, ha⟩ := image_line distinct_two distinct_three f 0
  obtain ⟨_, ⟨j, b, rfl⟩, hb⟩ := image_line distinct_two distinct_three f 1
  have hn (r s : Fin 4) (c : ZMod 7)
      (h : f (plane (four 2) (four 2 r)) = plane (four 3) (c • four 3 s)) : c ≠ 0 := by
    intro he
    rw [he, zero_smul, (plane_zero _ _).mpr rfl] at h
    exact distinct_two.1 r ((plane_zero _ _).mp (f.injective (h.trans (map_one f).symm)))
  have ha₀ := hn _ _ _ ha
  have hb₀ := hn _ _ _ hb
  have hij : i ≠ j := by
    intro he
    subst j
    have hh := plane_map f _ _ ha (b / a)
    rw [smul_smul, div_mul_cancel₀ _ ha₀, ← hb] at hh
    have hy := congrArg (fun x => x.z.2) (f.injective hh)
    simp [four, plane] at hy
  obtain ⟨u, hu, he⟩ := image_line distinct_two distinct_three f 2
  obtain ⟨v, hv, hf⟩ := image_line distinct_two distinct_three f 3
  rw [show four 2 2 = four 2 0 + four 2 1 by decide, plane_add, map_mul, ha, hb,
    ← plane_add] at he
  rw [show four 2 3 = four 2 0 + four 2 0 + four 2 1 by decide, plane_add, plane_add, map_mul,
    map_mul, ha, hb, ← plane_add, ← plane_add] at hf
  have h₁ := target_smul hu a⁻¹
  have h₂ := target_smul hv a⁻¹
  simp only [plane, Heisenberg.mk.injEq, true_and] at he hf
  rw [← he, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ ha₀, one_smul] at h₁
  rw [← hf, smul_add, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ ha₀, one_smul] at h₂
  exact incidence i j _ hij (mul_ne_zero (inv_ne_zero ha₀) hb₀) h₁ h₂

/-- Two concrete nonisomorphic groups of equal order with indistinguishable
site permutation moments and negativity curves at every grouped cut. -/
theorem joint_counterexample :
    let G := Extension (four 2)
    let H := Extension (four 3)
    IsEmpty (G ≃* H) ∧ Fintype.card G = 282475249 ∧ Fintype.card H = 282475249 ∧
    (∀ n (τ : Equiv.Perm (Fin (n + 1))),
      (regularBoundaryDensity (G := G) n * permOp (copyPerm G (n + 1)) τ).trace =
      (regularBoundaryDensity (G := H) n * permOp (copyPerm H (n + 1)) τ).trace) ∧
    (∀ a b n (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) (v : ℝ), 0 ≤ v → v ≤ 1 →
      negativity (noisy v (cut G e)) = negativity (noisy v (cut H e))) := by
  intro G H
  have hc (t : ZMod 7) : Fintype.card (Extension (four t)) = 282475249 := by
    rw [Heisenberg.card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  refine ⟨nonisomorphic, hc _, hc _, ?_, fun _ _ _ e _ hv hv' =>
    same_negativity distinct_two distinct_three e hv hv'⟩
  intro n τ
  let : CharP (Fin 4 → ZMod 7) 7 :=
    ⟨fun n => by simp [funext_iff, CharP.cast_eq_zero_iff (ZMod 7) 7]⟩
  exact trace_permutation_prime ((hc _).trans (hc _).symm)
    (Heisenberg.exponent (by decide : 2 < 7) distinct_two.surjective)
    (Heisenberg.exponent (by decide : 2 < 7) distinct_three.surjective) τ

end TNLean.PEPS.RegularBoundary.Pencil
