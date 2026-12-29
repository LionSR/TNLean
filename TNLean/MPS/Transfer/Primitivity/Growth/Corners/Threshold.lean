/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Normalized
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TNLean.MPS.Transfer.Primitivity.Growth.Quadratic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Sharp vector spreading and the trace test for exact powers

At `K = D(D−1)+1` every nonzero input spreads and all traceless
operators occur. Full span at this length is equivalent to having a
nonzero trace there. One additional step always gives full span.

Project results on Questions 2 and 3 of arXiv:1903.09439,
`FinalversionOP.tex`, lines 925–929 and 944–948.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable [CharZero F] [IsAlgClosed F] {k : ℕ}

section

variable (hd : 2 ≤ finrank F V) (hn : 0 < N) (he : S ^ N = ⊤)
include hd hn he

/-- The Lie normalizer of the companion power is the entire algebra. -/
theorem lie_companion :
    lieNormalizer (S ^ (finrank F V * (finrank F V - 1) + 1)) = ⊤ := by
  by_cases h : S ^ (finrank F V * (finrank F V - 1) + 1) = ⊤
  · rw [h]
    exact top_unique fun _ _ _ _ ↦ Submodule.mem_top
  have hf : Pencil.Failure S (finrank F V) N := ⟨rfl, hd, hn, he, h⟩
  exact hf.normalizer hf.normalized

/-- The sharp transitivity bound, with arbitrary input and target. -/
theorem transitive_companion {v : V} (hv : v ≠ 0) (w : V) :
    ∃ Y ∈ S ^ (finrank F V * (finrank F V - 1) + 1), Y v = w := by
  refine transitive_of_lieNormalizer_eq_top hd (N := N) ?_ (lie_companion hd hn he) hv w
  rw [← pow_mul]
  exact Wielandt.submodule_pow_eq_top_of_le hn he (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- At the companion length all traceless operators are available. -/
theorem trace_le_companion :
    ker (trace F V) ≤ S ^ (finrank F V * (finrank F V - 1) + 1) := by
  refine trace_ker_le_of_lieNormalizer_eq_top hd (N := N) ?_ (lie_companion hd hn he)
  rw [← pow_mul]
  exact Wielandt.submodule_pow_eq_top_of_le hn he (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- A single nonzero trace at the companion length gives full span. -/
theorem full_iff_companion_trace :
    S ^ (finrank F V * (finrank F V - 1) + 1) = ⊤ ↔
      ∃ X ∈ S ^ (finrank F V * (finrank F V - 1) + 1), trace F V X ≠ 0 := by
  constructor
  · intro ht
    rw [ht]
    exact ⟨1, Submodule.mem_top, by rw [trace_one]; exact Nat.cast_ne_zero.mpr (by omega)⟩
  rintro ⟨X, hx, ht⟩
  by_contra h
  have hf : Pencil.Failure S (finrank F V) N := ⟨rfl, hd, hn, he, h⟩
  exact ht (mem_ker.mp (hf.hyperplane.le hx))

/-- The next length always suffices for exact matrix spanning. -/
theorem full_after_companion (hk : finrank F V * (finrank F V - 1) + 2 ≤ k) :
    S ^ k = ⊤ := by
  by_cases h : S ^ (finrank F V * (finrank F V - 1) + 1) = ⊤
  · exact Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos _) h (by omega)
  have hf : Pencil.Failure S (finrank F V) N := ⟨rfl, hd, hn, he, h⟩
  obtain ⟨B, hb⟩ := hf.exists_unit
  exact Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos _)
    (full_succ_of_trace_ker_le hb B.isUnit hn he hf.hyperplane.ge) hk

end

variable {I : Type*} [Fintype I] [DecidableEq I] {U : Submodule F (Matrix I I F)}

/-- Matrix form of the companion spreading theorem. -/
theorem matrix_transitive_companion (hd : 2 ≤ Fintype.card I) (hn : 0 < N)
    (he : U ^ N = ⊤) {v : I → F} (hv : v ≠ 0) (w : I → F) :
    ∃ Y ∈ U ^ (Fintype.card I * (Fintype.card I - 1) + 1), Y.mulVec v = w := by
  let e : Matrix I I F ≃ₐ[F] End F (I → F) := Matrix.toLinAlgEquiv'
  rw [matrix_pow_eq_top_iff] at he
  let k := Fintype.card I * (Fintype.card I - 1) + 1
  obtain ⟨Z, hz, heq⟩ := transitive_companion (by simpa using hd) hn he hv w
  rw [finrank_pi] at hz
  have hm : (U ^ k).map e.toLinearMap = (U.map e.toLinearMap) ^ k :=
    Submodule.map_pow U e.toAlgHom k
  obtain ⟨Y, hy, rfl⟩ := hm.ge hz
  exact ⟨Y, hy, heq⟩

/-- Matrix spanning at all strictly larger lengths. -/
theorem matrix_full_after_companion (hd : 2 ≤ Fintype.card I) (hn : 0 < N)
    (he : U ^ N = ⊤) (hk : Fintype.card I * (Fintype.card I - 1) + 2 ≤ k) :
    U ^ k = ⊤ := by
  rw [matrix_pow_eq_top_iff] at he ⊢
  exact full_after_companion (by simpa using hd) hn he (by simpa using hk)

end MPSTensor.WordGrowth
