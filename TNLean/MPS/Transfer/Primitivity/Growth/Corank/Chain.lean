/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corank.SmallCommutators
import QICLean.Spectral.Jordan.FittingDecomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A nilpotent chain closed by a second letter

For a nilpotent `X` of nullity one every vector outside its image is
cyclic. A second letter taking the kernel outside the image closes the
resulting chain, after rescaling. This gives coordinates for the
small-commutator argument without invoking a canonical form.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corank

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {D : ℕ}

/-- Coordinates for two letters in a space with small commutator images.
The order of the basis is chosen so that `X` increases the index. -/
structure Chain (S : Submodule F (End F V)) (X Y : End F V) (D : ℕ) where
  /-- At least three sites in the chain. -/
  hd : 3 ≤ D
  /-- The first letter. -/
  hx : X ∈ S
  /-- The closing letter. -/
  hy : Y ∈ S
  /-- Initial vector. -/
  v : V
  /-- Cyclic basis. -/
  b : Basis (Fin D) F V
  /-- Basis vectors in terms of the first letter. -/
  basis_eq : ∀ i : Fin D, b i = (X ^ i.val) v
  /-- The chain terminates. -/
  nil : X ^ D = 0
  /-- The second letter takes the last vector back to the first. -/
  close : Y ((X ^ (D - 1)) v) = v
  /-- Zero trace of the closing letter. -/
  tr : trace F V Y = 0
  /-- A dimension bound at every intermediate length. -/
  small : ∀ j, finrank F ((S ^ j).map (sylvester (F := F) X X)) ≤ j

private theorem cyclic_span (hr : finrank F (ker X) = 1)
    (hn : X ^ D = 0) {v : V} (hv : v ∉ range X) :
    ⊤ ≤ Submodule.span F (Set.range fun i : Fin D ↦ (X ^ i.val) v) := by
  let U := Submodule.span F (Set.range fun i : Fin D ↦ (X ^ i.val) v)
  have htop : range X ⊔ Submodule.span F {v} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hv, ← hr]
    exact X.finrank_range_add_finrank_ker
  have h (j : ℕ) (hj : j ≤ D) (w : V) : ∃ z, w - (X ^ j) z ∈ U := by
    induction j generalizing w with
    | zero => exact ⟨w, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih (by omega) w
      obtain ⟨_, ⟨y, rfl⟩, _, hmem, rfl⟩ := Submodule.mem_sup.mp
        (show z ∈ range X ⊔ Submodule.span F {v} by rw [htop]; exact Submodule.mem_top)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
      have hm : (X ^ j) v ∈ U := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      rw [map_add, map_smul, ← mul_apply_eq_comp, ← pow_succ] at hz
      exact ⟨y, by simpa [← sub_sub] using U.add_mem hz (U.smul_mem c hm)⟩
  intro w _
  obtain ⟨z, hz⟩ := h D le_rfl w
  simpa [hn] using hz

/-- Existence of the cyclic coordinates. A unit taking the kernel
outside the image supplies the closing letter. -/
theorem exists_chain (hd : 3 ≤ D) (hD : D = finrank F V) (hx : X ∈ S) (hn : IsNilpotent X)
    (hr : finrank F (ker X) = 1) (hy : Y ∈ S) (ht : trace F V Y = 0)
    (ho : ¬ (ker X).map Y ≤ range X)
    (hs : ∀ j, finrank F ((S ^ j).map (sylvester (F := F) X X)) ≤ j) :
    ∃ B : End F V, Nonempty (Chain S X B D) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hv⟩ := Set.not_subset.mp ho
  let v := Y u
  have hn' : X ^ D = 0 := by rw [hD]; exact Wielandt.nilpotent_pow_eq_zero_of_finrank X hn
  let e := fun i : Fin D ↦ (X ^ i.val) v
  have hh : ⊤ ≤ Submodule.span F (Set.range e) := cyclic_span hr hn' hv
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hh (by simpa using hD)
  let b := Basis.mk hi hh
  have he (i : Fin D) : b i = (X ^ i.val) v := Basis.mk_apply _ _ i
  have hw : (X ^ (D - 1)) v ≠ 0 := by
    rw [← show b ⟨D - 1, by omega⟩ = (X ^ (D - 1)) v from he _]
    exact b.ne_zero _
  have hspan : Submodule.span F {(X ^ (D - 1)) v} = ker X := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      (by rw [hr, finrank_span_singleton hw])
    rw [mem_ker, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D), hn']
    rfl
  change u ∈ ker X at hu
  rw [← hspan] at hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  have hclose : (c • Y : End F V) ((X ^ (D - 1)) v) = v := by
    change c • Y _ = Y u
    rw [← map_smul, hc]
  exact ⟨_, ⟨⟨hd, hx, S.smul_mem c hy, v, b, he, hn', hclose, by rw [map_smul, ht, smul_zero],
    hs⟩⟩⟩

namespace Chain

omit [Module.Finite F V]

variable (c : Chain S X Y D)

/-- Chain vectors, extended by zero above the last index. -/
def e (i : ℕ) : V := (X ^ i) c.v

/-- The coordinate functionals, extended by zero above the last index. -/
def p (i : ℕ) : Dual F V := if hi : i < D then c.b.coord ⟨i, hi⟩ else 0

/-- Shifting a basis vector by any number of letters. -/
theorem shift (i a : ℕ) : (X ^ a) (c.e i) = c.e (i + a) := by
  rw [e, e, add_comm i, pow_add, mul_apply_eq_comp]

/-- One application of the shift. -/
theorem step (i : ℕ) : X (c.e i) = c.e (i + 1) := by simpa using c.shift i 1

/-- The second letter closes the chain. -/
theorem reset : Y (c.e (D - 1)) = c.e 0 := by simpa [e] using c.close

/-- No vector remains after the last step. -/
theorem vanish {i : ℕ} (hi : D ≤ i) : c.e i = 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp [e, pow_add, c.nil]

/-- Coordinate evaluation on the chain. -/
theorem coord {i : ℕ} (hi : i < D) (j : ℕ) : c.p i (c.e j) = if i = j then 1 else 0 := by
  by_cases hj : j < D
  · rw [p, dite_eq_left hi, Basis.coord_apply, e, ← show c.b ⟨j, hj⟩ = _ from c.basis_eq _,
      Basis.repr_self, Finsupp.single_apply]
    simp
  rw [c.vanish (by omega : D ≤ j), map_zero, ite_eq_right (by omega)]

/-- Maps out of the chain are determined by their values below `D`. -/
theorem ext_maps {f g : V →ₗ[F] W} (h : ∀ j < D, f (c.e j) = g (c.e j)) : f = g := by
  apply c.b.ext
  intro i
  rw [c.basis_eq]
  exact h _ i.isLt

end Chain

end MPSTensor.WordGrowth.Corank
