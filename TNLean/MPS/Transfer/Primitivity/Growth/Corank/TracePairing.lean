/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Commutator
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Complementary lengths under a vanishing trace

When all traces at length `j+n` vanish, the commutators of `S^j` with
`X` pair trivially with the inverse image of `S^n` under the commutator
map. Hence their dimension plus the number of independent commutators
already in `S^n` is at most the rank of that map.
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

/-- Trace pairing of endomorphisms, curried as a linear map to the dual. -/
def tracePair : End F V →ₗ[F] Dual F (End F V) where
  toFun X := (trace F V).comp (mulLeft F X)
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change trace F V ((X + Y) * Z) = trace F V (X * Z) + trace F V (Y * Z)
    rw [add_mul, map_add]
  map_smul' c X := by
    apply LinearMap.ext
    intro Z
    change trace F V ((c • X) * Z) = c • trace F V (X * Z)
    rw [smul_mul_assoc, map_smul]

/-- Nondegeneracy of the trace pairing in finite dimension. -/
theorem tracePair_injective : Function.Injective (tracePair (F := F) (V := V)) := by
  refine ker_eq_bot.mp (ker_eq_bot'.mpr ?_)
  intro X h
  apply LinearMap.ext
  intro z
  by_contra hc
  change X z ≠ 0 at hc
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hc
  have he : trace F V (X * f.smulRight z) = 0 := LinearMap.congr_fun h (f.smulRight z)
  rw [show X * f.smulRight z = f.smulRight (X z) from
    LinearMap.ext fun _ ↦ map_smul X _ _, trace_smulRight, hf] at he
  exact one_ne_zero he

/-- Subspaces orthogonal for the trace form have complementary dimension bounds. -/
theorem finrank_add_le_of_trace_mul_eq_zero
    (h : ∀ A ∈ S, ∀ B ∈ T, trace F V (A * B) = 0) :
    finrank F S + finrank F T ≤ finrank F (End F V) := by
  have hl : range (tracePair.comp S.subtype) ≤ T.dualAnnihilator := by
    rintro _ ⟨A, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h A.val A.property)
  have hh := Submodule.finrank_mono hl
  rw [finrank_range_of_inj (f := tracePair.comp S.subtype)
    (fun _ _ he ↦ S.subtype_injective (tracePair_injective he))] at hh
  rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq T, add_comm (finrank F S)]
  exact Nat.add_le_add_left hh _

/-- Dimension of an inverse image in the space of endomorphisms. -/
theorem finrank_comap (L : End F (End F V)) (U : Submodule F (End F V)) :
    finrank F (U.comap L) =
      finrank F ↥(U ⊓ range L : Submodule F (End F V)) + finrank F (ker L) := by
  have hk : ker L ≤ U.comap L := by
    intro z hz
    change L z ∈ U
    rw [mem_ker.mp hz]
    exact U.zero_mem
  have h := (L.domRestrict (U.comap L)).finrank_range_add_finrank_ker
  rw [range_domRestrict, Submodule.map_comap_eq, inf_comm, ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr hk] at h
  exact h.symm

/-- Pairing the two parts of a word of vanishing trace saves the
dimension of the commutators already present at the complementary length. -/
theorem commutator_add_shiftDim_le (S : Submodule F (End F V)) (X : End F V)
    {j n : ℕ} (ht : S ^ (j + n) ≤ ker (trace F V)) :
    finrank F ((S ^ j).map (sylvester (F := F) X X)) + shiftDim S X X n ≤
      finrank F (range (sylvester (F := F) X X)) := by
  let L := sylvester (F := F) X X
  have hh : ∀ A ∈ (S ^ j).map L, ∀ B ∈ (S ^ n).comap L, trace F V (A * B) = 0 := by
    rintro _ ⟨A, ha, rfl⟩ B hb
    have h : trace F V (A * L B) = 0 := mem_ker.mp (ht (by
      rw [pow_add]
      exact Submodule.mul_mem_mul ha hb))
    change trace F V (A * (X * B - B * X)) = 0 at h
    change trace F V ((X * A - A * X) * B) = 0
    rw [mul_sub, map_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle F A B X] at h
    rw [sub_mul, map_sub]
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  have h := finrank_add_le_of_trace_mul_eq_zero hh
  rw [finrank_comap, ← L.finrank_range_add_finrank_ker, ← add_assoc] at h
  exact Nat.le_of_add_le_add_right h

end MPSTensor.WordGrowth.Corank
