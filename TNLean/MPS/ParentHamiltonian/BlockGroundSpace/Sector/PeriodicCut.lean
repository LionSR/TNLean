/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.CyclicDimension
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.PGVWC07CutRank

/-!
# Exact cut rank for a periodic block family

When the word tuples on each side span the corresponding cyclic matrix spaces,
the columns of the physical cut are precisely the image of the opposite cyclic
degree under the weighted boundary map. The map is injective. This generalizes
the injective-block argument in Pérez-García, Verstraete, Wolf and Cirac,
arXiv:quant-ph/0608197, lines 2193–2204, to arbitrary periods.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace MPSTensor

/-- At a compatible cut, the dimension of the column span is exactly the sum of
the dimensions of the cyclic boundary spaces. The coefficients may be arbitrary
nonzero complex numbers. -/
theorem finrank_span_periodic_cut {α : Type*} [Fintype α] {b N R R' : ℕ}
    {d m L₀ : Fin b → ℕ} [∀ j, NeZero (m j)]
    (B : (j : Fin b) → MPTensor α (Fin (d j))) (coef : Fin b → ℂ)
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (L₀ j))
    (hRR' : R + R' = N) (hm_dvd : ∀ j, m j ∣ N) (hcoef_ne : ∀ j, coef j ≠ 0)
    (hleft : ∀ Z, (∀ j, Z j ∈ cyclicMatrixSubspace (C j).Q R) →
      Z ∈ Submodule.span ℂ (Set.range (wordTuple B R)))
    (hright : ∀ Z, (∀ j, Z j ∈ cyclicMatrixSubspace (C j).Q R') →
      Z ∈ Submodule.span ℂ (Set.range (wordTuple B R'))) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun τ : Fin R' → α ↦
      fun σ : Fin R → α ↦ ∑ j, coef j * (Kraus.evalWord (B j) (List.ofFn σ) *
        Kraus.evalWord (B j) (List.ofFn τ)).trace)) =
      ∑ j, Module.finrank ℂ (cyclicBoundarySpace (C j).Q R) := by
  classical
  have hdual_eq_R' : ∀ j : Fin b,
      cyclicBoundarySpace (C j).Q R = cyclicMatrixSubspace (C j).Q R' := fun j ↦ by
    have hN0 : (N : ZMod (m j)) = 0 := (ZMod.natCast_eq_zero_iff N (m j)).mpr (hm_dvd j)
    have hR'neg : (R' : ZMod (m j)) = -(R : ZMod (m j)) := by
      have h : (R : ZMod (m j)) + (R' : ZMod (m j)) = 0 := by rw [← Nat.cast_add, hRR', hN0]
      exact eq_neg_of_add_eq_zero_right h
    ext X
    constructor
    · intro hX u
      have := hX (u - (R : ZMod (m j)))
      simpa [hR'neg, sub_add_cancel, sub_eq_add_neg] using this
    · intro hX u
      have := hX (u + (R : ZMod (m j)))
      simpa [hR'neg, add_assoc] using this
  let L := blockTracePairing B R ∘ₗ (LinearMap.pi fun j : Fin b ↦
    coef j • (LinearMap.proj j : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₗ[ℂ] _))
  have hL (Z : ∀ j : Fin b, Matrix (Fin (d j)) (Fin (d j)) ℂ) (σ : Fin R → α) :
      L Z σ = ∑ j : Fin b, coef j * Matrix.trace (Z j * Kraus.evalWord (B j) (List.ofFn σ)) := by
    simp [L, blockTracePairing]
  let Ψ : (∀ j : Fin b, cyclicBoundarySpace (C j).Q R) →ₗ[ℂ] (Fin R → α) → ℂ :=
    L ∘ₗ LinearMap.pi fun j ↦ (cyclicBoundarySpace (C j).Q R).subtype ∘ₗ LinearMap.proj j
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro Y hY0
    funext j
    apply Subtype.ext
    let φ : (∀ k : Fin b, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] ℂ :=
      ∑ k : Fin b, coef k • (Matrix.traceLinearMap (Fin (d k)) ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (Y k).val ∘ₗ LinearMap.proj k)
    have hmem : Pi.single j ((Y j).valᴴ) ∈ Submodule.span ℂ (Set.range fun σ : Fin R → α ↦
        fun k : Fin b ↦ Kraus.evalWord (B k) (List.ofFn σ)) := by
      refine hleft _ ?_
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [Pi.single_eq_same]
        exact (conjTranspose_mem_cyclicMatrixSubspace_iff (fun u ↦ ((C k).proj u).left)).mpr
          (Y k).property
      · rw [Pi.single_eq_of_ne hkj]; exact Submodule.zero_mem _
    have hker : Submodule.span ℂ (Set.range fun σ : Fin R → α ↦
        fun k : Fin b ↦ Kraus.evalWord (B k) (List.ofFn σ)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      simpa [φ] using (hL _ σ).symm.trans (congrFun hY0 σ)
    have htr0 : coef j * Matrix.trace ((Y j).val * (Y j).valᴴ) = 0 := by
      have h : φ (Pi.single j ((Y j).valᴴ)) = 0 := LinearMap.mem_ker.mp (hker hmem)
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
        smul_eq_mul] at h
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)] at h
      simpa using h
    open scoped ComplexOrder in
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
      ((mul_eq_zero.mp htr0).resolve_left (hcoef_ne j))
  let col := fun (τ : Fin R' → α) (σ : Fin R → α) ↦ ∑ j, coef j *
    (Kraus.evalWord (B j) (List.ofFn σ) * Kraus.evalWord (B j) (List.ofFn τ)).trace
  have hcol (τ : Fin R' → α) : L (wordTuple B R' τ) = col τ := by
    ext σ
    rw [hL]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (coef j * ·) (Matrix.trace_mul_comm _ _)
  have hrange : LinearMap.range Ψ = Submodule.span ℂ (Set.range col) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨Y, rfl⟩
      have hmem := hright (fun j ↦ (Y j).val) (fun j ↦ (hdual_eq_R' j) ▸ (Y j).property)
      refine (Submodule.span_le.mpr ?_ :
        _ ≤ (Submodule.span ℂ (Set.range col)).comap L) hmem
      rintro _ ⟨τ, rfl⟩
      exact Submodule.subset_span ⟨τ, (hcol τ).symm⟩
    · rintro _ ⟨τ, rfl⟩
      have hmem (j : Fin b) : wordTuple B R' τ j ∈ cyclicBoundarySpace (C j).Q R := by
        rw [hdual_eq_R']
        simpa only [List.length_ofFn, wordTuple] using
          evalWord_mem_cyclicMatrixSubspace (B j) (C j).Q (C j).shift (List.ofFn τ)
      exact ⟨fun j ↦ ⟨_, hmem j⟩, hcol τ⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hΨ_inj, Module.finrank_pi_fintype]

end MPSTensor
