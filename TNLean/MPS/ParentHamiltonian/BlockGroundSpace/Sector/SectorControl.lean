/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.CyclicDimension
import TNLean.MPS.Transfer.Primitivity.ShitovBounds
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation

/-!
# Controlling a single periodic sector

Once a product has its range in a designated sector, it suffices to control
the next word on that sector alone. At sector rank \(r\) and period \(m\), a
length of \(m(r^2+2r-3)\) sites suffices by Shitov's theorem applied to the
compression of the \(m\)-site tensor. Other sectors need not be separated.
-/

@[expose] public section

noncomputable section

open MPTensor Module

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m L₀ r k : ℕ} [NeZero m] {A : MPTensor α (Fin D)}

/-- A word combination with prescribed action on one cyclic sector. -/
theorem PeriodicCyclicSpanData.exists_word_mul_proj (C : PeriodicCyclicSpanData A m L₀)
    (u : ZMod m) (hr : finrank ℂ (projRange (C.Q u)) = r)
    (hk : r ^ 2 + 2 * r - 3 ≤ k) {Z : Matrix (Fin D) (Fin D) ℂ}
    (hZ : C.Q u * Z * C.Q u = Z) :
    ∃ W ∈ Kraus.wordSpan A (k * m), W * C.Q u = Z := by
  obtain ⟨L, R, hLR, hRL⟩ := exists_factorization_of_finrank_projRange (C.proj u).2 hr
  have hcomm (s) {X} (hX : X ∈ Kraus.wordSpan A (s * m)) : C.Q u * X = X * C.Q u := by
    have h := wordSpan_le_cyclicMatrixSubspace A C.Q C.shift _ hX u
    rwa [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left m s), add_zero] at h
  let B := Kraus.block A m
  let π : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun X ↦ R * X * L
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp }
  have hint (σ) : B σ * L = L * (π ∘ B) σ := by
    have hx : B σ ∈ Kraus.wordSpan A (1 * m) := by
      rw [one_mul]
      exact Submodule.subset_span ⟨σ, rfl⟩
    change B σ * L = L * (R * B σ * L)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLR, hcomm 1 hx, Matrix.mul_assoc,
      ← hLR, Matrix.mul_assoc L R L, hRL, Matrix.mul_one]
  have hmap (s) : (Kraus.wordSpan A (s * m)).map π = Kraus.wordSpan (π ∘ B) s := by
    rw [← Kraus.wordSpan_block, Kraus.wordSpan, Kraus.wordSpan, Submodule.map_span,
      ← Set.range_comp]
    refine congrArg (Submodule.span ℂ) (congrArg Set.range (funext fun σ ↦ ?_))
    change R * Kraus.evalWord B (List.ofFn σ) * L = _
    rw [Matrix.mul_assoc, Kraus.evalWord_intertwine B _ L hint, ← Matrix.mul_assoc,
      hRL, Matrix.one_mul]
  have hnorm : Kraus.IsNormal (π ∘ B) := by
    refine ⟨L₀ + 1, Nat.succ_pos _, ?_⟩
    rw [Kraus.IsNBlkInjective, ← hmap, C.wordSpan_eq _
      ((Nat.le_succ L₀).trans (Nat.le_mul_of_pos_right _ (NeZero.pos m)))]
    refine eq_top_iff.mpr fun X _ ↦ ?_
    have hx := C.proj_mul_mul_proj_mem u ((L₀ + 1) * m) (L * X * R)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left m _), add_zero] at hx
    refine ⟨_, hx, ?_⟩
    change R * (C.Q u * (L * X * R) * C.Q u) * L = X
    rw [← hLR]
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc R L, hRL, Matrix.one_mul, Matrix.mul_one]
  have hi := isNBlkInjective_of_isNormal_of_bondDim_le_shitov (π ∘ B) hnorm le_rfl hk
  have hmem : π Z ∈ (Kraus.wordSpan A (k * m)).map π := by
    rw [hmap, Kraus.wordSpan, hi.span_eq_top]
    exact Submodule.mem_top
  obtain ⟨W, hW, he⟩ := hmem
  refine ⟨W, hW, ?_⟩
  have h : C.Q u * W * C.Q u = C.Q u * Z * C.Q u := by
    change R * W * L = R * Z * L at he
    rw [← hLR]
    simpa only [Matrix.mul_assoc] using congrArg (fun Y ↦ L * Y * R) he
  rwa [hcomm k hW, Matrix.mul_assoc, (C.proj u).2, hZ] at h

end MPSTensor
