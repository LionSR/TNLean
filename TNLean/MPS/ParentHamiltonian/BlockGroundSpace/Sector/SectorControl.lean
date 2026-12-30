/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.CyclicDimension
public import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation

/-!
# Controlling a single periodic sector

Once a product has its range in a designated sector, it suffices to control
the next word on that sector alone. At sector rank \(r\) and period \(m\), a
length of \(m(r(r-1)+1)\) sites suffices by the sharp word bound applied to the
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
    (hk : wordSpanBound r ≤ k) {Z : Matrix (Fin D) (Fin D) ℂ}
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
  have hi := hnorm.isNBlkInjective_of_wordSpanBound_le hk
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

/-- Pass through any chosen sector `v` to control sector `u`. Cut a long
word at the two visits to `v` one period in from the ends. Replace its
middle by a short combination on `v` and leave those end pieces intact.
Only one additional period is spent, even for a rank-one intermediate
sector. Project result. -/
theorem PeriodicCyclicSpanData.exists_word_mul_proj_via (C : PeriodicCyclicSpanData A m L₀)
    (u v : ZMod m) (hr : finrank ℂ (projRange (C.Q v)) = r)
    (hk : wordSpanBound r + 1 ≤ k) {Z : Matrix (Fin D) (Fin D) ℂ}
    (hZ : C.Q u * Z * C.Q u = Z) :
    ∃ W ∈ Kraus.wordSpan A (k * m), W * C.Q u = Z := by
  let t := (u - v).val
  have ht : t < m := ZMod.val_lt _
  have ht' : v + (t : ZMod m) = u := by rw [ZMod.natCast_zmod_val]; abel
  let U := (Kraus.wordSpan A (k * m)).map (LinearMap.mulRight ℂ (C.Q u))
  have hlong : Z ∈ Kraus.wordSpan A ((L₀ + 1) * m) := by
    rw [C.wordSpan_eq _ ((Nat.le_succ L₀).trans (Nat.le_mul_of_pos_right _ (NeZero.pos m)))]
    have h := C.proj_mul_mul_proj_mem u ((L₀ + 1) * m) Z
    rwa [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _), add_zero, hZ] at h
  have hfix : Z * C.Q u = Z := by
    calc
      _ = C.Q u * Z * C.Q u * C.Q u := by rw [hZ]
      _ = _ := by rw [Matrix.mul_assoc, (C.proj u).2, hZ]
  suffices Z * C.Q u ∈ U by
    rw [hfix] at this
    exact this
  rw [show (L₀ + 1) * m = m - t + L₀ * m + t by rw [Nat.succ_mul]; omega,
    Kraus.wordSpan_add, Kraus.wordSpan_add] at hlong
  refine Submodule.mul_induction_on hlong (C := fun X ↦ X * C.Q u ∈ U) ?_ ?_
  · intro X hx Y hy
    have hY : C.Q v * Y = Y * C.Q u := by
      simpa only [ht'] using wordSpan_le_cyclicMatrixSubspace A C.Q C.shift t hy v
    refine Submodule.mul_induction_on hx (C := fun W ↦ W * Y * C.Q u ∈ U) ?_ ?_
    · intro R hR T hT
      have hT' : C.Q v * T = T * C.Q v := by
        have h := wordSpan_le_cyclicMatrixSubspace A C.Q C.shift _ hT v
        rwa [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _), add_zero] at h
      have hcorner : C.Q v * (T * C.Q v) * C.Q v = T * C.Q v := by
        rw [← Matrix.mul_assoc, hT', Matrix.mul_assoc, (C.proj v).2, Matrix.mul_assoc,
          (C.proj v).2]
      obtain ⟨M, hM, he⟩ := C.exists_word_mul_proj v hr
        (show wordSpanBound r ≤ k - 1 by omega) hcorner
      refine ⟨R * M * Y, ?_, ?_⟩
      · have heq : k * m = m - t + (k - 1) * m + t := by
          have h := congrArg (· * m) (Nat.sub_add_cancel (by omega : 1 ≤ k))
          rw [Nat.succ_mul] at h
          omega
        rw [heq, Kraus.wordSpan_add, Kraus.wordSpan_add]
        exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hR hM) hy
      · change R * M * Y * C.Q u = R * T * Y * C.Q u
        simp only [Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc M, he]
    · intro W W' h h'
      rw [Matrix.add_mul, Matrix.add_mul]
      exact U.add_mem h h'
  · intro X X' h h'
    rw [Matrix.add_mul]
    exact U.add_mem h h'

end MPSTensor
