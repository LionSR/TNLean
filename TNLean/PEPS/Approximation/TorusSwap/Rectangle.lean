/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Horizontal
public import TNLean.PEPS.Approximation.TorusSwap.SpinTests
public import TNLean.PEPS.Approximation.TorusConstraints.Bands

/-!
# Feeding the square probes into the horizontal alternative

Only the matched strips of the rectangular ket are needed.
The two bands are chosen by distance from the actual periodic cuts.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSwap

open Approximation.Periodic (Ket Density)
open TorusPreparation TorusExtension TorusCover TorusSeams TorusHorizontal
open Function ManyBody.GlobalMarkov TorusInformation TorusSweep

variable {m n h q b d k t : ℕ} [NeZero m] [NeZero n]

variable {I : Type} [Fintype I] {σ : Cells m h I} {Y : Rows n h}
  {u : Ket (TorusVertex m n) q} {D : ℝ}

open Approximation.Periodic (Site Point)
open Approximation.Projection TorusConstraints SpectralFilter

variable {K : Density (Point k) q} {J Δ ε μ : ℝ} {Ω : Ket (Site n) q}
  {hk : 0 < k} {hs : k ≤ n} {hn : side k d ≤ n} {hm : side k d ≤ m}

/-- Width lost at each cut, including the original collar, two
support radii and the full propagation range of the sweep. -/
def margin (h k d t : ℕ) :=
  2 * h + 2 * (d + k) + 2 * t * (degree k d + 1) * width k d

theorem horizontal_tests (ha : Accurate hk hn K Δ ε) (hh : K.IsHermitian) (hJ : ‖K‖ ≤ J)
    (hΔ : 0 < Δ) (hg : Ground hs K Δ Ω) (hε : 0 ≤ ε) (hμ : 0 ≤ μ)
    (hz : Strips n m b (Embedding.refl _) Ω u μ) (hsz : side k d + 8 * b ≤ min m n)
    (ht : 0 < t) (hl : Y.len < n) :
    ∃ L R, SpinTests (torusTest hm hn K Δ J (density hs K Ω)) L R
      (rows m Y) (away m Y (2 * h)) (away m Y (margin h k d t))
      (degree k d) t (allowance m n Δ J ε μ) u := by
  let c := 2 * h + (d + k) + 1
  let w := 2 * t * (degree k d + 1) * width k d
  let f := fun x : TorusVertex m n ↦ depth Y.start Y.len x.2
  let L := Finset.univ.filter fun x ↦ f x < c + w
  let R := Finset.univ.filter fun x ↦ c ≤ f x
  have hb : Bands f c w L R :=
    ⟨fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let e := density hs K Ω
  have he : readTest (Embedding.refl _) hm hn K Δ J e = torusTest hm hn K Δ J e := by
    funext i
    exact placeAlong_refl _
  refine ⟨L, R, torusTest_nonneg hm hn, torusTest_le_one hm hn hΔ hh hJ (density_bound hg hJ),
    ?_, ht, ⟨f, width k d, c, ?_, hb⟩, ?_, ?_, away_mono _ _ ?_, ?_, ?_⟩
  · rw [← he]
    exact TorusConstraints.read_degree
  · rw [← he]
    exact read_range (rows_slow Y)
  · have := positiveNormalization_pos 1 Δ J
    unfold allowance
    positivity
  · rw [← he]
    exact matched_budget ha hh hJ hΔ hg hε hμ (strips_matched hz hsz _)
  · unfold margin
    omega
  · intro i hi
    exact supportedOperators_mono (fun _ ↦ near_box (Y := Y) (w := w)
      (Finset.mem_filter.mp hi).2) (torusTest_support hm hn i)
  · intro i hi
    have hi' : 2 * h + (d + k) + 1 ≤ depth Y.start Y.len i.2 := (Finset.mem_filter.mp hi).2
    exact ⟨_, fun _ ↦ away_box hi', torusTest_support hm hn i, box_side hl (by omega)⟩

end TNLean.PEPS.TorusSwap
