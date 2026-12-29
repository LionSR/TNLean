/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFactorization
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# The exact gluing problem with one exterior tensor fixed

For a fixed right tensor, equality of the common space and the glued
space for all left tensors is a linear feasibility problem. Look for a
projection onto the right constraint that preserves the kernel of the
middle tensor, including the right physical spectator. Orthogonality
is not required. The converse uses one left tensor built from bases of
the kernel and the quotient by the right constraint.

This criterion concerns equality of spaces alone. It need not control
the angle of their projections.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap

variable {L E R α γ a c W H : Type*} [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Acting in every row by the same operator preserves the subspace `K`. -/
def PreservesRows (K : Submodule ℂ (L → W)) (T : W →ₗ[ℂ] W) : Prop :=
  ∀ x ∈ K, T ∘ x ∈ K

/-- A possibly oblique projection onto `Y` that preserves the row constraints `K`.
These are linear conditions on `T`. -/
def SplitsRows (K : Submodule ℂ (L → W)) (Y : Submodule ℂ W) : Prop :=
  ∃ T : W →ₗ[ℂ] W, (∀ z, T z ∈ Y) ∧ (∀ z ∈ Y, T z = z) ∧ PreservesRows K T

/-- The middle kernel with an untouched physical spectator on the right. -/
def spectatorKernel (γ : Type*) (M : (L → E → R → ℂ) →ₗ[ℂ] H) :
    Submodule ℂ (L → E → R → γ → ℂ) where
  carrier := {x | ∀ q, M (fun l e r ↦ x l e r q) = 0}
  zero_mem' q := M.map_zero
  add_mem' {x y} hx hy q :=
    (M.map_add (fun l e r ↦ x l e r q) (fun l e r ↦ y l e r q)).trans
      (by rw [hx q, hy q, add_zero])
  smul_mem' z x hx q := (M.map_smul z (fun l e r ↦ x l e r q)).trans
    (by rw [hx q, smul_zero])

variable (M : (L → E → R → ℂ) →ₗ[ℂ] H) (C : c → R → γ → ℂ)

/-- Exact gluing, without a metric condition on the relative angle. -/
def Glues (A : a → α → L → ℂ) : Prop :=
  (both A C).map (contract M) =
    (left A).map (contract M) ⊓ (right C).map (contract M)

theorem contract_eq_iff {x y : Amplitude α L E R γ} :
    contract M x = contract M y ↔ ∀ p, x p - y p ∈ spectatorKernel γ M := by
  constructor
  · intro h p q
    change M (slice x (p, q) - slice y (p, q)) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun z ↦ z (p, q)) h
  · intro h
    ext ⟨p, q⟩
    exact sub_eq_zero.mp ((M.map_sub (slice x (p, q)) (slice y (p, q))).symm.trans (h p q))

/-- A common row action into the right space imposes both constraints. -/
lemma act_mem_both (A : a → α → L → ℂ)
    (T : (E → R → γ → ℂ) →ₗ[ℂ] (E → R → γ → ℂ))
    (hT : ∀ z, T z ∈ rightSpace C) {x : Amplitude α L E R γ} (hx : x ∈ left A) :
    (fun p ↦ T ∘ x p) ∈ both A C := by
  let g : Amplitude α L E R γ →ₗ[ℂ] Amplitude α L E R γ :=
    { toFun x p := T ∘ x p
      map_add' x y := by funext p l; exact T.map_add (x p l) (y p l)
      map_smul' z x := by funext p l; exact T.map_smul z (x p l) }
  suffices left A ≤ (both A C).comap g from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, z⟩, rfl⟩
  change (fun p l ↦ T (A i p l • z)) ∈ both A C
  simp only [map_smul]
  exact left_mul_mem_both A C i (hT z)

/-- A solution of the linear projection problem works for all left tensors. -/
theorem Glues.of_splitsRows [Finite α] [Finite L]
    (h : SplitsRows (spectatorKernel γ M) (rightSpace C)) (A : a → α → L → ℂ) :
    Glues M C A := by
  obtain ⟨T, hr, hf, hk⟩ := h
  refine le_antisymm (le_inf (Submodule.map_mono (both_le_left A C))
    (Submodule.map_mono (both_le_right A C))) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  refine ⟨_, act_mem_both C A T hr hx, Eq.trans ?_ he⟩
  rw [contract_eq_iff] at he ⊢
  intro p
  have ht := hk _ (he p)
  have hy' : T ∘ y p = y p := funext fun l ↦ hf _ ((mem_right_iff C).mp hy p l)
  have ht' : T ∘ (y p - x p) = y p - T ∘ x p := by
    exact (show T ∘ (y p - x p) = T ∘ y p - T ∘ x p from
      funext fun l ↦ T.map_sub _ _).trans (by rw [hy'])
  rw [ht'] at ht
  simpa only [neg_sub] using (spectatorKernel γ M).neg_mem ht

section Probe

variable [Finite L]

private lemma preserves_of_basis [FiniteDimensional ℂ W] (K : Submodule ℂ (L → W))
    (T : W →ₗ[ℂ] W) (h : ∀ i, T ∘ (finBasis ℂ K i).val ∈ K) : PreservesRows K T := by
  intro x hx
  let b := finBasis ℂ K
  let u : K := ⟨x, hx⟩
  let f : K →ₗ[ℂ] (L → W) :=
    { toFun v := T ∘ v.val
      map_add' v w := by funext l; exact T.map_add _ _
      map_smul' t v := by funext l; exact T.map_smul t _ }
  change f u ∈ K
  rw [← b.sum_repr u, map_sum]
  exact K.sum_mem fun i _ ↦ by rw [map_smul]; exact K.smul_mem _ (h i)

/-- Encode a stack of quotient maps as the columns of a left attachment. -/
def leftCoordinates [FiniteDimensional ℂ W] (Y : Submodule ℂ W)
    (q : α → L → W ⧸ Y) : Fin (finrank ℂ (W ⧸ Y)) → α → L → ℂ :=
  fun j p l ↦ (finBasis ℂ (W ⧸ Y)).coord j (q p l)

/-- A single left attachment. Its physical labels run over a basis of
`K` and its exposed labels run over coordinates of the quotient by `Y`. -/
def testLeft [FiniteDimensional ℂ W] (K : Submodule ℂ (L → W)) (Y : Submodule ℂ W) :
    Fin (finrank ℂ (W ⧸ Y)) → Fin (finrank ℂ K) → L → ℂ :=
  leftCoordinates Y fun p l ↦ Y.mkQ ((finBasis ℂ K p).val l)

variable [Finite E] [Finite R] [Finite γ]

omit [Finite L] in
/-- Applying a common linear lift produces an allowed left amplitude. -/
lemma lift_mem_leftCoordinates (Y : Submodule ℂ (E → R → γ → ℂ))
    (q : α → L → (E → R → γ → ℂ) ⧸ Y)
    (s : ((E → R → γ → ℂ) ⧸ Y) →ₗ[ℂ] (E → R → γ → ℂ)) :
    (fun p l ↦ s (q p l)) ∈ left (leftCoordinates Y q) := by
  let b := finBasis ℂ ((E → R → γ → ℂ) ⧸ Y)
  have h (j) : (fun p l ↦ leftCoordinates Y q j p l • s (b j)) ∈ left (leftCoordinates Y q) :=
    Submodule.subset_span ⟨(j, s (b j)), rfl⟩
  convert Submodule.sum_mem (left (leftCoordinates Y q)) (t := univ) (fun j _ ↦ h j) using 1
  funext p l
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, leftCoordinates, Basis.coord_apply, ← map_smul, ← map_sum]
  exact congrArg s (b.sum_repr _).symm

omit [Finite L] in
/-- Every joint amplitude for this attachment is a common map into the right space. -/
lemma form_of_both_leftCoordinates
    (q : α → L → (E → R → γ → ℂ) ⧸ rightSpace C)
    {z : Amplitude α L E R γ}
    (hz : z ∈ both (leftCoordinates (rightSpace C) q) C) :
    ∃ F : ((E → R → γ → ℂ) ⧸ rightSpace C) →ₗ[ℂ] (E → R → γ → ℂ),
      (∀ u, F u ∈ rightSpace C) ∧
      ∀ p l, F (q p l) = z p l := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨j, i, w⟩, rfl⟩ := hz
    let b := finBasis ℂ ((E → R → γ → ℂ) ⧸ rightSpace C)
    let u := fun e r q ↦ w e * C i r q
    have hu : u ∈ rightSpace C := Submodule.subset_span ⟨(i, w), rfl⟩
    exact ⟨(b.coord j).smulRight u, fun _ ↦ (rightSpace C).smul_mem _ hu, fun _ _ ↦ rfl⟩
  | zero =>
    exact ⟨0, fun _ ↦ (rightSpace C).zero_mem, fun _ _ ↦ rfl⟩
  | add z w _ _ hz hw =>
    obtain ⟨F, hr, hf⟩ := hz
    obtain ⟨G, hs, hg⟩ := hw
    refine ⟨F + G, fun u ↦ (rightSpace C).add_mem (hr u) (hs u), fun p l ↦ ?_⟩
    rw [LinearMap.add_apply, hf, hg]
    rfl
  | smul c z _ hz =>
    obtain ⟨F, hr, hf⟩ := hz
    refine ⟨c • F, fun u ↦ (rightSpace C).smul_mem c (hr u), fun p l ↦ ?_⟩
    rw [LinearMap.smul_apply, hf]
    rfl

/-- **One left tensor tests all left attachments.** For fixed `C`, the
probe glues exactly if and only if the linear projection problem has
a solution. This remains true for singular middle tensors. -/
theorem glues_testLeft_iff :
    Glues M C (testLeft (spectatorKernel γ M) (rightSpace C)) ↔
      SplitsRows (spectatorKernel γ M) (rightSpace C) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Glues.of_splitsRows M C h _⟩
  let B := spectatorKernel γ M
  let Y := rightSpace (E := E) C
  let b := finBasis ℂ B
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Y.mkQ
    (LinearMap.range_eq_top.mpr Y.mkQ_surjective)
  have hs' (u) : Y.mkQ (s u) = u := LinearMap.congr_fun hs u
  let q := fun p l ↦ Y.mkQ ((b p).val l)
  let x := fun p l ↦ s (q p l)
  let y := fun p ↦ x p - (b p).val
  have hy : y ∈ right C := by
    refine (mem_right_iff C).mpr fun p l ↦ ?_
    change s (Y.mkQ ((b p).val l)) - (b p).val l ∈ Y
    rw [← Submodule.Quotient.mk_eq_zero]
    change Y.mkQ _ = 0
    rw [map_sub, hs', sub_self]
  have he : contract M x = contract M y := by
    refine (contract_eq_iff M).mpr fun p ↦ ?_
    change x p - (x p - (b p).val) ∈ B
    rw [sub_sub_cancel]
    exact (b p).property
  have hz : contract M x ∈ (both (testLeft B Y) C).map (contract M) := by
    rw [show (both (testLeft B Y) C).map (contract M) = _ from h]
    exact ⟨Submodule.mem_map_of_mem (lift_mem_leftCoordinates Y q s), y, hy, he.symm⟩
  obtain ⟨z, hzb, hzx⟩ := hz
  obtain ⟨F, hf, hf'⟩ := form_of_both_leftCoordinates C q hzb
  let T := LinearMap.id - s.comp Y.mkQ + F.comp Y.mkQ
  refine ⟨T, fun u ↦ ?_, fun u hu ↦ ?_, preserves_of_basis B T fun p ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero]
    change Y.mkQ (u - s (Y.mkQ u) + F (Y.mkQ u)) = 0
    rw [map_add, map_sub, hs', sub_self, zero_add]
    exact (Submodule.Quotient.mk_eq_zero Y).mpr (hf _)
  · have hu' : Y.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hu
    change u - s (Y.mkQ u) + F (Y.mkQ u) = u
    rw [hu', map_zero, map_zero, sub_zero, add_zero]
  · have hzy := (contract_eq_iff M).mp (hzx.trans he) p
    have ht : T ∘ (b p).val = z p - y p := by
      funext l
      change (b p).val l - s (Y.mkQ ((b p).val l)) + F (Y.mkQ ((b p).val l)) =
        z p l - (s (Y.mkQ ((b p).val l)) - (b p).val l)
      rw [show F (Y.mkQ ((b p).val l)) = z p l from hf' p l]
      abel
    exact ht.symm ▸ hzy

/-- **One-sided exact gluing.** The left attachment may have arbitrary
finite physical dimension. The single probe depends only on the kernel
and the subspace specified by the right tensor. -/
theorem glues_all_iff_testLeft :
    (∀ k j : ℕ, ∀ A : Fin k → Fin j → L → ℂ, Glues M C A) ↔
      Glues M C (testLeft (spectatorKernel γ M) (rightSpace C)) :=
  ⟨fun h ↦ h _ _ _, fun h _ _ ↦ Glues.of_splitsRows M C ((glues_testLeft_iff M C).mp h)⟩

end Probe

/-- Trivial row constraints always split, by any choice of a section
of the quotient map. -/
theorem SplitsRows.bot (Y : Submodule ℂ W) :
    SplitsRows (⊥ : Submodule ℂ (L → W)) Y := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Y.mkQ
    (LinearMap.range_eq_top.mpr Y.mkQ_surjective)
  refine ⟨LinearMap.id - s.comp Y.mkQ, fun u ↦ ?_, fun u hu ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero]
    change Y.mkQ (u - s (Y.mkQ u)) = 0
    rw [map_sub, show Y.mkQ (s (Y.mkQ u)) = Y.mkQ u from LinearMap.congr_fun hs _, sub_self]
  · have hu' : Y.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hu
    change u - s (Y.mkQ u) = u
    rw [hu', map_zero, sub_zero]
  · rw [Submodule.mem_bot] at hx ⊢
    exact funext fun l ↦ by rw [hx]; exact map_zero _

/-- An injective middle tensor gives no kernel constraint. -/
theorem splitsRows_of_injective (hM : Function.Injective M) :
    SplitsRows (spectatorKernel γ M) (rightSpace C) := by
  have h : spectatorKernel γ M = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    funext l e r q
    have he : (fun i j k ↦ x i j k q) = 0 := hM ((hx q).trans M.map_zero.symm)
    exact congrFun (congrFun (congrFun he l) e) r
  rw [h]
  exact SplitsRows.bot _

/-- If just the middle tensor is injective, both outer tensors can be arbitrary. -/
theorem Glues.of_injective [Finite α] [Finite L] (hM : Function.Injective M)
    (A : a → α → L → ℂ) : Glues M C A :=
  Glues.of_splitsRows M C (splitsRows_of_injective M C hM) A

/-- A relative factorization with error strictly below one automatically
solves the projection problem, for any choice of the right tensor. -/
theorem HasFactorization.splitsRows [Fintype L] [Fintype E] [Fintype R]
    [Finite γ] [FiniteDimensional ℂ H] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : HasFactorization M ε) : SplitsRows (spectatorKernel γ M) (rightSpace C) := by
  let := Fintype.ofFinite γ
  obtain ⟨S, T, B, h⟩ := hf
  exact (glues_testLeft_iff M C).mp
    (h.overlap hε hε1 (testLeft (spectatorKernel γ M) (rightSpace C)) C).1

end TNLean.PEPS.Overlap
