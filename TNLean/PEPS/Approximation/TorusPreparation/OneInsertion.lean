/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.PartialTrace
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Performing one insertion by a unitary on its own sites

The trace-preserving identity gives exact equality of all exterior
tests, including spectator tests. Uhlmann's theorem at zero error
then supplies a unitary on the shoulder, gap and partner of the gap.
The normalization compensates for the maximally mixed gap input.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

/-- Square root of the Hilbert space dimension of a region. -/
noncomputable def factor (q : ℕ) (B : Finset V) : ℂ :=
  ↑(√(Fintype.card (RegionConfig (Qudits V q) B) : ℝ))

omit [Fintype V] in
theorem factor_sq : (starRingEnd ℂ) (factor q B) * factor q B =
    Fintype.card (RegionConfig (Qudits V q) B) := by
  rw [factor, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast]

variable {K : Matrix (RegionConfig (Qudits V q) (S ∪ B))
    (RegionConfig (Qudits V q) (S ∪ B)) ℂ} {h : Disjoint S B}

theorem BellOn.exterior (hp : BellOn f g B x)
    (hfg : Disjoint ((S ∪ B).map f) (B.map g)) (hk : IsInsertion h K)
    {O : Matrix (W → Fin q) (W → Fin q) ℂ}
    (ho : O ∈ supportedOperators (Qudits W q) ((S ∪ B).map f ∪ B.map g)ᶜ) :
    let y := factor q B • toEuclideanLin (placeAlong (X := Qudits W q) f (place (S ∪ B) K)) x
    ⟪y, toEuclideanLin O y⟫_ℂ = ⟪x, toEuclideanLin O x⟫_ℂ := by
  intro y
  have hf : Disjoint ((S ∪ B).map f) ((S ∪ B).map f ∪ B.map g)ᶜ :=
    disjoint_compl_right.mono_left Finset.subset_union_left
  have hg : Disjoint (B.map g) ((S ∪ B).map f ∪ B.map g)ᶜ :=
    disjoint_compl_right.mono_left Finset.subset_union_right
  have ht := hp.restrict h hfg ho
    (hf.mono_left (Finset.map_subset_map.mpr Finset.subset_union_right)) hg (Kᴴ * K)
  rw [show restrictLeft h (Kᴴ * K) = 1 from hk, place_one, placeAlong_one, one_mul] at ht
  have hs := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
    (place_mem_supportedOperators K)
  have hc := commute_of_mem_supportedOperators_of_disjoint ho hs hf.symm
  unfold y
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, factor_sq,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_apply O, hc.eq, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    ← placeAlong_conjTranspose, ← place_conjTranspose, ← placeAlong_mul, ← place_mul, ht]

theorem BellOn.unitary (hp : BellOn f g B x)
    (hfg : Disjoint ((S ∪ B).map f) (B.map g)) (hk : IsInsertion h K) :
    ∃ U ∈ unitaryGroup (W → Fin q) ℂ,
      U ∈ supportedOperators (Qudits W q) ((S ∪ B).map f ∪ B.map g) ∧
      toEuclideanLin U x =
        factor q B • toEuclideanLin (placeAlong (X := Qudits W q) f (place (S ∪ B) K)) x := by
  let y := factor q B • toEuclideanLin (placeAlong (X := Qudits W q) f (place (S ∪ B) K)) x
  let D := (S ∪ B).map f ∪ B.map g
  have he : ∀ O ∈ supportedOperators (Qudits W q) Dᶜ, ‖O‖ ≤ 1 →
      ‖⟪x, toEuclideanLin O x⟫_ℂ - ⟪y, toEuclideanLin O y⟫_ℂ‖ ≤ 0 := by
    intro O ho _
    rw [show ⟪y, toEuclideanLin O y⟫_ℂ = _ from hp.exterior hfg hk ho, sub_self, norm_zero]
  obtain ⟨U, hu, hs, hd⟩ := exists_supported_unitary_norm_sub_sq_le he
  rw [compl_compl] at hs
  exact ⟨U, hu, hs, sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))))⟩

end TNLean.PEPS.TorusPreparation
