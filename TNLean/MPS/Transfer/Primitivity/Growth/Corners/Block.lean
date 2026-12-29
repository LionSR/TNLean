/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Closure
import TNLean.MPS.Transfer.Primitivity.Growth.LieGeneration
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.TracePowers
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Full off-diagonal blocks give a rank-one projection

Fix a line in the second block. Factoring a rank-one operator
in the first block through that line shows that it belongs to
the Lie normalizer modulo a fixed rank-one projection. Sum over
a resolution of the first block. Its trace is nonzero, so the
rank-one projection itself belongs to the normalizer.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

namespace Split

variable (s : Split (lieNormalizer T))

omit [Module.Finite F V] in
private theorem line :
    ∃ (v : V) (f : Dual F V), s.p 1 v = v ∧ f.comp (s.p 1) = f ∧ f v = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, s.p 1 v ≠ 0 := by
    by_contra! h
    exact s.ne 1 (LinearMap.ext h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hv
  have hh : s.p 1 (s.p 1 v) = s.p 1 v := by rw [← mul_apply_eq_comp, s.idem]
  refine ⟨_, f.comp (s.p 1), hh, ?_, by rw [comp_apply, hh, hf]⟩
  exact LinearMap.ext fun z ↦ congrArg f (LinearMap.congr_fun (s.idem 1) z)

private theorem through_line (ht : s.algebra.toSubmodule = ⊤)
    {v : V} {f : Dual F V} (hv : s.p 1 v = v) (hf : f.comp (s.p 1) = f) (h1 : f v = 1)
    (w : V) (g : Dual F V) :
    (g.comp (s.p 0)).smulRight (s.p 0 w) -
      trace F V ((g.comp (s.p 0)).smulRight (s.p 0 w)) • f.smulRight v ∈ lieNormalizer T := by
  have hm (X : End F V) : X ∈ s.algebra :=
    (show X ∈ s.algebra.toSubmodule from ht.symm ▸ Submodule.mem_top)
  have ha := s.off_diagonal (hm (f.smulRight w)) (show (0 : Fin 3) ≠ 1 by decide)
  have hb := s.off_diagonal (hm (g.smulRight v)) (show (1 : Fin 3) ≠ 0 by decide)
  convert commutator_mem_lieNormalizer ha hb using 1
  apply LinearMap.ext
  intro z
  have hc (u : V) : f (s.p 1 u) = f u := LinearMap.congr_fun hf u
  simp only [trace_smulRight, LinearMap.sub_apply, LinearMap.smul_apply, smulRight_apply,
    comp_apply, mul_apply_eq_comp, map_smul, hv, hc, h1, one_smul]
  rw [smul_comm]

private theorem trace_nonzero [CharZero F] : trace F V (s.p 0) ≠ 0 := by
  intro h
  have hh (n : ℕ) (hn : 0 < n) : s.p 0 ^ n = s.p 0 := by
    induction n, hn using Nat.le_induction with
    | base => rw [pow_one]
    | succ n _ ih => rw [pow_succ, ih, s.idem]
  obtain ⟨n, hn⟩ := Regular.nilpotent_of_traces (X := s.p 0)
    (fun i hi ↦ by rw [hh i hi, h])
  exact s.ne 0 (by rw [← hh (n + 1) (Nat.succ_pos _), pow_succ, hn, zero_mul])

/-- A full three-block algebra forces a full Lie normalizer. -/
theorem lie_full [CharZero F] (he : lieNormalizer T ^ N = ⊤)
    (ht : s.algebra.toSubmodule = ⊤) : lieNormalizer T = ⊤ := by
  obtain ⟨v, f, hv, hf, h1⟩ := s.line
  let Q := f.smulRight v
  let b := finBasis F V
  let Z (i : Fin (finrank F V)) := ((b.coord i).comp (s.p 0)).smulRight (s.p 0 (b i))
  have hs : ∑ i, Z i = s.p 0 := by
    apply LinearMap.ext
    intro w
    have hh := congrArg (s.p 0) (b.sum_repr (s.p 0 w))
    rw [map_sum, ← mul_apply_eq_comp, s.idem] at hh
    simpa only [Z, LinearMap.sum_apply, smulRight_apply, comp_apply, Basis.coord_apply,
      map_smul] using hh
  have hh : ∑ i, (Z i - trace F V (Z i) • Q) ∈ lieNormalizer T :=
    Submodule.sum_mem _ fun i _ ↦ s.through_line ht hv hf h1 (b i) (b.coord i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum, hs,
    (lieNormalizer T).sub_mem_iff_right (s.mem 0), (lieNormalizer T).smul_mem_iff
      s.trace_nonzero] at hh
  apply lieNormalizer_eq_top_of_idempotent hh _ _ he
  · exact LinearMap.ext fun x ↦ by simp [Q, h1]
  have hr : range Q = Submodule.span F {v} := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨f u, rfl⟩
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v, by simp [Q, h1]⟩
  rw [hr, finrank_span_singleton (show v ≠ 0 from fun h ↦ by simp [h] at h1)]

end Split

end MPSTensor.WordGrowth.Corners
