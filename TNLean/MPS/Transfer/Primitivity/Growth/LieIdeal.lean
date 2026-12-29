/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Normalizer
public import Mathlib.LinearAlgebra.Trace
import TNLean.MPS.Transfer.Primitivity.Growth.Columns
import TNLean.MPS.Transfer.Primitivity.Growth.Centralizer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A normal Lie ideal contains all traceless operators

The proof is elementary. An irreducible space invariant under every
commutator acts transitively on each nonzero vector. Double commutators
then isolate the traceless rank-one operators, and these span the kernel
of the trace.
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

omit [Module.Finite F V] in
/-- In the absence of a common invariant line, a Lie ideal acts
transitively on every nonzero vector. -/
theorem transitive_of_lieNormalizer_eq_top (hd : 2 ≤ finrank F V) (he : T ^ N = ⊤)
    (hl : lieNormalizer T = ⊤) {x : V} (hx : x ≠ 0) (y : V) :
    ∃ A ∈ T, A x = y := by
  let U := Submodule.span F {x}
  have hu : finrank F U = 1 := finrank_span_singleton hx
  obtain ⟨A, ha, hn⟩ : ∃ A ∈ T, A x ∉ U := by
    by_contra! h
    have ht : U = ⊤ := by
      refine eq_top_of_invariant he (fun h ↦ by rw [h, finrank_bot] at hu; omega) ?_
      intro A ha z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [map_smul]
      exact U.smul_mem c (h A ha)
    rw [ht, finrank_top] at hu
    omega
  obtain ⟨B, hb, hby⟩ := separate_vector U hn y
  have hm : B ∈ lieNormalizer T := hl.symm ▸ Submodule.mem_top
  refine ⟨_, hm A ha, ?_⟩
  change B (A x) - A (B x) = y
  rw [hby, hb x (Submodule.mem_span_singleton_self x), map_zero, sub_zero]

omit [Module.Finite F V] in
/-- Every traceless rank-one operator belongs to a normal Lie ideal. -/
theorem smulRight_mem_of_lieNormalizer_eq_top [CharZero F] (hd : 2 ≤ finrank F V)
    (he : T ^ N = ⊤) (hl : lieNormalizer T = ⊤) (x : V) (f : Dual F V) (hf : f x = 0) :
    f.smulRight x ∈ T := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hz : f = 0
  · simp [hz]
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! h
    exact hz (LinearMap.ext h)
  obtain ⟨A, ha, hA⟩ := transitive_of_lieNormalizer_eq_top hd he hl hx y
  let R := f.smulRight x
  have hr : R ∈ lieNormalizer T := hl.symm ▸ Submodule.mem_top
  have hh := hr _ (hr A ha)
  have h0 : R * R = 0 := LinearMap.ext fun v ↦ by simp [R, hf]
  have h1 : R * A * R = f y • R := by
    apply LinearMap.ext
    intro v
    change f (A (f v • x)) • x = f y • f v • x
    rw [map_smul, hA, map_smul, smul_eq_mul, mul_smul, smul_comm]
  rw [mul_sub, sub_mul, ← mul_assoc R R, mul_assoc A R R, ← mul_assoc R A, h0, zero_mul,
    mul_zero, h1, zero_sub, sub_zero, ← neg_add', ← two_smul F, neg_mem_iff,
    T.smul_mem_iff (two_ne_zero : (2 : F) ≠ 0), T.smul_mem_iff hy] at hh
  exact hh

omit [Module.Finite F V] in
private theorem rank_one_mod_trace [CharZero F] (hd : 2 ≤ finrank F V) (he : T ^ N = ⊤)
    (hl : lieNormalizer T = ⊤) {v : V} {g : Dual F V} (hg : g v = 1)
    (x : V) (f : Dual F V) :
    f.smulRight x - f x • g.smulRight v ∈ T := by
  have hline : f.smulRight v - f v • g.smulRight v ∈ T := by
    have hh := smulRight_mem_of_lieNormalizer_eq_top hd he hl v (f - f v • g)
      (by simp [hg])
    convert hh using 1
    ext z
    simp [sub_smul, mul_smul]
  let u := x - g x • v
  have hu := smulRight_mem_of_lieNormalizer_eq_top hd he hl u g (by simp [u, hg])
  have hr : f.smulRight v ∈ lieNormalizer T := hl.symm ▸ Submodule.mem_top
  have hh := T.neg_mem (hr _ hu)
  have hshift : f.smulRight u - f u • g.smulRight v ∈ T := by
    convert hh using 1
    ext z
    simp [hg, smul_comm (g z) (f u)]
  convert T.add_mem hshift (T.smul_mem (g x) hline) using 1
  ext z
  simp only [u, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smulRight_apply, map_sub, map_smul, smul_sub, sub_smul, smul_eq_mul, mul_smul]
  rw [smul_comm (f z) (g x)]
  abel

/-- A space with a full power that is invariant under all commutators
contains the whole kernel of the trace. -/
theorem trace_ker_le_of_lieNormalizer_eq_top [CharZero F] (hd : 2 ≤ finrank F V)
    (he : T ^ N = ⊤) (hl : lieNormalizer T = ⊤) : ker (trace F V) ≤ T := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one F hv
  let b := finBasis F V
  intro X hx
  let Y (i : Fin (finrank F V)) := ((b.coord i).comp X).smulRight (b i)
  have hs : ∑ i, Y i = X := by
    apply LinearMap.ext
    intro z
    simpa only [Y, LinearMap.sum_apply, smulRight_apply, comp_apply, Basis.coord_apply] using
      b.sum_repr (X z)
  have ht : ∑ i, (Y i - trace F V (Y i) • g.smulRight v) ∈ T := by
    apply T.sum_mem
    intro i _
    rw [show Y i = _ from rfl, trace_smulRight]
    exact rank_one_mod_trace hd he hl hg _ _
  rwa [Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum, hs, mem_ker.mp hx,
    zero_smul, sub_zero] at ht

end MPSTensor.WordGrowth
