/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.Wielandt.Shitov.OrbitQuotient
import TNLean.Wielandt.Shitov.PrefixSpans

/-!
# Padding and assembling the shortened families

Once a left multiplier generates its whole space of left multiples at one
suffix length, it does so at all larger lengths. The earlier column
spaces form a filtration, so it suffices to produce the shortened
families separately in the corresponding quotients.
-/

namespace Wielandt

variable {F V W ι : Type*} [Field F] [LinearOrder ι] [WellFoundedLT ι]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable {A : ι → Module.End F V}

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- A spanning family of left multiples can be padded by any number of letters. -/
theorem map_pow_add_eq_range (P : V →ₗ[F] W) (S : Submodule F (Module.End F V))
    {N e : ℕ} (hN : 0 < N) (hfull : S ^ N = ⊤)
    (hspan : (S ^ e).map (postcomp V P) = LinearMap.range (postcomp V P)) (x : ℕ) :
    (S ^ (e + x)).map (postcomp V P) = LinearMap.range (postcomp V P) := by
  apply le_antisymm LinearMap.map_le_range
  have htop : (⊤ : Submodule F (Module.End F V)) * S ^ x = ⊤ := by
    nth_rw 1 [← hfull]
    rw [← pow_add]
    exact submodule_pow_eq_top_of_le hN hfull (Nat.le_add_right _ _)
  rintro _ ⟨f, rfl⟩
  have hf : f ∈ (⊤ : Submodule F (Module.End F V)) * S ^ x := htop.symm ▸ Submodule.mem_top
  let T := (S ^ (e + x)).map (postcomp V P)
  change postcomp V P f ∈ T
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a _ b hb
    obtain ⟨a', ha', heq⟩ := hspan.symm ▸ LinearMap.mem_range_self (postcomp V P) a
    have hmem : a' * b ∈ S ^ (e + x) := by
      rw [pow_add]
      exact Submodule.mul_mem_mul ha' hb
    refine ⟨a' * b, hmem, ?_⟩
    exact congrArg (fun g : V →ₗ[F] W => g.comp b) heq
  · intro a b ha hb
    rw [map_add]
    exact T.add_mem ha hb

variable [Module.Finite F V]

omit [WellFoundedLT ι] [Module.Finite F V] in
/-- Quotienting by the earlier column spaces annihilates each earlier head. -/
theorem earlierColumns_mkQ_comp_eval_eq_zero {u v : List ι}
    (hlen : v.length = u.length) (hlt : v < u) :
    (earlierColumns A u).mkQ.comp (wordEval A v) = 0 := by
  ext x
  change (earlierColumns A u).mkQ (wordEval A v x) = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  let T := {w : List ι // w.length = u.length ∧ w < u}
  change wordEval A v x ∈ ⨆ w : T, LinearMap.range (wordEval A w.1)
  exact Submodule.mem_iSup_of_mem (p := fun w : T => LinearMap.range (wordEval A w.1))
    ⟨v, hlen, hlt⟩ ⟨x, rfl⟩

/-- Full spanning in the successive column quotients implies full spanning
in the original algebra. -/
theorem pow_eq_top_of_spanning_head_quotients {h k N : ℕ}
    (hN : 0 < N) (hfull : Submodule.span F (Set.range A) ^ N = ⊤)
    (hspans : ∀ w : List ι, w.length = h → IsPersistentPrefix A w →
      LinearMap.range (postcomp V ((earlierColumns A w).mkQ.comp (wordEval A w))) ≤
        (Submodule.span F (Set.range A) ^ k).map (postcomp V (earlierColumns A w).mkQ)) :
    Submodule.span F (Set.range A) ^ k = ⊤ := by
  let S := Submodule.span F (Set.range A)
  have hW : ∀ w : List ι, w.length = h → LinearMap.range (postcomp V (wordEval A w)) ≤ S ^ k := by
    intro w
    induction w using (List.Shortlex.wf (r := (· < · : ι → ι → Prop)) wellFounded_lt).induction with
    | h w ih =>
      intro hw
      let C := earlierColumns A w
      have hprevious {f : Module.End F V} (hf : LinearMap.range f ≤ C) : f ∈ S ^ k := by
        let T := {v : List ι // v.length = w.length ∧ v < w}
        have hmem := (mem_iSup_range_postcomp_iff (fun v : T => wordEval A v.1) f).mpr hf
        have hle : (⨆ v : T, LinearMap.range (postcomp V (wordEval A v.1))) ≤ S ^ k :=
          iSup_le fun v => ih v.1 (List.Shortlex.of_lex v.2.1 v.2.2) (v.2.1.trans hw)
        exact hle hmem
      rintro _ ⟨g, rfl⟩
      let f : Module.End F V := (wordEval A w).comp g
      change f ∈ S ^ k
      by_cases hp : IsPersistentPrefix A w
      · have hq : C.mkQ.comp f ∈ LinearMap.range (postcomp V (C.mkQ.comp (wordEval A w))) :=
          ⟨g, by ext x; rfl⟩
        obtain ⟨a, ha, haq⟩ := hspans w hw hp hq
        have hres : LinearMap.range (f - a) ≤ C := by
          rintro _ ⟨x, rfl⟩
          change (f - a) x ∈ C
          rw [← Submodule.ker_mkQ C, LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
          exact sub_eq_zero.mpr (LinearMap.congr_fun haq x).symm
        have hh := (S ^ k).add_mem (hprevious hres) ha
        rwa [sub_add_cancel] at hh
      · apply hprevious
        exact (LinearMap.range_comp_le_range g (wordEval A w)).trans (not_not.mp hp)
  have hh : S ^ (N + h) = ⊤ :=
    submodule_pow_eq_top_of_le hN hfull (Nat.le_add_right N h)
  apply top_unique
  rw [← hh, ← span_evalWords_eq_pow]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  have hlen : (v.take h).length = h := by
    change v.length = N + h at hv
    rw [List.length_take, Nat.min_eq_left (by omega)]
  nth_rw 1 [← List.take_append_drop h v]
  exact hW (v.take h) hlen ⟨wordEval A (v.drop h), by
    change (wordEval A (v.take h)).comp (wordEval A (v.drop h)) =
      wordEval A (v.take h ++ v.drop h)
    simp only [wordEval, List.map_append, List.prod_append, Module.End.mul_eq_comp]⟩

end Wielandt
