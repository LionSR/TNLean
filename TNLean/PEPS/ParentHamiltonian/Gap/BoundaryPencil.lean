/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryAveraging
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryKernel
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Realizing the averaging graphs by right PEPS tensors

A right attachment with spectator `γ` can give exactly the subspaces
of `γ` copies of the virtual row space invariant under every change
of the exposed leg. We construct a family whose images after removing
the dead rows are the graphs in `Robust.hasAverage_of_graph`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {E R γ c V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Action on just the exposed boundary, with the right leg free. -/
def exposeLeg (R : Type*) (a : End ℂ (E → ℂ)) : End ℂ (E → R → ℂ) where
  toFun x e r := a (fun i ↦ x i r) e
  map_add' x y := by
    funext e r
    exact congrFun (a.map_add (fun i ↦ x i r) (fun i ↦ y i r)) e
  map_smul' z x := by
    funext e r
    exact congrFun (a.map_smul z (fun i ↦ x i r)) e

/-- Regroup the right amplitudes by the physical spectator. -/
def regroup (γ E R : Type*) : (E → R → γ → ℂ) ≃ₗ[ℂ] (γ → E → R → ℂ) where
  toFun x j e r := x e r j
  invFun y e r j := y j e r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A right attachment before quotienting out invisible rows. -/
def rawRight (E : Type*) (A : c → R → γ → ℂ) : Submodule ℂ (γ → E → R → ℂ) :=
  (rightSpace A).map (regroup γ E R).toLinearMap

/-- Stability under every common change of the exposed virtual leg. -/
def Stable (Y : Submodule ℂ (γ → E → R → ℂ)) : Prop :=
  ∀ a : End ℂ (E → ℂ), ∀ x ∈ Y, exposeLeg R a ∘ x ∈ Y

private lemma raw_mem (A : c → R → γ → ℂ) (i : c) (f : E → ℂ) :
    (fun j e r ↦ f e * A i r j) ∈ rawRight E A :=
  Submodule.mem_map_of_mem (Submodule.subset_span ⟨(i, f), rfl⟩)

private lemma raw_le (A : c → R → γ → ℂ) (Y : Submodule ℂ (γ → E → R → ℂ))
    (h : ∀ i (f : E → ℂ), (fun j e r ↦ f e * A i r j) ∈ Y) :
    rawRight E A ≤ Y := by
  refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨i, f⟩, rfl⟩
  exact h i f

theorem rawRight_stable (E : Type*) (A : c → R → γ → ℂ) : Stable (rawRight E A) := by
  intro a
  suffices rawRight E A ≤ (rawRight E A).comap ((exposeLeg R a).compLeft γ) from
    fun _ hx ↦ this hx
  refine raw_le A _ fun i f ↦ ?_
  have he : exposeLeg R a ∘ (fun j e r ↦ f e * A i r j) =
      fun j e r ↦ a f e * A i r j := by
    funext j e r
    change a (fun k ↦ f k * A i r j) e = _
    simp only [mul_comm _ (A i r j)]
    exact congrFun (a.map_smul (A i r j) f) _
  exact (show exposeLeg R a ∘ (fun j e r ↦ f e * A i r j) ∈ rawRight E A by
    rw [he]
    exact raw_mem A i _)

private def external (Y : Submodule ℂ (γ → E → R → ℂ)) : Submodule ℂ (R → γ → ℂ) where
  carrier := {z | ∀ f : E → ℂ, (fun j e r ↦ f e * z r j) ∈ Y}
  zero_mem' f := by simp only [Pi.zero_apply, mul_zero]; exact Y.zero_mem
  add_mem' {x y} hx hy f := by simpa [mul_add, Pi.add_def] using Y.add_mem (hx f) (hy f)
  smul_mem' z x hx f := by
    simpa [Pi.smul_def, mul_left_comm] using Y.smul_mem z (hx f)

/-- Every stable space is realized by a tensor with finitely many external labels. -/
theorem Stable.realize [Finite E] [Finite R] [Finite γ]
    {Y : Submodule ℂ (γ → E → R → ℂ)} (h : Stable Y) :
    ∃ (k : ℕ) (A : Fin k → R → γ → ℂ), k ≤ finrank ℂ (R → γ → ℂ) ∧
      rawRight E A = Y := by
  classical
  let := Fintype.ofFinite E
  let b := finBasis ℂ (external Y)
  let A := fun i ↦ (b i).val
  refine ⟨_, A, (external Y).finrank_le, le_antisymm (raw_le A _ fun i ↦ (b i).property)
    fun x hx ↦ ?_⟩
  have hrow (i : E) : (fun r j ↦ x j i r) ∈ external Y := fun f ↦ by
    have he := h ((LinearMap.proj i).smulRight f) x hx
    simpa only [exposeLeg, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using he
  let w (i : E) : external Y := ⟨_, hrow i⟩
  let F (i : E) : external Y →ₗ[ℂ] (γ → E → R → ℂ) :=
    { toFun y := fun j e r ↦ (Pi.single i 1 : E → ℂ) e * y.val r j
      map_add' u v := by funext j e r; exact mul_add _ _ _
      map_smul' c u := by funext j e r; exact mul_left_comm _ _ _ }
  have hmem (i) : F i (w i) ∈ rawRight E A := by
    rw [← b.sum_repr (w i), map_sum]
    refine (rawRight E A).sum_mem fun k _ ↦ ?_
    rw [map_smul]
    exact (rawRight E A).smul_mem _ (raw_mem A k (Pi.single i 1))
  have hs : ∑ i, F i (w i) = x := by
    funext j e r
    simp [Finset.sum_apply, F, w, Pi.single_apply, ite_mul]
  rw [← hs]
  exact (rawRight E A).sum_mem fun i _ ↦ hmem i

section Algebra

variable (π : (E → R → ℂ) →ₗ[ℂ] V)

/-- The algebra acting on the effective rows by changes on the exposed leg. -/
def pencil : Subalgebra ℂ (End ℂ V) where
  carrier := {c | ∃ a : End ℂ (E → ℂ), ∀ x, c (π x) = π (exposeLeg R a x)}
  mul_mem' := by
    rintro c d ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun x ↦ ?_⟩
    rw [mul_apply_eq_comp, hb, ha]
    rfl
  add_mem' := by
    rintro c d ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun x ↦ ?_⟩
    rw [LinearMap.add_apply, ha, hb, ← map_add]
    rfl
  algebraMap_mem' z := by
    refine ⟨z • LinearMap.id, fun x ↦ ?_⟩
    change z • π x = π (z • x)
    rw [map_smul]

/-- Apply an exposed operator after a lift and take effective rows. -/
def afterLift {U : Type*} [AddCommGroup U] [Module ℂ U] (f : U →ₗ[ℂ] (E → R → ℂ)) :
    End ℂ (E → ℂ) →ₗ[ℂ] U →ₗ[ℂ] V where
  toFun a := π.comp ((exposeLeg R a).comp f)
  map_add' a b := by
    ext1 u
    change π (exposeLeg R a (f u) + exposeLeg R b (f u)) = π _ + π _
    rw [map_add]
    rfl
  map_smul' z a := by
    ext1 u
    change π (z • exposeLeg R a (f u)) = z • π _
    rw [map_smul]
    rfl

variable (σ : V →ₗ[ℂ] (E → R → ℂ)) (hσ : ∀ v, π (σ v) = v)

include hσ in
/-- Changes on the exposed leg descend precisely when they preserve the dead rows. -/
theorem mem_pencil (c : End ℂ V) :
    c ∈ pencil π ↔ ∃ a, afterLift π (LinearMap.ker π).subtype a = 0 ∧ afterLift π σ a = c := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · ext1 x
      change π (exposeLeg R a x.val) = 0
      rw [← ha, LinearMap.mem_ker.mp x.property, map_zero]
    · ext1 v
      change π (exposeLeg R a (σ v)) = c v
      rw [← ha, hσ]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, fun x ↦ ?_⟩
    have hz : σ (π x) - x ∈ π.ker := by rw [LinearMap.mem_ker, map_sub, hσ, sub_self]
    have he : π (exposeLeg R a (σ (π x) - x)) = 0 := LinearMap.congr_fun ha ⟨_, hz⟩
    rw [map_sub, map_sub, sub_eq_zero] at he
    exact he

/-- The effective space of a right tensor. -/
def effective (A : c → R → γ → ℂ) : Submodule ℂ (γ → V) :=
  (rawRight E A).map (π.compLeft γ)

/-- Every effective right space is invariant under the pencil algebra. -/
theorem effective_invariant (A : c → R → γ → ℂ) {b : End ℂ V} (hb : b ∈ pencil π)
    {y : γ → V} (hy : y ∈ effective π A) : b ∘ y ∈ effective π A := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨_, rawRight_stable E A a x hx, funext fun i ↦ (ha (x i)).symm⟩

end Algebra

section Silent

private lemma rectangular_dual {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (f : Dual ℂ (U →ₗ[ℂ] V)) :
    ∃ z : V →ₗ[ℂ] U, ∀ X, LinearMap.trace ℂ V (X.comp z) = f X := by
  let T : (V →ₗ[ℂ] U) →ₗ[ℂ] Dual ℂ (U →ₗ[ℂ] V) :=
    { toFun x :=
        { toFun X := LinearMap.trace ℂ V (X.comp x)
          map_add' X Y := by rw [LinearMap.add_comp, map_add]
          map_smul' c X := by rw [LinearMap.smul_comp, map_smul]; rfl }
      map_add' x y := by
        ext X
        change LinearMap.trace ℂ V (X.comp (x + y)) = _ + _
        rw [LinearMap.comp_add, map_add]
        rfl
      map_smul' c x := by
        ext X
        change LinearMap.trace ℂ V (X.comp (c • x)) = c • _
        rw [LinearMap.comp_smul, map_smul]
        rfl }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [Submodule.mem_bot]
    ext1 v
    refine (forall_dual_apply_eq_zero_iff ℂ _).mp fun p ↦ ?_
    have he : LinearMap.trace ℂ V ((p.comp x).smulRight v) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (p.smulRight v)
    rw [LinearMap.trace_smulRight] at he
    exact he
  have he : finrank ℂ (V →ₗ[ℂ] U) = finrank ℂ (Dual ℂ (U →ₗ[ℂ] V)) := by
    rw [Subspace.dual_finrank_eq, finrank_linearMap, finrank_linearMap, mul_comm]
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi f
  exact ⟨x, fun X ↦ LinearMap.congr_fun hx X⟩

variable (π : (E → R → ℂ) →ₗ[ℂ] V)

private def silent : Submodule ℂ (V →ₗ[ℂ] (E → R → ℂ)) where
  carrier := {z | ∀ a, LinearMap.trace ℂ V (afterLift π z a) = 0}
  zero_mem' a := by
    change LinearMap.trace ℂ V (π.comp ((exposeLeg R a).comp 0)) = 0
    simp
  add_mem' {z y} hz hy a := by
    have he : afterLift π (z + y) a = afterLift π z a + afterLift π y a := by
      change π.comp ((exposeLeg R a).comp (z + y)) = _
      rw [LinearMap.comp_add, LinearMap.comp_add]
      rfl
    rw [he, map_add, hz a, hy a, add_zero]
  smul_mem' c z hz a := by
    have he : afterLift π (c • z) a = c • afterLift π z a := by
      change π.comp ((exposeLeg R a).comp (c • z)) = _
      rw [LinearMap.comp_smul, LinearMap.comp_smul]
      rfl
    rw [he, map_smul, hz a, smul_zero]

private lemma silent_closed (a : End ℂ (E → ℂ)) {z} (hz : z ∈ silent π) :
    (exposeLeg R a).comp z ∈ silent π :=
  fun b ↦ hz (b * a)

private lemma silent_mem {z} (hz : z ∈ silent π) :
    π.comp z ∈ polar (pencil π).toSubmodule := by
  intro b hb
  obtain ⟨a, ha⟩ := hb
  rw [LinearMap.trace_mul_comm]
  have he : b * π.comp z = afterLift π z a := LinearMap.ext fun v ↦ ha (z v)
  rw [he]
  exact hz a

variable (σ : V →ₗ[ℂ] (E → R → ℂ)) (hσ : ∀ v, π (σ v) = v)

include hσ in
private lemma silent_surjective [Finite E] [Finite R] [FiniteDimensional ℂ V]
    {d} (hd : d ∈ polar (pencil π).toSubmodule) :
    ∃ z ∈ silent π, π.comp z = d := by
  let g := afterLift π π.ker.subtype
  let r := afterLift π σ
  obtain ⟨p, hp⟩ := factor_dual g ((tracePair d).comp r) (fun a ha ↦
    hd _ ((mem_pencil π σ hσ (r a)).mpr ⟨a, ha, rfl⟩))
  obtain ⟨b, hb⟩ := rectangular_dual p
  let z := σ.comp d - π.ker.subtype.comp b
  refine ⟨z, fun a ↦ ?_, ?_⟩
  · have he : afterLift π z a = (r a) * d - (g a).comp b := by
      ext1 v
      change π (exposeLeg R a (σ (d v) - (b v).val)) = _
      rw [map_sub, map_sub]
      rfl
    rw [he, map_sub, hb, hp, LinearMap.trace_mul_comm, sub_eq_zero]
    rfl
  · ext1 v
    change π (σ (d v) - (b v).val) = d v
    rw [map_sub, hσ, LinearMap.mem_ker.mp (b v).property, sub_zero]

end Silent

section Graph

/-- Read the three maps as a list of columns in an arbitrary basis. -/
def pack {N : Type*} [AddCommGroup N] [Module ℂ N] (b : Basis γ ℂ (V × V × N)) :
    ProbeSpace V (N →ₗ[ℂ] V) ≃ₗ[ℂ] (γ → V) :=
  ((LinearEquiv.refl ℂ (End ℂ V)).prodCongr (LinearMap.coprodEquiv ℂ)).trans
    ((LinearMap.coprodEquiv ℂ).trans (b.constr ℂ).symm)

theorem pack_apply {N : Type*} [AddCommGroup N] [Module ℂ N]
    (b : Basis γ ℂ (V × V × N)) (z : ProbeSpace V (N →ₗ[ℂ] V)) (i : γ) :
    pack b z i = z.1 (b i).1 + (z.2.1 (b i).2.1 + z.2.2 (b i).2.2) := rfl

variable (π : (E → R → ℂ) →ₗ[ℂ] V) (σ : V →ₗ[ℂ] (E → R → ℂ))
    (b : Basis γ ℂ (V × V × π.ker)) (s : ℂ)

private def seed (i : γ) : E → R → ℂ :=
  s • σ (b i).1 + (σ (b i).2.1 + s⁻¹ • (b i).2.2.val)

private def upstairs : Submodule ℂ (γ → E → R → ℂ) where
  carrier := {x | ∃ (a : End ℂ (E → ℂ)) (z : V →ₗ[ℂ] (E → R → ℂ)), z ∈ silent π ∧
    ∀ i, x i = exposeLeg R a (seed π σ b s i) + z (b i).2.1}
  zero_mem' := ⟨0, 0, (silent π).zero_mem, fun i ↦ (add_zero (0 : E → R → ℂ)).symm⟩
  add_mem' := by
    rintro x y ⟨a, z, hz, hx⟩ ⟨a', z', hz', hy⟩
    refine ⟨a + a', z + z', (silent π).add_mem hz hz', fun i ↦ ?_⟩
    rw [Pi.add_apply, hx, hy, add_add_add_comm]
    rfl
  smul_mem' := by
    rintro c x ⟨a, z, hz, hx⟩
    refine ⟨c • a, c • z, (silent π).smul_mem _ hz, fun i ↦ ?_⟩
    rw [Pi.smul_apply, hx, smul_add]
    rfl

private lemma upstairs_stable : Stable (upstairs π σ b s) := by
  rintro a x ⟨a', z, hz, hx⟩
  refine ⟨a * a', _, silent_closed π a hz, fun i ↦ ?_⟩
  rw [Function.comp_apply, hx, map_add]
  rfl

private lemma seed_image (a : End ℂ (E → ℂ)) (z : V →ₗ[ℂ] (E → R → ℂ)) :
    (fun i ↦ π (exposeLeg R a (seed π σ b s i) + z (b i).2.1)) =
      pack b (s • afterLift π σ a, afterLift π σ a + π.comp z,
        s⁻¹ • afterLift π π.ker.subtype a) := by
  funext i
  simp only [seed, pack_apply, map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, afterLift, LinearMap.coe_mk, AddHom.coe_mk, Submodule.subtype_apply]
  abel

variable (hσ : ∀ v, π (σ v) = v) (hs : s ≠ 0)

include hσ hs in
private lemma upstairs_image [Finite E] [Finite R] [FiniteDimensional ℂ V]
    (w : ProbeSpace V (π.ker →ₗ[ℂ] V)) :
    pack b w ∈ (upstairs π σ b s).map (π.compLeft γ) ↔
      InGraph (pencil π) (afterLift π σ) (afterLift π π.ker.subtype) s w := by
  constructor
  · rintro ⟨x, ⟨a, z, hz, hx⟩, hw⟩
    have he : w = (s • afterLift π σ a, afterLift π σ a + π.comp z,
        s⁻¹ • afterLift π π.ker.subtype a) := by
      apply (pack b).injective
      rw [← hw, ← seed_image]
      exact funext fun i ↦ congrArg π (hx i)
    rw [he]
    refine ⟨a, rfl, ?_, ?_⟩
    · simpa only [add_sub_cancel_left] using silent_mem π hz
    · exact (smul_inv_smul₀ hs _).symm
  · rintro ⟨a, h1, h2, h3⟩
    obtain ⟨z, hz, he⟩ := silent_surjective π σ hσ h2
    refine ⟨fun i ↦ exposeLeg R a (seed π σ b s i) + z (b i).2.1, ⟨a, z, hz, fun _ ↦ rfl⟩,
      (seed_image π σ b s a z).trans ?_⟩
    rw [he, h3, inv_smul_smul₀ hs, add_sub_cancel, ← h1]

include hσ hs in
/-- **PEPS realization of the graph test.** Both matrix blocks and all
dead-row constraints fit in a single spectator of dimension
`2 dim V + dim ker π`. No rank assumption on the middle map is needed. -/
theorem graph_attachment [Finite γ] [Finite E] [Finite R] [FiniteDimensional ℂ V] :
    ∃ (k : ℕ) (A : Fin k → R → γ → ℂ), k ≤ finrank ℂ (R → γ → ℂ) ∧
      ∀ w, pack b w ∈ effective π A ↔
        InGraph (pencil π) (afterLift π σ) (afterLift π π.ker.subtype) s w := by
  obtain ⟨k, A, hk, hA⟩ := (upstairs_stable π σ b s).realize
  refine ⟨k, A, hk, fun w ↦ ?_⟩
  rw [effective, hA, upstairs_image π σ b s hσ hs w]

end Graph

/-- An operator entry with a linear combination of input columns. -/
def block (T : End ℂ (γ → V)) (f : γ → ℂ) (i : γ) : End ℂ V where
  toFun v := T (fun j ↦ f j • v) i
  map_add' v w := by
    simp only [smul_add, ← Pi.add_def, map_add, Pi.add_apply]
  map_smul' z v := by
    simp only [smul_comm _ z, ← Pi.smul_def, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Every block belongs to the specified algebra. -/
def Blocks (B : Subalgebra ℂ (End ℂ V)) (T : End ℂ (γ → V)) : Prop :=
  ∀ f i, block T f i ∈ B

theorem Blocks.complement {B : Subalgebra ℂ (End ℂ V)} {T : End ℂ (γ → V)}
    (h : Blocks B T) : Blocks B (1 - T) := by
  intro f i
  have he : block (1 - T) f i = f i • (1 : End ℂ V) - block T f i := rfl
  rw [he]
  exact B.sub_mem (B.smul_mem B.one_mem _) (h _ _)

/-- Restricting to the two matrix components keeps the block constraints. -/
theorem hasEntries_cross [Finite γ] {N : Type*} [AddCommGroup N] [Module ℂ N]
    (b : Basis γ ℂ (V × V × N)) {B : Subalgebra ℂ (End ℂ V)} {T : End ℂ (γ → V)}
    (h : Blocks B T) : HasEntries B (cross ((pack b).symm.conj T)) := by
  let := Fintype.ofFinite γ
  intro f w
  let g := fun j ↦ f (b j).2.1
  have he : entry (cross ((pack b).symm.conj T)) f w =
      ∑ i, b.repr (w, 0, 0) i • block T g i := by
    ext1 v
    let z := (pack b).symm (T (fun j ↦ g j • v))
    let A := z.1.coprod (z.2.1.coprod z.2.2)
    have hA (i) : A (b i) = T (fun j ↦ g j • v) i :=
      congrFun ((pack b).apply_symm_apply _) i
    have hf : pack b (0, f.smulRight v, 0) = fun j ↦ g j • v := by
      funext j
      simp [pack_apply, g]
    change ((pack b).symm (T (pack b (0, f.smulRight v, 0)))).1 w = _
    rw [hf]
    have hw := congrArg A (b.sum_repr (w, 0, 0)).symm
    rw [map_sum] at hw
    simp only [map_smul, hA] at hw
    rw [← show A (w, 0, 0) = z.1 w by simp [A], hw, LinearMap.sum_apply]
    rfl
  rw [he]
  exact B.sum_mem fun i _ ↦ B.smul_mem (h g i) _

section Bounds

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Fintype γ] {B : Subalgebra ℂ (End ℂ V)}

/-- A residual projection with kernel `Y`, entries in an algebra and a bound
on its squared Hilbert norm. -/
def BoundedResidual (B : Subalgebra ℂ (End ℂ V)) (Y : Submodule ℂ (γ → V)) (t : ℝ) : Prop :=
  ∃ T : End ℂ (γ → V), Blocks B T ∧ (∀ x, x - T x ∈ Y) ∧ (∀ x ∈ Y, T x = 0) ∧
    ∀ x, ∑ i, ‖T x i‖ ^ 2 ≤ t * ∑ i, ‖x i‖ ^ 2

private lemma weak_limit (s : ℕ → ℂ) (hs : Tendsto s atTop (𝓝 0))
    (x : ℕ → γ → V) {C : ℝ} (h : ∀ n, ∑ i, ‖x n i‖ ^ 2 ≤ C) (f : Dual ℂ (γ → V)) :
    Tendsto (fun n ↦ s n * f (x n)) atTop (𝓝 0) := by
  have hb (n) : ‖x n‖ ≤ Real.sqrt C := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    exact le_trans (single_le_sum (f := fun i ↦ ‖x n i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i)) (h n)
  have ht := hs.norm.mul_const (‖f.toContinuousLinearMap‖ * Real.sqrt C)
  rw [norm_zero, zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((f.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))) (norm_nonneg _)

/-- **Finite spectator suffices.** A uniform bound for right tensors at just
one physical dimension and bounded external dimension forces an average. -/
theorem hasAverage_of_bounded [Finite E] [Finite R]
    (π : (E → R → ℂ) →ₗ[ℂ] V) (σ : V →ₗ[ℂ] (E → R → ℂ)) (hσ : ∀ v, π (σ v) = v)
    (b : Basis γ ℂ (V × V × π.ker)) {t : ℝ}
    (h : ∀ k ≤ finrank ℂ (R → γ → ℂ), ∀ A : Fin k → R → γ → ℂ,
      BoundedResidual B (effective π A) t) :
    HasAverage (pencil π) B := by
  let s (n : ℕ) : ℂ := 1 / (n + 1)
  have hs (n) : s n ≠ 0 := one_div_ne_zero (Nat.cast_add_one_ne_zero n)
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k A hk hA using fun n ↦ graph_attachment π σ b (s n) hσ (hs n)
  choose T hT hp hq hb using fun n ↦ h (k n) (hk n) (A n)
  refine hasAverage_of_graph _ _ (mem_pencil π σ hσ) s hs
    (fun n ↦ (pack b).symm.conj (1 - T n)) (fun n ↦ hasEntries_cross b (hT n).complement)
    ?_ ?_ ?_
  · intro n x
    rw [← hA, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply]
    exact hp n _
  · intro n x hx
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearMap.sub_apply,
      hq n _ ((hA n x).mpr hx), sub_zero, one_apply_eq_self,
      LinearEquiv.symm_apply_apply]
  · intro x f
    let g := f.comp (pack b).symm.toLinearMap
    have he := (ht.mul_const (g (pack b x))).sub
      (weak_limit s ht _ (fun n ↦ hb n (pack b x)) g)
    rw [zero_mul, sub_zero] at he
    refine he.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [← mul_sub, ← map_sub]
    rfl

/-- A certificate with explicit squared row and column operator norm bounds.
The product controls the squared norm after arbitrary amplification. -/
def BoundedAverage (C B : Subalgebra ℂ (End ℂ V)) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → End ℂ V), (∀ i, a i ∈ C) ∧ (∀ i, b i ∈ C) ∧
    (∑ i, a i * b i = 1) ∧ (∀ X : End ℂ V, ∑ i, a i * X * b i ∈ B) ∧
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u * v = t ∧
      (∀ x : Fin n → V, ‖∑ i, a i (x i)‖ ^ 2 ≤ u * ∑ i, ‖x i‖ ^ 2) ∧
      (∀ x : V, ∑ i, ‖b i x‖ ^ 2 ≤ v * ‖x‖ ^ 2)

theorem HasAverage.bounded {C : Subalgebra ℂ (End ℂ V)} (h : HasAverage C B) :
    ∃ t, 0 ≤ t ∧ BoundedAverage C B t := by
  obtain ⟨n, a, b, ha, hb, he, hx⟩ := h
  let u := ∑ i, ‖(LinearMap.toContinuousLinearMap (a i))‖ ^ 2
  let v := ∑ i, ‖(LinearMap.toContinuousLinearMap (b i))‖ ^ 2
  have hu : 0 ≤ u := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv : 0 ≤ v := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨u * v, mul_nonneg hu hv, n, a, b, ha, hb, he, hx, u, v, hu, hv, rfl, ?_, ?_⟩
  · intro x
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦
        (LinearMap.toContinuousLinearMap (a i)).le_opNorm (x i))) 2)
      (sum_mul_sq_le_sq_mul_sq _ _ _)
  · intro x
    dsimp only [v]
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((LinearMap.toContinuousLinearMap (b i)).le_opNorm x) _

open scoped InnerProductSpace

/-- An orthogonal residual commutes with any change of rows preserving
the constraint together with its adjoint. -/
theorem orthogonal_residual (Y : Submodule ℂ (γ → V)) :
    ∃ P : End ℂ (γ → V), (∀ x, x - P x ∈ Y) ∧ (∀ x ∈ Y, P x = 0) ∧
      (∀ x, ∑ i, ‖P x i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2) ∧
      ∀ a b : End ℂ V, (∀ v w, ⟪a v, w⟫_ℂ = ⟪v, b w⟫_ℂ) →
        (∀ x ∈ Y, a ∘ x ∈ Y) → (∀ x ∈ Y, b ∘ x ∈ Y) →
        ∀ f j, a * block P f j = block P f j * a := by
  let e : (γ → V) ≃ₗ[ℂ] PiLp 2 (fun _ : γ ↦ V) := (WithLp.linearEquiv 2 ℂ _).symm
  let Z := Y.map e.toLinearMap
  let P := e.symm.conj Zᗮ.starProjection.toLinearMap
  refine ⟨P, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, ?_⟩
  · have hz := Submodule.sub_starProjection_mem_orthogonal (K := Zᗮ) (e x)
    rw [Z.orthogonal_orthogonal] at hz
    simpa only [map_sub, LinearEquiv.symm_apply_apply] using! (Y.mem_map_equiv.mp hz)
  · have hz : e x ∈ Z := Submodule.mem_map_of_mem hx
    rw [show P x = e.symm (Zᗮ.starProjection (e x)) from rfl,
      Zᗮ.starProjection_apply_eq_zero_iff.mpr (by rwa [Z.orthogonal_orthogonal]), map_zero]
  · have h := pow_le_pow_left₀ (norm_nonneg _) (Zᗮ.norm_starProjection_apply_le (e x)) 2
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
    exact h
  · intro a b hadj ha hb f j
    let A := e.conj (a.compLeft γ)
    let B := e.conj (b.compLeft γ)
    have hz (x) (hx : x ∈ Z) : A x ∈ Z :=
      Submodule.mem_map_of_mem (ha _ (Y.mem_map_equiv.mp hx))
    have hz' (x) (hx : x ∈ Z) : B x ∈ Z :=
      Submodule.mem_map_of_mem (hb _ (Y.mem_map_equiv.mp hx))
    have ho (x) (hx : x ∈ Zᗮ) : A x ∈ Zᗮ := by
      refine (Z.mem_orthogonal' _).mpr fun y hy ↦ ?_
      calc
        _ = ⟪x, B y⟫_ℂ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          exact sum_congr rfl fun i _ ↦ hadj _ _
        _ = 0 := (Z.mem_orthogonal' _).mp hx _ (hz' y hy)
    have hc (x) : A (Zᗮ.starProjection x) = Zᗮ.starProjection (A x) := by
      have h := hz _ (Z.starProjection_apply_mem x)
      have h' := ho _ (Zᗮ.starProjection_apply_mem x)
      have h₀ := Zᗮ.starProjection_apply_eq_zero_iff.mpr
        (by rwa [Z.orthogonal_orthogonal] : A (Z.starProjection x) ∈ Zᗮᗮ)
      have h₁ := Submodule.starProjection_eq_self_iff.mpr h'
      conv_rhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := Z) x]
      rw [map_add, map_add, h₀, zero_add, h₁]
    ext1 v
    have he : a ∘ (fun i ↦ f i • v) = (fun i ↦ f i • a v) :=
      funext fun i ↦ a.map_smul _ _
    have he' : a (P (fun i ↦ f i • v) j) = P (a ∘ (fun i ↦ f i • v)) j :=
      congrArg (fun z ↦ e.symm z j) (hc (e (fun i ↦ f i • v)))
    rw [he] at he'
    exact he'

/-- **Amplification with the same bound.** Apply the average blockwise
to the orthogonal residual. Invariance ensures that the kernel is unchanged. -/
theorem BoundedAverage.residual {C : Subalgebra ℂ (End ℂ V)} {t : ℝ} (h : BoundedAverage C B t)
    (Y : Submodule ℂ (γ → V)) (hY : ∀ c ∈ C, ∀ x ∈ Y, c ∘ x ∈ Y) :
    BoundedResidual B Y t := by
  obtain ⟨n, a, b, ha, hb, he, hx, u, v, hu, _, rfl, ha', hb'⟩ := h
  obtain ⟨P, hP, hz, hnorm, _⟩ := orthogonal_residual Y
  let T := ∑ i, (a i).compLeft γ * P * (b i).compLeft γ
  have hT (x) (j) : T x j = ∑ i, a i (P (b i ∘ x) j) := by
    simp only [T, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  refine ⟨T, fun f j ↦ ?_, fun x ↦ ?_, fun x hxy ↦ ?_, fun x ↦ ?_⟩
  · have hf : block T f j = ∑ i, a i * block P f j * b i := by
      ext1 w
      change T (fun k ↦ f k • w) j = _
      rw [hT, LinearMap.sum_apply]
      simp only [Function.comp_def, map_smul]
      rfl
    rw [hf]
    exact hx _
  · have hw : x - T x = ∑ i, a i ∘ (b i ∘ x - P (b i ∘ x)) := by
      funext j
      have hj := LinearMap.congr_fun he (x j)
      rw [LinearMap.sum_apply, one_apply_eq_self] at hj
      simp only [Pi.sub_apply, hT, Finset.sum_apply, Function.comp_apply, map_sub,
        sum_sub_distrib]
      exact congrArg (· - _) hj.symm
    rw [hw]
    exact Y.sum_mem fun i _ ↦ hY _ (ha i) _ (hP _)
  · funext j
    rw [hT]
    exact sum_eq_zero fun i _ ↦ by rw [hz _ (hY _ (hb i) _ hxy), Pi.zero_apply, map_zero]
  · simp only [hT]
    refine (sum_le_sum fun j _ ↦ ha' (fun i ↦ P (b i ∘ x) j)).trans ?_
    rw [← Finset.mul_sum, sum_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hu
    refine (sum_le_sum fun i _ ↦ hnorm (b i ∘ x)).trans ?_
    rw [sum_comm, Finset.mul_sum]
    exact sum_le_sum fun j _ ↦ hb' (x j)

end Bounds

end TNLean.PEPS.Overlap.Robust
