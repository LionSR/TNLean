/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Injective.VirtualBondGroundSpace
public import QICLean.ManyBody.Dynamics.Interaction
public import Mathlib.Analysis.Matrix.Order

/-!
# Bell constraints on separate endpoint registers

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570),
Eqs. (3), (6). Label the paired registers by a bond and a side, and the remaining
registers by a separate type. This lets a filter touch just one side of a bond.
-/

@[expose] public section

open Matrix ManyBody
open scoped ComplexOrder

noncomputable section

namespace TNLean.PEPS.Bell

variable {E U : Type} [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U]
  {d : ℕ}

/-- The two sites of bond `e`. -/
def pair (U : Type) [DecidableEq U] (e : E) : Finset ((E × Bool) ⊕ U) :=
  {.inl (e, false), .inl (e, true)}

omit [Fintype E] [Fintype U] in
theorem pair_disjoint {e f : E} (h : e ≠ f) : Disjoint (pair U e) (pair U f) := by
  simp [pair, Finset.disjoint_left, h]

/-- Separate labels for each endpoint and each free site. -/
abbrev Registers (E U : Type) (d : ℕ) := Config (fun _ : (E × Bool) ⊕ U ↦ Fin d)

def pack (z : VirtualBondConfig (fun _ : E ↦ d)) (u : U → Fin d) : Registers E U d
  | .inl (e, false) => (z e).1
  | .inl (e, true) => (z e).2
  | .inr i => u i

def bonds (x : Registers E U d) : VirtualBondConfig (fun _ : E ↦ d) :=
  fun e ↦ (x (.inl (e, false)), x (.inl (e, true)))

omit [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U] in
private theorem pack_bonds (x : Registers E U d) : pack (bonds x) (x ∘ Sum.inr) = x := by
  funext v
  rcases v with ⟨e, _ | _⟩ | i <;> rfl

/-- Projection onto the normalized Bell vector, with identity on every other site. -/
def projection (d : ℕ) (e : E) : Matrix (Registers E U d) (Registers E U d) ℂ :=
  Matrix.of fun x y ↦
    if (bonds x e).1 = (bonds x e).2 ∧ (bonds y e).1 = (bonds y e).2 ∧
        ∀ v ∉ pair U e, x v = y v then (d : ℂ)⁻¹ else 0

theorem projection_mem (e : E) :
    projection d e ∈ supportedOperators (fun _ : (E × Bool) ⊕ U ↦ Fin d) (pair U e) := by
  apply mem_supportedOperators_iff.mpr
  constructor
  · rintro x y ⟨v, hv, hne⟩
    exact ite_eq_right fun h ↦ hne (h.2.2 v hv)
  · intro x y x' y' hx hy h h'
    simp only [projection, of_apply, bonds, and_iff_left h, and_iff_left h',
      hx _ (show Sum.inl (e, false) ∈ pair U e by simp [pair]),
      hx _ (show Sum.inl (e, true) ∈ pair U e by simp [pair]),
      hy _ (show Sum.inl (e, false) ∈ pair U e by simp [pair]),
      hy _ (show Sum.inl (e, true) ∈ pair U e by simp [pair])]

private theorem projection_hermitian (e : E) :
    (projection (U := U) d e).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, projection, of_apply, apply_ite star, star_inv₀, star_natCast,
    star_zero]
  congr 1
  exact propext ⟨fun h ↦ ⟨h.2.1, h.1, fun v hv ↦ (h.2.2 v hv).symm⟩,
    fun h ↦ ⟨h.2.1, h.1, fun v hv ↦ (h.2.2 v hv).symm⟩⟩

omit [Fintype E] [Fintype U] in
private theorem outside (e : E) (z : VirtualBondConfig (fun _ : E ↦ d)) (u : U → Fin d)
    (p : Fin d × Fin d) : ∀ v ∉ pair U e, pack (Function.update z e p) u v = pack z u v := by
  rintro (⟨f, _ | _⟩ | i) hv
  · simp [pair] at hv
    simp [pack, Function.update_of_ne hv]
  · simp [pair] at hv
    simp [pack, Function.update_of_ne hv]
  · rfl

private theorem projection_apply (e : E) (z : VirtualBondConfig (fun _ : E ↦ d))
    (u : U → Fin d) (p : Fin d × Fin d) (x : Registers E U d → ℂ) :
    (projection d e *ᵥ x) (pack (Function.update z e p) u) =
      ((d : ℂ)⁻¹ * ∑ k : Fin d, x (pack (Function.update z e (k, k)) u)) *
        virtualBondBell (fun _ ↦ d) e p := by
  let f := fun k : Fin d ↦ pack (Function.update z e (k, k)) u
  have hf : Function.Injective f := by
    intro k l h
    simpa [f, pack] using congrFun h (.inl (e, false))
  let a := pack (Function.update z e p) u
  change (∑ y, projection d e a y * x y) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_,
    Finset.sum_image hf.injOn, Finset.mul_sum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ho : ∀ v ∉ pair U e, a v = f k v := fun v hv ↦
      (outside e z u p v hv).trans (outside e z u (k, k) v hv).symm
    simp only [projection, of_apply, and_iff_left ho]
    by_cases hp : p.1 = p.2 <;> simp [virtualBondBell, bonds, a, f, pack, hp]
  · intro y _ hy
    refine mul_eq_zero_of_left (ite_eq_right fun h ↦ hy ?_) _
    refine Finset.mem_image.mpr ⟨(bonds y e).1, Finset.mem_univ _, ?_⟩
    funext v
    by_cases hv : v ∈ pair U e
    · simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [f, pack, bonds]
      · simpa [f, pack, bonds] using h.2.1
    · exact (outside e z u _ v hv).trans ((outside e z u p v hv).symm.trans (h.2.2 v hv))

def slice (e : E) (x : Registers E U d → ℂ) : Prop :=
  ∀ (u : U → Fin d) z, virtualBondSlice (fun _ ↦ d) e z (fun w ↦ x (pack w u)) ∈
    Submodule.span ℂ {virtualBondBell (fun _ ↦ d) e}

private theorem projection_slice (e : E) (x : Registers E U d → ℂ) :
    slice e (projection d e *ᵥ x) := by
  intro u z
  exact Submodule.mem_span_singleton.mpr ⟨_, funext fun p ↦ (projection_apply e z u p x).symm⟩

variable [NeZero d]

private theorem fixed {e : E} {x : Registers E U d → ℂ} (h : slice e x) :
    projection d e *ᵥ x = x := by
  funext a
  let z := bonds a
  let u := a ∘ Sum.inr
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h u z)
  have he (p : Fin d × Fin d) :
      x (pack (Function.update z e p) u) = c * virtualBondBell (fun _ ↦ d) e p :=
    (congrFun hc p).symm
  have ha : pack (Function.update z e (z e)) u = a := by
    rw [Function.update_eq_self]
    exact pack_bonds a
  rw [← ha, projection_apply, he]
  simp [he, virtualBondBell, NeZero.ne d]

/-- The orthogonal Bell complements of Eq. (6). -/
def constraints (E U : Type) [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U]
    (d : ℕ) : Interaction (fun _ : (E × Bool) ⊕ U ↦ Fin d) (pair U) where
  term e := 1 - projection d e
  mem e := sub_mem (one_mem _) (projection_mem e)

/-- The projections onto the Bell pairs are idempotent. -/
theorem projection_mul_self (e : E) :
    projection (U := U) d e * projection d e = projection d e := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec]
  exact fixed (projection_slice e x)

theorem constraints_positive (e : E) : ((constraints E U d).term e).PosSemidef := by
  have hi := projection_mul_self (U := U) (d := d) e
  have h := posSemidef_conjTranspose_mul_self (1 - projection (U := U) d e)
  rwa [conjTranspose_sub, conjTranspose_one, (projection_hermitian e).eq, sub_mul, one_mul,
    mul_sub, mul_one, hi, sub_self, sub_zero] at h

/-- The unnormalized Bell product tensored with arbitrary amplitudes on the free sites. -/
def extend (E : Type) [Fintype E] : ((U → Fin d) → ℂ) →ₗ[ℂ] (Registers E U d → ℂ) where
  toFun c x := c (x ∘ Sum.inr) * virtualBondProduct (fun _ ↦ d) (bonds x)
  map_add' c b := by ext x; exact add_mul _ _ _
  map_smul' a c := by ext x; exact mul_assoc _ _ _

omit [DecidableEq E] [Fintype U] [DecidableEq U] in
theorem extend_injective : Function.Injective (extend (U := U) (d := d) E) := by
  intro a b h
  funext u
  let z : VirtualBondConfig (fun _ : E ↦ d) := fun _ ↦ (0, 0)
  have h' := congrFun h (pack z u)
  change a u * virtualBondProduct _ z = b u * virtualBondProduct _ z at h'
  simpa [z, virtualBondProduct, virtualBondBell] using h'

theorem constraints_kernel (x : Registers E U d → ℂ) :
    (∀ e, (constraints E U d).term e *ᵥ x = 0) ↔ ∃ c, extend E c = x := by
  have hs (e : E) : (constraints E U d).term e *ᵥ x = 0 ↔ slice e x := by
    change (1 - projection d e) *ᵥ x = 0 ↔ _
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun h ↦ h.symm ▸ projection_slice e x, fun h ↦ (fixed h).symm⟩
  simp only [hs]
  constructor
  · intro h
    have hex (u : U → Fin d) : ∃ c : ℂ, c • virtualBondProduct (fun _ : E ↦ d) =
        fun z ↦ x (pack z u) := by
      rw [← Submodule.mem_span_singleton, ← virtualBondGroundSpace_eq_span,
        mem_virtualBondGroundSpace_iff]
      exact fun e ↦ h e u
    choose c hc using hex
    refine ⟨c, funext fun a ↦ ?_⟩
    exact (congrFun (hc (a ∘ Sum.inr)) (bonds a)).trans (congrArg x (pack_bonds a))
  · rintro ⟨c, rfl⟩ e u z
    have h := (virtualBondGroundSpace (fun _ : E ↦ d)).smul_mem (c u)
      (virtualBondProduct_mem_virtualBondGroundSpace _)
    exact (mem_virtualBondGroundSpace_iff _ _).mp h e z

end TNLean.PEPS.Bell
