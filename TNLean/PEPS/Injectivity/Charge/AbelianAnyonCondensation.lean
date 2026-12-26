/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Anyon condensation by restriction to a subgroup, for abelian groups

The anyons of a `G`-injective tensor for a finite abelian group `G` are the pairs `(g, α)` of a flux
`g ∈ G` and a charge `α`, a character of `G`. The string of the anyon is the action of `g` on the
bonds. Restrict the tensor to a subgroup `H`, so that only the strings of `H` can be moved freely
(`TNLean.PEPS.IsGInjective.exists_quotient_symmetry`). An anyon with `g ∈ H` is then the anyon
`(g, α|_H)` of the `H`-injective tensor. The others are confined, and the ones that become the
vacuum are condensed. These notions satisfy the rules of anyon condensation:

1. condensed anyons have trivial self-statistics;
2. an anyon is confined if and only if it has nontrivial mutual statistics with a condensed anyon;
3. two unconfined anyons become the same anyon if and only if they differ by a condensed one.

The spin and the mutual statistics of unconfined anyons do not change, and all anyons of the
`H`-injective tensor appear. For abelian groups no anyon splits, so the fourth rule is empty.

**Local fix (confined, not condensed):** the source states rule 2 for "condensed" anyons. In the
toric code with condensed charge the flux has mutual statistics `-1` with the charge, and it is
confined. Documented in `docs/paper-gaps/cpgsv21_anyon_condensation_rule.tex`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, lines 1701 and 1703](https://arxiv.org/abs/2011.12127)
-/

@[expose] public section

namespace TNLean.PEPS.AbelianAnyon

variable {G : Type*} [CommGroup G]

/-- The self-statistics `α(g)` of the anyon `(g, α)`. -/
def spin (a : G × (G →* ℂˣ)) : ℂˣ :=
  a.2 a.1

/-- The mutual statistics `α(g') α'(g)` of the anyons `(g, α)` and `(g', α')`. -/
def mutualStatistics (a b : G × (G →* ℂˣ)) : ℂˣ :=
  a.2 b.1 * b.2 a.1

/-- The mutual statistics is the change of the self-statistics under fusion. -/
theorem spin_mul (a b : G × (G →* ℂˣ)) : spin (a * b) = spin a * spin b * mutualStatistics a b := by
  simp only [spin, mutualStatistics, Prod.fst_mul, Prod.snd_mul, MonoidHom.mul_apply, map_mul]
  ac_rfl

variable (H : Subgroup G)

/-- The anyons whose string is in `H`. The other anyons are confined by the restriction to `H`. -/
def unconfined : Subgroup (G × (G →* ℂˣ)) :=
  H.prod ⊤

/-- The anyon `(g, α|_H)` of the `H`-injective tensor that an unconfined anyon `(g, α)` becomes. -/
def restrict : unconfined H →* H × (H →* ℂˣ) where
  toFun a := (⟨a.val.1, a.property.1⟩, a.val.2.comp H.subtype)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The anyons that become the vacuum of the `H`-injective tensor. -/
def condensed : Subgroup (G × (G →* ℂˣ)) :=
  (restrict H).ker.map (unconfined H).subtype

variable {H}

/-- The condensed anyons are the charges that are trivial on `H`. -/
theorem mem_condensed_iff {a : G × (G →* ℂˣ)} : a ∈ condensed H ↔ a.1 = 1 ∧ ∀ h ∈ H, a.2 h = 1 := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb : restrict H b = 1 := hb
    exact ⟨congrArg (fun c ↦ (c.1 : G)) hb, fun h hh ↦
      DFunLike.congr_fun (congrArg Prod.snd hb) ⟨h, hh⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨a, h1 ▸ H.one_mem, trivial⟩, Prod.ext (Subtype.ext h1)
      (MonoidHom.ext fun h ↦ h2 h h.property), rfl⟩

/-- **Rule 1.** Condensed anyons have trivial self-statistics. -/
theorem spin_eq_one_of_mem_condensed {a : G × (G →* ℂˣ)} (ha : a ∈ condensed H) : spin a = 1 := by
  rw [spin, (mem_condensed_iff.mp ha).1, map_one]

/-- **Rule 2.** An anyon is confined if and only if it has nontrivial mutual statistics with some
condensed anyon. -/
theorem notMem_unconfined_iff [Finite G] {a : G × (G →* ℂˣ)} :
    a ∉ unconfined H ↔ ∃ c ∈ condensed H, mutualStatistics a c ≠ 1 := by
  have hmem : a ∈ unconfined H ↔ a.1 ∈ H := ⟨And.left, fun h ↦ ⟨h, trivial⟩⟩
  rw [hmem]
  constructor
  · intro ha
    by_contra! h
    refine ha ((CommGroup.forall_monoidHom_apply_eq_one_iff ℂ H a.1).mp fun α hα ↦ ?_)
    simpa [mutualStatistics] using h (1, α) (mem_condensed_iff.mpr ⟨rfl, hα⟩)
  · rintro ⟨c, hc, hac⟩ ha
    obtain ⟨h1, h2⟩ := mem_condensed_iff.mp hc
    exact hac (by rw [mutualStatistics, h1, map_one, one_mul, h2 _ ha])

/-- **Rule 3.** Two unconfined anyons become the same anyon if and only if they differ by a
condensed one. -/
theorem restrict_eq_iff {a b : unconfined H} :
    restrict H a = restrict H b ↔ ∃ c ∈ condensed H, (b : G × (G →* ℂˣ)) = a * c := by
  constructor
  · intro h
    exact ⟨a⁻¹ * b, ⟨a⁻¹ * b, MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv, h]; exact inv_mul_cancel (restrict H b)), rfl⟩,
      (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    rw [show b = a * c from Subtype.ext h, map_mul, MonoidHom.mem_ker.mp hc, mul_one]

/-- Every anyon of the `H`-injective tensor comes from an unconfined one. -/
theorem restrict_surjective [Finite G] : Function.Surjective (restrict H) := by
  rintro ⟨h, β⟩
  obtain ⟨α, rfl⟩ := MonoidHom.domRestrict_surjective ℂ H β
  exact ⟨⟨(h, α), h.property, trivial⟩, rfl⟩

/-- The self-statistics of unconfined anyons do not change. -/
theorem spin_restrict (a : unconfined H) : spin (restrict H a) = spin (a : G × (G →* ℂˣ)) :=
  rfl

/-- The mutual statistics of unconfined anyons do not change. -/
theorem mutualStatistics_restrict (a b : unconfined H) :
    mutualStatistics (restrict H a) (restrict H b) =
      mutualStatistics (a : G × (G →* ℂˣ)) (b : G × (G →* ℂˣ)) :=
  rfl

end TNLean.PEPS.AbelianAnyon
