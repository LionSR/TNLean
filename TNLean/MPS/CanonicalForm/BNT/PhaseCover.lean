/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import Mathlib.Topology.Path
import TNLean.MPS.Transfer.Spectrum.GaugePhase

/-!
# MPV phase covers for canonical-form block families

This file contains the MPV phase-equivalence and phase-cover constructions used by the
canonical-form equal-norm and sector comparisons.

## Main statements

* `MPVPhaseClassData.enumEquiv`: the dependent family of class copies is
  equivalent to the original block-index set.
* `MPVPhaseClassData.regroup_matrix`: a matrix-valued sum can be regrouped by
  phase classes and their copies.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {α : Type*}

/-! ### Section 4. MPV phase-class representatives -/

/-- MPV phase equivalence between two individual blocks with possibly different bond dimensions.

`MPVBlockPhaseEquiv A B` means that the finite-chain MPV of `B` is a nonzero
scalar power times the finite-chain MPV of `A`, uniformly in every positive
chain length and physical word.  The bond dimensions of `A` and `B` may differ.

Source: CPSV16, Proposition `prop:char-BNT`, lines 1135–1148. -/
def MPVBlockPhaseEquiv {DA DB : ℕ} (A : MPTensor α (Fin DA))
    (B : MPTensor α (Fin DB)) : Prop :=
  ∃ ζ : ℂ, ζ ≠ 0 ∧ ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → α,
    mpv B σ = ζ ^ N * mpv A σ

namespace MPVBlockPhaseEquiv

/-- Reflexivity of MPV phase equivalence for different bond dimensions. -/
lemma refl {D : ℕ} (A : MPTensor α (Fin D)) : MPVBlockPhaseEquiv A A :=
  ⟨1, one_ne_zero, fun N _hN σ => by simp⟩

/-- Symmetry of MPV phase equivalence for different bond dimensions. -/
lemma symm {DA DB : ℕ} {A : MPTensor α (Fin DA)} {B : MPTensor α (Fin DB)}
    (h : MPVBlockPhaseEquiv A B) : MPVBlockPhaseEquiv B A := by
  rcases h with ⟨ζ, hζ, hmpv⟩
  refine ⟨ζ⁻¹, inv_ne_zero hζ, ?_⟩
  intro N hN σ
  rw [hmpv N hN σ]
  rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hζ), one_mul]

/-- Transitivity of MPV phase equivalence for different bond dimensions. -/
lemma trans {DA DB DC : ℕ} {A : MPTensor α (Fin DA)} {B : MPTensor α (Fin DB)}
    {C : MPTensor α (Fin DC)} (hAB : MPVBlockPhaseEquiv A B)
    (hBC : MPVBlockPhaseEquiv B C) : MPVBlockPhaseEquiv A C := by
  rcases hAB with ⟨ζ, hζ, hζmpv⟩
  rcases hBC with ⟨η, hη, hηmpv⟩
  refine ⟨η * ζ, mul_ne_zero hη hζ, ?_⟩
  intro N hN σ
  rw [hηmpv N hN σ, hζmpv N hN σ, mul_pow]
  ring

/-- Gauge-phase equivalence after a dimension cast gives rectangular MPV phase equivalence. -/
lemma of_gaugePhaseEquiv_cast {DA DB : ℕ} (A : MPTensor α (Fin DA)) (B : MPTensor α (Fin DB))
    (hdim : DA = DB)
    (hGPE : GaugePhaseEquiv
      (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    MPVBlockPhaseEquiv A B := by
  rcases hGPE with ⟨X, ζ, hζ, hX⟩
  exact ⟨ζ, hζ, fun N _ σ => mpv_eq_pow_mul_of_cast_gaugePhase hdim hX σ⟩

end MPVBlockPhaseEquiv

/-- MPV phase equivalence for a dependent block family.

`MPVPhaseEquiv blocks j k` means that block `k` has the same MPV family as
block `j` after multiplying length-`N` vectors by a nonzero scalar power
`ζ ^ N` for positive `N`. Gauge-phase equivalence implies this relation, and
quotienting a finite family by this relation is enough to absorb all repeated scalar-power
copies into sector weights.

This is the family-indexed specialization of `MPVBlockPhaseEquiv`, so the
fixed-family phase-class relation shares the block-level relation for different
bond dimensions rather than duplicating it. -/
def MPVPhaseEquiv {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) (j k : Fin r) : Prop :=
  MPVBlockPhaseEquiv (blocks j) (blocks k)

/-- Equivalence relation on block indices given by MPV phase equivalence. -/
def mpvPhaseSetoid {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) : Setoid (Fin r) where
  r := MPVPhaseEquiv blocks
  iseqv := {
    refl := fun j => MPVBlockPhaseEquiv.refl (blocks j)
    symm := fun {_ _} h => MPVBlockPhaseEquiv.symm h
    trans := fun {_ _ _} h₁ h₂ => MPVBlockPhaseEquiv.trans h₁ h₂
  }

/-- Quotient set of MPV phase equivalence classes. -/
abbrev MPVPhaseClass {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) :=
  Quotient (mpvPhaseSetoid blocks)

/-- The finite quotient by MPV phase classes is finite. -/
noncomputable instance instFintypeMPVPhaseClass {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) : Fintype (MPVPhaseClass blocks) := by
  dsimp [MPVPhaseClass]
  exact Fintype.ofFinite _

/-- Finite class data for the MPV phase relation.

The data consist of an enumeration of the quotient classes, a choice of
representative per class, the scalar-power relation from each representative to
each member, the separation property for the representatives, and the regrouping
identity for finite sums over the original blocks. -/
structure MPVPhaseClassData {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) where
  g : ℕ
  copies : Fin g → ℕ
  copies_pos : ∀ j, 0 < copies j
  enum : (j : Fin g) → Fin (copies j) → Fin r
  repr : Fin g → Fin r
  enum_phase : ∀ j q, MPVPhaseEquiv blocks (repr j) (enum j q)
  blocks_not_equiv : BlocksNotGaugePhaseEquiv (fun j => blocks (repr j))
  regroup : ∀ f : Fin r → ℂ,
    ∑ j : Fin g, ∑ q : Fin (copies j), f (enum j q) = ∑ k : Fin r, f k

namespace MPVPhaseClassData

variable {r : ℕ} {dim : Fin r → ℕ}
variable {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}

/-- Every original block index occurs in the finite enumeration of MPV phase classes. -/
lemma exists_enum_eq (classes : MPVPhaseClassData blocks) (k : Fin r) :
    ∃ j : Fin classes.g, ∃ q : Fin (classes.copies j), classes.enum j q = k := by
  classical
  by_contra h
  push Not at h
  have hzero :
      (∑ j : Fin classes.g, ∑ q : Fin (classes.copies j),
        (if classes.enum j q = k then (1 : ℂ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro q _
    simp [h j q]
  have hone : (∑ x : Fin r, (if x = k then (1 : ℂ) else 0)) = 1 := by
    simp
  have hregroup := classes.regroup (fun x : Fin r => if x = k then (1 : ℂ) else 0)
  rw [hzero, hone] at hregroup
  exact zero_ne_one hregroup

/-- The phase-class enumeration is an equivalence with the original block indices.

The regrouping identity shows that the dependent sum of all class copies has the same
cardinality as the original index set.  Since every original index occurs in the enumeration,
the enumeration is therefore bijective. -/
noncomputable def enumEquiv (classes : MPVPhaseClassData blocks) :
    (Σ j : Fin classes.g, Fin (classes.copies j)) ≃ Fin r := by
  classical
  let enumFn : (Σ j : Fin classes.g, Fin (classes.copies j)) → Fin r :=
    fun jq ↦ classes.enum jq.1 jq.2
  refine Equiv.ofBijective enumFn
    ((Fintype.bijective_iff_surjective_and_card enumFn).2 ⟨?_, ?_⟩)
  · intro k
    obtain ⟨j, q, hq⟩ := classes.exists_enum_eq k
    exact ⟨⟨j, q⟩, hq⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hcard := classes.regroup (fun _ ↦ (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcard
    exact_mod_cast hcard

@[simp]
lemma enumEquiv_apply (classes : MPVPhaseClassData blocks)
    (j : Fin classes.g) (q : Fin (classes.copies j)) :
    classes.enumEquiv ⟨j, q⟩ = classes.enum j q :=
  rfl

/-- A nonempty block family has at least one MPV phase class. -/
lemma g_pos_of_r_pos (classes : MPVPhaseClassData blocks) (hr : 0 < r) :
    0 < classes.g := by
  obtain ⟨j, _q, _hq⟩ := classes.exists_enum_eq ⟨0, hr⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le j) j.isLt

/-- Regroup a matrix-valued sum over the original block indices by phase
classes and their copies. -/
lemma regroup_matrix (classes : MPVPhaseClassData blocks) {n : ℕ}
    (f : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    ∑ j : Fin classes.g, ∑ q : Fin (classes.copies j), f (classes.enum j q) =
      ∑ k : Fin r, f k := by
  apply Matrix.ext
  intro a b
  simp_rw [Matrix.sum_apply]
  exact classes.regroup (fun k => f k a b)

end MPVPhaseClassData

/-- Construct the finite MPV phase classes of a block family.

The representative of each class is the first element in the finite enumeration
of that class.  If two representatives were gauge-phase equivalent, then they
would be MPV-phase equivalent and hence lie in the same quotient class; this
proves that distinct representatives are pairwise not gauge-phase equivalent. -/
noncomputable def mpvPhaseClassData {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) : MPVPhaseClassData blocks := by
  classical
  let e := Fintype.equivFin (MPVPhaseClass blocks)
  let classOf : Fin r → Fin (Fintype.card (MPVPhaseClass blocks)) :=
    fun k => e (Quotient.mk _ k)
  have hphase {k l : Fin r} : classOf k = classOf l ↔ MPVPhaseEquiv blocks k l :=
    e.injective.eq_iff.trans Quotient.eq
  let members := fun j => Finset.univ.filter (fun k => classOf k = j)
  have hpos : ∀ j, 0 < (members j).card := by
    intro j
    obtain ⟨k, hk⟩ := Quotient.exists_rep (e.symm j)
    exact Finset.card_pos.mpr ⟨k, by simp [members, classOf, hk]⟩
  let enum := fun j => (members j).orderEmbOfFin rfl
  have henum : ∀ j q, classOf (enum j q) = j :=
    fun j q => (Finset.mem_filter.mp ((members j).orderEmbOfFin_mem rfl q)).2
  exact {
    g := Fintype.card (MPVPhaseClass blocks)
    copies := fun j => (members j).card
    copies_pos := hpos
    enum := fun j q => enum j q
    repr := fun j => enum j ⟨0, hpos j⟩
    enum_phase := fun j q => hphase.mp ((henum j _).trans (henum j q).symm)
    blocks_not_equiv := fun j k hjk hdim hGPE => hjk <|
      (henum j _).symm.trans <| (hphase.mpr
        (MPVBlockPhaseEquiv.of_gaugePhaseEquiv_cast _ _ hdim hGPE)).trans (henum k _)
    regroup := fun f => by
      rw [← Finset.sum_fiberwise Finset.univ classOf f]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Finset.sum_map _ _ _).symm.trans
        (congrArg (fun s => ∑ k ∈ s, f k) (Finset.map_orderEmbOfFin_univ (members j) rfl)) }

/-- The distinguished first member of each concrete phase class is its chosen
representative.

This is the normalization used for the copy labelled $k=1$ in the proof of
Proposition 4.13 of arXiv:1606.00608, line 1898. -/
@[simp] theorem mpvPhaseClassData_enum_zero_eq_repr
    {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (j : Fin (mpvPhaseClassData blocks).g) :
    (mpvPhaseClassData blocks).enum j
        ⟨0, (mpvPhaseClassData blocks).copies_pos j⟩ =
      (mpvPhaseClassData blocks).repr j :=
  rfl

/-- The concrete phase-class representatives have distinct original indices.
Use the zeroth copy of each class in the enumeration equivalence. -/
theorem mpvPhaseClassData_repr_injective {r : ℕ} {dim : Fin r → ℕ}
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) :
    Function.Injective (mpvPhaseClassData blocks).repr := by
  let C := mpvPhaseClassData blocks
  intro i j hij
  have h : C.enumEquiv ⟨i, ⟨0, C.copies_pos i⟩⟩ = C.enumEquiv ⟨j, ⟨0, C.copies_pos j⟩⟩ := hij
  exact congrArg Sigma.fst (C.enumEquiv.injective h)

end MPSTensor
