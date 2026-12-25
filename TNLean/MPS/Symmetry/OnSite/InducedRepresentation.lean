/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.PhaseCover
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
public import Mathlib.GroupTheory.GroupAction.Defs
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.MPS.Transfer.Irreducible.PeriodicRotation
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible

/-!
# Several ground states: the symmetry acts by an induced representation

Let `A k` be finitely many normal tensors in the left-canonical gauge, no two of them related by a
gauge and a scalar, and let a unitary representation `U` of a group `G` on one site preserve the
span of their matrix product vectors. This is the situation of a Hamiltonian which commutes with
`U` and whose ground space on each ring is that span.

* `U g` takes `A k` to a unitary conjugate of `A (π g k)` times a phase, where `π` is an action of
  `G` on the labels (`MPSTensor.exists_permHom_twistedTensor`).
* Fix a label `k₀` with stabilizer `H`, and for each label `k` in its orbit an element `s k` of
  `G` with `π (s k) k₀ = k`. In a gauge adapted to these elements all tensors of the orbit have
  the bond space of `k₀`, and `U g` takes the tensor at `k` to the tensor at `π g k` conjugated by
  `V h` and multiplied by `χ h`. Here `V` is one projective unitary representation of `H`, `χ` one
  character of `H`, and `h` is determined by `g * s k = s (π g k) * h`
  (`MPSTensor.exists_induced_virtual_action`).

The adapted gauge at `k` is the tensor `A k₀` twisted by `U (s k)`.

## Source

arXiv:1010.3732, Section II.G, "Induced representations and the structure of systems with symmetry
breaking", and the appendix "Standard form for non-injective MPS under symmetries".
-/

@[expose] public section

open MPTensor Filter

open scoped Matrix BigOperators

namespace MPSTensor

variable {d D₁ D₂ D₃ : ℕ}

/-- Two tensors, possibly with different bond spaces, are related by a unitary between the bond
spaces and a phase. -/
def UnitaryPhaseEquiv (A : MPSTensor d D₁) (B : MPSTensor d D₂) : Prop :=
  ∃ (χ : ℂ) (X : Matrix (Fin D₁) (Fin D₂) ℂ), ‖χ‖ = 1 ∧ X * Xᴴ = 1 ∧ Xᴴ * X = 1 ∧
    ∀ i, A i = χ • (X * B i * Xᴴ)

namespace UnitaryPhaseEquiv

variable {A : MPSTensor d D₁} {B : MPSTensor d D₂} {C : MPSTensor d D₃}

theorem refl (A : MPSTensor d D₁) : UnitaryPhaseEquiv A A :=
  ⟨1, 1, by simp⟩

theorem symm (h : UnitaryPhaseEquiv A B) : UnitaryPhaseEquiv B A := by
  obtain ⟨χ, X, hχ, hX, hX', h⟩ := h
  refine ⟨χ⁻¹, Xᴴ, by simp [hχ], by simpa using hX', by simpa using hX, fun i ↦ ?_⟩
  have hne : χ ≠ 0 := Complex.ne_zero_of_norm_eq_one hχ
  rw [h i, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ hne, Matrix.conjTranspose_conjTranspose]
  calc B i = (Xᴴ * X) * B i * (Xᴴ * X) := by simp [hX']
    _ = _ := by simp only [Matrix.mul_assoc]

theorem trans (h : UnitaryPhaseEquiv A B) (h' : UnitaryPhaseEquiv B C) :
    UnitaryPhaseEquiv A C := by
  obtain ⟨χ, X, hχ, hX, hX', h⟩ := h
  obtain ⟨ξ, Y, hξ, hY, hY', h'⟩ := h'
  refine ⟨χ * ξ, X * Y, by simp [hχ, hξ], ?_, ?_, fun i ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY, Matrix.one_mul, hX]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX', Matrix.one_mul,
      hY']
  · rw [h i, h' i, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Twisting on the physical index preserves the relation. -/
theorem twistedTensor {G : Type*} [Monoid G] (h : UnitaryPhaseEquiv A B)
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    UnitaryPhaseEquiv (twistedTensor A U g) (MPSTensor.twistedTensor B U g) := by
  obtain ⟨χ, X, hχ, hX, hX', h⟩ := h
  refine ⟨χ, X, hχ, hX, hX', fun i ↦ ?_⟩
  simp only [MPSTensor.twistedTensor, h, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
    Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- The relation implies equality of the bond dimensions and gauge equivalence up to a phase. -/
theorem exists_gaugePhaseEquiv (h : UnitaryPhaseEquiv A B) :
    ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor (Fin d) (Fin n)) hdim) A) B := by
  obtain ⟨χ, X, hχ, hX, hX', h⟩ := h.symm
  have hdim : D₁ = D₂ := by
    have := Matrix.trace_mul_comm X Xᴴ
    rw [hX, hX', Matrix.trace_one, Matrix.trace_one] at this
    simpa using this.symm
  subst hdim
  exact ⟨rfl, ⟨X, Xᴴ, hX, hX'⟩, χ, Complex.ne_zero_of_norm_eq_one hχ, fun i ↦ by
    rw [cast_eq]; exact h i⟩

/-- For two left-canonical normal tensors, gauge equivalence up to a scalar is a unitary relation
up to a phase. -/
theorem of_gaugePhaseEquiv [NeZero D₁] (hA : IsLeftCanonical A) (hB : IsLeftCanonical B)
    (hBn : Kraus.IsNormal B) (hdim : D₁ = D₂)
    (h : GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor (Fin d) (Fin n)) hdim) A) B) :
    UnitaryPhaseEquiv A B := by
  subst hdim
  obtain ⟨X, χ, hχ, hX⟩ := exists_unitaryConj_gaugePhase_of_leftCanonical_irreducible h hA hB
    (isIrreducibleFamily_of_isNormal B hBn)
  exact symm ⟨χ, X, hχ, Matrix.mem_unitaryGroup_iff.1 X.property,
    Matrix.mem_unitaryGroup_iff'.1 X.property, hX⟩

end UnitaryPhaseEquiv

section Family

variable {ι : Type*} {dim : ι → ℕ} {A : (k : ι) → MPSTensor d (dim k)}

/-- At most one member of a separated family is related to a given tensor. -/
theorem BlocksNotGaugePhaseEquiv.eq_of_unitaryPhaseEquiv (hA : BlocksNotGaugePhaseEquiv A)
    {B : MPSTensor d D₁} {j k : ι} (hj : UnitaryPhaseEquiv B (A j))
    (hk : UnitaryPhaseEquiv B (A k)) : j = k := by
  by_contra hjk
  obtain ⟨hdim, h⟩ := (hj.symm.trans hk).exists_gaugePhaseEquiv
  exact hA j k hjk hdim h

/-- A left-canonical normal tensor whose matrix product vector lies in the span of those of a
separated family, at infinitely many lengths, is related to a member of the family. -/
theorem exists_unitaryPhaseEquiv_of_frequently_mem_span [Finite ι] [∀ k, NeZero (dim k)]
    (hNormal : ∀ k, Kraus.IsNormal (A k)) (hLeft : ∀ k, IsLeftCanonical (A k))
    (hA : BlocksNotGaugePhaseEquiv A) [NeZero D₁] {B : MPSTensor d D₁} (hB : Kraus.IsNormal B)
    (hBL : IsLeftCanonical B)
    (h : ∃ᶠ N in atTop, mpvState B N ∈
      Submodule.span ℂ (Set.range fun k ↦ mpvState (A k) N)) :
    ∃ k, UnitaryPhaseEquiv B (A k) := by
  by_contra! hNot
  let dim' : Option ι → ℕ := fun o ↦ o.elim D₁ dim
  let F : (o : Option ι) → MPSTensor d (dim' o) := fun o ↦ match o with
    | none => B
    | some k => A k
  have : ∀ o, NeZero (dim' o) := by
    rintro (_ | k)
    · exact ‹NeZero D₁›
    · exact inferInstanceAs (NeZero (dim k))
  obtain ⟨N₀, hLI⟩ := exists_eventually_linearIndependent_of_isNormal F
    (by rintro (_ | k) <;> [exact hB; exact hNormal k]) (by
      rintro (_ | j) (_ | k) hjk hdim hG
      · exact hjk rfl
      · exact hNot k (.of_gaugePhaseEquiv hBL (hLeft k) (hNormal k) hdim hG)
      · exact hNot j (UnitaryPhaseEquiv.of_gaugePhaseEquiv (hLeft j) hBL hB hdim hG).symm
      · exact hA j k (fun e ↦ hjk (congrArg some e)) hdim hG)
  obtain ⟨N, hmem, hN⟩ := (h.and_eventually (eventually_gt_atTop N₀)).exists
  exact (linearIndependent_option.1 (hLI N hN)).2 hmem

variable {G : Type} [Group G] {U : G →* Matrix (Fin d) (Fin d) ℂ}

/-- **A symmetry permutes the ground states.** If a unitary on-site representation maps the span
of the matrix product vectors of a separated family of left-canonical normal tensors into itself,
then it acts on the labels of the family, and it takes each tensor to a unitary conjugate of its
image times a phase. It suffices to have the invariance at infinitely many lengths for each group
element and label.

Source: arXiv:1010.3732, eq. `eq:sym:noninj:2223`, in the appendix on the standard form of
non-injective tensors. -/
theorem exists_permHom_twistedTensor [Finite ι] [∀ k, NeZero (dim k)]
    (hNormal : ∀ k, Kraus.IsNormal (A k)) (hLeft : ∀ k, IsLeftCanonical (A k))
    (hA : BlocksNotGaugePhaseEquiv A) (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSym : ∀ g k, ∃ᶠ N in atTop, mpvState (twistedTensor (A k) U g) N ∈
      Submodule.span ℂ (Set.range fun l ↦ mpvState (A l) N)) :
    ∃ π : G →* Equiv.Perm ι, ∀ g k, UnitaryPhaseEquiv (twistedTensor (A k) U g) (A (π g k)) := by
  have hex (g : G) (k : ι) : ∃ l, UnitaryPhaseEquiv (twistedTensor (A k) U g) (A l) :=
    exists_unitaryPhaseEquiv_of_frequently_mem_span hNormal hLeft hA
      (isNormal_rotatePhysical_isometry (Matrix.mem_unitaryGroup_iff'.1 (hU g)) (hNormal k))
      (isLeftCanonical_rotatePhysical _ _ (Matrix.mem_unitaryGroup_iff.1 (hU g)) (hLeft k))
      (hSym g k)
  choose π hπ using hex
  let act : G →* Function.End ι :=
    { toFun := π
      map_one' := funext fun k ↦ hA.eq_of_unitaryPhaseEquiv (hπ 1 k)
        (by rw [twistedTensor_one]; exact .refl _)
      map_mul' := fun g h ↦ funext fun k ↦ hA.eq_of_unitaryPhaseEquiv (hπ (g * h) k)
        (by
          have : twistedTensor (A k) U (g * h) =
              twistedTensor (twistedTensor (A k) U h) U g := twistedTensor_mul _ _ _ _
          rw [this]
          exact ((hπ h k).twistedTensor U g).trans (hπ g _)) }
  exact ⟨act.toHomPerm, hπ⟩

/-- A left-canonical normal tensor which each group element takes to a unitary conjugate of itself
times a phase carries a projective unitary representation, and the phases form a character.

Source: arXiv:1010.3732, the end of the appendix on the standard form of non-injective tensors. -/
theorem exists_unitary_projectiveRepresentation_of_unitaryPhaseEquiv {D : ℕ} [NeZero D]
    {A : MPSTensor d D} (hA : Kraus.IsNormal A)
    (hSym : ∀ g, UnitaryPhaseEquiv (twistedTensor A U g) A) :
    ∃ (χ : G →* ℂ) (ω : ScalarCocycle G) (V : ProjectiveRepresentation (D := D) ω),
      (∀ g, ‖χ g‖ = 1) ∧
      (∀ g, (V.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup (Fin D) ℂ) ∧
      ∀ g i, twistedTensor A U g i =
        χ g • ((V.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i * invMat (V.X g⁻¹)) := by
  choose χ X hχ hX hX' h using hSym
  let Y (g : G) : GL (Fin D) ℂ := ⟨X g, (X g)ᴴ, hX g, hX' g⟩
  have hY (g : G) (i : Fin d) : twistedTensor A U g i =
      χ g • ((Y g : Matrix (Fin D) (Fin D) ℂ) * A i * invMat (Y g)) := h g i
  obtain ⟨φ, ω₀, ρ₀, hρ₀⟩ := exists_projectiveRepresentation_of_isOnSiteSymmetricUpToPhase hA
    (U := U) fun g N ↦ ⟨χ g ^ N, fun σ ↦
      mpv_eq_pow_mul_of_cast_gaugePhase rfl (hY g) (σ := σ)⟩
  have hφ (g : G) : φ g = χ g := by
    have hne : χ g ≠ 0 := Complex.ne_zero_of_norm_eq_one (hχ g)
    have := (gauge_phase_unique_of_isNormal hA (X := (Y g)⁻¹) (Y := (ρ₀.X g⁻¹)⁻¹)
      (c := (χ g)⁻¹ * φ g) fun i ↦ by
        rw [mul_smul, inv_inv, inv_inv, ← hρ₀ g i, hY g i, inv_smul_smul₀ hne]).1
    rwa [inv_mul_eq_one₀ hne, eq_comm] at this
  obtain ⟨ω, V, hV⟩ := exists_projectiveRepresentation_of_virtual_covariance_smul hA φ Y
    fun g i ↦ by rw [hφ, hY g i]
  exact ⟨φ, ω, V, fun g ↦ by rw [hφ, hχ],
    fun g ↦ by rw [hV]; exact Matrix.mem_unitaryGroup_iff.2 (hX _),
    fun g i ↦ by rw [hV, inv_inv, hφ, hY g i]⟩

/-- **The symmetry acts on an orbit of ground states by an induced representation.** Let a unitary
on-site representation take each `A k` to a unitary conjugate of `A (π g k)` times a phase, and fix
a label `k₀` with stabilizer `H`. There are a character `χ` of `H` and a projective unitary
representation `V` of `H` on the bond space of `k₀` such that, for every choice of elements `s k`
with `π (s k) k₀ = k` for `k` in the orbit of `k₀`, the tensors `B k = U (s k) · A k₀` are unitarily
equivalent to the `A k` up to a phase, and

`U g · B k = χ h • V h⁻¹ (B (π g k)) (V h⁻¹)⁻¹`, where `g * s k = s (π g k) * h` with `h ∈ H`.

Source: arXiv:1010.3732, eqs. `eq:noninj:sym-oneblock`, `eq:noninj:gbeta-to-kgamma` and
`eq:app-noninj-sym:final-form-irrep`, `eq:app-noninj-sym:diagonal-part-irrep`. -/
theorem exists_induced_virtual_action {π : G →* Equiv.Perm ι}
    (hπ : ∀ g k, UnitaryPhaseEquiv (twistedTensor (A k) U g) (A (π g k)))
    (k₀ : ι) [NeZero (dim k₀)] (hNormal : Kraus.IsNormal (A k₀)) :
    let H : Subgroup G := (MulAction.stabilizer (Equiv.Perm ι) k₀).comap π
    ∃ (χ : H →* ℂ) (ω : ScalarCocycle H) (V : ProjectiveRepresentation (D := dim k₀) ω),
      (∀ h, ‖χ h‖ = 1) ∧
      (∀ h, (V.X h : Matrix (Fin (dim k₀)) (Fin (dim k₀)) ℂ) ∈
        Matrix.unitaryGroup (Fin (dim k₀)) ℂ) ∧
      ∀ s : ι → G, (∀ g, π (s (π g k₀)) k₀ = π g k₀) →
        (∀ g, UnitaryPhaseEquiv (twistedTensor (A k₀) U (s (π g k₀))) (A (π g k₀))) ∧
        ∀ g k, k ∈ Set.range (fun g' ↦ π g' k₀) → ∃ h : H, g * s k = s (π g k) * h ∧
          ∀ i, twistedTensor (twistedTensor (A k₀) U (s k)) U g i =
            χ h • ((V.X h⁻¹ : Matrix (Fin (dim k₀)) (Fin (dim k₀)) ℂ) *
              twistedTensor (A k₀) U (s (π g k)) i * invMat (V.X h⁻¹)) := by
  intro H
  have hH (h : H) : π h k₀ = k₀ := h.property
  obtain ⟨χ, ω, V, hχ, hV, hAct⟩ := exists_unitary_projectiveRepresentation_of_unitaryPhaseEquiv
    (U := U.comp H.subtype) hNormal fun h ↦ by
      have := hπ h k₀
      rwa [hH h] at this
  refine ⟨χ, ω, V, hχ, hV, fun s hs ↦ ⟨fun g ↦ ?_, ?_⟩⟩
  · have := hπ (s (π g k₀)) k₀
    rwa [hs g] at this
  · rintro g _ ⟨g', rfl⟩
    have hgg' : π g (π g' k₀) = π (g * g') k₀ := by rw [map_mul]; rfl
    let h : H := ⟨(s (π g (π g' k₀)))⁻¹ * (g * s (π g' k₀)), by
      change π _ k₀ = k₀
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs g',
        Equiv.Perm.inv_eq_iff_eq, hgg', hs]⟩
    have hh : g * s (π g' k₀) = s (π g (π g' k₀)) * h := (mul_inv_cancel_left _ _).symm
    refine ⟨h, hh, fun i ↦ ?_⟩
    have hA' : twistedTensor (A k₀) U h = χ h • fun j ↦
        (V.X h⁻¹ : Matrix (Fin (dim k₀)) (Fin (dim k₀)) ℂ) * A k₀ j * invMat (V.X h⁻¹) :=
      funext (hAct h)
    rw [← twistedTensor_mul, hh, twistedTensor_mul, hA']
    refine Eq.trans ?_ (congrArg (χ h • ·)
      (congrFun (twistedTensor_gaugeEquiv (A k₀) U (V.X h⁻¹) (s (π g (π g' k₀)))) i))
    simp only [twistedTensor, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

end Family

end MPSTensor
