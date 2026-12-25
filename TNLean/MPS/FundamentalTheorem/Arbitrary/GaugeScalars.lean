/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
public import TNLean.MPS.Operator.Fusion.ZipperUniqueness
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.FundamentalTheorem.WordModule.GaugeWordModule
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.BlockPermutation
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Arbitrary.GaugeConversions
import TNLean.MPS.FundamentalTheorem.Arbitrary.Proportional
import TNLean.MPS.FundamentalTheorem.Compression.AdmissibleBlock
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Kraus.Transfer
import QICLean.Channel.Peripheral.Projection.CesaroRecurrence

/-!
# The gauge scalars of admissible, normal and periodic blocks

For an admissible tensor `R` (irreducible, with a nonzero letter), every gauge scalar `c`
(`c • R` gauge related to `R`) is a root of unity; for a normal tensor of positive bond dimension
the only gauge scalar is `1`. For an irreducible block
whose transfer map has spectral radius one and peripheral spectrum the `m`-th roots of unity,
every gauge scalar satisfies `c ^ m = 1`, as do the scalars in the `ℤ_m`-gauge clause of the
periodic equal case.

The period is the one of `MPSTensor.IsSpectrallyPeriodic`, which records exactly the
three conditions: irreducible transfer map, spectral radius one, peripheral
spectrum the `m`-th roots of unity.

## Main results

* `MPSTensor.exists_pos_pow_eq_one_of_mem_gaugeScalars`.
* `MPSTensor.gaugeScalars_eq_singleton_one_of_isNormal`.
* `MPSTensor.IsSpectrallyPeriodic.pow_eq_one_of_mem_gaugeScalars`.
* `MPSTensor.gaugeScalarsSubgroup`, `MPSTensor.gaugeScalars_eq_image_gaugeScalarsSubgroup`,
  `MPSTensor.finite_gaugeScalars`, `MPSTensor.finite_gaugeScalarsSubgroup`: the gauge scalars of
  an admissible tensor form a finite subgroup of `ℂˣ`.
* `MPSTensor.gaugeScalars`,
  `MPSTensor.forall_sum_pow_mul_mpv_eq_iff_exists_equiv_eq_and_div_mem_gaugeScalars`: grouping into
  classes: the form of the classical theorems.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, arXiv:1708.00029, lines 248–261 (periodic blocks).

## Normal blocks: blocks and weights agree exactly

In the class form for weighted sums with every representative normal of positive bond dimension, the
gauge scalars are trivial, so two weighted sums agree at every positive length exactly when a
bijection of the index sets preserves the classes and the weights. This is the block-and-weight form
of the fundamental theorem for canonical forms.

### Main results

* `MPSTensor.forall_sum_pow_mul_mpv_eq_iff_exists_equiv_eq_and_eq_of_isNormal`.

### References

* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608 (canonical forms); Molnár, Ge,
  Schuch, Cirac, arXiv:1706.07329 (the same form for canonical forms of matrix product states).
-/

@[expose] public section

open MPTensor

section ClassForm

/-!
## Grouping into classes: the form of the classical theorems

Let `(R j)_{j ∈ J}` be admissible tensors, pairwise not related by a scalar and a gauge. A tensor
whose states are `∑_s μ_s ^ N V_N(R_{j(s)})`, for a finite index set with a class map `j` and
nonzero weights `μ`, is compared with a second datum `(j', μ')` of the same kind: the two sums
agree at every positive length exactly when there is a bijection `τ` of the index sets with
`j'(τ s) = j(s)` and `μ_s / μ'_{τ s}` a gauge scalar of `R_{j(s)}`. In words: the blocks agree class
by class with multiplicities, and the weights agree up to the gauge scalars of each class.

### Main definitions

* `MPSTensor.gaugeScalars`: the gauge scalars `Sc(A) = {c | c • A ≃ A}` of a tensor.

### Main results

* `MPSTensor.forall_sum_pow_mul_mpv_eq_iff_exists_equiv_eq_and_div_mem_gaugeScalars`.
-/

namespace MPSTensor

variable {d : ℕ}

/-- The **gauge scalars** of a tensor `A`: the complex numbers `c` with `c • A` gauge related to
`A` (written `Sc(R)`). -/
def gaugeScalars {D : ℕ} (A : MPSTensor d D) : Set ℂ :=
  {c | IsGaugeRelated (c • A) A}

/-- **Classes of factors for weighted sums.** For admissible representatives `R j`, pairwise not
related by a scalar and a gauge, two weighted sums `∑_s μ_s ^ N V_N(R_{cls s})` and `∑_t μ'_t ^ N
V_N(R_{cls' t})` with nonzero weights agree at every positive length exactly when a bijection `τ` of
the index types preserves the classes and sends each weight to one differing from it by a gauge
scalar of its class. -/
theorem forall_sum_pow_mul_mpv_eq_iff_exists_equiv_eq_and_div_mem_gaugeScalars {J : Type*}
    {DR : J → ℕ} {R : ∀ j, MPSTensor d (DR j)}
    (hadm : ∀ j, IsAdmissible (R j))
    (hsep : ∀ j j', j ≠ j' → ∀ c : ℂ, ¬ IsGaugeRelated (c • R j) (R j'))
    {I K : Type*} [Fintype I] [Fintype K] (cls : I → J) (cls' : K → J) {μ : I → ℂ}
    {μ' : K → ℂ} (hμ : ∀ s, μ s ≠ 0) (hμ' : ∀ t, μ' t ≠ 0) :
    (∀ N, 0 < N → ∀ σ : Fin N → Fin d,
        ∑ s, μ s ^ N * mpv (R (cls s)) σ = ∑ t, μ' t ^ N * mpv (R (cls' t)) σ) ↔
      ∃ τ : I ≃ K, ∀ s, cls' (τ s) = cls s ∧ μ s / μ' (τ s) ∈ gaugeScalars (R (cls s)) := by
  have key : ∀ (a b : ℂ), b ≠ 0 → ∀ j j',
      IsGaugeRelated (a • R j) (b • R j') ↔ j' = j ∧ a / b ∈ gaugeScalars (R j) := by
    intro a b hb j j'
    constructor
    · intro h
      have h' : IsGaugeRelated ((a / b) • R j) (R j') := by
        have := h.smul b⁻¹
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, inv_mul_eq_div] at this
      by_cases hj : j = j'
      · subst hj
        exact ⟨rfl, h'⟩
      · exact absurd h' (hsep j j' hj _)
    · rintro ⟨rfl, hc⟩
      have h := IsGaugeRelated.smul hc b
      have hab : b * (a / b) = a := by field_simp
      rwa [smul_smul, hab] at h
  exact (forall_sum_pow_mul_mpv_eq_iff_exists_equiv_isGaugeRelated (C := fun s => R (cls s))
    (C' := fun t => R (cls' t)) (fun s => hadm _) (fun t => hadm _) hμ hμ').trans
    (exists_congr fun τ => forall_congr' fun s => key _ _ (hμ' (τ s)) _ _)

end MPSTensor

end ClassForm

section GaugeScalars

section

open scoped Matrix

namespace MPSTensor

variable {d D : ℕ} {R : MPSTensor d D} {c : ℂ}

/-- If a word with nonzero trace has length `n`, every gauge scalar satisfies `c ^ n = 1`: the trace
of a word `w` on `c • R` is `c ^ |w| tr R^w`, and equals `tr R^w`. -/
private theorem pow_length_eq_one_of_mem_gaugeScalars (hc : c ∈ gaugeScalars R)
    {w : List (Fin d)} (hw : Matrix.trace (Kraus.evalWord R w) ≠ 0) : c ^ w.length = 1 := by
  have h := IsGaugeRelated.trace_evalWord_eq hc w
  rw [show c • R = fun i => c • R i from rfl, Kraus.evalWord_smul, Matrix.trace_smul,
    smul_eq_mul] at h
  exact mul_right_cancel₀ hw (h.trans (one_mul _).symm)

/-- **Gauge scalars are roots of unity.** Every gauge scalar of an admissible tensor is a root of
unity. -/
theorem exists_pos_pow_eq_one_of_mem_gaugeScalars (hadm : IsAdmissible R) (hc : c ∈ gaugeScalars R)
    : ∃ n : ℕ, 0 < n ∧ c ^ n = 1 := by
  obtain ⟨w, hw, htr⟩ := exists_ne_nil_and_trace_evalWord_ne_zero hadm
  exact ⟨w.length, List.length_pos_of_ne_nil hw, pow_length_eq_one_of_mem_gaugeScalars hc htr⟩

/-- **Normal tensors have trivial gauge scalars.** A normal tensor of positive bond dimension has
`1` as its only gauge scalar. -/
theorem gaugeScalars_eq_singleton_one_of_isNormal (hR : Kraus.IsNormal R) (hD : 0 < D) :
    gaugeScalars R = {1} := by
  have : NeZero D := ⟨hD.ne'⟩
  ext c
  rw [Set.mem_singleton_iff]
  constructor
  · intro hc
    obtain ⟨X, hX⟩ := isGaugeRelated_iff_gaugeEquiv.1 hc
    exact (gauge_phase_unique_of_isNormal hR (X := 1) (Y := X⁻¹) fun i => by simpa using hX i).1
  · rintro rfl
    change IsGaugeRelated ((1 : ℂ) • R) R
    rw [one_smul]
    exact IsGaugeRelated.refl R

/-- **Gauge scalars of a periodic block.** For a block with irreducible transfer map of spectral
radius one and peripheral spectrum the `m`-th roots of unity, every gauge scalar is an `m`-th root
of unity. -/
theorem IsSpectrallyPeriodic.pow_eq_one_of_mem_gaugeScalars {m : ℕ}
    (hR : IsSpectrallyPeriodic m R) (hc : c ∈ gaugeScalars R) : c ^ m = 1 := by
  have hc' : IsGaugeRelated (c • R) R := hc
  have hnorm := norm_eq_one_of_isGaugeRelated_smul hR.spectral_radius_one hR.spectral_radius_one
    hc'.symm
  -- `1` is a peripheral eigenvalue; let `v` be an eigenvector
  have h1 : (1 : ℂ) ∈ peripheralEigenvalues (Kraus.mapLM (ι := Fin d) (n := Fin D) R) := by
    rw [hR.peripheral_eq]
    exact one_pow m
  obtain ⟨v, hv⟩ := h1.1.exists_hasEigenvector
  obtain ⟨X, Y, hXY, hYX, hint⟩ := hc'
  have hY : ∀ i, R i * Y = c • (Y * R i) := fun i => by
    calc R i * Y = Y * (X * R i) * Y := by
          rw [← Matrix.mul_assoc, hYX, Matrix.one_mul]
      _ = Y * ((c • R) i * X) * Y := by rw [hint]
      _ = c • (Y * R i * (X * Y)) := by
          simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = c • (Y * R i) := by rw [hXY, Matrix.mul_one]
  -- `c` is an eigenvalue, with eigenvector `Y v`
  have hEY : Kraus.mapLM (ι := Fin d) (n := Fin D) R (Y * v) = c • (Y * v) := by
    have hEv := Module.End.mem_eigenspace_iff.mp hv.1
    rw [one_smul, Kraus.transferMap_apply] at hEv
    conv_rhs => rw [← hEv, Matrix.mul_sum, Finset.smul_sum]
    rw [Kraus.transferMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, hY i]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hYv : Y * v ≠ 0 := fun h0 => hv.2 (by
    rw [← Matrix.one_mul v, ← hXY, Matrix.mul_assoc, h0, Matrix.mul_zero])
  have hmem : c ∈ peripheralEigenvalues (Kraus.mapLM (ι := Fin d) (n := Fin D) R) :=
    ⟨hasEigenvalue_of_eigenvector_eq _ c _ hEY hYv, hnorm⟩
  rw [hR.peripheral_eq] at hmem
  exact hmem

/-! ### The group of gauge scalars -/

/-- The units among the gauge scalars of `R`, a subgroup of `ℂˣ`: if
`c R ≃ R` and `c' R ≃ R`, then `c c' R ≃ c R ≃ R`, and `c⁻¹ R ≃ c⁻¹ c R = R`. -/
def gaugeScalarsSubgroup {D : ℕ} (R : MPSTensor d D) : Subgroup ℂˣ where
  carrier := {u | (u : ℂ) ∈ gaugeScalars R}
  mul_mem' {u v} hu hv := by
    have hu' : IsGaugeRelated ((u : ℂ) • R) R := hu
    have hv' : IsGaugeRelated ((v : ℂ) • R) R := hv
    change IsGaugeRelated (((u * v : ℂˣ) : ℂ) • R) R
    rw [Units.val_mul, ← smul_smul]
    exact (hv'.smul (u : ℂ)).trans hu'
  one_mem' := by
    change IsGaugeRelated (((1 : ℂˣ) : ℂ) • R) R
    rw [Units.val_one, one_smul]
    exact IsGaugeRelated.refl R
  inv_mem' {u} hu := by
    have hu' : IsGaugeRelated ((u : ℂ) • R) R := hu
    change IsGaugeRelated (((u⁻¹ : ℂˣ) : ℂ) • R) R
    have h := (hu'.smul ((u⁻¹ : ℂˣ) : ℂ)).symm
    rwa [smul_smul, Units.inv_mul, one_smul] at h

/-- `0` is not a gauge scalar of a tensor with a nonzero letter. -/
theorem zero_notMem_gaugeScalars (hlet : ∃ i, R i ≠ 0) : (0 : ℂ) ∉ gaugeScalars R := by
  intro h0
  have h : IsGaugeRelated ((0 : ℂ) • R) R := h0
  obtain ⟨i, hi⟩ := hlet
  exact hi ((h.forall_eq_zero_iff.1 fun j => by rw [Pi.smul_apply, zero_smul]) i)

/-- **Gauge scalars form a group.** For a tensor with a nonzero letter,
the gauge scalars are exactly the image of the subgroup `gaugeScalarsSubgroup R` of `ℂˣ`. -/
theorem gaugeScalars_eq_image_gaugeScalarsSubgroup (hlet : ∃ i, R i ≠ 0) :
    gaugeScalars R = ((↑) : ℂˣ → ℂ) '' (gaugeScalarsSubgroup R : Set ℂˣ) := by
  ext c
  constructor
  · intro hc
    have hc0 : c ≠ 0 := fun h => zero_notMem_gaugeScalars hlet (h ▸ hc)
    exact ⟨Units.mk0 c hc0, hc, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu

/-- **Gauge scalars are finite.** An admissible tensor has finitely
many gauge scalars: all of them are `|w|`-th roots of unity for one nonempty word `w` with
`tr R^w ≠ 0`. -/
theorem finite_gaugeScalars (hadm : IsAdmissible R) :
    (gaugeScalars R).Finite := by
  obtain ⟨w, hw, htr⟩ := exists_ne_nil_and_trace_evalWord_ne_zero hadm
  have hn : 0 < w.length := List.length_pos_of_ne_nil hw
  refine (Polynomial.nthRoots w.length (1 : ℂ)).toFinset.finite_toSet.subset fun c hc => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  exact pow_length_eq_one_of_mem_gaugeScalars hc htr

/-- **The group of gauge scalars is finite.** For an admissible
tensor, the subgroup `gaugeScalarsSubgroup R` of `ℂˣ` is finite. -/
theorem finite_gaugeScalarsSubgroup (hadm : IsAdmissible R) : Finite (gaugeScalarsSubgroup R) :=
  ((finite_gaugeScalars hadm).preimage Units.val_injective.injOn).to_subtype

end MPSTensor

end

section

namespace MPSTensor

variable {d : ℕ}

/-- **Blocks and weights for normal representatives.** For normal representatives `R j` of positive
bond dimension, pairwise not related by a scalar and a gauge, two weighted sums `∑_s μ_s ^ N
V_N(R_{cls s})` and `∑_t μ'_t ^ N V_N(R_{cls' t})` with nonzero weights agree at every positive
length exactly when a bijection `τ` of the index types preserves the classes and the weights. -/
theorem forall_sum_pow_mul_mpv_eq_iff_exists_equiv_eq_and_eq_of_isNormal {J : Type*}
    {DR : J → ℕ} {R : ∀ j, MPSTensor d (DR j)} (hR : ∀ j, Kraus.IsNormal (R j))
    (hD : ∀ j, 0 < DR j)
    (hsep : ∀ j j', j ≠ j' → ∀ c : ℂ, ¬ IsGaugeRelated (c • R j) (R j'))
    {I K : Type*} [Fintype I] [Fintype K] (cls : I → J) (cls' : K → J) {μ : I → ℂ}
    {μ' : K → ℂ} (hμ : ∀ s, μ s ≠ 0) (hμ' : ∀ t, μ' t ≠ 0) :
    (∀ N, 0 < N → ∀ σ : Fin N → Fin d,
        ∑ s, μ s ^ N * mpv (R (cls s)) σ = ∑ t, μ' t ^ N * mpv (R (cls' t)) σ) ↔
      ∃ τ : I ≃ K, ∀ s, cls' (τ s) = cls s ∧ μ' (τ s) = μ s := by
  refine (forall_sum_pow_mul_mpv_eq_iff_exists_equiv_eq_and_div_mem_gaugeScalars
    (fun j => .of_isNormal (hR j) (hD j)) hsep cls cls' hμ hμ').trans
      (exists_congr fun τ => forall_congr' fun s => and_congr_right fun _ => ?_)
  rw [gaugeScalars_eq_singleton_one_of_isNormal (hR _) (hD _), Set.mem_singleton_iff,
    div_eq_one_iff_eq (hμ' (τ s)), eq_comm]

end MPSTensor

end

end GaugeScalars
