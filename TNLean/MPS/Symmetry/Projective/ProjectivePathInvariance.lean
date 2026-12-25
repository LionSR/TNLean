/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UnitInterval
import QICLean.Analysis.Cohomology.ProjectiveUnitary
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cohomology along a continuous virtual projective path

At a fixed positive virtual dimension, the factor system of a continuous
family of projective matrices cannot change cohomology class. The argument
lifts the determinant of each virtual matrix through the finite covering
`z ↦ z ^ D` of the nonzero complex numbers. After determinant-one
normalization, the factor system takes values among the `D`th roots of
unity and is therefore constant along the interval.

This is the virtual-path part of Schuch–Pérez-García–Cirac,
arXiv:1010.3732, Section II.F.2. The module ends with the passage from local to global constancy
of a scalar cohomology class on a preconnected parameter space.
-/

@[expose] public section

section

namespace MPSTensor

open scoped ScalarCohomology
open scoped Matrix
open ScalarCohomology

/-- A continuous family of `D`th roots of unity on the unit interval is
constant. This is the discreteness step in the virtual-path argument of
arXiv:1010.3732, Section II.F.2. -/
theorem continuous_rootOfUnity_path_const
    {D : ℕ} (hD : 0 < D) (f : unitInterval → ℂ)
    (hf : Continuous f) (hpow : ∀ t, f t ^ D = 1)
    (s t : unitInterval) : f s = f t := by
  have hfinite : ({z : ℂ | z ^ D = 1} : Set ℂ).Finite := by
    convert (Polynomial.nthRootsFinset D (1 : ℂ)).finite_toSet using 1
    ext z
    exact (Polynomial.mem_nthRootsFinset hD (1 : ℂ)).symm
  have hmaps : Set.MapsTo f Set.univ {z : ℂ | z ^ D = 1} :=
    fun t _ => hpow t
  exact isPreconnected_univ.constant_of_mapsTo hfinite.isDiscrete
    hf.continuousOn hmaps (Set.mem_univ s) (Set.mem_univ t)

/-- Every continuous nonvanishing complex path has a continuous `D`th root
when `D>0`. The proof uses the `D`th-power covering of the punctured plane.
This is the determinant-lifting step in arXiv:1010.3732, Section II.F.2. -/
theorem exists_continuous_pow_root_path
    {D : ℕ} (hD : 0 < D) (d : unitInterval → ℂ)
    (hdcont : Continuous d) (hdnz : ∀ t, d t ≠ 0) :
    ∃ β : unitInterval → ℂ,
      Continuous β ∧ (∀ t, β t ^ D = d t) ∧ ∀ t, β t ≠ 0 := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
  let p : {z : ℂ // z ≠ 0} → {z : ℂ // z ≠ 0} :=
    fun z => ⟨z.val ^ D, pow_ne_zero D z.property⟩
  have hcover : IsCoveringMap p := isCoveringMap_npow D hDc
  let dpath : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨d t, hdnz t⟩, by fun_prop⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (d 0) hD
  have hznz : z ≠ 0 := by
    intro hz0
    exact hdnz 0 (by simpa [hz0, Nat.ne_of_gt hD] using hz.symm)
  let z₀ : {z : ℂ // z ≠ 0} := ⟨z, hznz⟩
  have hbase : p z₀ = dpath 0 := Subtype.ext hz
  let βpath := hcover.liftPath dpath z₀ hbase.symm
  refine ⟨fun t => (βpath t).val, ?_, ?_, ?_⟩
  · exact continuous_subtypeVal.comp βpath.continuous
  · intro t
    have hlift := congrArg Subtype.val
      (congrFun (hcover.liftPath_lifts dpath z₀ hbase.symm) t)
    exact hlift
  · intro t
    exact (βpath t).property

/-- Endpoint factor systems are cohomologous when their `D`th powers are
the determinant coboundary of a continuous nonvanishing path. This is the
algebraic core of the fixed-dimension obstruction argument in
arXiv:1010.3732, Section II.F.2. -/
theorem projectiveFactor_endpoints_cohomologous_of_det_path
    {G : Type} [Group G] {D : ℕ} (hD : 0 < D)
    (ω : unitInterval → ScalarCocycle G)
    (d : unitInterval → G → ℂ)
    (hωcont : ∀ g h, Continuous fun t => (ω t (g, h) : ℂ))
    (hdcont : ∀ g, Continuous fun t => d t g)
    (hdnz : ∀ t g, d t g ≠ 0)
    (hdet : ∀ t g h, d t g * d t h = (ω t (g, h) : ℂ) ^ D * d t (g * h)) :
    groupCohomology.IsMulCoboundary₂ (ω 1 / ω 0) := by
  apply (isMulCoboundary₂_div_iff _ _).mpr
  have hroot (g : G) : ∃ β : unitInterval → ℂ,
      Continuous β ∧ (∀ t, β t ^ D = d t g) ∧ ∀ t, β t ≠ 0 :=
    exists_continuous_pow_root_path hD (fun t => d t g) (hdcont g)
      (fun t => hdnz t g)
  choose β hβcont hβpow hβnz using hroot
  let η : unitInterval → G → G → ℂ := fun t g h =>
    (ω t (g, h) : ℂ) * β (g * h) t * (β g t * β h t)⁻¹
  have hηpow (t : unitInterval) (g h : G) : η t g h ^ D = 1 := by
    have hdeteq : β g t ^ D * β h t ^ D =
        (ω t (g, h) : ℂ) ^ D * β (g * h) t ^ D := by
      simpa only [hβpow] using hdet t g h
    calc
      η t g h ^ D = ((ω t (g, h) : ℂ) ^ D * β (g * h) t ^ D) *
          (β g t ^ D * β h t ^ D)⁻¹ := by
        simp only [η, mul_pow, inv_pow, mul_assoc]
      _ = (β g t ^ D * β h t ^ D) *
          (β g t ^ D * β h t ^ D)⁻¹ := by rw [← hdeteq]
      _ = 1 := by field_simp [hβnz g t, hβnz h t]
  have hηcont (g h : G) : Continuous fun t => η t g h := by
    have hden : Continuous fun t => β g t * β h t :=
      (hβcont g).mul (hβcont h)
    have hdennz : ∀ t, β g t * β h t ≠ 0 :=
      fun t => mul_ne_zero (hβnz g t) (hβnz h t)
    exact ((hωcont g h).mul (hβcont (g * h))).mul
      (hden.inv₀ hdennz)
  have hηeq (g h : G) : η 0 g h = η 1 g h :=
    continuous_rootOfUnity_path_const hD (fun t => η t g h)
      (hηcont g h) (fun t => hηpow t g h) 0 1
  let φ : G → Units ℂ := fun g =>
    Units.mk0 (β g 1 / β g 0)
      (div_ne_zero (hβnz g 1) (hβnz g 0))
  refine ⟨φ, ?_⟩
  intro g h
  apply Units.ext
  have hc := hηeq g h
  dsimp only [η] at hc
  change (ω 1 (g, h) : ℂ) =
    (β g 1 / β g 0) * (β h 1 / β h 0) *
      (β (g * h) 1 / β (g * h) 0)⁻¹ * (ω 0 (g, h) : ℂ)
  field_simp [hβnz g 0, hβnz h 0, hβnz (g * h) 1,
    hβnz g 1, hβnz h 1, hβnz (g * h) 0] at hc ⊢
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hc.symm

/-- **The class is constant along a continuous path of projective representations.** At a fixed
positive dimension, let the invertible matrices of the representation of each group element depend
continuously on the parameter. Then the two endpoint factor systems have the same class. The
matrices need not be unitary. Source: arXiv:1010.3732, Section II.F.2, lines 1000–1063. -/
theorem cohomologousTo_of_continuous_projectivePath
    {G : Type} [Group G] {D : ℕ} (hD : 0 < D) {ω : unitInterval → ScalarCocycle G}
    (ρ : ∀ t, ProjectiveRepresentation (D := D) (ω t))
    (hρ : ∀ g, Continuous fun t ↦ ((ρ t).X g : Matrix (Fin D) (Fin D) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep (ρ 1) hD)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep (ρ 0) hD)) := by
  refine (H2π_eq_iff_isMulCoboundary₂_div _ _).mpr
    (projectiveFactor_endpoints_cohomologous_of_det_path hD ω
      (fun t g ↦ ((ρ t).X g : Matrix (Fin D) (Fin D) ℂ).det)
      (ProjectiveRepresentation.continuous_factor_family hD ω ρ hρ)
      (fun g ↦ (hρ g).matrix_det) (fun t g ↦ ((ρ t).X g).det_ne_zero) fun t g h ↦ ?_)
  simpa only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] using
    congrArg Matrix.det ((ρ t).map_mul g h)

end MPSTensor

end

open scoped Topology ScalarCohomology in
/-- On a preconnected parameter space, locally constant classes of arbitrary
scalar two-cochains modulo coboundaries are constant. Applied to the unit
interval, this is the local-to-global step in SPC11, Appendix C. -/
theorem TNLean.Algebra.isMulCoboundary₂_div_of_eventually_at_all_points
    {G : Type} [Group G] {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (ω : T → G × G → ℂˣ)
    (hω : ∀ t₀, ∀ᶠ t in 𝓝 t₀, groupCohomology.IsMulCoboundary₂ (ω t / ω t₀))
    (t₁ t₀ : T) : groupCohomology.IsMulCoboundary₂ (ω t₁ / ω t₀) := by
  let f : T → (G × G → Rep.ofMulDistribMulAction G ℂˣ) ⧸
      groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G ℂˣ) :=
    fun t ↦ Submodule.Quotient.mk ((@Additive.ofMul ℂˣ) ∘ ω t)
  have hf : IsLocallyConstant f :=
    (IsLocallyConstant.iff_eventually_eq f).mpr
      (fun t₀ ↦ (hω t₀).mono
        (fun t ht ↦ (ScalarCohomology.isMulCoboundary₂_div_iff_quotient_mk_eq _ _).mp ht))
  exact (ScalarCohomology.isMulCoboundary₂_div_iff_quotient_mk_eq _ _).mpr
    (hf.apply_eq_of_preconnectedSpace t₁ t₀)
