/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
import QICLean.Analysis.Projection.OverlapMatrix
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GramInverseConvergence
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.ParentHamiltonian.BoundaryMap.SectorGram
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# Independence of periodic tensor boundary spaces

For a normalized periodic tensor, the primitive cyclic sectors supply bounded
virtual preimages of every original-chain boundary vector: a length is a
multiple of the period and one of finitely many remainders, and for each
remainder the bound holds with a constant independent of the length. Thus the
preimage bound holds at every sufficiently large original length, rather than
only at blocked lengths.

For two inequivalent periodic tensors, the original mixed-transfer operator
has spectral radius below one. Its powers therefore tend to zero; the
preimage bounds convert this into uniform decay of the boundary-space angle.
A finite family consequently has independent boundary spaces eventually.

This follows the boundary normalization and mixed-transfer argument in
Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint, equations C1C2 and limP12,
using the cyclic decomposition of arXiv:1708.00029, Lemma bdcf. The conclusions
concern normalized periodic generating tensors; no purity classification is
asserted here.

It also contains the following results.

* `MPSTensor.map_groundSpace_le_of_isometric_cointertwiner`,
  `MPSTensor.IsPeriodic.not_gaugePhaseEquiv_of_primitive_corners`: separation of corners belonging
  to distinct periodic tensors.
-/

@[expose] public section

open MPTensor

section PeriodicGroundSpaceIndependence

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
open Filter
namespace MPSTensor
variable {α : Type*} [Fintype α] {D : ℕ}

/-- Every sufficiently long original-chain boundary vector of a normalized
periodic tensor has a uniformly bounded virtual preimage. This holds at all
residue lengths, without injectivity of the full boundary map.
Source: the boundary normalization argument in Nachtergaele,
arXiv:cond-mat/9410110, proof of Lemma disjoint, equations C1C2 and limP12,
combined with arXiv:1708.00029, Lemma bdcf. -/
theorem IsPeriodic.exists_eventually_groundSpaceMapES_preimage_norm_le
    {m : ℕ} {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ x ∈ ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap), ∃ u, groundSpaceMapES A n u = x ∧ ‖u‖ ≤ C * ‖x‖ := by
  classical
  let _ : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
  obtain ⟨dim, hdim, B, P, V, ρ, hP, hρ, hDistinct, -, hSum, -, -, hV, hInt, -⟩ :=
    hA.exists_cyclic_primitive_sector_resolution
  let _ : ∀ j, NeZero (dim j) := fun j ↦ ⟨Nat.ne_of_gt (hdim j)⟩
  choose C hC hLift using exists_eventually_boundary_lift_of_primitive_sectors
    A B V ρ hP hρ hDistinct (by simpa only [hV] using hSum)
  -- A length is a multiple of the period and one of finitely many remainders.
  refine ⟨∑ r : Fin m, C r, Finset.sum_pos (fun r _ ↦ hC r) Finset.univ_nonempty, ?_⟩
  have hdiv : Tendsto (· / m) atTop atTop := Nat.tendsto_div_const_atTop (NeZero.ne m)
  filter_upwards [hdiv.eventually (eventually_all.2 fun r : Fin m ↦ hLift r)] with n hn
  let r : Fin m := ⟨n % m, Nat.mod_lt n hA.period_pos⟩
  have heq : n / m * m + r = n := Nat.div_add_mod' n m
  have h := hn r (n / m * m) (Kraus.blockConfigEquiv α (n / m) m).symm
    fun j ↦ evalWord_mul_eq_of_block_intertwine (hInt j) _
  rw [heq] at h
  intro x hx
  obtain ⟨u, hu, hle⟩ := h x hx
  exact ⟨u, hu, hle.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun r : Fin m ↦ C r) (fun r _ ↦ (hC r).le)
      (Finset.mem_univ r)) (norm_nonneg x))⟩

/-- Gauge-phase inequivalent normalized periodic tensors have uniformly
vanishing overlaps between their original local boundary spaces. Their
periods may differ. No inequivalence of blocked corners is assumed.
Source: the mixed-transfer and boundary normalization argument in
Nachtergaele, arXiv:cond-mat/9410110, proof of Lemma disjoint,
equations C1C2 and limP12. This is a statement about periodic generating
tensors and does not assert purity of their associated states. -/
theorem IsPeriodic.eventually_norm_inner_map_groundSpace_le_of_inequivalent
    {D₂ m m₂ : ℕ} {A : MPTensor α (Fin D)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m A) (hB : IsPeriodic m₂ B)
    (hDistinct : ∀ e : D₂ = D, ¬ GaugePhaseEquiv (e ▸ B) A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap), ∀ y ∈ ((groundSpace B n).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap),
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖ := by
  classical
  let _ : NeZero D := ⟨hA.bondDim_ne_zero⟩
  let _ : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  have hgap := mixedMapSpectralRadius_lt_one_of_inequivalent_of_irreducible_TP B A
    hB.irreducible hA.irreducible hB.leftCanonical hA.leftCanonical hDistinct
  obtain ⟨C, hC, hLiftA⟩ := hA.exists_eventually_groundSpaceMapES_preimage_norm_le
  obtain ⟨C₂, hC₂, hLiftB⟩ := hB.exists_eventually_groundSpaceMapES_preimage_norm_le
  have hDecay : Tendsto (fun n => C *
      ‖(groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)‖ * C₂)
      atTop (nhds 0) := by
    simpa only [norm_zero, mul_zero, zero_mul] using
      (tendsto_const_nhds.mul
        (adjoint_groundSpaceMapES_comp_tendsto_zero_of_spectralRadius_lt_one A B hgap).norm).mul
        tendsto_const_nhds
  filter_upwards [hLiftA, hLiftB, (tendsto_order.1 hDecay).2 ε hε] with n hAn hBn hn
  intro x hx y hy
  obtain ⟨u, hu, hUnorm⟩ := hAn x hx
  obtain ⟨v, hv, hVnorm⟩ := hBn y hy
  rw [← hu, ← hv, ← ContinuousLinearMap.adjoint_inner_right]
  have h := (norm_inner_le_norm (𝕜 := ℂ) u
    (((groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)) v)).trans
    (mul_le_mul_of_nonneg_left
      (((groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)).le_opNorm v)
      (norm_nonneg u))
  have hbound : ‖u‖ *
      (‖(groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)‖ * ‖v‖) ≤
      (C * ‖(groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)‖ * C₂) *
        ‖x‖ * ‖y‖ := by
    calc
      _ ≤ (C * ‖x‖) *
          (‖(groundSpaceMapES A n).adjoint.comp (groundSpaceMapES B n)‖ * (C₂ * ‖y‖)) :=
        mul_le_mul hUnorm (mul_le_mul_of_nonneg_left hVnorm (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC.le (norm_nonneg _))
      _ = _ := by ring
  simpa only [ContinuousLinearMap.comp_apply, hu, hv] using
    h.trans (hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)) (norm_nonneg y)))

/-- A finite family of pairwise gauge-phase inequivalent normalized periodic
tensors has independent original-chain boundary spaces at every sufficiently
large length. No common period or additional dimension hypothesis is needed.
Source: the mixed-transfer argument of Nachtergaele,
arXiv:cond-mat/9410110, Lemma disjoint, followed by the lower Gram estimate
of Lemma overlapestimate, lines 2109--2175. -/
theorem eventually_map_groundSpace_iSupIndep_of_isPeriodic
    {ι : Type*} [Finite ι] {dim : ι → ℕ}
    (A : ∀ j, MPTensor α (Fin (dim j))) (m : ι → ℕ)
    (hA : ∀ j, IsPeriodic (m j) (A j))
    (hDistinct : BlocksNotGaugePhaseEquiv A) :
    ∀ᶠ n in atTop, iSupIndep (fun j => ((groundSpace (A j) n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap)) := by
  classical
  apply Submodule.eventually_iSupIndep_of_pairwise_overlap
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun hij =>
      (hA i).eventually_norm_inner_map_groundSpace_le_of_inequivalent
        (hA j) (hDistinct.forall_ne_transport i j hij) hε] with n hn
  exact fun i j hij => hn i j hij

end MPSTensor

end PeriodicGroundSpaceIndependence

section PeriodicCornerSeparation

/-!
## Separation of corners belonging to distinct periodic tensors

An isometric corner with a letter intertwiner has its boundary spaces
contained in those of the original tensor. If two primitive blocked corners
were equivalent up to gauge and phase, their boundary spaces would agree.
A nonzero vector in this common space, reindexed into the original site
coordinates, would then belong to both original boundary spaces. The
vanishing original-chain angle for inequivalent periodic tensors excludes
this possibility.

The result concerns arbitrary common positive blocking lengths and literal
isometric corners. It does not infer corner separation from the names of the
blocks or from inequivalence at a single finite volume.

Sources: arXiv:1708.00029, Lemma bdcf;
Nachtergaele, arXiv:cond-mat/9410110, proof of Lemma disjoint, equations
C1C2 and limP12.
-/

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Frobenius ComplexOrder
open Filter
namespace MPSTensor
variable {α : Type*} [Fintype α] {D E D₂ F L : ℕ}

omit [Fintype α] in
/-- An isometric virtual embedding with the adjoint letter intertwiner
places every sector boundary vector in the original boundary space.
Source: arXiv:1708.00029, Lemma bdcf and equation Aoffdiag. -/
theorem map_groundSpace_le_of_isometric_cointertwiner [Finite α]
    (A : MPTensor α (Fin D)) (B : MPTensor α (Fin E)) (V : Matrix (Fin D) (Fin E) ℂ)
    (hV : Vᴴ * V = 1) (hInt : ∀ i, Vᴴ * A i = B i * Vᴴ) (N : ℕ) :
    ((groundSpace B N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ ((groundSpace A N).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  have : Fintype α := Fintype.ofFinite α
  have hEmbed (Y : Matrix (Fin E) (Fin E) ℂ) :
      groundSpaceMap A N (V * Y * Vᴴ) = groundSpaceMap B N Y := by
    ext σ
    simp only [groundSpaceMap_apply]
    have hWord := Kraus.evalWord_intertwine B A Vᴴ (fun i => (hInt i).symm) (List.ofFn σ)
    calc
      _ = Matrix.trace (Vᴴ * (Kraus.evalWord A (List.ofFn σ) * V * Y)) := by
        simpa only [Matrix.mul_assoc] using
          Matrix.trace_mul_comm (Kraus.evalWord A (List.ofFn σ) * V * Y) Vᴴ
      _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hWord, Matrix.mul_assoc,
          Matrix.mul_assoc (Kraus.evalWord B (List.ofFn σ)) Vᴴ (V * Y),
          ← Matrix.mul_assoc Vᴴ V Y, hV, Matrix.one_mul]
  rw [← range_groundSpaceMapES, ← range_groundSpaceMapES]
  rintro _ ⟨u, rfl⟩
  obtain ⟨Y, rfl⟩ := (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)).surjective u
  refine ⟨Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) (V * Y * Vᴴ), ?_⟩
  change groundSpaceMapES A N (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
    (V * Y * Vᴴ)) = groundSpaceMapES B N (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E) Y)
  rw [groundSpaceMapES_frobeniusEquivEuclidean_apply,
    groundSpaceMapES_frobeniusEquivEuclidean_apply, hEmbed]

/-- Primitive corners of gauge-phase inequivalent normalized periodic
original tensors cannot be gauge-phase equivalent at a common positive
blocking length. Only one corner requires a primitive faithful witness.
Source: arXiv:1708.00029, Lemma bdcf;
Nachtergaele, arXiv:cond-mat/9410110, proof of Lemma disjoint, equations
C1C2 and limP12. The proof uses original-chain boundary-space separation,
not an unproved separation assumption on compressed sectors. -/
theorem IsPeriodic.not_gaugePhaseEquiv_of_primitive_corners
    [NeZero E] {m m₂ : ℕ} {A : MPTensor α (Fin D)} {A' : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m A) (hA' : IsPeriodic m₂ A')
    (hDistinct : ∀ e : D₂ = D, ¬ GaugePhaseEquiv (e ▸ A') A)
    (hL : 0 < L) (B : MPTensor (Fin L → α) (Fin E))
    (C : MPTensor (Fin L → α) (Fin F))
    (V : Matrix (Fin D) (Fin E) ℂ) (W : Matrix (Fin D₂) (Fin F) ℂ)
    {ρ : Matrix (Fin E) (Fin E) ℂ} (hB : Kraus.HasComplementaryFixedPointGap B ρ)
    (hρ : ρ.PosDef)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (hInt : ∀ i, Vᴴ * Kraus.block A L i = B i * Vᴴ)
    (hInt' : ∀ i, Wᴴ * Kraus.block A' L i = C i * Wᴴ) :
    ∀ e : F = E, ¬ GaugePhaseEquiv (e ▸ C) B := by
  classical
  intro e hGauge
  subst F
  have hCLength : Tendsto (fun n : ℕ => n * L) atTop atTop :=
    tendsto_id.atTop_mul_one_le (fun _ => hL)
  have hAngle := hCLength.eventually
    (hA.eventually_norm_inner_map_groundSpace_le_of_inequivalent hA' hDistinct
      (show (0 : ℝ) < 1 / 2 by norm_num))
  have hInject := hB.eventually_groundSpaceMapES_injective_and_inverseGram_bound hρ
    (a := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N, hN, hInj, hInverse⟩ := (hAngle.and hInject).exists
  let u : EuclideanSpace ℂ (Fin E × Fin E) :=
    Matrix.frobeniusEquivEuclidean (Fin E) (Fin E) 1
  let x := groundSpaceMapES B N u
  have hx : x ∈ ((groundSpace B N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    rw [← range_groundSpaceMapES]
    exact ⟨u, rfl⟩
  have hxne : x ≠ 0 := by
    intro hz
    have hu : u = 0 := hInj (by simpa only [map_zero, x] using hz)
    have h1 : (1 : Matrix (Fin E) (Fin E) ℂ) = 0 :=
      (Matrix.frobeniusEquivEuclidean (Fin E) (Fin E)).injective (by
        simpa only [map_zero, u] using hu)
    exact one_ne_zero h1
  have hxC : x ∈ ((groundSpace C N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    have hGauge' : GaugePhaseEquiv C B := by simpa using hGauge
    rw [hGauge'.groundSpace_eq N]
    exact hx
  let U := blockedConfigLinearIsometryEquiv (α := α) N L
  have hxA : U x ∈ ((groundSpace A (N * L)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    rw [← map_groundSpace_blockTensor_map A L N]
    exact ⟨x, map_groundSpace_le_of_isometric_cointertwiner
      (Kraus.block A L) B V hV hInt N hx, rfl⟩
  have hxA' : U x ∈ ((groundSpace A' (N * L)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    rw [← map_groundSpace_blockTensor_map A' L N]
    exact ⟨x, map_groundSpace_le_of_isometric_cointertwiner
      (Kraus.block A' L) C W hW hInt' N hxC, rfl⟩
  have h := hN (U x) hxA (U x) hxA'
  rw [U.inner_map_map, U.norm_map] at h
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x)] at h
  nlinarith only [h, norm_pos_iff.mpr hxne]

end MPSTensor

end PeriodicCornerSeparation
