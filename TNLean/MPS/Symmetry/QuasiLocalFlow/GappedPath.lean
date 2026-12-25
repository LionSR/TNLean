/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateClass

/-!
# The cohomology class along a gapped symmetric path of interactions

Let `h(γ)`, `0 ≤ γ ≤ 1`, be a continuous path of two-site interactions whose Hamiltonians commute
with an on-site symmetry and, on the rings of `N ≥ N₀` sites, have a gap above the ground energy
bounded below uniformly in `γ` and `N`. If the ground spaces at the two ends of the path are, on
sufficiently long rings, spanned by the periodic states of two normal matrix product tensors, then
the virtual projective representations of the two tensors have the same class in `H²(G, ℂˣ)`.

Nothing is assumed about the ground states between the two ends: they need not be matrix product
states. The theorem of
`TNLean.MPS.Symmetry.SPTClassification.ExactMPSPhaseCohomologyObstruction` assumes a continuous
family of matrix product tensors for the ground states along the path.

On each ring the path is replaced by a chain of polynomially many short segments. The spectral flow
of a segment carries the edge operators of one ground state to those of the next, and their factor
system changes by a coboundary up to an error smaller than every power of the length of the ring.

## Main definitions

* `MPSTensor.IsEventuallyUniqueGroundLine`: the periodic states of a tensor are the unique ground
  states on long rings.

## Main results

* `MPSTensor.cohomologousTo_of_gappedPath`: the two classes in `H²(G, ℂˣ)` agree.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Sections II.C and II.F.
* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, for the spectral flow.
* Ogata, arXiv:1810.01045, for the invariance on the infinite chain.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody Set

namespace MPSTensor

variable {d D D' : ℕ}

/-- The periodic states of `A` span the lowest eigenspace of the translation-invariant Hamiltonian
with two-site term `h` on all sufficiently long rings. On short rings nothing is assumed: the
Hamiltonian of the AKLT chain has four ground states on the ring of two sites. -/
def IsEventuallyUniqueGroundLine (h : MPOTensor.ChainOperator d 2) (A : MPSTensor d D) : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, ∀ _ : NeZero N, mpvState A N ≠ 0 ∧ ∃ E : ℝ,
    (∀ z ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian, E ≤ z.re) ∧
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian E =
        Submodule.span ℂ {mpvState A N}

theorem IsUniqueGroundLine.isEventuallyUniqueGroundLine {h : MPOTensor.ChainOperator d 2}
    {A : MPSTensor d D} (hA : IsUniqueGroundLine h A) : IsEventuallyUniqueGroundLine h A := by
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN _
  obtain ⟨E, -, hmin, hline⟩ := hA N hN
  refine ⟨fun h0 ↦ IsUniqueGroundLine.mpv_ne_zero hN hA (congrArg WithLp.ofLp h0), E, hmin,
    Eq.trans ?_ hline⟩
  ext φ
  rw [mem_groundSpace_iff_mulVec, LinearMap.mem_ker, ← (WithLp.ofLp_injective 2).eq_iff]
  simp [smul_mulVec, sub_eq_zero]

open scoped ComplexOrder in
/-- On the rings of `N ≥ N₀` sites let the Hamiltonian be bounded below by `e N`, and let the
vectors of energy `e N` be the multiples of the nonzero periodic state of `A`. Then the periodic
states of `A` span the lowest eigenspaces on long rings. -/
theorem IsEventuallyUniqueGroundLine.of_posSemidef_sub {h : MPOTensor.ChainOperator d 2}
    {A : MPSTensor d D} {e : ℕ → ℝ} {N₀ : ℕ}
    (hA : ∀ (N : ℕ) [NeZero N], N₀ ≤ N → mpvState A N ≠ 0)
    (hpos : ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ((Interaction.translationInvariant N h).hamiltonian - (e N : ℂ) • 1).PosSemidef)
    (hline : ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian (e N) =
        Submodule.span ℂ {mpvState A N}) : IsEventuallyUniqueGroundLine h A := by
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN _
  refine ⟨hA N hN, e N, fun z hz ↦ ?_, hline N hN⟩
  have h0 := (posSemidef_iff_isHermitian_and_spectrum_nonneg.mp (hpos N hN)).2
  have h1 : z - e N ∈ spectrum ℂ
      ((Interaction.translationInvariant N h).hamiltonian - (e N : ℂ) • 1) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub hz rfl
  have h2 := (Complex.le_def.mp (h0 h1)).1
  simpa using h2

/-- The ground space of a gapped Hamiltonian whose lowest eigenspace is spanned by one vector. -/
private theorem groundSpace_eq_span_of_isGapped {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {ψ : EuclideanSpace ℂ n} (hψ : ψ ≠ 0) {E₀ E δ : ℝ}
    (hmin : ∀ z ∈ spectrum ℂ H, E₀ ≤ z.re)
    (hline : ManyBody.groundSpace H E₀ = Submodule.span ℂ {ψ}) (hδ : 0 ≤ δ)
    (hg : IsGapped H E δ) : ManyBody.groundSpace H E = Submodule.span ℂ {ψ} := by
  have hmem : ∀ {x : ℝ}, ManyBody.groundSpace H x ≠ ⊥ →
      Module.End.HasEigenvalue (toEuclideanLin H) (x : ℂ) := fun hx ↦ by
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨hφ, hφ0⟩)
  have h1 : E₀ ≤ E := by
    simpa using hmin _ (hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp (hmem hg.1))
  have h2 : E₀ = E := by
    have h3 : ManyBody.groundSpace H E₀ ≠ ⊥ := by
      rw [hline]; exact Submodule.span_singleton_eq_bot.not.mpr hψ
    rcases hg.2 _ (hmem h3) with h4 | h4
    · exact_mod_cast h4
    · have h5 : E + δ ≤ E₀ := by exact_mod_cast h4
      linarith
  rw [← h2, hline]

/-- The normalized periodic states of `A` are the ground states of a gapped interaction on long
rings. -/
private theorem IsEventuallyUniqueGroundLine.eventually_isGappedRingState
    {h : MPOTensor.ChainOperator d 2} {A : MPSTensor d D} (hA : IsEventuallyUniqueGroundLine h A)
    (hherm : h.IsHermitian) {J δ : ℝ} (hJ : ‖h‖ ≤ J) (hδ : 0 < δ) {N₀ : ℕ}
    (hgap : ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
      ∃ E : ℝ, IsGapped (Interaction.translationInvariant n h).hamiltonian E δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ _ : NeZero N, IsGappedRingState J δ h (normalizedMPVState A N) := by
  filter_upwards [hA, Filter.eventually_ge_atTop N₀] with N hN hN₀ hN0
  obtain ⟨hne, E₀, hmin, hline⟩ := hN hN0
  obtain ⟨E, hE⟩ := hgap N hN₀
  refine ⟨hherm, hJ, norm_normalizedMPVState hne, E, hE, ?_⟩
  rw [groundSpace_eq_span_of_isGapped hne hmin hline hδ.le hE, normalizedMPVState]
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (by
    exact_mod_cast norm_ne_zero_iff.mpr hne))) _).symm

open groupCohomology ScalarCohomology in
/-- **The class in `H²(G, ℂˣ)` is constant along a gapped symmetric path.** Let `h` be a continuous
path of two-site interactions whose Hamiltonians commute with the on-site symmetry `u` and, on the
rings of at least `N₀` sites, have a gap at least `δ > 0`. Let the ground spaces at its two ends, on
sufficiently long rings, be spanned by the periodic states of normal tensors `A` and `B`, on which
the symmetry acts up to characters through the projective representations `ρ` and `ρ'`. Then the
factor systems of `ρ` and `ρ'` have the same class.

There is no assumption on the ground states inside the path, and none on the Hamiltonians on short
rings. This is the invariance of arXiv:1010.3732, Section II.F, for paths of interactions in the
sense of Section II.C, without the matrix product form of the ground states along the path. -/
theorem cohomologousTo_of_gappedPath {G : Type} [Group G]
    {u : G →* unitaryGroup (Fin d) ℂ} {h : ℝ → MPOTensor.ChainOperator d 2}
    (hP : ContinuousOn h (Icc 0 1)) (hherm : ∀ s ∈ Icc (0 : ℝ) 1, (h s).IsHermitian)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (g : G) (n : ℕ) [NeZero n], 2 ≤ n →
      Commute (Interaction.translationInvariant n (h s)).hamiltonian
        (piKronecker fun _ : Fin n ↦ (u g : Matrix (Fin d) (Fin d) ℂ)))
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ} (hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (n : ℕ) [NeZero n], N₀ ≤ n →
      ∃ E : ℝ, IsGapped (Interaction.translationInvariant n (h s)).hamiltonian E δ)
    {A : MPSTensor d D} {B : MPSTensor d D'} (hA : IsEventuallyUniqueGroundLine (h 0) A)
    (hB : IsEventuallyUniqueGroundLine (h 1) B)
    (hAn : Kraus.IsNormal A) (hBn : Kraus.IsNormal B) (hD : 0 < D) (hD' : 0 < D')
    {χ χ' : G →* ℂ} {ω ω' : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω)
    (ρ' : ProjectiveRepresentation (D := D') ω')
    (hρ : ∀ g i, twistedTensor A ((unitaryGroup (Fin d) ℂ).subtype.comp u) g i =
      χ g • ((ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hρ' : ∀ g i, twistedTensor B ((unitaryGroup (Fin d) ℂ).subtype.comp u) g i =
      χ' g • ((ρ'.X g⁻¹ : Matrix (Fin D') (Fin D') ℂ) * B i *
        (((ρ'.X g⁻¹)⁻¹ : GL (Fin D') ℂ) : Matrix (Fin D') (Fin D') ℂ))) :
    H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) =
      H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ' hD')) := by
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero D' := ⟨hD'.ne'⟩
  obtain ⟨J, hJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨S, hS, hAS⟩ := hAn
  obtain ⟨S', hS', hBS⟩ := hBn
  -- a sequence of long rings
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hA.eventually_isGappedRingState (hherm 0 h0) (hJ 0 h0) hδ (hgap 0 h0)).and
      (hB.eventually_isGappedRingState (hherm 1 h1) (hJ 1 h1) hδ (hgap 1 h1)))
  obtain ⟨s, hs⟩ : ∃ s, s = N₀ + N₁ + (S + S') * (S + S') := ⟨_, rfl⟩
  have hsqrt (n : ℕ) : S + S' ≤ Nat.sqrt (n + s) := Nat.le_sqrt.mpr (by omega)
  have hle (n : ℕ) : Nat.sqrt (n + s) ≤ n + s := Nat.sqrt_le_self _
  set 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have harc := (isArcSequence_sqrt s).mono (l' := (𝒰 : Filter ℕ)) Nat.hyperfilter_le_atTop
  have : ∀ n, NeZero (4 * (n + s + 1)) := fun n ↦ ⟨by omega⟩
  have hψ (n : ℕ) := (hN₁ (4 * (n + s + 1)) (by omega)).imp (fun h ↦ h (this n)) fun h ↦ h (this n)
  have : NeZero d := ⟨by
    rintro rfl
    have h2 := (hψ 0).1.norm_eq_one
    rw [Subsingleton.elim (normalizedMPVState A _) 0, norm_zero] at h2
    exact zero_ne_one h2⟩
  -- the edge operators of the matrix product states
  obtain ⟨L, R, hLR⟩ := exists_isApproxEdgeFamily (l := (𝒰 : Filter ℕ))
    (a := fun n ↦ (⟨0, by omega⟩ : Fin (4 * (n + s + 1))))
    (b := fun n ↦ (⟨2 * (n + s + 1), by omega⟩ : Fin (4 * (n + s + 1))))
    (r := fun n ↦ Nat.sqrt (n + s)) hS hAS (u := (unitaryGroup (Fin d) ℂ).subtype.comp u)
    (fun g ↦ (u g).property) (χ := χ) (V := fun g ↦ ρ.X g⁻¹)
    (ω := fun g k ↦ (ω (k⁻¹, g⁻¹) : ℂ)) (fun g ↦ funext (hρ g))
    (fun g k ↦ by rw [_root_.mul_inv_rev]; exact ρ.map_mul _ _)
    (fun n ↦ by have := hsqrt n; omega)
    (fun n ↦ by have := hsqrt n; have := hle n; dsimp only; omega)
  obtain ⟨L', R', hLR'⟩ := exists_isApproxEdgeFamily (l := (𝒰 : Filter ℕ))
    (a := fun n ↦ (⟨0, by omega⟩ : Fin (4 * (n + s + 1))))
    (b := fun n ↦ (⟨2 * (n + s + 1), by omega⟩ : Fin (4 * (n + s + 1))))
    (r := fun n ↦ Nat.sqrt (n + s)) hS' hBS (u := (unitaryGroup (Fin d) ℂ).subtype.comp u)
    (fun g ↦ (u g).property) (χ := χ') (V := fun g ↦ ρ'.X g⁻¹)
    (ω := fun g k ↦ (ω' (k⁻¹, g⁻¹) : ℂ)) (fun g ↦ funext (hρ' g))
    (fun g k ↦ by rw [_root_.mul_inv_rev]; exact ρ'.map_mul _ _)
    (fun n ↦ by have := hsqrt n; omega)
    (fun n ↦ by have := hsqrt n; have := hle n; dsimp only; omega)
  exact H2π_eq_of_exists_factor_eq hD hD' ρ ρ' (harc.exists_factor_eq_of_continuousOn hδ hP
    hherm hJ hu (.of_forall fun n s hs ↦ hgap s hs _ (by omega)) (fun n ↦ (hψ n).1.norm_eq_one)
    (fun n ↦ (hψ n).2.norm_eq_one) (.of_forall fun n ↦ (hψ n).1) (.of_forall fun n ↦ (hψ n).2)
    hLR hLR')

open groupCohomology ScalarCohomology in
/-- The class in `H²(G, ℂˣ)` is constant along a symmetric gapped path in the sense of
arXiv:1010.3732, Section II.C, with a uniform gap on the rings of at least two sites. -/
theorem SymmetricGappedInteractionPath.cohomologousTo {G : Type} [Group G]
    {u : G →* unitaryGroup (Fin d) ℂ} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : SymmetricGappedInteractionPath u h₀ h₁) {A : MPSTensor d D} {B : MPSTensor d D'}
    (hA : IsEventuallyUniqueGroundLine h₀ A) (hB : IsEventuallyUniqueGroundLine h₁ B)
    (hAn : Kraus.IsNormal A) (hBn : Kraus.IsNormal B) (hD : 0 < D) (hD' : 0 < D')
    {χ χ' : G →* ℂ} {ω ω' : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D) ω)
    (ρ' : ProjectiveRepresentation (D := D') ω')
    (hρ : ∀ g i, twistedTensor A ((unitaryGroup (Fin d) ℂ).subtype.comp u) g i =
      χ g • ((ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hρ' : ∀ g i, twistedTensor B ((unitaryGroup (Fin d) ℂ).subtype.comp u) g i =
      χ' g • ((ρ'.X g⁻¹ : Matrix (Fin D') (Fin D') ℂ) * B i *
        (((ρ'.X g⁻¹)⁻¹ : GL (Fin D') ℂ) : Matrix (Fin D') (Fin D') ℂ))) :
    H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) =
      H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ' hD')) :=
  cohomologousTo_of_gappedPath P.continuous P.hermitian
    (fun s hs g n _ hn ↦ P.symmetric s hs g n hn) P.gap.choose_spec.1
    (fun s hs n _ hn ↦ P.gap.choose_spec.2 s hs n hn) (P.interaction_zero.symm ▸ hA)
    (P.interaction_one.symm ▸ hB) hAn hBn hD hD' ρ ρ' hρ hρ'

end MPSTensor
