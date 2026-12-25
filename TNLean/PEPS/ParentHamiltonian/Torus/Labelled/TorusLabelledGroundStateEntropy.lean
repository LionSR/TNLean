/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.CutMatrix
public import TNLean.PEPS.Injectivity.Entropy.TorusRegionDensity
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
import TNLean.PEPS.Injectivity.Entropy.RegularGInjectiveSimplyConnectedEntropy
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace

/-!
# Entropy and local equivalence of the parent ground states on every torus

The ground space of the plaquette parent Hamiltonian on a torus with periods at least two is
spanned by the commuting closures. The entropy and local equivalence statements for superpositions
of commuting closures therefore hold for every ground state. The four sites of a plaquette are
distinct exactly when both periods are at least two, and only then does a nonempty simply
connected region exist.

Source: SCP10, arXiv:1001.3807, Theorems 6.7 and 6.9 and Corollaries 6.8 and 6.10
(`Papers/1001.3807/paper_v3.tex`, lines 1995–2090).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- The coefficients of a vector in the coordinates of `R` and its complement. -/
def regionCoefficients (ψ : (X → Fin d) → ℂ) (R : Finset X) :
    Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
  fun σ τ => ψ (assembleRegionσ R σ τ)

private noncomputable local instance decidablePredCommutePairs :
    DecidablePred (fun p : G × G => Commute p.1 p.2) :=
  fun _ => Classical.propDecidable _

variable {a : G → G → G → G → Fin d → ℂ}

private theorem exists_closure_sum
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : X) → Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) {ψ : (X → Fin d) → ℂ}
    (hψ : ψ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian).ker) :
    ∃ μ : {p : G × G // Commute p.1 p.2} → ℂ,
      ∑ p, μ p • torusGClosure (leftRegularMatrix G) a p.val.1 p.val.2 = ψ := by
  rw [ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan P hP] at hψ
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hψ

/-- On a torus with periods at least two, all ground states of the plaquette parent Hamiltonian of
a `G`-isometric tensor have the same normalized reduced density on a contiguous simply connected
region with `b` boundary bonds. Its rank is `|G| ^ (b - 1)`, its spectrum is flat, and its von
Neumann entropy and all its Rényi entropies of finite order `α ≥ 0` are `(b - 1) * log |G|`.
Source: SCP10, Theorem 6.9, lines 2027–2072. -/
theorem IsGIsometric.exists_torusGroundState_common_density
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : X) → Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) :
    let b := Fintype.card (TorusCrossingBond R)
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ∀ ψ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
          torusLabelledPlaquetteRegion P).hamiltonian).ker, ψ ≠ 0 →
        let M := regionCoefficients ψ R
        0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ ∧
          ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
          ρ * ρ = ((Fintype.card G : ℂ) ^ (b - 1))⁻¹ • ρ ∧
          ∃ hρ : ρ.IsHermitian,
            vonNeumannEntropy ρ hρ = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
              ∀ α : ℝ, 0 ≤ α →
                renyiEntropy ρ hρ α = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) := by
  obtain ⟨ρ, hρ⟩ := ha.exists_torusRegion_common_density R hR hSC
  refine ⟨ρ, fun ψ hψ hne => ?_⟩
  obtain ⟨μ, rfl⟩ := exists_closure_sum ha.toIsGInjective P hP hψ
  exact hρ Subtype.val (fun p => p.property) μ (torusClosureSumCut_ne_zero hne)

/-- On a torus with periods at least two, any two ground states have the same normalized
expectation of every operator on a contiguous simply connected region, and a unitary on the
complement of the region maps one normalized ground state to the other.
Source: SCP10, Theorem 6.7 and Corollary 6.8, lines 1995–2025. -/
theorem IsGIsometric.torusGroundState_local_equivalence
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : X) → Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) {ψ φ : (X → Fin d) → ℂ}
    (hψ : ψ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian).ker)
    (hφ : φ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian).ker)
    (hψ0 : ψ ≠ 0) (hφ0 : φ ≠ 0) :
    let A := normalizedPureCutMatrix (regionCoefficients ψ R)
    let B := normalizedPureCutMatrix (regionCoefficients φ R)
    (∀ O : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      (O * (B * Bᴴ)).trace = (O * (A * Aᴴ)).trace) ∧
      ∃ U : Matrix.unitaryGroup (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ,
        B = A * (U : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
          (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ)ᵀ := by
  obtain ⟨μ, rfl⟩ := exists_closure_sum ha.toIsGInjective P hP hψ
  obtain ⟨ν, rfl⟩ := exists_closure_sum ha.toIsGInjective P hP hφ
  exact ha.torusRegion_local_equivalence R hR hSC Subtype.val Subtype.val (fun p => p.property)
    (fun p => p.property) μ ν (torusClosureSumCut_ne_zero hψ0) (torusClosureSumCut_ne_zero hφ0)

/-- On a torus with periods at least two, a unitary on the row and the column through the origin
maps any normalized ground state to any other. Here `R` is the set of the remaining sites.
Source: SCP10, Theorem 6.7, lines 1995–2015. -/
theorem IsGIsometric.torusGroundState_stripes_local_equivalence
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : X) → Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) {ψ φ : (X → Fin d) → ℂ}
    (hψ : ψ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian).ker)
    (hφ : φ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian).ker)
    (hψ0 : ψ ≠ 0) (hφ0 : φ ≠ 0) (R : Finset X) (hR : ∀ v, v ∈ R ↔ v.1 ≠ 0 ∧ v.2 ≠ 0) :
    ∃ U : Matrix.unitaryGroup (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ,
      normalizedPureCutMatrix (regionCoefficients φ R) =
        normalizedPureCutMatrix (regionCoefficients ψ R) *
          (U : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
            (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ)ᵀ := by
  obtain ⟨μ, rfl⟩ := exists_closure_sum ha.toIsGInjective P hP hψ
  obtain ⟨ν, rfl⟩ := exists_closure_sum ha.toIsGInjective P hP hφ
  exact ha.torusStripes_local_equivalence Subtype.val Subtype.val (fun p => p.property)
    (fun p => p.property) μ ν hψ0 hφ0 R hR

/-- On a torus with periods at least two, the normalized reduced density of every ground state of
the plaquette parent Hamiltonian of a `G`-injective tensor has rank `|G| ^ (b - 1)` on a contiguous
simply connected region with `b` boundary bonds, and its zero-order Rényi entropy is
`(b - 1) * log |G|`. Source: SCP10, Corollary 6.10, lines 2074–2090. -/
theorem IsGInjective.torusGroundState_rank_zeroEntropy
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : X) → Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) (R : Finset X)
    (hR : ((Γₜ).induce (R : Set X)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) {ψ : (X → Fin d) → ℂ}
    (hψ : ψ ∈ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace («X» := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian).ker) (hψ0 : ψ ≠ 0) :
    let b := Fintype.card (TorusCrossingBond R)
    let M := ManyBody.cutMatrix R ψ
    let ρ := (M * Mᴴ).trace⁻¹ • (M * Mᴴ)
    0 < (M * Mᴴ).trace ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
      ∃ hρ : ρ.IsHermitian,
        renyiEntropy ρ hρ 0 = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) := by
  obtain ⟨μ, rfl⟩ := exists_closure_sum ha P hP hψ
  obtain ⟨h1, h2, h3, h4, -, hρ, h5⟩ :=
    ha.torusRegion_rank_zeroEntropy R hR hSC Subtype.val (fun p => p.property) μ hψ0
  refine ⟨h1, h2, h3, h4, hρ, ?_⟩
  convert h5

end TNLean.PEPS
