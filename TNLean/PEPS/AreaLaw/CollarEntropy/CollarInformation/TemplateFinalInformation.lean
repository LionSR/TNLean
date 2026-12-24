/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.SourceFinalInformation
public import TNLean.PEPS.AreaLaw.Collar.Scales.FinalScannerAdmissibility
public import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.TemplateSourceEntropy
public import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
public import Mathlib.Data.Fintype.EquivFin
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.PEPS.AreaLaw.Scanner.Histories.DesignatedSampling
public import QICLean.ManyBody.Sites.Lattice.SupDistance
public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents

/-!
# Original-template information from the uniform safe-box estimate

Construct the actual physical scanner and discharge its graph, depth,
anchor, multiplicity, volume, row and clearance premises. The sole remaining
analytic input beyond the physical gapped-ground-state model is the genuine
uniform safe-box estimate at the specified final exponent. The original
state and literal template regions appear in the conclusion.

This theorem does not derive the improved safe-box exponent and does not
claim an unconditional Proposition 9.6 or the full area law. It leaves the
already accepted cut/volume packaging theorem unchanged.
See `docs/paper-gaps/arealaw2d_safe_box_collar_scope.tex`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 32--58, 571--590 and 808--944, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently proved from the manuscript; no upstream Lean proof reused.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.finalTemplateScanner`,
  `TNLean.PEPS.AreaLaw.Scan.finalTemplateScanner_truncationSet`: the literal physical scanner of an
  ambient template.
-/

@[expose] public section

open ManyBody (Template boundaryEndpoints card_anchor_fiber_le latticeTruncationRadiusConstant
  latticeTruncationRadiusConstant_pos template_card_le template_layer_card_le)

section SourceRoundedInformation

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist
  AdmissibleSupport ambientDilation planeDomainGraph)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter ActualTerminals

/-- The explicit threshold of the final-scale source information at the literal rounded
scales: the final-scale source information threshold and the final scanner admissibility
threshold (`08-scanner.tex`, lines 32--58 and 808--941). -/
noncomputable def sourceRoundedInformationThreshold (q R : ℕ) (g C_T C₁ : ℝ)
    (multiplicity : ℕ) (P Ce Ctr ct Cent eent Cen een : ℝ) : ℕ :=
  max (sourceFinalInformationThreshold q R g C_T C₁ multiplicity P Ce Ctr ct Cent eent Cen een)
    (finalScannerAdmissibilityThreshold Ctr)

/-- The rounded-scale source information threshold is at least two. -/
theorem two_le_sourceRoundedInformationThreshold (q R : ℕ) (g C_T C₁ : ℝ)
    (multiplicity : ℕ) (P Ce Ctr ct Cent eent Cen een : ℝ) :
    2 ≤ sourceRoundedInformationThreshold q R g C_T C₁ multiplicity P Ce Ctr ct Cent eent Cen
      een :=
  (two_le_sourceFinalInformationThreshold _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans (le_max_left _ _)

open Classical in
/-- The rounded-scale collar information bound of
`exists_sourceTarget_finalScale_mutualInformation_of_rounded_scales` at the named
truncation constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only
on `R, J, Δ, C_T`, and at any transport constants with `0 < ct` satisfying the finite-family
transport bound. Source: `08-scanner.tex`, lines 32--58 and 808--941. -/
theorem sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    (hP : (Exponents.scannerNu : ℝ) ≤ P)
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
      ∀ Ce : ℝ, 0 ≤ Ce →
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
          sourceRoundedInformationThreshold q R (Δ / positiveNormalization 1 (Δ / 2) J) C_T C₁
            multiplicity P Ce Ctr ct Cent eent Cen een ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = ⌊(S.n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊ →
          S.D = ⌈(S.n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊ →
          S.K = ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ / (8 * S.m) →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r →
            r ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ +
              10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
            Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) →
          (∀ j : ℕ, j ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) *
                ((⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ : ℕ) : ℝ) ^
                  (Exponents.boxError : ℝ) + S.n)) →
          let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
          let X := S.A.filter fun x ↦ x.val ∈ T
          2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              sourceFinalInformationConstant q (Δ / positiveNormalization 1 (Δ / 2) J) C_T Ce *
                (S.n : ℝ) ^ (62497 / 62500 : ℝ) ∧
            2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              sourceFinalInformationConstant q (Δ / positiveNormalization 1 (Δ / 2) J) C_T Ce *
                (S.n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  classical
  have hsource := sourceTarget_finalScale_mutualInformation_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P hP hct htransport hCtrEq
  have hCtr : 0 < Ctr := by
    rw [hCtrEq]; exact latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  intro Ce hCe Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix
  have hscales := finalScanner_admissibility_of_threshold_le hCtr.le
    ((le_max_right _ _).trans hn)
  simp only [roundedLogRadius, ← hmScale, ← hDScale, ← hKScale, ← hr] at hscales
  exact hsource Ce hCe Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor
      ((le_max_left _ _).trans hn) hr
    hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix
    hscales.1 hscales.2.1 hscales.2.2.1


open Classical in
/-- The concrete original-state information bound requires only the literal
rounded final scales, without separate doubled-radius, positive-separation
or four-separation hypotheses. The radius coefficient still precedes the
source entropy coefficient, and one size threshold precedes every physical
instance. All geometric and entropy premises are retained.
Source: `08-scanner.tex`, lines 32--58 and 808--941. -/
theorem exists_sourceTarget_finalScale_mutualInformation_of_rounded_scales
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    (hP : (Exponents.scannerNu : ℝ) ≤ P) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ Ce : ℝ, 0 ≤ Ce → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = ⌊(S.n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊ →
          S.D = ⌈(S.n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊ →
          S.K = ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ / (8 * S.m) →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r →
            r ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ +
              10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
            Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) →
          (∀ j : ℕ, j ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) *
                ((⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ : ℕ) : ℝ) ^
                  (Exponents.boxError : ℝ) + S.n)) →
          let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
          let X := S.A.filter fun x ↦ x.val ∈ T
          2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              C * (S.n : ℝ) ^ (62497 / 62500 : ℝ) ∧
            2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              C * (S.n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have hall := sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit hq R hJ hΔ
    hC_T hC₁ multiplicity hmultiplicity P hP hct htransport (Ctr := Ctr) rfl
  exact ⟨Ctr, hCtr, fun Ce hCe => ⟨_, sourceFinalInformationConstant_pos hq _ hC_T hCe, _,
    two_le_sourceRoundedInformationThreshold _ _ _ _ _ _ _ _ _ _ _ _ _ _, hall Ce hCe⟩⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end SourceRoundedInformation

section TemplateScanner

/-!
## The literal physical scanner of an ambient template

Use the accepted actual-history scanner with the actual induced domain
and ambient target depth. Each original interaction is anchored at a
chosen member of its nonempty support. All scales are the paper's literal
final floors, ceilings and natural-number band division.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 32--58, 83--154 and 839--845, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently written from the manuscript; no upstream Lean proof reused.
-/

noncomputable section

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph ambientDepth
  ambientDepth_le_iff_mem_ambientDilation)

namespace TNLean.PEPS.AreaLaw.Scan

/-- The actual finite-history scanner at the final rounded scales, with
no geometric or entropy certificate stored as a field. Source:
`08-scanner.tex`, lines 32--58, 83--154 and 839--845. -/
def finalTemplateScanner {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (A : Finset ↥Λ) (R n : ℕ) (Cr C₁ : ℝ) :
    CollarScan ↥Λ (AdmissibleSupport Λ R) where
  graph := planeDomainGraph Λ
  A := A
  depth := fun x ↦ ambientDepth T hT x.val
  anchor := fun i ↦ i.property.1.choose
  n := n
  m := ⌊(n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊
  K := ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ /
    (8 * ⌊(n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊)
  D := ⌈(n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊
  r₀ := ⌈Cr * Real.log (n : ℝ) ^ 2⌉₊
  C₁ := C₁

/-- The scanner's actual truncation set is exactly the original template
collar inside the chosen cut. This identity is independent of all scale,
clearance and entropy estimates. Source: `08-scanner.tex`, lines 21--29
and 50--53. -/
theorem finalTemplateScanner_truncationSet {Λ T : Finset (ℤ × ℤ)}
    (hT : T.Nonempty) (A : Finset ↥Λ) (R n : ℕ) (Cr C₁ : ℝ) (L : ℕ) :
    (finalTemplateScanner hT A R n Cr C₁).truncationSet L =
      A.filter fun x ↦ x.val ∈ ambientDilation T L := by
  classical
  ext x
  simp only [finalTemplateScanner, CollarScan.truncationSet, Finset.mem_filter,
    ambientDepth_le_iff_mem_ambientDilation]

end TNLean.PEPS.AreaLaw.Scan

end

end TemplateScanner

section TemplateFinalInformation

noncomputable section

open Matrix

open ManyBody (IsGapped groundSpace PlaneInteraction supDist natCast_supDist)
open scoped Matrix.Norms.L2Operator

open ManyBody (AdmissibleSupport ambientDilation)

namespace TNLean.PEPS.AreaLaw.Scan

open _root_.TNLean.PEPS.AreaLaw.Geometry

private theorem template_target_volume {Ctpl : ℝ} {n s₀ : ℕ}
    (T : Template Ctpl n s₀) (hC : 24 ≤ Ctpl) :
    (T.points.card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
  have hp : (1 : ℝ) ≤ T.pieceCount := by exact_mod_cast T.pieceCount_pos
  have hm : (1 : ℝ) ≤ Ctpl * T.pieceCount := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ Ctpl by linarith))
      (sub_nonneg.mpr hp)]
  have hs : (s₀ : ℝ) ≤ n := by
    have h := (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s₀ + 1) hm).trans
      T.scale
    linarith
  have hcard : (T.points.card : ℝ) ≤ 9 * (n : ℝ) * s₀ := by
    exact_mod_cast template_card_le T (by linarith)
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 9 * n)]

private theorem template_scanner_clearance
    {Ctpl D₀ : ℝ} {n s₀ L m D r₀ K : ℕ} (T : Template Ctpl n s₀)
    {Z : Finset (ℤ × ℤ)} (hsep : T.IsSeparated D₀ Z) (hD₀ : 1 ≤ D₀)
    (hL : L ≤ s₀) (hr : 2 * r₀ ≤ D) (hDm : 4 * D ≤ m)
    (hK : 1 ≤ K) (hKL : 8 * K * m ≤ L) :
    ∀ t ∈ T.points, ∀ z ∈ Z,
      ((2 * L + 10 * r₀ : ℕ) : ℤ) < (supDist t z : ℤ) := by
  have hmL : 8 * m ≤ L := by
    have h := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 8 hK)
    omega
  have hrL : 5 * r₀ ≤ L := by omega
  have hbudget : 2 * L + 10 * r₀ ≤ 4 * s₀ := by omega
  have hbudgetR : ((2 * L + 10 * r₀ : ℕ) : ℝ) ≤ 4 * (s₀ : ℝ) := by
    exact_mod_cast hbudget
  have hDmul := mul_le_mul_of_nonneg_right hD₀ (Nat.cast_nonneg s₀)
  intro t ht z hz
  have hclear := hsep t ht z hz
  have hresult : ((2 * L + 10 * r₀ : ℕ) : ℝ) <
      max |(t.1 : ℝ) - z.1| |(t.2 : ℝ) - z.2| := by
    linarith
  rw [natCast_supDist]
  exact_mod_cast hresult

/-- The anchor multiplicity `2 ^ (2 R (R + 1))` of the final template scanner: the number of
subsets of an `R`-ball containing a fixed site (`08-scanner.tex`, lines 32--58). -/
def collarMultiplicity (R : ℕ) : ℕ :=
  2 ^ ((1 + 2 * R * (R + 1)) - 1)

/-- The explicit collar information coefficient `C_m` of Proposition 9.6 at the safe-box constant
`Cbox`: the final-scale source information coefficient at target-volume constant `9` and
source-entropy coefficient `templateSourceEntropyConstant q ε_box Cbox`, where
`g = Δ / positiveNormalization 1 (Δ / 2) J` (`08-scanner.tex`, lines 808--944). -/
noncomputable def collarConstant (q : ℕ) (J Δ Cbox : ℝ) : ℝ :=
  CollarScan.sourceFinalInformationConstant q
    (Δ / SpectralFilter.positiveNormalization 1 (Δ / 2) J) 9
    (templateSourceEntropyConstant q (Exponents.boxError : ℝ) Cbox)

/-- The collar information coefficient is positive. -/
theorem collarConstant_pos {q : ℕ} (hq : 1 ≤ q) (J Δ Cbox : ℝ) : 0 < collarConstant q J Δ Cbox :=
  CollarScan.sourceFinalInformationConstant_pos hq _ (by norm_num)
    (templateSourceEntropyConstant_nonneg _ _ _)

/-- The explicit collar size threshold `N₁` of Proposition 9.6 at the safe-box constant `Cbox`:
the rounded-scale source information threshold at target-volume constant `9`, charge constant
`3 μ`, multiplicity `μ = collarMultiplicity R`, rate `P = 1` and source-entropy coefficient
`templateSourceEntropyConstant q ε_box Cbox`. The truncation constant `Ctr` and the transport
constants `ct, Cent, eent, Cen, een` are its remaining inputs (`08-scanner.tex`,
lines 808--944). -/
noncomputable def collarThreshold (q R : ℕ) (J Δ Cbox Ctr ct Cent eent Cen een : ℝ) : ℕ :=
  CollarScan.sourceRoundedInformationThreshold q R
    (Δ / SpectralFilter.positiveNormalization 1 (Δ / 2) J) 9
    (3 * (collarMultiplicity R : ℝ)) (collarMultiplicity R) 1
    (templateSourceEntropyConstant q (Exponents.boxError : ℝ) Cbox) Ctr ct Cent eent Cen een

/-- The collar size threshold is at least two. -/
theorem two_le_collarThreshold (q R : ℕ) (J Δ Cbox Ctr ct Cent eent Cen een : ℝ) :
    2 ≤ collarThreshold q R J Δ Cbox Ctr ct Cent eent Cen een :=
  CollarScan.two_le_sourceRoundedInformationThreshold _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Both final information powers for every separated template in the original gapped ground
state, as in `exists_template_final_mutualInformation_of_boxEntropy`, at the named
truncation constant `latticeTruncationRadiusConstant R J Δ 10` (target-volume constant `9`) and at
any transport constants with `0 < ct` satisfying the finite-family transport bound.
Source: `08-scanner.tex`, lines 808--944. -/
theorem template_final_mutualInformation_of_boxEntropy_explicit
    (q R D₀ : ℕ) (hq : 1 ≤ q) (hD₀ : 1 ≤ D₀)
    {J Δ Ctpl Cbox : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hCtpl : 24 ≤ Ctpl) (hCbox : 0 ≤ Cbox)
    (hbox : ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
      Cbox * (r : ℝ) ^ (1 + (Exponents.boxError : ℝ)))
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : CollarScan.FiniteFamilyTransportBound ct Cent eent Cen een) :
      ∀ n s₀ : ℕ, collarThreshold q R J Δ Cbox (latticeTruncationRadiusConstant R J Δ 10) ct Cent
          eent Cen een ≤ n →
        ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
            (_ : ∀ X, ‖h.term X‖ ≤ J)
          (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          ∀ (A : Finset ↥Λ) (T : Template Ctpl n s₀),
            T.IsSeparated D₀ (boundaryEndpoints Λ A) →
            ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ ≤ s₀ →
            let L := ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
            let X := A.filter fun x ↦ x.val ∈ T.points
            let S₀ := A.filter fun x ↦ x.val ∈ ambientDilation T.points L
            2 * ManyBody.regionMutualInformation Ω X S₀ᶜ ≤
                collarConstant q J Δ Cbox * (n : ℝ) ^ (62497 / 62500 : ℝ) ∧
              2 * ManyBody.regionMutualInformation Ω X S₀ᶜ ≤
                collarConstant q J Δ Cbox *
                  (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let μ : ℕ := collarMultiplicity R
  let C₁ : ℝ := 3 * (μ : ℝ)
  have hC₁ : 0 < C₁ := by dsimp [C₁, μ, collarMultiplicity]; positivity
  set Ctr := latticeTruncationRadiusConstant R J Δ 10 with hCtrDef
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by norm_num)
  have hsource :=
    CollarScan.sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit
      hq R hJ hΔ (by norm_num : (0 : ℝ) ≤ 9) hC₁ μ le_rfl 1
      (by norm_num [Exponents.scannerNu]) hct htransport (Ctr := Ctr)
      (by norm_num [hCtrDef])
  have hentropy := template_final_source_entropy_bounds_of_boxEntropy q R D₀ hq hD₀ hCbox hbox
  have hbound := hsource _ (templateSourceEntropyConstant_nonneg q (Exponents.boxError : ℝ) Cbox)
  intro n s₀ hn Λ h hh hhJ E₀ Ω hΩ hgap hspan A T hsep hL
  let : LinearOrder (AdmissibleSupport Λ R) :=
    LinearOrder.lift' (Fintype.equivFin (AdmissibleSupport Λ R))
      (Fintype.equivFin (AdmissibleSupport Λ R)).injective
  let S := finalTemplateScanner T.nonempty A R n Ctr C₁
  let L := ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
  have hnS : collarThreshold q R J Δ Cbox Ctr ct Cent eent Cen een ≤ n := hn
  have hnG : finalScannerAdmissibilityThreshold Ctr ≤ n := by
    unfold collarThreshold CollarScan.sourceRoundedInformationThreshold at hn
    exact (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := (two_le_collarThreshold q R J Δ Cbox Ctr ct Cent eent Cen een).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLpos : 1 ≤ L := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hnR
      (by norm_num [Exponents.scannerEll] : 0 ≤ 1 - (Exponents.scannerEll : ℝ)))
  have hscales := finalScanner_admissibility_of_threshold_le hCtr.le hnG
  change 2 * S.r₀ ≤ S.D ∧ 1 ≤ S.D ∧ 4 * S.D ≤ S.m ∧
    1 ≤ S.K ∧ 8 * S.K * S.m ≤ L at hscales
  have hanchor : ∀ i, S.anchor i ∈ i.val := fun i ↦ i.property.1.choose_spec
  have hmult : ∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ :=
    fun x ↦ card_anchor_fiber_le S.anchor hanchor x
  have hrows : ∀ r : ℕ, 1 ≤ r → r ≤ L →
      (ambientDilation T.points r \ ambientDilation T.points (r - 1)).card ≤ n := by
    intro r hr hrL
    exact template_layer_card_le T hCtpl r hr (hrL.trans hL)
  have hclear : ∀ t ∈ T.points, ∀ z ∈ boundaryEndpoints Λ A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ) :=
    template_scanner_clearance T hsep (by exact_mod_cast hD₀) hL
      hscales.1 hscales.2.2.1 hscales.2.2.2.1 hscales.2.2.2.2
  obtain ⟨htarget, hprefix⟩ := hentropy Λ h hh hhJ E₀ Ω hΩ hgap hspan S T hCtpl hsep rfl L hLpos hL
  have hinfo := hbound Λ T.points T.nonempty h hh hhJ S E₀ Ω hΩ hgap hspan rfl hanchor hnS
    rfl rfl rfl rfl rfl (template_target_volume T hCtpl) rfl
    hrows hmult hclear htarget hprefix
  have htrunc (r : ℕ) : S.truncationSet r =
      A.filter fun x ↦ x.val ∈ ambientDilation T.points r :=
    finalTemplateScanner_truncationSet T.nonempty A R n Ctr C₁ r
  dsimp only at hinfo
  rw [htrunc] at hinfo
  simpa only [S, finalTemplateScanner, collarConstant] using hinfo


/-- The literal uniform safe-box estimate at the improved exponent implies
both final information powers for every separated template in the original
gapped ground state. The scanner, support anchors and all geometric inputs
are constructed or derived; none is an additional hypothesis. Constants and
thresholds precede the entire physical instance. The fixed-exponent safe-box
estimate remains an explicit analytic premise. Source: `08-scanner.tex`,
lines 808--944. -/
theorem exists_template_final_mutualInformation_of_boxEntropy
    (q R D₀ : ℕ) (hq : 1 ≤ q) (hD₀ : 1 ≤ D₀)
    {J Δ Ctpl Cbox : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hCtpl : 24 ≤ Ctpl) (hCbox : 0 ≤ Cbox)
    (hbox : ∀ r : ℕ, 1 ≤ r → boxEntropy q R J Δ D₀ r ≤
      Cbox * (r : ℝ) ^ (1 + (Exponents.boxError : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n s₀ : ℕ, N ≤ n →
        ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
            (_ : ∀ X, ‖h.term X‖ ≤ J)
          (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          ∀ (A : Finset ↥Λ) (T : Template Ctpl n s₀),
            T.IsSeparated D₀ (boundaryEndpoints Λ A) →
            ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ ≤ s₀ →
            let L := ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
            let X := A.filter fun x ↦ x.val ∈ T.points
            let S₀ := A.filter fun x ↦ x.val ∈ ambientDilation T.points L
            2 * ManyBody.regionMutualInformation Ω X S₀ᶜ ≤
                C * (n : ℝ) ^ (62497 / 62500 : ℝ) ∧
              2 * ManyBody.regionMutualInformation Ω X S₀ᶜ ≤
                C * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ :=
    CollarScan.exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ 10
  have hall := template_final_mutualInformation_of_boxEntropy_explicit q R D₀ hq hD₀ hJ hΔ hCtpl
    hCbox hbox hct htransport
  exact ⟨_, collarConstant_pos hq J Δ Cbox, _, two_le_collarThreshold q R J Δ Cbox Ctr ct Cent
    eent Cen een, hall⟩

end TNLean.PEPS.AreaLaw.Scan

end

end TemplateFinalInformation
