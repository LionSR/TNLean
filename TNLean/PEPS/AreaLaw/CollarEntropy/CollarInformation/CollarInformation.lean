/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Template.BoundaryEntropyAssembly
public import QICLean.ManyBody.Entropy.PlaneBoundaryEntropy
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.ManyBody.Sites.Lattice.SupDistance
public import QICLean.ManyBody.Sites.Dyadic.CellCounting
public import TNLean.PEPS.AreaLaw.Collar.Scales.RadiusScales
public import TNLean.PEPS.AreaLaw.PlaneGroundState
public import QICLean.ManyBody.Entropy.MutualInformationPerturbation
public import QICLean.Analysis.TraceNorm.PureStateTraceDistance
public import QICLean.ManyBody.Sites.Template.CutBoundary
public import QICLean.ManyBody.Sites.Template.Layers

/-!
# The deterministic steps of the sublinear collar bound

The proof of the sublinear collar bound (Proposition 9.6) has three steps that use
no scanner estimate. This module proves them.

* At each leaf of the scan, the physical sites are partitioned into `X, U, Y, V`.
  For a pure state the two quantities `g_pre = S(XU) + S(V) - S(Y)` and
  `g_post = S(U) + S(UY) - S(Y)` of the sharp comparisons satisfy the exact identity
  `2 S(X) + g_pre - g_post = I(X : V) + I(X : YV)`. If a fixed region `W` lies in
  every far part `V`, monotonicity bounds the left side below by `2 I(X : W)`, and
  the bound survives any average over the leaves.
* The mutual information of `X` with any disjoint region changes, between two pure
  states, by at most `8 √δ log(e dim X)`, where `δ` is the trace distance of the
  states. Only the dimension of `X` enters. A trace distance `C n^(-500)` and
  `log dim X ≤ C n²` give the correction `O(n^(-248))`.
* For a template separated from the cut with `L ≤ s₀`, the cuts of `X = A ∩ T`,
  `S₀ = A ∩ T_L` and `S₀ ∖ X` have `O(n)` edges and `|S₀| = O(n²)`. These are the
  final assertions of Proposition 9.6, obtained from Lemma 9.4.

Consequently `SublinearCollarBound` reduces to its mutual-information inequality.

## Main definitions

* `IsPlaneGroundState`: the unit gapped ground vectors of the model.
* `CollarEstimate`: the information, cut and size bounds of one collar, the conclusion of
  Proposition 9.6 and the hypothesis of Proposition 10.2.
* `SublinearCollarBound`: Proposition 9.6 (`prop:collar`), and `SublinearCollarBoundAt`, the
  same at a given constant and threshold.
* `ManyBody.collarPreQuantity`, `ManyBody.collarPostQuantity`: the leaf
  quantities `g_pre` and `g_post`.

## Main statements

* `ManyBody.collarLeaf_regionEntropy_identity`: the identity
  `2 S(X) + g_pre - g_post = I(X : V) + I(X : YV)`.
* `ManyBody.two_regionMutualInformation_le_collarLeaf_average`: the lower bound by
  `2 I(X : W)` after an average over leaves.
* `Geometry.Template.collar_cut_card_le`: the cut and size assertions.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24,
  2026, Proposition 9.6 (`prop:collar`), `08-scanner.tex` lines 808–827 and its proof,
  lines 868–873, 900–911 and 936–943; Lemma 9.4 (`scanner:templates`), lines
  571–590; Lemma 2.1 (`lem:continuity`), `01-preliminaries.tex` lines 33–46.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (Template boundaryEndpoints template_card_le template_core_boundary_card_le
  template_cut_boundary_card_le template_layer_card_le template_shell_cut_boundary_card_le)

open scoped Matrix.Norms.L2Operator

open Matrix

open ManyBody (IsGapped groundSpace PlaneInteraction card_ambientDilation_le_of_layers)
open scoped ComplexOrder
open ManyBody (planeDomainGraph edgeBoundary ambientDilation)

namespace ManyBody

open TNLean.PEPS.AreaLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (β : ι → Type*) [∀ v, Fintype (β v)] [∀ v, DecidableEq (β v)]

/-- The leaf quantity `g_pre = S(XU) + S(V) - S(Y)` of the sharp comparisons.
Source: `08-scanner.tex`, lines 868–873. -/
noncomputable def collarPreQuantity (ψ : EuclideanSpace ℂ ((v : ι) → β v))
    (X U Y V : Finset ι) : ℝ :=
  ManyBody.regionEntropy ψ (X ∪ U) + ManyBody.regionEntropy ψ V - ManyBody.regionEntropy ψ Y

/-- The leaf quantity `g_post = S(U) + S(UY) - S(Y)` of the sharp comparisons.
Source: `08-scanner.tex`, lines 868–873. -/
noncomputable def collarPostQuantity (ψ : EuclideanSpace ℂ ((v : ι) → β v))
    (U Y : Finset ι) : ℝ :=
  ManyBody.regionEntropy ψ U + ManyBody.regionEntropy ψ (U ∪ Y) - ManyBody.regionEntropy ψ Y

/-- **The leaf entropy identity.** Let `X, U, Y, V` be pairwise disjoint regions
covering all sites. For every vector `ψ`, purity gives
`2 S(X) + g_pre - g_post = I(X : V) + I(X : YV)`. No normalization is needed.
Source: `08-scanner.tex`, lines 868–873 and 900–905 (`scanner:ManyBody.regionEntropy-identity`). -/
theorem collarLeaf_regionEntropy_identity (ψ : EuclideanSpace ℂ ((v : ι) → β v))
    {X U Y V : Finset ι} (hXU : Disjoint X U) (hXY : Disjoint X Y) (hXV : Disjoint X V)
    (hUY : Disjoint U Y) (hUV : Disjoint U V) (hYV : Disjoint Y V)
    (hcover : X ∪ U ∪ Y ∪ V = Finset.univ) :
    2 * ManyBody.regionEntropy ψ X + (collarPreQuantity β ψ X U Y V - collarPostQuantity β ψ U Y) =
      ManyBody.regionMutualInformation ψ X V + ManyBody.regionMutualInformation ψ X (Y ∪ V) := by
  have hcompl {A B : Finset ι} (hAB : Disjoint A B) (h : A ∪ B = X ∪ U ∪ Y ∪ V) : Aᶜ = B :=
    IsCompl.compl_eq ⟨hAB, codisjoint_iff.2 (h.trans hcover)⟩
  have hc₁ : (X ∪ V)ᶜ = U ∪ Y := by
    refine hcompl ?_ (by ac_rfl)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hXU, hXY⟩, hUV.symm, hYV.symm⟩
  have hc₂ : (X ∪ (Y ∪ V))ᶜ = U := by
    refine hcompl ?_ (by ac_rfl)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨hXU, hUY.symm, hUV.symm⟩
  have hc₃ : (Y ∪ V)ᶜ = X ∪ U := by
    refine hcompl ?_ (by ac_rfl)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hXY.symm, hUY.symm⟩, hXV.symm, hUV.symm⟩
  have e₁ : ManyBody.regionEntropy ψ (X ∪ V) = ManyBody.regionEntropy ψ (U ∪ Y) := by
    rw [← hc₁, ManyBody.regionEntropy_compl]
  have e₂ : ManyBody.regionEntropy ψ (X ∪ (Y ∪ V)) = ManyBody.regionEntropy ψ U := by
    rw [← hc₂, ManyBody.regionEntropy_compl]
  have e₃ : ManyBody.regionEntropy ψ (Y ∪ V) = ManyBody.regionEntropy ψ (X ∪ U) := by
    rw [← hc₃, ManyBody.regionEntropy_compl]
  simp only [collarPreQuantity, collarPostQuantity, ManyBody.regionMutualInformation, e₁, e₂, e₃]
  ring

/-- **The lower bound at one leaf.** If moreover a region `W` lies in the far part
`V`, then `2 I(X : W) ≤ 2 S(X) + g_pre - g_post`, since both `V` and `YV` contain `W`.
Source: `08-scanner.tex`, lines 906–910. -/
theorem two_regionMutualInformation_le_collarLeaf (ψ : EuclideanSpace ℂ ((v : ι) → β v))
    {X U Y V W : Finset ι} (hXU : Disjoint X U) (hXY : Disjoint X Y) (hXV : Disjoint X V)
    (hUY : Disjoint U Y) (hUV : Disjoint U V) (hYV : Disjoint Y V)
    (hcover : X ∪ U ∪ Y ∪ V = Finset.univ) (hWV : W ⊆ V) :
    2 * ManyBody.regionMutualInformation ψ X W ≤
      2 * ManyBody.regionEntropy ψ X +
          (collarPreQuantity β ψ X U Y V - collarPostQuantity β ψ U Y) := by
  rw [collarLeaf_regionEntropy_identity β ψ hXU hXY hXV hUY hUV hYV hcover]
  have h₁ := regionMutualInformation_mono_right β ψ hWV hXV
  have h₂ := regionMutualInformation_mono_right β ψ (hWV.trans Finset.subset_union_right)
    (Finset.disjoint_union_right.mpr ⟨hXY, hXV⟩)
  linarith only [h₁, h₂]

/-- **The lower bound after the leaf average.** Let a finite family of leaves carry
nonnegative weights summing to one, each leaf with its own partition `X, Uᵢ, Yᵢ, Vᵢ`
of all sites, and let a fixed region `W` lie in every `Vᵢ`. Then
`2 I(X : W) ≤ 2 S(X) + ⟨g_pre - g_post⟩`. The leaves and weights are arbitrary, so
the bound holds whatever the selected history.
Source: `08-scanner.tex`, lines 906–911. -/
theorem two_regionMutualInformation_le_collarLeaf_average (ψ : EuclideanSpace ℂ ((v : ι) → β v))
    {κ : Type*} (s : Finset κ) (p : κ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (X W : Finset ι) (U Y V : κ → Finset ι)
    (hXU : ∀ i ∈ s, Disjoint X (U i)) (hXY : ∀ i ∈ s, Disjoint X (Y i))
    (hXV : ∀ i ∈ s, Disjoint X (V i)) (hUY : ∀ i ∈ s, Disjoint (U i) (Y i))
    (hUV : ∀ i ∈ s, Disjoint (U i) (V i)) (hYV : ∀ i ∈ s, Disjoint (Y i) (V i))
    (hcover : ∀ i ∈ s, X ∪ U i ∪ Y i ∪ V i = Finset.univ) (hWV : ∀ i ∈ s, W ⊆ V i) :
    2 * ManyBody.regionMutualInformation ψ X W ≤
      2 * ManyBody.regionEntropy ψ X + ∑ i ∈ s, p i *
        (collarPreQuantity β ψ X (U i) (Y i) (V i) - collarPostQuantity β ψ (U i) (Y i)) := by
  have hleaf : ∀ i ∈ s, p i * (2 * ManyBody.regionMutualInformation ψ X W) ≤
      p i * (2 * ManyBody.regionEntropy ψ X + (collarPreQuantity β ψ X (U i) (Y i) (V i) -
        collarPostQuantity β ψ (U i) (Y i))) := fun i hi ↦
    mul_le_mul_of_nonneg_left (two_regionMutualInformation_le_collarLeaf β ψ (hXU i hi)
      (hXY i hi) (hXV i hi) (hUY i hi) (hUV i hi) (hYV i hi) (hcover i hi) (hWV i hi))
      (hp i hi)
  have h := Finset.sum_le_sum hleaf
  simp only [← Finset.sum_mul, hsum, one_mul, mul_add, Finset.sum_add_distrib] at h
  linarith only [h]

end ManyBody

namespace TNLean.PEPS.AreaLaw

/-- The collar width `L = ⌊n^(1-ε)⌋`, `ε = 10⁻⁵`, at the scale `n`.
Source: `08-scanner.tex`, lines 808–827. -/
noncomputable abbrev Exponents.collarWidth (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊

/-- The part `S₀ = A ∩ T_L` of the cut `A` in the collar of width `L = ⌊n^(1-ε)⌋` around the
ambient set `T`. Source: `08-scanner.tex`, lines 808–827. -/
noncomputable abbrev collarPart {Λ : Finset (ℤ × ℤ)} (A : Finset ↥Λ) (T : Finset (ℤ × ℤ))
    (n : ℕ) : Finset ↥Λ :=
  A.filter fun x ↦ x.val ∈ ambientDilation T (Exponents.collarWidth n)

/-- **The collar estimate at the scale `n` with constant `C`.** With `X = A ∩ T` and
`S₀ = A ∩ T_L`, `L = ⌊n^(1-ε)⌋`: the information across the collar satisfies
`I_Ω(X : Λ ∖ S₀) ≤ C n^(1-ε)`, the cuts of `X`, `S₀` and `S₀ ∖ X` have at most `C n` edges,
and `|S₀| ≤ C n²`. This is the conclusion of Proposition 9.6 (`08-scanner.tex`,
lines 808–827) and the hypothesis of Proposition 10.2 (`09-amplification.tex`,
lines 261–280). -/
structure CollarEstimate {Λ : Finset (ℤ × ℤ)} {q : ℕ} (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) (n : ℕ) (C : ℝ) : Prop where
  /-- The information between `A ∩ T` and the sites outside the collar is sublinear. -/
  information : ManyBody.regionMutualInformation Ω (A.filter fun x ↦ x.val ∈ T)
    (collarPart A T n)ᶜ ≤ C * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))
  /-- The cut of `A ∩ T`. -/
  card_core_cut : ((edgeBoundary (planeDomainGraph Λ)
    (A.filter fun x ↦ x.val ∈ T)).card : ℝ) ≤ C * n
  /-- The cut of `A ∩ T_L`. -/
  card_collar_cut : ((edgeBoundary (planeDomainGraph Λ) (collarPart A T n)).card : ℝ) ≤ C * n
  /-- The cut of the shell `(A ∩ T_L) ∖ (A ∩ T)`. -/
  card_shell_cut : ((edgeBoundary (planeDomainGraph Λ)
    (collarPart A T n \ A.filter fun x ↦ x.val ∈ T)).card : ℝ) ≤ C * n
  /-- The number of sites of `A ∩ T_L`. -/
  card_collar : ((collarPart A T n).card : ℝ) ≤ C * (n : ℝ) ^ 2

/-- The collar estimate is monotone in its constant. -/
theorem CollarEstimate.mono {Λ : Finset (ℤ × ℤ)} {q : ℕ} {Ω : EuclideanSpace ℂ (↥Λ → Fin q)}
    {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)} {n : ℕ} {C C' : ℝ} (h : CollarEstimate Ω A T n C)
    (hC : C ≤ C') : CollarEstimate Ω A T n C' where
  information := h.information.trans (by gcongr)
  card_core_cut := h.card_core_cut.trans (by gcongr)
  card_collar_cut := h.card_collar_cut.trans (by gcongr)
  card_shell_cut := h.card_shell_cut.trans (by gcongr)
  card_collar := h.card_collar.trans (by gcongr)

/-- **Proposition 9.6 at a given constant and threshold** (`prop:collar`, `08-scanner.tex`
lines 808–827), for the Hamiltonian parameters `q, R, J, Δ` and the template constants
`D₀, Ctpl` of Definition 9.3: from the scale `N` on, every template `T` with parameters
`(n, s₀)` that is separated from the cut and has `⌊n^(1-ε)⌋ ≤ s₀` satisfies the collar
estimate with constant `C`. -/
def SublinearCollarBoundAt (q R : ℕ) (J Δ D₀ Ctpl C : ℝ) (N : ℕ) : Prop :=
  ∀ n s₀ : ℕ, N ≤ n → ∀ (Λ : Finset (ℤ × ℤ)) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
    IsPlaneGroundState R J Δ Ω → ∀ (A : Finset ↥Λ) (T : ManyBody.Template Ctpl n s₀),
      T.IsSeparated D₀ (ManyBody.boundaryEndpoints Λ A) → Exponents.collarWidth n ≤ s₀ →
        CollarEstimate Ω A T.points n C

/-- **Proposition 9.6** (`prop:collar`, `08-scanner.tex` lines 808–827), for the
Hamiltonian parameters `q, R, J, Δ` and the template constants `D₀, Ctpl` of
Definition 9.3: the bound of `SublinearCollarBoundAt` holds with some constant and some
threshold, chosen before `T, s₀, n, Λ`, the ground vector and `A`. -/
def SublinearCollarBound (q R : ℕ) (J Δ D₀ Ctpl : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, SublinearCollarBoundAt q R J Δ D₀ Ctpl C N

namespace Geometry

/-- **The cut and size assertions of Proposition 9.6.** Let `T` be a template
separated from the cut, with `L ≤ s₀`, and put `X = A ∩ T` and `S₀ = A ∩ T_L`. Then
the cuts of `X` and `S₀` have at most `4n` edges, the cut of `S₀ ∖ X` at most `8n`
edges, and `|S₀| ≤ 10 n²`. The constants are universal; `24 ≤ Ctpl` is the sufficient
template constant of Lemma 9.4, and `1 ≤ D₀` follows from the standing choice
`D₀ > 2R + 10`.
Source: `08-scanner.tex`, lines 824–826 and 942–943, from Lemma 9.4, lines 571–590. -/
theorem _root_.ManyBody.Template.collar_cut_card_le {Ctpl D₀ : ℝ} {n s₀ : ℕ}
    (T : Template Ctpl n s₀) (hC : 24 ≤ Ctpl)
    (Λ : Finset (ℤ × ℤ)) (A : Finset ↥Λ)
    (hsep : T.IsSeparated D₀ (boundaryEndpoints Λ A)) (hD : 1 ≤ D₀)
    {L : ℕ} (hL : L ≤ s₀) :
    (edgeBoundary (planeDomainGraph Λ) (A.filter fun x ↦ x.val ∈ T.points)).card ≤ 4 * n ∧
    (edgeBoundary (planeDomainGraph Λ) (A.filter fun x ↦ x.val ∈ ambientDilation T.points L)).card ≤
      4 * n ∧
    (edgeBoundary (planeDomainGraph Λ) ((A.filter fun x ↦ x.val ∈ ambientDilation T.points L) \
      A.filter fun x ↦ x.val ∈ T.points)).card ≤ 8 * n ∧
    (A.filter fun x ↦ x.val ∈ ambientDilation T.points L).card ≤ 10 * n ^ 2 := by
  have hsd : (A.filter fun x ↦ x.val ∈ ambientDilation T.points L) \
      A.filter (fun x ↦ x.val ∈ T.points) =
      A.filter fun x ↦ x.val ∈ ambientDilation T.points L \ T.points := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  refine ⟨template_core_boundary_card_le T hC Λ A hsep hD,
    template_cut_boundary_card_le T hC Λ A hsep hD L hL, ?_, ?_⟩
  · rw [hsd]
    exact template_shell_cut_boundary_card_le T hC Λ A hsep hD L hL
  · have hlayers := card_ambientDilation_le_of_layers T.points n L
      (fun d hd hdL ↦ template_layer_card_le T hC d hd (hdL.trans hL))
    have hfilter : (A.filter fun x ↦ x.val ∈ ambientDilation T.points L).card ≤
        (ambientDilation T.points L).card :=
      Finset.card_le_card_of_injOn Subtype.val (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        Subtype.val_injective.injOn
    have hcore := template_card_le T (by linarith)
    have hs : s₀ ≤ n := by
      have hscale : (s₀ : ℝ) ≤ n := by
        have h1 : (1 : ℝ) ≤ T.pieceCount := by exact_mod_cast T.pieceCount_pos
        have h0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
        nlinarith only [T.scale, mul_le_mul h1 (le_refl ((s₀ : ℝ) + 1)) (by positivity)
          (by positivity : (0 : ℝ) ≤ T.pieceCount), hC, h1]
      exact_mod_cast hscale
    have hLn : L ≤ n := hL.trans hs
    calc (A.filter fun x ↦ x.val ∈ ambientDilation T.points L).card
        ≤ T.points.card + n * L := hfilter.trans hlayers
      _ ≤ 9 * n * s₀ + n * L := by gcongr
      _ ≤ 9 * n * n + n * n := by gcongr
      _ = 10 * n ^ 2 := by ring

end Geometry

/-- **Proposition 9.6 from its mutual-information inequality, at a named constant and
threshold.** If `I_Ω(X : Λ ∖ S₀) ≤ C n^(1-ε)` holds for every separated template from the
scale `N` on, then every assertion of the sublinear collar bound holds from the same scale `N`
on, with the constant `max C 10`. The cut and size assertions use only the template geometry.
The hypotheses `24 ≤ Ctpl` and `1 ≤ D₀` are the standing sufficient choices of the template
constant and of the clearance constant `D₀ > 2R + 10`.

This is a reduction, not a proof of Proposition 9.6: the information inequality is
assumed. Source: `08-scanner.tex`, lines 808–827 and 942–943. -/
theorem sublinearCollarBound_of_mutualInformation_le_at {q R : ℕ} {J Δ D₀ Ctpl : ℝ}
    (hC : 24 ≤ Ctpl) (hD : 1 ≤ D₀) (C : ℝ) (N : ℕ)
    (hI : ∀ n s₀ : ℕ, N ≤ n → ∀ (Λ : Finset (ℤ × ℤ)) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
      IsPlaneGroundState R J Δ Ω → ∀ (A : Finset ↥Λ) (T : ManyBody.Template Ctpl n s₀),
        T.IsSeparated D₀ (ManyBody.boundaryEndpoints Λ A) → Exponents.collarWidth n ≤ s₀ →
          ManyBody.regionMutualInformation Ω (A.filter fun x ↦ x.val ∈ T.points)
              (collarPart A T.points n)ᶜ ≤
            C * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))) :
    SublinearCollarBoundAt q R J Δ D₀ Ctpl (max C 10) N := by
  intro n s₀ hn Λ Ω hΩ A T hsep hL
  obtain ⟨hX, hS, hY, hcard⟩ := T.collar_cut_card_le hC Λ A hsep hD hL
  have hC10 : (10 : ℝ) ≤ max C 10 := le_max_right _ _
  have hcut {c k : ℕ} (hc : c ≤ k * n) (hk : k ≤ 10) : (c : ℝ) ≤ max C 10 * n :=
    (by exact_mod_cast hc : (c : ℝ) ≤ k * n).trans
      (mul_le_mul_of_nonneg_right ((by exact_mod_cast hk : (k : ℝ) ≤ 10).trans hC10)
        (Nat.cast_nonneg n))
  exact {
    information := (hI n s₀ hn Λ Ω hΩ A T hsep hL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    card_core_cut := hcut hX (by norm_num)
    card_collar_cut := hcut hS (by norm_num)
    card_shell_cut := hcut hY (by norm_num)
    card_collar := (by exact_mod_cast hcard : ((collarPart A T.points n).card : ℝ) ≤
      10 * (n : ℝ) ^ 2).trans (mul_le_mul_of_nonneg_right hC10 (by positivity)) }

end TNLean.PEPS.AreaLaw
