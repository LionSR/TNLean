/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixComparison
public import QICLean.ManyBody.Sites.Lattice.SupDistance
public import QICLean.ManyBody.Sites.Template.CutBoundary
public import QICLean.ManyBody.Sites.Template.AmbientBoundary

/-!
# Physical edge boundaries of deterministic depth prefixes

The source clearance rules out compact-to-opposite-colour edges. At a positive
outer front every crossing edge meets the last included row. At depth zero,
every crossing edge meets the first positive row instead. Thus the row bound
on depths one through `L` controls every full prefix, without a row estimate
at `L + 1` or a bound on the size of the target. Removing the target gives the
positive-depth prefix bound.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Lemma 9.1(2), lines 243–257, at `openai/math@adc7f124`.
-/

@[expose] public section

open ManyBody (ambientBoundary card_ambientBoundary_dilation_le_layer
  card_ambientBoundary_le_outer_layer mem_ambientDilation_iff)

open ManyBody (ambientDilation ambientDilation_zero edgeBoundary mem_ambientDilation_iff
  planeDomainGraph ambientDepth ambientDepth_le_iff_mem_ambientDilation ambientDepth_nonneg supDist
  natCast_supDist)

namespace TNLean.PEPS.AreaLaw.Scan

/-- The scanner clearance excludes actual cut endpoints from every permitted dilation.
Source: `08-scanner.tex`, lines 43–48 and 254–255. -/
theorem disjoint_ambientDilation_boundaryEndpoints_of_clearance
    (Λ T : Finset (ℤ × ℤ)) (A : Finset ↥Λ) (L r₀ : ℕ)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ A,
      ((2 * L + 10 * r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {j : ℕ} (hj : j ≤ L) :
    Disjoint (ambientDilation T j) (ManyBody.boundaryEndpoints Λ A) := by
  apply Finset.disjoint_left.mpr
  intro z hz hzcut
  obtain ⟨t, ht, hdist⟩ := mem_ambientDilation_iff.mp hz
  have hnear : (supDist t z : ℤ) ≤ (j : ℤ) := by
    simp only [natCast_supDist, max_le_iff, abs_le]
    omega
  have hfar := hclear t ht z hzcut
  omega

private theorem card_ambientBoundary_dilation_le_of_rows
    (T : Finset (ℤ × ℤ)) {n L : ℕ} (hL : 1 ≤ L)
    (hrow : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ n)
    {j : ℕ} (hj : j ≤ L) :
    (ambientBoundary (ambientDilation T j)).card ≤ 4 * n := by
  by_cases hj0 : j = 0
  · subst j
    rw [ambientDilation_zero]
    have hfirst := hrow 1 (by omega) hL
    simp only [Nat.sub_self, ambientDilation_zero] at hfirst
    exact (card_ambientBoundary_le_outer_layer T).trans (Nat.mul_le_mul_left 4 hfirst)
  · exact (card_ambientBoundary_dilation_le_layer T j (by omega)).trans
      (Nat.mul_le_mul_left 4 (hrow j (by omega) hj))

/-- Full physical depth prefixes have at most `4n` edges. The source hypotheses
are ambient row counts and clearance at actual cut endpoints; no boundary
estimate is an input. Negative fronts give the empty prefix, and the zero front
uses the first positive row. Source: Lemma 9.1(2), lines 251–255. -/
theorem card_edgeBoundary_depthPrefix_le (Λ T : Finset (ℤ × ℤ))
    (hT : T.Nonempty) (A : Finset ↥Λ) {n L r₀ : ℕ} (hL : 1 ≤ L)
    (hrow : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ n)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ A,
      ((2 * L + 10 * r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {j : ℤ} (hj : j ≤ L) :
    (edgeBoundary (planeDomainGraph Λ)
      (depthPrefix A (fun x ↦ ambientDepth T hT x.val) j)).card ≤ 4 * n := by
  by_cases hj0 : 0 ≤ j
  · lift j to ℕ using hj0
    have hjL : j ≤ L := by exact_mod_cast hj
    have heq : depthPrefix A (fun x ↦ ambientDepth T hT x.val) j =
        A.filter fun x ↦ x.val ∈ ambientDilation T j := by
      ext x
      simp only [depthPrefix, Finset.mem_filter, ambientDepth_le_iff_mem_ambientDilation]
    rw [heq]
    exact (ManyBody.card_edgeBoundary_filter_le_ambientBoundary Λ A _
      (disjoint_ambientDilation_boundaryEndpoints_of_clearance Λ T A L r₀ hclear hjL)).trans
      (card_ambientBoundary_dilation_le_of_rows T hL hrow hjL)
  · have heq : depthPrefix A (fun x ↦ ambientDepth T hT x.val) j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hd : ambientDepth T hT x.val ≤ j := (Finset.mem_filter.mp hx).2
      have hn := ambientDepth_nonneg T hT x.val
      omega
    simp [heq]

/-- Positive-depth prefixes remove the zero-depth prefix from the full prefix. -/
theorem positiveDepthPrefix_eq_sdiff {V : Type*} [DecidableEq V]
    (A : Finset V) (depth : V → ℤ) (j : ℤ) :
    positiveDepthPrefix A depth j = depthPrefix A depth j \ depthPrefix A depth 0 := by
  ext x
  simp only [positiveDepthPrefix, depthPrefix, Finset.mem_filter, Finset.mem_sdiff]
  by_cases hx : x ∈ A <;> simp [hx, not_le, and_comm]

/-- The positive-depth prefix is the chosen color restricted to the ambient
collar. Source: OpenAI, A two-dimensional area law from a global spectral gap,
08-scanner.tex, lines 21–29, at
openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a. -/
theorem positiveDepthPrefix_eq_filter_ambientDilation
    {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    (A : Finset ↥Λ) (j : ℤ) :
    positiveDepthPrefix A (fun x ↦ ambientDepth T hT x.val) j =
      A.filter fun x ↦ x.val ∈ (ambientDilation T j.toNat \ T) := by
  simp only [Finset.ext_iff, positiveDepthPrefix, Finset.mem_filter, Finset.mem_sdiff]
  by_cases hj : 0 ≤ j
  · simp only [← ambientDepth_le_iff_mem_ambientDilation T hT, Int.toNat_of_nonneg hj]
    have hzero (x : ℤ × ℤ) : ambientDepth T hT x ≤ 0 ↔ x ∈ T :=
      (ambientDepth_le_iff_mem_ambientDilation T hT x 0).trans
        (Iff.of_eq (congrArg (fun U : Finset (ℤ × ℤ) ↦ x ∈ U) (ambientDilation_zero T)))
    simp [← hzero, not_le, and_comm]
  · simp [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge hj)),
      fun x : ℤ × ℤ ↦ not_le.mpr
        ((lt_of_not_ge hj).trans_le (ambientDepth_nonneg T hT x))]

/-- Positive-depth physical prefixes have at most `8n` edges, including the
zero and negative fronts. The two contributions are the last included row
and the first positive row. Source: Lemma 9.1(2), lines 251–255. -/
theorem card_edgeBoundary_positiveDepthPrefix_le (Λ T : Finset (ℤ × ℤ))
    (hT : T.Nonempty) (A : Finset ↥Λ) {n L r₀ : ℕ} (hL : 1 ≤ L)
    (hrow : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ n)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ A,
      ((2 * L + 10 * r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {j : ℤ} (hj : j ≤ L) :
    (edgeBoundary (planeDomainGraph Λ)
      (positiveDepthPrefix A (fun x ↦ ambientDepth T hT x.val) j)).card ≤ 8 * n := by
  rw [positiveDepthPrefix_eq_sdiff]
  have hjbound := card_edgeBoundary_depthPrefix_le Λ T hT A hL hrow hclear hj
  have hzero := card_edgeBoundary_depthPrefix_le Λ T hT A hL hrow hclear
    (j := 0) (by omega)
  have hdiff := ManyBody.card_edgeBoundary_sdiff_le (G := planeDomainGraph Λ)
    (A := depthPrefix A (fun x ↦ ambientDepth T hT x.val) j)
    (B := depthPrefix A (fun x ↦ ambientDepth T hT x.val) 0)
  omega

namespace CollarScan

variable {Λ : Finset (ℤ × ℤ)} {I : Type*} (S : CollarScan ↥Λ I)

/-- The target `X = A ∩ T` (`08-scanner.tex`, line 23). -/
def target (T : Finset (ℤ × ℤ)) : Finset ↥Λ := S.A.filter fun x ↦ x.val ∈ T

/-- The shell `Q_j = A ∩ (T_j \ T)` with `T_j = T + [-j, j]²` (`08-scanner.tex`,
line 22). -/
def shell (T : Finset (ℤ × ℤ)) (j : ℕ) : Finset ↥Λ :=
  S.A.filter fun x ↦ x.val ∈ ambientDilation T j ∧ x.val ∉ T

end CollarScan

end TNLean.PEPS.AreaLaw.Scan
