/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.AbsorbedEquality
public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
import TNLean.PEPS.FundamentalTheorem.Torus.TorusFundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Injective.OneVertexComparison
import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGaugeFamily
import TNLean.PEPS.FundamentalTheorem.Torus.TorusAbsorbedCovariance
import TNLean.PEPS.FundamentalTheorem.Torus.TorusEdgeGaugeCovariance

/-!
# Uniqueness of the torus gauge family up to a multiplicative constant

This file formalizes the last clause of Theorem 3 of the normal PEPS Fundamental Theorem on the
torus: *"`X` and `Y` are unique up to a multiplicative constant"* (arXiv:1804.04964, Section 3,
Theorem 3, line 1471 of `Papers/1804.04964/paper_normal.tex`).  The source derives it from the
determinacy of the per-edge conjugator in the proof of the isomorphism lemma: the conjugating
matrix realizing the bond-algebra isomorphism *"is uniquely defined (up to a multiplicative
constant)"* (lines 560--583 of `Papers/1804.04964/paper_normal.tex`).

The route mirrors the source.  A gauge family realizing the bare-edge absorbed equality at an
edge `e` induces, at any region with `e` on its boundary, the region-insertion coefficient
identity in conjugation form, conjugated by the orientation-adapted absorbing gauge of `X e`
(`regionConjIdentity_of_edgeAbsorbed`); two families realizing the same bare-edge equality
therefore induce the same conjugation map (`gaugeConj_eq_of_coeffIdentities_target`), so their
absorbing gauges differ by a nonzero scalar (`gl_conj_unique_scalar`), and unwinding the
orientation adaptation gives the per-edge proportionality `X' e = c · X e`
(`torusAbsorbedGauge_unique_scalar_of_region`).

The uniqueness clause of the source concerns the relation `B = λ · (X, Y) A` itself, which implies
the bare-edge absorbed equality at every edge (`edgeAbsorbed_of_perVertex`). The clause is stated
in `torusGauge_unique_scalar_of_normalArcWindows` for every window size, and in
`fundamentalTheorem_normalSquarePEPS_unique` for the rectangles of Theorem 3.

**Local fix (nonzero virtual spaces):** the source treats the virtual bond spaces as nonzero
(arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`).
`torusAbsorbedGauge_unique_scalar_of_region` takes its tensor only through injectivity of one
region and its complement, which does not force nonzero bonds, so it assumes positivity.
Documented in `docs/paper-gaps/peps_injective_ft_section3_route.tex`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected entangled pair states
  generating the same state*, arXiv:1804.04964, Section 3, Theorem 3 (line 1471) and the proof
  of the isomorphism lemma (lines 560--583) of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

-- Comparing `(applyGauge B X).bondDim` with `B.bondDim` must not unfold the site tensors.
attribute [local irreducible] gaugeVertex

/-! ### Scalar bookkeeping for invertible matrices -/

/-- A proportionality between invertible matrices inverts its constant on the inverses:
if `W' = c · W` entrywise, then `W'⁻¹ = c⁻¹ · W⁻¹` entrywise.  The candidate
`c⁻¹ · W⁻¹` is a two-sided inverse of `W'`, and the matrix inverse is unique.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3 (the scalar bookkeeping behind the
uniqueness clause, line 1471 of `Papers/1804.04964/paper_normal.tex`). -/
theorem gl_inv_coe_smul {n : ℕ} {W W' : GL (Fin n) ℂ} {c : ℂˣ}
    (h : (W' : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • (W : Matrix (Fin n) (Fin n) ℂ)) :
    (↑W'⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      ((c⁻¹ : ℂˣ) : ℂ) • (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  have hWW : (W : Matrix (Fin n) (Fin n) ℂ) * (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hprod : (W' : Matrix (Fin n) (Fin n) ℂ) *
      (((c⁻¹ : ℂˣ) : ℂ) • (↑W⁻¹ : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, hWW]
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_eq_right_inv hprod]

/-! ### The conjugation-form identity of an absorbing family -/

section CoeffBridge

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] in
/-- The orientation-adapted absorbing gauge is an involution: absorbing twice returns the
original gauge.  Both branches are involutions — the packaged transpose and the group inverse.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1519--1544 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem absorbedBoundaryGauge_absorbedBoundaryGauge (B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (Z : GL (Fin (B.bondDim f.val)) ℂ) :
    absorbedBoundaryGauge (G := G) B R f (absorbedBoundaryGauge (G := G) B R f Z) = Z := by
  unfold absorbedBoundaryGauge
  split_ifs with h
  · exact glTranspose_glTranspose Z
  · exact inv_inv Z

/-- **The conjugation-form coefficient identity of an absorbing family.**

If the gauge family `X` realizes the bare-edge absorbed equality at the boundary edge `f.1` of a
region `R` — inserting `N` on `A`'s edge matches inserting the reindexed `N` on
`applyGauge B X`'s edge for every global physical configuration — then `A`'s region-insertion
coefficient at `R`, `f` matches `B`'s with the inserted matrix conjugated by the
orientation-adapted absorbing gauge of `X f.1`.

This inverts the production of the absorbed equality: the bare-edge identity lifts to the region
absorbed equality at `R` (`regionInsertedCoeff_eq_applyGauge_of_edge`), the gauge-absorption
bridge `regionInsertedCoeff_applyGauge` exposes the boundary conjugation, and the orientation
reconciliation `regionEdgeOrient_absorbedBoundaryGauge`, read through the involution of the
absorbing adaptation, rewrites it as conjugation by `absorbedBoundaryGauge B R f (X f.1)`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1519--1544 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem regionConjIdentity_of_edgeAbsorbed (A B : Tensor G d) (hbd : A.bondDim = B.bondDim)
    (X : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ)
    (R : Finset V) (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hedge : ∀ (σ : V → Fin d) (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := G) A f.val σ N =
        edgeInsertedCoeff (G := G) (applyGauge B X) f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N))
    (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
    (σ : RegionPhysicalConfig (V := V) (d := d) R)
    (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)) :
    regionInsertedCoeff (G := G) A R f M σ τ =
      regionInsertedCoeff (G := G) B R f
        ((absorbedBoundaryGauge (G := G) B R f (X f.val) :
            Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
            Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) M *
          (↑(absorbedBoundaryGauge (G := G) B R f (X f.val))⁻¹ :
            Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ)) σ τ := by
  rw [regionInsertedCoeff_eq_applyGauge_of_edge A B hbd X f.val hedge R f rfl M σ τ,
    regionInsertedCoeff_applyGauge B R X f
      (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) M) σ τ]
  have hkey := regionEdgeOrient_absorbedBoundaryGauge B R f
    (absorbedBoundaryGauge (G := G) B R f (X f.val))
    (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) M)
  rw [absorbedBoundaryGauge_absorbedBoundaryGauge B R f (X f.val)] at hkey
  rw [hkey]

end CoeffBridge

/-! ### Per-edge uniqueness of the absorbing gauge up to a scalar -/

section TorusUniqueness

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- **Per-edge uniqueness up to a scalar, from a comparison region.**

Two gauge families `X`, `X'` both realizing the bare-edge absorbed equality at the boundary edge
`f.1` of a region `R` at which `B` is region- and complement-injective have proportional gauges
at that edge: `X' f.1 = c · X f.1` for a nonzero scalar `c`.

Both families induce the conjugation-form coefficient identity at `R`, `f`, conjugated by their
orientation-adapted absorbing gauges (`regionConjIdentity_of_edgeAbsorbed`); the region-insertion
transfer map is determined by the identity (`gaugeConj_eq_of_coeffIdentities_target`), so the two
absorbing gauges induce the same conjugation and differ by a nonzero scalar
(`gl_conj_unique_scalar`).  Unwinding the orientation adaptation gives the proportionality of
the gauges themselves — with the inverse constant on the transposed-inverse branch, which the
final scalar absorbs.

Source: arXiv:1804.04964, Section 3, Theorem 3, line 1471, via the conjugator determinacy of the
isomorphism lemma, lines 560--583 of `Papers/1804.04964/paper_normal.tex`. -/
theorem torusAbsorbedGauge_unique_scalar_of_region
    {A B : Tensor (torusGraph width height) d} (hbd : A.bondDim = B.bondDim)
    (R : Finset (TorusVertex width height))
    (f : {f : Edge (torusGraph width height) //
      ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) R f})
    (hRB : RegionBlockedTensorInjective (G := torusGraph width height) B R)
    (hCB : RegionBlockedTensorInjective (G := torusGraph width height) B (Finset.univ \ R))
    (hposB : ∀ g : Edge (torusGraph width height), 0 < B.bondDim g)
    (X X' : (g : Edge (torusGraph width height)) → GL (Fin (B.bondDim g)) ℂ)
    (hedgeX : ∀ (σ : TorusVertex width height → Fin d)
      (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := torusGraph width height) A f.val σ N =
        edgeInsertedCoeff (G := torusGraph width height) (applyGauge B X) f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N))
    (hedgeX' : ∀ (σ : TorusVertex width height → Fin d)
      (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := torusGraph width height) A f.val σ N =
        edgeInsertedCoeff (G := torusGraph width height) (applyGauge B X') f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N)) :
    ∃ c : ℂˣ, (X' f.val : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (c : ℂ) • (X f.val : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := by
  -- The two absorbing gauges induce the same conjugation map.
  have hconj : ∀ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
      (absorbedBoundaryGauge (G := torusGraph width height) B R f (X f.val) :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑(absorbedBoundaryGauge (G := torusGraph width height) B R f (X f.val))⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (absorbedBoundaryGauge (G := torusGraph width height) B R f (X' f.val) :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑(absorbedBoundaryGauge (G := torusGraph width height) B R f (X' f.val))⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := fun N =>
    gaugeConj_eq_of_coeffIdentities_target (A := A) (B := B) R f hRB hCB hposB
      (hE₁ := congr_fun hbd f.val) (hE₂ := congr_fun hbd f.val)
      (absorbedBoundaryGauge (G := torusGraph width height) B R f (X f.val))
      (absorbedBoundaryGauge (G := torusGraph width height) B R f (X' f.val))
      (fun M σ τ => regionConjIdentity_of_edgeAbsorbed A B hbd X R f hedgeX M σ τ)
      (fun M σ τ => regionConjIdentity_of_edgeAbsorbed A B hbd X' R f hedgeX' M σ τ) N
  obtain ⟨c, hc⟩ := gl_conj_unique_scalar
    (absorbedBoundaryGauge (G := torusGraph width height) B R f (X f.val))
    (absorbedBoundaryGauge (G := torusGraph width height) B R f (X' f.val)) hconj
  -- Unwind the orientation adaptation on each branch.
  by_cases hmem : f.val.val.1 ∈ R
  · refine ⟨c, ?_⟩
    have hZ : absorbedBoundaryGauge (G := torusGraph width height) B R f (X f.val) =
        glTranspose (X f.val) := by
      unfold absorbedBoundaryGauge; rw [ite_eq_left hmem]
    have hZ' : absorbedBoundaryGauge (G := torusGraph width height) B R f (X' f.val) =
        glTranspose (X' f.val) := by
      unfold absorbedBoundaryGauge; rw [ite_eq_left hmem]
    rw [hZ, hZ', glTranspose_coe, glTranspose_coe] at hc
    have htr := congrArg Matrix.transpose hc
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at htr
  · refine ⟨c⁻¹, ?_⟩
    have hZ : absorbedBoundaryGauge (G := torusGraph width height) B R f (X f.val) =
        (X f.val)⁻¹ := by
      unfold absorbedBoundaryGauge; rw [ite_eq_right hmem]
    have hZ' : absorbedBoundaryGauge (G := torusGraph width height) B R f (X' f.val) =
        (X' f.val)⁻¹ := by
      unfold absorbedBoundaryGauge; rw [ite_eq_right hmem]
    rw [hZ, hZ'] at hc
    have hinv := gl_inv_coe_smul (W := (X f.val)⁻¹) (W' := (X' f.val)⁻¹) hc
    rwa [inv_inv, inv_inv] at hinv

end TorusUniqueness

/-! ### The bare-edge absorbed equality from the per-vertex relation

The torus Fundamental Theorem's per-vertex relation `A_v = λ · (gauge action of B)_v` with
`λ^{nm} = 1` already implies the bare-edge absorbed equality at every edge: the edge-inserted
coefficient is multilinear in the vertex tensors, so scaling every vertex by `λ` scales the
coefficient by `λ^{nm} = 1`.  The uniqueness of the gauge family therefore holds against the
per-vertex relation itself, the literal display `B = λ · (X, Y)A` of the source. -/

section PerVertex

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open scoped Classical in
/-- Each vertex contributes its scalar once to the edge-inserted coefficient.
This is the multilinear scaling used in the one-site comparison of
arXiv:1804.04964, proof of Theorem 3, lines 1544–1571. -/
theorem edgeInsertedCoeff_eq_prod_mul_reindexTensor (A C : Tensor G d)
    (hbd : A.bondDim = C.bondDim) (c : V → ℂ)
    (hcomp : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σp : Fin d),
      A.component v η σp =
        c v * C.component v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σp)
    (e : Edge G) (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := G) A e σ N =
      (∏ v, c v) *
        edgeInsertedCoeff (G := G) (reindexTensor (G := G) C hbd) e σ N := by
  classical
  let N' : Matrix (Fin ((reindexTensor (G := G) C hbd).bondDim e))
      (Fin ((reindexTensor (G := G) C hbd).bondDim e)) ℂ := fun i j => N i j
  change edgeInsertedCoeff (G := G) A e σ N =
    (∏ v, c v) * edgeInsertedCoeff (G := G) (reindexTensor (G := G) C hbd) e σ N'
  rw [edgeInsertedCoeff_eq_doubled, edgeInsertedCoeff_eq_doubled, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ (fun x => ?_)
  simp only [Equiv.refl_apply]
  obtain ⟨i, k, ζ⟩ := x
  have hterm : (∏ v : V, A.component v (localOfDoubled (G := G) A e i k ζ v) (σ v)) =
      (∏ v, c v) *
        ∏ v : V, (reindexTensor (G := G) C hbd).component v
          (localOfDoubled (G := G) (reindexTensor (G := G) C hbd) e i k ζ v) (σ v) :=
    calc (∏ v : V, A.component v (localOfDoubled (G := G) A e i k ζ v) (σ v))
        = ∏ v : V, c v * (reindexTensor (G := G) C hbd).component v
            (localOfDoubled (G := G) (reindexTensor (G := G) C hbd) e i k ζ v) (σ v) :=
          Finset.prod_congr rfl
            (fun v _ => hcomp v (localOfDoubled (G := G) A e i k ζ v) (σ v))
      _ = (∏ v : V, c v) * ∏ v : V, (reindexTensor (G := G) C hbd).component v
            (localOfDoubled (G := G) (reindexTensor (G := G) C hbd) e i k ζ v) (σ v) :=
          Finset.prod_mul_distrib
  rw [hterm]
  ring

open scoped Classical in
/-- **Multilinearity of the edge-inserted coefficient in the vertex tensors.**

If every component of `A` is `λ` times the corresponding component of `C` (carried across the
bond-dimension equality), then every edge-inserted coefficient of `A` is `λ^{|V|}` times that of
the reindexed `C`: the coefficient is a sum of products with one component factor per vertex.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1544--1571 of
`Papers/1804.04964/paper_normal.tex` (the per-vertex relation scales the closed contraction by
one factor of `λ` per site). -/
theorem edgeInsertedCoeff_eq_pow_card_mul_reindexTensor (A C : Tensor G d)
    (hbd : A.bondDim = C.bondDim) (lam : ℂ)
    (hcomp : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σp : Fin d),
      A.component v η σp =
        lam * C.component v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σp)
    (e : Edge G) (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := G) A e σ N =
      lam ^ (Fintype.card V) *
        edgeInsertedCoeff (G := G) (reindexTensor (G := G) C hbd) e σ N := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    (edgeInsertedCoeff_eq_prod_mul_reindexTensor A C hbd (fun _ ↦ lam) hcomp e σ N)

end PerVertex

section TorusPerVertex

variable {width height d : ℕ} [NeZero width] [NeZero height]
  [Fact (1 < width)] [Fact (1 < height)]

/-- **The bare-edge absorbed equality from the per-vertex relation.**

If `A` satisfies the per-vertex relation `A_v = λ · (gauge action of B at v)` at every torus
vertex with `λ^{nm} = 1`, then the bare-edge absorbed equality holds at every edge: inserting
`N` on `A`'s edge matches inserting the reindexed `N` on `applyGauge B X`'s edge.  The
edge-inserted coefficient picks up one factor of `λ` per site
(`edgeInsertedCoeff_eq_pow_card_mul_reindexTensor`), and `λ^{nm} = 1`.

Source: arXiv:1804.04964, Section 3, Theorem 3, lines 1449--1471 of
`Papers/1804.04964/paper_normal.tex` (the displayed relation `B = λ · (X, Y)A` with
`λ^{n·m} = 1`). -/
theorem edgeAbsorbed_of_perVertex
    {A B : Tensor (torusGraph width height) d} (hbond : A.bondDim = B.bondDim)
    (X : (g : Edge (torusGraph width height)) → GL (Fin (B.bondDim g)) ℂ) {lam : ℂ}
    (hPV : ∀ (v : TorusVertex width height)
      (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
      (σ : Fin d),
      A.component v η σ =
        lam * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (hlam : lam ^ (width * height) = 1)
    (e : Edge (torusGraph width height)) (σ : TorusVertex width height → Fin d)
    (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := torusGraph width height) A e σ N =
      edgeInsertedCoeff (G := torusGraph width height) (applyGauge B X) e σ
        (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
  have hscale := edgeInsertedCoeff_eq_pow_card_mul_reindexTensor A (applyGauge B X) hbond lam
    hPV e σ N
  rw [hscale, edgeInsertedCoeff_reindexTensor (applyGauge B X) hbond e σ N,
    card_torusVertex width height, hlam, one_mul]
  rfl

end TorusPerVertex

end PEPS
end TNLean
