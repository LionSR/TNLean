/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.AbsorbedEquality
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionTransferCovariance
import TNLean.PEPS.FundamentalTheorem.Injective.TwoInjectiveComparison
import TNLean.PEPS.FundamentalTheorem.Normal.NormalEdgeGaugeFamily

/-!
# Uniqueness of the gauge on an edge up to a scalar

This file proves that the edge gauges in the normal PEPS Fundamental Theorem are unique up to a
multiplicative constant (arXiv:1804.04964, Section 3, Theorem 3, line 1471, and the theorem
labelled `normal`, lines 1576--1583 of `Papers/1804.04964/paper_normal.tex`), on an arbitrary
finite simple graph.

A relation `A_v = c_v · (X · B)_v` with `∏ v, c v = 1` gives equal matrix insertions on every
edge of `A` and `X · B` (`edgeAbsorbed_of_perVertex`). At a region with the edge on its boundary
this is an identity of region insertions conjugated by the gauge
(`regionConjIdentity_of_edgeAbsorbed`). If the region and its complement are injective, the
identity determines the conjugation, so two gauges differ by a nonzero scalar
(`absorbedGauge_unique_scalar_of_region`).

**Local fix (nonzero virtual spaces):** the source treats the virtual bond spaces as nonzero
(arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`).
`absorbedGauge_unique_scalar_of_region` takes its tensor only through injectivity of one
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

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **The conjugation is determined by the coefficient identity.**

Suppose two invertible matrices `Z₁` and `Z₂` on the boundary edge `f` of a region `R` both
express the region insertions of `A` through those of `B` by conjugation, and `R` and its
complement are injective for `B`. Then `Z₁ N Z₁⁻¹ = Z₂ N Z₂⁻¹` for every bond matrix `N`, since
the insertion coefficient of `B` determines the inserted matrix
(`regionInsertedCoeff_transferMap_unique`).

Source: arXiv:1804.04964, Section 3, Lemma `inj_isomorph`, lines 377--457 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem gaugeConj_eq_of_coeffIdentities (A B : Tensor G d) (R : Finset V)
    (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hposB : ∀ e : Edge G, 0 < B.bondDim e)
    {hE : A.bondDim f.val = B.bondDim f.val}
    (Z₁ Z₂ : GL (Fin (B.bondDim f.val)) ℂ)
    (h₁ : ∀ (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
      (σ : RegionPhysicalConfig (V := V) (d := d) R)
      (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
      regionInsertedCoeff (G := G) A R f M σ τ =
        regionInsertedCoeff (G := G) B R f
          ((Z₁ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
            (↑Z₁⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ)) σ τ)
    (h₂ : ∀ (M : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ)
      (σ : RegionPhysicalConfig (V := V) (d := d) R)
      (τ : RegionPhysicalConfig (V := V) (d := d) (Finset.univ \ R)),
      regionInsertedCoeff (G := G) A R f M σ τ =
        regionInsertedCoeff (G := G) B R f
          ((Z₂ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) M *
            (↑Z₂⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ)) σ τ)
    (N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) :
    (Z₁ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑Z₁⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (Z₂ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑Z₂⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := by
  obtain ⟨M, rfl⟩ := (Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE)).surjective N
  exact regionInsertedCoeff_transferMap_unique A B R f hRB hCB hposB
    (fun N => (Z₁ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) N *
      (↑Z₁⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ))
    (fun N => (Z₂ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) *
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr hE) N *
      (↑Z₂⁻¹ : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ))
    h₁ h₂ M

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

open scoped Classical in
/-- **Per-edge uniqueness of an absorbing gauge family, from a comparison
region.**

Two gauge families `X`, `X'` both realizing the bare-edge absorbed equality at
the boundary edge `f.1` of a region `R` at which `B` is region- and
complement-injective are proportional at that edge: `X' f.1 = c · X f.1` for a
nonzero scalar `c`: both families induce the
conjugation-form coefficient identity at `R`, `f`
(`regionConjIdentity_of_edgeAbsorbed`), the region-insertion transfer map is
determined by the identity (`gaugeConj_eq_of_coeffIdentities`), so the two
absorbing gauges differ by a scalar (`gl_conj_unique_scalar`), and unwinding
the orientation adaptation gives the proportionality of the gauges themselves.

Source: arXiv:1804.04964, Section 3, theorem labelled `normal`, lines
1576--1583 (the gauges are unique up to a multiplicative constant), via the
conjugator determinacy of the isomorphism lemma, lines 560--583 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem absorbedGauge_unique_scalar_of_region
    (A B : Tensor G d) (hbd : A.bondDim = B.bondDim)
    (R : Finset V) (f : {f : Edge G // ManyBody.IsRegionBoundaryEdge (G := G) R f})
    (hRB : RegionBlockedTensorInjective (G := G) B R)
    (hCB : RegionBlockedTensorInjective (G := G) B (Finset.univ \ R))
    (hposB : ∀ g : Edge G, 0 < B.bondDim g)
    (X X' : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ)
    (hedgeX : ∀ (σ : V → Fin d)
      (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := G) A f.val σ N =
        edgeInsertedCoeff (G := G) (applyGauge B X) f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N))
    (hedgeX' : ∀ (σ : V → Fin d)
      (N : Matrix (Fin (A.bondDim f.val)) (Fin (A.bondDim f.val)) ℂ),
      edgeInsertedCoeff (G := G) A f.val σ N =
        edgeInsertedCoeff (G := G) (applyGauge B X') f.val σ
          (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd f.val)) N)) :
    ∃ c : ℂˣ, (X' f.val : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (c : ℂ) • (X f.val : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := by
  -- The two absorbing gauges induce the same conjugation map.
  have hconj : ∀ N : Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ,
      (absorbedBoundaryGauge (G := G) B R f (X f.val) :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑(absorbedBoundaryGauge (G := G) B R f (X f.val))⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) =
      (absorbedBoundaryGauge (G := G) B R f (X' f.val) :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) * N *
        (↑(absorbedBoundaryGauge (G := G) B R f (X' f.val))⁻¹ :
          Matrix (Fin (B.bondDim f.val)) (Fin (B.bondDim f.val)) ℂ) := by
    intro N
    exact gaugeConj_eq_of_coeffIdentities A B R f hRB hCB hposB
      (hE := congr_fun hbd f.val)
      (absorbedBoundaryGauge (G := G) B R f (X f.val))
      (absorbedBoundaryGauge (G := G) B R f (X' f.val))
      (fun M σ τ => regionConjIdentity_of_edgeAbsorbed A B hbd X R f hedgeX M σ τ)
      (fun M σ τ => regionConjIdentity_of_edgeAbsorbed A B hbd X' R f hedgeX' M σ τ) N
  obtain ⟨c, hc⟩ := gl_conj_unique_scalar
    (absorbedBoundaryGauge (G := G) B R f (X f.val))
    (absorbedBoundaryGauge (G := G) B R f (X' f.val)) hconj
  -- Unwind the orientation adaptation on each branch.
  by_cases hmem : f.val.val.1 ∈ R
  · refine ⟨c, ?_⟩
    have hZ : absorbedBoundaryGauge (G := G) B R f (X f.val) = glTranspose (X f.val) := by
      unfold absorbedBoundaryGauge; rw [ite_eq_left hmem]
    have hZ' : absorbedBoundaryGauge (G := G) B R f (X' f.val) = glTranspose (X' f.val) := by
      unfold absorbedBoundaryGauge; rw [ite_eq_left hmem]
    rw [hZ, hZ', glTranspose_coe, glTranspose_coe] at hc
    have htr := congrArg Matrix.transpose hc
    rwa [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at htr
  · refine ⟨c⁻¹, ?_⟩
    have hZ : absorbedBoundaryGauge (G := G) B R f (X f.val) = (X f.val)⁻¹ := by
      unfold absorbedBoundaryGauge; rw [ite_eq_right hmem]
    have hZ' : absorbedBoundaryGauge (G := G) B R f (X' f.val) = (X' f.val)⁻¹ := by
      unfold absorbedBoundaryGauge; rw [ite_eq_right hmem]
    rw [hZ, hZ'] at hc
    have hinv := gl_inv_coe_smul (W := (X f.val)⁻¹) (W' := (X' f.val)⁻¹) hc
    rwa [inv_inv, inv_inv] at hinv

/-! ### The bare-edge absorbed equality from the per-vertex relation -/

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
  unfold edgeInsertedCoeff
  rw [Finset.mul_sum]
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
/-- **The bare-edge absorbed equality from the per-vertex relation.**

If `A_v = c_v · (gauge action of B at v)` at every vertex with `∏ v, c v = 1`, then inserting
`N` on an edge of `A` matches inserting the reindexed `N` on the same edge of `applyGauge B X`.

Source: arXiv:1804.04964, Section 3, proof of Theorem 3, lines 1449--1471 of
`Papers/1804.04964/paper_normal.tex` (the relation `B = λ · (X, Y)A` with `λ^{n·m} = 1`). -/
theorem edgeAbsorbed_of_perVertex
    (A B : Tensor G d) (hbond : A.bondDim = B.bondDim)
    (X : (g : Edge G) → GL (Fin (B.bondDim g)) ℂ) (c : V → ℂ) (hc : (∏ v, c v) = 1)
    (hPV : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      A.component v η σ =
        c v * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (e : Edge G) (σ : V → Fin d)
    (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := G) A e σ N =
      edgeInsertedCoeff (G := G) (applyGauge B X) e σ
        (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbond e)) N) := by
  rw [edgeInsertedCoeff_eq_prod_mul_reindexTensor A (applyGauge B X) hbond c hPV e σ N,
    edgeInsertedCoeff_reindexTensor (applyGauge B X) hbond e σ N, hc, one_mul]
  rfl

end PEPS
end TNLean
