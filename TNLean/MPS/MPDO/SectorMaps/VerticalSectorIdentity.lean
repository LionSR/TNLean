/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockRetraction
import QICLean.Channel.FixedPoint.DirectSum.TraceNonincreasingDirectSum
import TNLean.MPS.MPDO.SectorMaps.VerticalSectorRetractions
import TNLean.MPS.MPDO.SectorMaps.VerticalSectorGeneration
import TNLean.MPS.MPDO.SectorMaps.VerticalSectorCompletePositivity
import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockPermutation

/-!
# Identity criterion for vertical-sector maps

A positive trace-preserving endomorphism of a finite product of matrix
algebras has a positive-definite fixed family when fixed factors generate the
identity by products of one positive length.  If its trace adjoint satisfies
the Schwarz inequality, the density-block description of its fixed points
then shows that the endomorphism is the identity.

It also contains the following results.

* `MPOTensor.transportedVerticalSector_exists_unitaryBlockEquiv_coefficient_eq`: coefficients of
  transported vertical sectors.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Appendix C.4, lines 1980--1995.
* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.14 and
  Equation (6.63).

## Identity compositions of the transported vertical-sector maps

The transported coarse-graining and refinement maps are mutually inverse on
their vertical-sector algebras.  Each square composite is positive and trace
preserving, and its trace adjoint satisfies the Schwarz inequality.  The
composite fixes the corresponding weighted vertical bond contractions, whose
positive-length products span the sector algebra.  The fixed-point
density-block criterion therefore makes each composite the identity.

No product of fixed contractions is assumed to be fixed.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608,
  Appendix C.4, lines 1974--1995.

## Relabelling of transported vertical sectors

The mutually inverse transported vertical-sector maps determine the same
matching of simple matrix summands as their trace-adjoint star-algebra
equivalence.  This file specializes the abstract classification to the
vertical canonical forms of an MPDO.

The source is CPSV16, arXiv:1606.00608, Appendix C.4, line 1997.  The
multiplicity and coefficient calculation at lines 2001--2008 is not used.
-/

section VerticalSectorIdentity

section

open scoped Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

namespace MPOTensor

private def matrixFixedPointProductSpan
    {n : Type*} [Fintype n] [DecidableEq n] (L : ℕ)
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Submodule ℂ (Matrix n n ℂ) :=
  Submodule.span ℂ (Set.range fun X : Fin L → F.fixedSubmodule ↦
    (List.ofFn fun t ↦ (X t : Matrix n n ℂ)).prod)

private def densityBlockLinearMap
    {K : ℕ} {m d : Fin K → ℕ}
    (σ : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ) :
    (∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ]
      Matrix ((k : Fin K) × (Fin (m k) × Fin (d k)))
        ((k : Fin K) × (Fin (m k) × Fin (d k))) ℂ where
  toFun X := Matrix.blockDiagonal' fun k ↦ σ k ⊗ₖ X k
  map_add' X Y := by
    rw [← Matrix.blockDiagonal'_add]
    congr 1
    funext k
    exact Matrix.kronecker_add (σ k) (X k) (Y k)
  map_smul' c X := by
    rw [← Matrix.blockDiagonal'_smul]
    congr 1
    funext k
    exact Matrix.kronecker_smul c (σ k) (X k)

private theorem densityBlockLinearMap_injective
    {K : ℕ} {m d : Fin K → ℕ}
    (σ : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ)
    (hσtrace : ∀ k, (σ k).trace = 1) :
    Function.Injective (densityBlockLinearMap (d := d) σ) := by
  intro X Y hXY
  apply funext
  intro k
  change Matrix.blockDiagonal' (fun k ↦ σ k ⊗ₖ X k) =
    Matrix.blockDiagonal' (fun k ↦ σ k ⊗ₖ Y k) at hXY
  have hblocks := Matrix.blockDiagonal'_injective hXY
  have hk := congrFun hblocks k
  have hpartial := congrArg Matrix.partialTraceLeft hk
  simpa only [Matrix.partialTraceLeft_kronecker, hσtrace, one_smul] using hpartial

private theorem unitaryReindexLinearEquiv_list_prod
    {n H : Type*} [Fintype n] [DecidableEq n]
    [Fintype H] [DecidableEq H] (e : H ≃ n)
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : List (Matrix n n ℂ)) :
    Matrix.unitaryReindexLinearEquiv e U hU A.prod =
      (A.map (Matrix.unitaryReindexLinearEquiv e U hU)).prod := by
  induction A with
  | nil =>
      simpa only [List.prod_nil, List.map_nil] using
        Matrix.unitaryReindexLinearEquiv_one e U hU
  | cons A l ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons,
        Matrix.unitaryReindexLinearEquiv_mul, ih]

private theorem densityBlockLinearMap_list_prod
    {K L : ℕ} {m d : Fin K → ℕ}
    (σ : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℂ)
    (X : Fin L → ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    (List.ofFn fun t ↦ densityBlockLinearMap σ (X t)).prod =
      densityBlockLinearMap (fun k ↦ (σ k) ^ L)
        (fun k ↦ (List.ofFn fun t ↦ X t k).prod) := by
  induction L with
  | zero =>
      simp only [List.ofFn_zero, List.prod_nil, pow_zero]
      change 1 = Matrix.blockDiagonal' fun k ↦
        (1 : Matrix (Fin (m k)) (Fin (m k)) ℂ) ⊗ₖ
          (1 : Matrix (Fin (d k)) (Fin (d k)) ℂ)
      simp only [Matrix.one_kronecker_one]
      rw [show (fun k ↦ (1 : Matrix (Fin (m k) × Fin (d k))
        (Fin (m k) × Fin (d k)) ℂ)) = 1 by rfl]
      exact Matrix.blockDiagonal'_one.symm
  | succ L ih =>
      rw [List.ofFn_succ, List.prod_cons]
      have ih' := ih (fun t ↦ X t.succ)
      rw [ih']
      change Matrix.blockDiagonal' (fun k ↦ σ k ⊗ₖ X 0 k) *
          Matrix.blockDiagonal' (fun k ↦
            ((σ k) ^ L) ⊗ₖ (List.ofFn fun t ↦ X t.succ k).prod) =
        Matrix.blockDiagonal' (fun k ↦
          ((σ k) ^ (L + 1)) ⊗ₖ (List.ofFn fun t ↦ X t k).prod)
      rw [← Matrix.blockDiagonal'_mul]
      congr 1
      funext k
      rw [← Matrix.mul_kronecker_mul, pow_succ']
      rw [List.ofFn_succ, List.prod_cons]

private theorem reindex_directSumDiagonalEmbedding_list_prod
    {ι β : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [Fintype β] [DecidableEq β] (e : ((k : ι) × n k) ≃ β)
    (A : List (∀ k, Matrix (n k) (n k) ℂ)) :
    Matrix.reindex e e (Matrix.directSumDiagonalEmbedding A.prod) =
      (A.map fun X ↦
        Matrix.reindex e e (Matrix.directSumDiagonalEmbedding X)).prod := by
  let := Fintype.ofFinite ι
  induction A with
  | nil =>
      simp only [List.prod_nil, List.map_nil]
      change Matrix.reindex e e (Matrix.blockDiagonal' 1) = 1
      rw [Matrix.blockDiagonal'_one]
      exact Matrix.reindexLinearEquiv_one ℂ ℂ e
  | cons A l ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons,
        Matrix.directSumDiagonalEmbedding_mul]
      rw [show Matrix.reindex e e
          (Matrix.directSumDiagonalEmbedding A *
            Matrix.directSumDiagonalEmbedding l.prod) =
          Matrix.reindex e e (Matrix.directSumDiagonalEmbedding A) *
            Matrix.reindex e e (Matrix.directSumDiagonalEmbedding l.prod) by
        exact (Matrix.reindexLinearEquiv_mul ℂ ℂ e e e _ _).symm]
      rw [ih]

/-- Full-matrix density-block argument underlying the public direct-sum
theorem below.  This is the dimension implication of Wolf, Theorem 6.14 and
Equation (6.63); see the public wrapper for the source and scope discussion. -/
private theorem matrixFixedPointProductSpan_finrank_le_of_densityBlocks
    {N : ℕ} {F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ]
      Matrix (Fin N) (Fin N) ℂ}
    (hF : IsPositiveMap F) (hTP : IsTracePreservingMap F)
    (hSchwarz : IsSchwarzMap (Matrix.traceAdjointMap F))
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.PosDef) (hρfix : F ρ = ρ)
    (L : ℕ) :
    Module.finrank ℂ (matrixFixedPointProductSpan L F) ≤
      Module.finrank ℂ F.fixedSubmodule := by
  obtain ⟨K, d, m, e, U, σ, hU, _, _, _, hσtrace, _, hfixed⟩ :=
    hF.exists_block_densities_of_meanErgodicProjection
      hTP hSchwarz hρ hρfix
  let Φ := Matrix.unitaryReindexLinearEquiv e U hU
  let D := densityBlockLinearMap (d := d) σ
  let DL := densityBlockLinearMap (d := d) (fun k ↦ (σ k) ^ L)
  have hDinj : Function.Injective D :=
    densityBlockLinearMap_injective (d := d) σ hσtrace
  have hFixedRange : F.fixedSubmodule.map Φ.toLinearMap =
      LinearMap.range D := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨X, hX⟩ :=
        (hfixed A).mp (LinearMap.mem_fixedSubmodule_iff.mp hA)
      refine ⟨X, ?_⟩
      apply Eq.symm
      dsimp only [D, Φ]
      change Matrix.reindex e.symm e.symm (star U * A * U) =
        densityBlockLinearMap (d := d) σ X
      change star U * A * U =
        Matrix.reindex e e (densityBlockLinearMap (d := d) σ X) at hX
      rw [hX]
      simpa only [Matrix.coe_reindexLinearEquiv,
        Matrix.symm_reindexLinearEquiv] using
        (Matrix.reindexLinearEquiv ℂ ℂ e e).symm_apply_apply
          (densityBlockLinearMap (d := d) σ X)
    · rintro ⟨X, rfl⟩
      let A := Φ.symm (D X)
      have hAcoord : star U * A * U = Matrix.reindex e e (D X) := by
        rw [show A = U * Matrix.reindex e e (D X) * star U by
          exact Matrix.unitaryReindexLinearEquiv_symm_apply e U hU (D X)]
        have hUleft : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
        calc
          star U * (U * Matrix.reindex e e (D X) * star U) * U =
              (star U * U) * Matrix.reindex e e (D X) * (star U * U) := by
            simp only [Matrix.mul_assoc]
          _ = Matrix.reindex e e (D X) := by rw [hUleft]; simp
      have hAfix : F A = A := (hfixed A).mpr ⟨X, hAcoord⟩
      refine ⟨A, LinearMap.mem_fixedSubmodule_iff.mpr hAfix, ?_⟩
      exact Φ.apply_symm_apply (D X)
  have hProductMap :
      (matrixFixedPointProductSpan L F).map Φ.toLinearMap ≤
        LinearMap.range DL := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    change Φ ((List.ofFn fun t ↦ (X t : Matrix (Fin N) (Fin N) ℂ)).prod) ∈
      LinearMap.range DL
    choose Y hY using fun t ↦ (hfixed (X t)).mp (X t).property
    have hΦ (t : Fin L) : Φ (X t) = D (Y t) := by
      dsimp only [Φ, D]
      change Matrix.reindex e.symm e.symm
          (star U * (X t : Matrix (Fin N) (Fin N) ℂ) * U) =
        densityBlockLinearMap (d := d) σ (Y t)
      have hYt := hY t
      change star U * (X t : Matrix (Fin N) (Fin N) ℂ) * U =
        Matrix.reindex e e (densityBlockLinearMap (d := d) σ (Y t)) at hYt
      rw [hYt]
      simpa only [Matrix.coe_reindexLinearEquiv,
        Matrix.symm_reindexLinearEquiv] using
        (Matrix.reindexLinearEquiv ℂ ℂ e e).symm_apply_apply
          (densityBlockLinearMap (d := d) σ (Y t))
    refine ⟨fun k ↦ (List.ofFn fun t ↦ Y t k).prod, ?_⟩
    calc
      DL (fun k ↦ (List.ofFn fun t ↦ Y t k).prod) =
          (List.ofFn fun t ↦ D (Y t)).prod := by
        exact (densityBlockLinearMap_list_prod σ Y).symm
      _ = (List.ofFn fun t ↦ Φ (X t)).prod := by
        congr 2
        funext t
        exact (hΦ t).symm
      _ = Φ ((List.ofFn fun t ↦
          (X t : Matrix (Fin N) (Fin N) ℂ)).prod) := by
        rw [unitaryReindexLinearEquiv_list_prod]
        rw [List.map_ofFn]
        rfl
  calc
    Module.finrank ℂ (matrixFixedPointProductSpan L F) =
        Module.finrank ℂ
          ((matrixFixedPointProductSpan L F).map Φ.toLinearMap) :=
      (LinearEquiv.finrank_map_eq Φ (matrixFixedPointProductSpan L F)).symm
    _ ≤ Module.finrank ℂ (LinearMap.range DL) :=
      Submodule.finrank_mono hProductMap
    _ ≤ Module.finrank ℂ (∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) :=
      LinearMap.finrank_range_le DL
    _ = Module.finrank ℂ (LinearMap.range D) :=
      (LinearMap.finrank_range_of_inj hDinj).symm
    _ = Module.finrank ℂ (F.fixedSubmodule.map Φ.toLinearMap) := by
      rw [hFixedRange]
    _ = Module.finrank ℂ F.fixedSubmodule :=
      LinearEquiv.finrank_map_eq Φ F.fixedSubmodule

/-- Products of $L$ fixed points of a positive trace-preserving map on a
finite direct sum have dimension at most that of the fixed-point space,
provided that the trace adjoint satisfies the Schwarz inequality and the map
has a positive-definite fixed family.

The proof applies Wolf's density-block classification to the canonical
full-matrix extension.  In density-block coordinates the fixed points are
$\bigoplus_k \sigma_k\otimes X_k$, whereas their $L$-fold products lie in the
range of $X\mapsto\bigoplus_k\sigma_k^L\otimes X_k$.  Both parameter spaces
therefore have the same dimension bound.

Source: Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.14 and
Equation (6.63); local source
`Notes/WolfNoteTexSource/ch06_spectral_properties.tex`, lines 1469--1494.
This is the dimension implication used in arXiv:1606.00608, Appendix C.4,
lines 1980--1995.

**Scope restriction (faithful fixed family):** Wolf's Theorem 6.14 does not
assume a positive-definite fixed point and allows a complementary zero
summand.  The present theorem is its full-support corollary for a direct-sum
map with a positive-definite fixed family.  In the CPSV16 argument this family
is supplied separately by the fixed contraction factors and their
positive-length product span.  This restriction and its elimination in the
tensor-attached argument are documented in
`docs/paper-gaps/cpsv16_vertical_sector_invertibility.tex`.

The condition $L>0$ is retained to match the quantifier in the cited
formulation; the proof also gives the bound for $L=0$. -/
theorem fixedPointProductSpan_finrank_le_of_densityBlocks
    {g : ℕ} {dim : Fin g → ℕ}
    {F : VerticalSectorAlgebra dim →ₗ[ℂ] VerticalSectorAlgebra dim}
    (hF : Matrix.IsPositiveDirectSumMap F)
    (hTP : Matrix.IsTracePreservingDirectSumMap F)
    (hSchwarz : Matrix.IsSchwarzDirectSumMap
      (Matrix.directSumTraceAdjointMap F))
    {ρ : VerticalSectorAlgebra dim} (hρ : ∀ k, (ρ k).PosDef)
    (hρfix : F ρ = ρ) (L : ℕ) (_hL : 0 < L) :
    Module.finrank ℂ (fixedPointProductSpan L F) ≤
      Module.finrank ℂ F.fixedSubmodule := by
  let s := (k : Fin g) × Fin (dim k)
  let efin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let E := Matrix.directSumExtension F
  let EFin := Matrix.reindexEndomorphism efin E
  let ρExt := Matrix.directSumDiagonalEmbedding ρ
  let ρFin := Matrix.reindex efin efin ρExt
  obtain ⟨hEFin, hTPFin, hSchwarzFin, hρFin, hρFinFix⟩ :
      IsPositiveMap EFin ∧ IsTracePreservingMap EFin ∧
        IsSchwarzMap (Matrix.traceAdjointMap EFin) ∧
        ρFin.PosDef ∧ EFin ρFin = ρFin := by
    simpa only [ρFin, ρExt, EFin, E] using
      hF.reindexedExtension_properties hTP hSchwarz hρ hρfix efin
  have hFull := matrixFixedPointProductSpan_finrank_le_of_densityBlocks
    hEFin hTPFin hSchwarzFin hρFin hρFinFix L
  let ιmap : VerticalSectorAlgebra dim →ₗ[ℂ]
      Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ efin efin).toLinearMap.comp
      Matrix.directSumDiagonalEmbedding
  have hιinj : Function.Injective ιmap := by
    intro A B hAB
    apply Matrix.blockDiagonal'_injective
    apply (Matrix.reindexLinearEquiv ℂ ℂ efin efin).injective
    exact hAB
  have hιfixed (A : VerticalSectorAlgebra dim) (hA : F A = A) :
      EFin (ιmap A) = ιmap A := by
    change Matrix.reindex efin efin
        (E (Matrix.reindex efin.symm efin.symm
          (Matrix.reindex efin efin
            (Matrix.directSumDiagonalEmbedding A)))) =
      Matrix.reindex efin efin (Matrix.directSumDiagonalEmbedding A)
    have hback : Matrix.reindex efin.symm efin.symm
        (Matrix.reindex efin efin (Matrix.directSumDiagonalEmbedding A)) =
        Matrix.directSumDiagonalEmbedding A := by
      simpa only [Matrix.coe_reindexLinearEquiv,
        Matrix.symm_reindexLinearEquiv] using
        (Matrix.reindexLinearEquiv ℂ ℂ efin efin).symm_apply_apply
          (Matrix.directSumDiagonalEmbedding A)
    rw [hback]
    rw [(Matrix.directSumExtension_embedding_eq_self_iff F A).2 hA]
  have hProductMap : (fixedPointProductSpan L F).map ιmap ≤
      matrixFixedPointProductSpan L EFin := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    change ιmap (fun α ↦
        (List.ofFn fun t ↦ (X t : VerticalSectorAlgebra dim) α).prod) ∈
      matrixFixedPointProductSpan L EFin
    have hsector : (fun α ↦
        (List.ofFn fun t ↦ (X t : VerticalSectorAlgebra dim) α).prod) =
        (List.ofFn fun t ↦ (X t : VerticalSectorAlgebra dim)).prod := by
      funext α
      rw [Pi.list_prod_apply, List.map_ofFn]
      rfl
    rw [hsector]
    apply Submodule.subset_span
    let XFin : Fin L → EFin.fixedSubmodule := fun t ↦
      ⟨ιmap (X t), hιfixed (X t) (X t).property⟩
    refine ⟨XFin, ?_⟩
    change (List.ofFn fun t ↦ (XFin t : Matrix (Fin (Fintype.card s))
        (Fin (Fintype.card s)) ℂ)).prod =
      ιmap (List.ofFn fun t ↦ (X t : VerticalSectorAlgebra dim)).prod
    symm
    change Matrix.reindex efin efin
        (Matrix.directSumDiagonalEmbedding
          (List.ofFn fun t ↦ (X t : VerticalSectorAlgebra dim)).prod) = _
    rw [reindex_directSumDiagonalEmbedding_list_prod]
    rw [List.map_ofFn]
    rfl
  let back : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℂ →ₗ[ℂ]
      Matrix s s ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ efin.symm efin.symm).toLinearMap
  let compress : EFin.fixedSubmodule →ₗ[ℂ] VerticalSectorAlgebra dim :=
    Matrix.directSumDiagonalCompression.comp
      (back.comp EFin.fixedSubmodule.subtype)
  have hBackFixed (B : EFin.fixedSubmodule) : E (back B) = back B := by
    have hB := B.property
    change Matrix.reindex efin efin
        (E (Matrix.reindex efin.symm efin.symm
          (B : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℂ))) =
      (B : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℂ) at hB
    apply (Matrix.reindexLinearEquiv ℂ ℂ efin efin).injective
    change Matrix.reindex efin efin (E (back B)) =
      Matrix.reindex efin efin (back B)
    calc
      Matrix.reindex efin efin (E (back B)) = B := hB
      _ = Matrix.reindex efin efin (back B) := by
        dsimp only [back, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply, Submodule.coe_subtype]
        simpa only [Matrix.coe_reindexLinearEquiv,
          Matrix.symm_reindexLinearEquiv] using
          ((Matrix.reindexLinearEquiv ℂ ℂ efin efin).apply_symm_apply
            (B : Matrix (Fin (Fintype.card s))
              (Fin (Fintype.card s)) ℂ)).symm
  have hCompressFixed (B : EFin.fixedSubmodule) : F (compress B) = compress B := by
    have hB := congrArg Matrix.directSumDiagonalCompression (hBackFixed B)
    change F (Matrix.directSumDiagonalCompression (back B)) =
      Matrix.directSumDiagonalCompression (back B)
    simpa only [E, Matrix.directSumExtension_apply,
      Matrix.directSumDiagonalCompression_embedding] using hB
  let κ : EFin.fixedSubmodule →ₗ[ℂ] F.fixedSubmodule :=
    LinearMap.codRestrict F.fixedSubmodule compress
      (fun B ↦ LinearMap.mem_fixedSubmodule_iff.mpr (hCompressFixed B))
  have hκinj : Function.Injective κ := by
    intro B C hBC
    apply Subtype.ext
    apply (Matrix.reindexLinearEquiv ℂ ℂ efin.symm efin.symm).injective
    change back B = back C
    have hEmbed (X : EFin.fixedSubmodule) :
        back X = Matrix.directSumDiagonalEmbedding (compress X) := by
      calc
        back X = E (back X) := (hBackFixed X).symm
        _ = Matrix.directSumDiagonalEmbedding
            (F (Matrix.directSumDiagonalCompression (back X))) := rfl
        _ = Matrix.directSumDiagonalEmbedding (compress X) := by
          change Matrix.directSumDiagonalEmbedding (F (compress X)) =
            Matrix.directSumDiagonalEmbedding (compress X)
          rw [hCompressFixed X]
    rw [hEmbed B, hEmbed C]
    congr 1
    change compress B = compress C
    exact congrArg Subtype.val hBC
  let ιProduct : fixedPointProductSpan L F →ₗ[ℂ]
      matrixFixedPointProductSpan L EFin :=
    LinearMap.codRestrict (matrixFixedPointProductSpan L EFin)
      (ιmap.comp (fixedPointProductSpan L F).subtype) (fun X ↦ by
        apply hProductMap
        exact ⟨X, X.property, rfl⟩)
  have hιProductInj : Function.Injective ιProduct := by
    intro A B hAB
    apply Subtype.ext
    apply hιinj
    exact congrArg Subtype.val hAB
  exact (LinearMap.finrank_le_finrank_of_injective hιProductInj).trans
    (hFull.trans (LinearMap.finrank_le_finrank_of_injective hκinj))

end MPOTensor
end

end

section

open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace MPOTensor

/-- A positive trace-preserving endomorphism of a vertical-sector algebra is
the identity if its trace adjoint satisfies the Schwarz inequality and it
fixes weighted bond contractions whose products span the sector algebra.

No product of fixed contractions is assumed to be fixed.  The fixed
contractions first give a positive-definite fixed family.  Wolf's
density-block description then bounds the dimension of the products of fixed
points, which forces every sector matrix to be fixed.

Source application: arXiv:1606.00608, Appendix C.4, lines 1980--1995. -/
theorem eq_id_of_weightedVerticalBondContractions_fixed_of_traceAdjointSchwarz
    {g D L : ℕ} {dim : Fin g → ℕ}
    (m : Fin g → ℂ)
    (A : (α : Fin g) → MPOTensor D (dim α))
    (F : VerticalSectorAlgebra dim →ₗ[ℂ] VerticalSectorAlgebra dim)
    (hL : 0 < L)
    (hF : Matrix.IsPositiveDirectSumMap F)
    (hTP : Matrix.IsTracePreservingDirectSumMap F)
    (hSchwarz : Matrix.IsSchwarzDirectSumMap
      (Matrix.directSumTraceAdjointMap F))
    (hSpan : WeightedVerticalBondContractionProductSpanTop m A L)
    (hFixed : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      F (weightedVerticalBondContraction m A X) =
        weightedVerticalBondContraction m A X) :
    F = LinearMap.id := by
  have hOne :=
    one_mem_product_span_of_weightedVerticalBondContractions m A hSpan
  obtain ⟨ρ, hρ, hρFixed⟩ :=
    hF.exists_posDef_fixedFamily_of_fixed_product_span
      hTP (weightedVerticalBondContraction m A) L hL hFixed hOne
  apply eq_id_of_weightedVerticalBondContractions_fixed_of_productSpan_finrank_le
    m A F hSpan hFixed
  exact fixedPointProductSpan_finrank_le_of_densityBlocks
    hF hTP hSchwarz hρ hρFixed L hL

end MPOTensor
end

end

section

open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

namespace MPOTensor

/-- The transported coarse-graining--refinement and
refinement--coarse-graining composites are the identities on their respective
vertical-sector algebras.

The hypotheses are precisely those of the tensor-derived trace-preservation
and trace-adjoint Schwarz theorems.  The proof uses only positivity, trace
preservation, the two Schwarz inequalities, fixedness of the distinguished
contraction families, and their positive-length product spans.

Source: arXiv:1606.00608, Appendix C.4, lines 1974--1995. -/
theorem transportedVerticalSector_composites_eq_id
    {g₁ g₂ d D : ℕ}
    (h : VerticalSectorHypotheses
      (g₁ := g₁) (g₂ := g₂) (d := d) (D := D)) :
    h.SbarTbar = LinearMap.id ∧
      h.TbarSbar = LinearMap.id := by
  classical
  have hTbarpos (X : VerticalSectorAlgebra h.dim₁)
      (hX : IsVerticalSectorPosSemidef X) :
      IsVerticalSectorPosSemidef (h.Tbar X) := by
    exact transportedVerticalSectorT_posSemidef
      h.dim₁ h.mult₁ h.weight₁ h.dim₂ h.mult₂ h.hMult₁ h.hWeight₁ h.U₁ h.U₂ h.T h.hTCPTP X hX
  have hSbarpos (X : VerticalSectorAlgebra h.dim₂)
      (hX : IsVerticalSectorPosSemidef X) :
      IsVerticalSectorPosSemidef (h.Sbar X) := by
    exact transportedVerticalSectorS_posSemidef
      h.dim₁ h.mult₁ h.dim₂ h.mult₂ h.weight₂ h.hMult₂ h.hWeight₂ h.U₁ h.U₂ h.S h.hSCPTP X hX
  have hF₁pos : Matrix.IsPositiveDirectSumMap h.SbarTbar := by
    intro X hX
    exact hSbarpos (h.Tbar X) (hTbarpos X hX)
  have hF₂pos : Matrix.IsPositiveDirectSumMap h.TbarSbar := by
    intro X hX
    exact hTbarpos (h.Sbar X) (hSbarpos X hX)
  obtain ⟨hF₁TP, hF₂TP, _, _⟩ :=
    transportedVerticalSector_composites_tracePreserving h
  obtain ⟨hF₁Schwarz, hF₂Schwarz⟩ :=
    transportedVerticalSector_composites_traceAdjointSchwarz h
  obtain ⟨L₁, hL₁, hSpan₁⟩ :=
    exists_positive_verticalMultiplicityTraceBondContractionProductSpanTop_of_bnt
      h.hBNT₁ h.weight₁ h.hMult₁ h.hWeight₁
  obtain ⟨L₂, hL₂, hSpan₂⟩ :=
    exists_positive_verticalMultiplicityTraceBondContractionProductSpanTop_of_bnt
      h.hBNT₂ h.weight₂ h.hMult₂ h.hWeight₂
  have hFixed₁ (X : Matrix (Fin D) (Fin D) ℂ) :
      h.SbarTbar (weightedVerticalBondContraction
        (verticalMultiplicityTrace h.weight₁) h.A₁ X) =
        weightedVerticalBondContraction
          (verticalMultiplicityTrace h.weight₁) h.A₁ X := by
    change h.SbarTbar (fun α ↦ verticalMultiplicityTrace h.weight₁ α •
      MPSTensor.contractBondMatrix (h.A₁ α) X) =
        fun α ↦ verticalMultiplicityTrace h.weight₁ α •
          MPSTensor.contractBondMatrix (h.A₁ α) X
    exact transportedVerticalSectorS_comp_T_fixed_contractBondMatrix_trace_smul
      h.toVerticalSectorFixedGeneratorHypotheses X
  have hFixed₂ (X : Matrix (Fin D) (Fin D) ℂ) :
      h.TbarSbar (weightedVerticalBondContraction
        (verticalMultiplicityTrace h.weight₂) h.A₂ X) =
        weightedVerticalBondContraction
          (verticalMultiplicityTrace h.weight₂) h.A₂ X := by
    change h.TbarSbar (fun β ↦ verticalMultiplicityTrace h.weight₂ β •
      MPSTensor.contractBondMatrix (h.A₂ β) X) =
        fun β ↦ verticalMultiplicityTrace h.weight₂ β •
          MPSTensor.contractBondMatrix (h.A₂ β) X
    exact transportedVerticalSectorT_comp_S_fixed_contractBondMatrix_trace_smul
      h.toVerticalSectorFixedGeneratorHypotheses X
  constructor
  · exact eq_id_of_weightedVerticalBondContractions_fixed_of_traceAdjointSchwarz
      (verticalMultiplicityTrace h.weight₁) h.A₁ h.SbarTbar hL₁ hF₁pos hF₁TP hF₁Schwarz
      hSpan₁ hFixed₁
  · exact eq_id_of_weightedVerticalBondContractions_fixed_of_traceAdjointSchwarz
      (verticalMultiplicityTrace h.weight₂) h.A₂ h.TbarSbar hL₂ hF₂pos hF₂TP hF₂Schwarz
      hSpan₂ hFixed₂

end MPOTensor
end

end

section

open scoped Matrix ComplexOrder

noncomputable section

namespace MPOTensor

/-- The two transported vertical-sector algebras have matched simple summands,
and their mutually inverse maps act by conjugation with the same unitaries.

Source: CPSV16, arXiv:1606.00608, Appendix C.4, line 1997. The multiplicity
and coefficient comparison at lines 2001--2008 is not asserted here. -/
theorem transportedVerticalSector_exists_unitaryBlockEquiv
    {g₁ g₂ d D : ℕ}
    (h : VerticalSectorHypotheses
      (g₁ := g₁) (g₂ := g₂) (d := d) (D := D)) :
    ∃ sigma : Fin g₁ ≃ Fin g₂, ∃ hDim : ∀ i, h.dim₁ i = h.dim₂ (sigma i),
      ∃ V : ∀ i, Matrix.unitaryGroup (Fin (h.dim₂ (sigma i))) ℂ,
        (∀ (i : Fin g₁) (X : Matrix (Fin (h.dim₁ i)) (Fin (h.dim₁ i)) ℂ),
            h.Tbar (Pi.single i X) = Pi.single (sigma i)
              ((V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ) *
                Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) X *
                  (V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ)ᴴ)) ∧
          ∀ (i : Fin g₁) (Y : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ),
            h.Sbar (Pi.single (sigma i) Y) = Pi.single i
              ((Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i))).symm
                ((V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ)ᴴ * Y *
                  (V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ))) := by
  classical
  let : ∀ i, NeZero (h.dim₁ i) := fun i ↦ ⟨(h.hBNT₁.blocks_dim_pos i).ne'⟩
  let : ∀ j, NeZero (h.dim₂ j) := fun j ↦ ⟨(h.hBNT₂.blocks_dim_pos j).ne'⟩
  have hTbar : Matrix.IsKrausDirectSumMap h.Tbar := by
    exact transportedVerticalSectorT_isKrausDirectSumMap
      h.dim₁ h.mult₁ h.weight₁ h.dim₂ h.mult₂ h.hMult₁ h.hWeight₁
      h.U₁ h.U₂ h.T h.hTCPTP.cp
  have hSbar : Matrix.IsKrausDirectSumMap h.Sbar := by
    exact transportedVerticalSectorS_isKrausDirectSumMap
      h.dim₁ h.mult₁ h.dim₂ h.mult₂ h.weight₂ h.hMult₂ h.hWeight₂
      h.U₁ h.U₂ h.S h.hSCPTP.cp
  obtain ⟨_, _, hTbarTP, hSbarTP⟩ :=
    transportedVerticalSector_composites_tracePreserving h
  obtain ⟨hST, hTS⟩ := transportedVerticalSector_composites_eq_id h
  obtain ⟨sigma, hDim, V, hVT, hVS⟩ :=
    Matrix.exists_blockEquiv_dim_eq_unitary_forward_of_mutual_inverse_kraus_direct_sum_maps
      h.Tbar h.Sbar hTbar hSbar hTbarTP hSbarTP hST hTS
  exact ⟨sigma, hDim, V, hVT, hVS⟩

end MPOTensor
end

end

end VerticalSectorIdentity

section VerticalSectorCoefficientComparison

/-!
## Coefficients of transported vertical sectors

The unitary relabelling of the transported vertical-sector maps determines the
coefficient relating each two-site vertical BNT representative to its paired
one-site representative.  The coefficient is the ratio of the traces of the
two positive multiplicity matrices.

The source is CPSV16, arXiv:1606.00608, Appendix C.4, lines 2001--2008.
-/

open scoped Matrix ComplexOrder

noncomputable section

namespace MPOTensor

private theorem component_eq_of_unitary_single
    {g₁ g₂ : ℕ} {dim₁ : Fin g₁ → ℕ} {dim₂ : Fin g₂ → ℕ}
    (Tbar : VerticalSectorAlgebra dim₁ →ₗ[ℂ] VerticalSectorAlgebra dim₂)
    (sigma : Fin g₁ ≃ Fin g₂) (hDim : ∀ i, dim₁ i = dim₂ (sigma i))
    (V : ∀ i, Matrix.unitaryGroup (Fin (dim₂ (sigma i))) ℂ)
    (hSingle : ∀ (i : Fin g₁)
      (X : Matrix (Fin (dim₁ i)) (Fin (dim₁ i)) ℂ),
      Tbar (Pi.single i X) = Pi.single (sigma i)
        ((V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) X *
            (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ))
    (Y : VerticalSectorAlgebra dim₁) (i : Fin g₁) :
    Tbar Y (sigma i) =
      (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (Y i) *
          (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ := by
  classical
  calc
    Tbar Y (sigma i) = Tbar (∑ j, Pi.single j (Y j)) (sigma i) := by
      rw [Finset.univ_sum_single]
    _ = ∑ j, Tbar (Pi.single j (Y j)) (sigma i) := by
      rw [map_sum, Finset.sum_apply]
    _ = (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (Y i) *
            (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ := by
      rw [Finset.sum_eq_single i]
      · rw [hSingle, Pi.single_eq_same]
      · intro j _ hji
        rw [hSingle, Pi.single_eq_of_ne]
        exact sigma.injective.ne hji.symm
      · simp

private theorem component_eq_trace_ratio_smul_of_unitary_single
    {g₁ g₂ : ℕ} {dim₁ : Fin g₁ → ℕ} {dim₂ : Fin g₂ → ℕ}
    {mult₁ : Fin g₁ → ℕ} {mult₂ : Fin g₂ → ℕ}
    (weight₁ : (α : Fin g₁) → Fin (mult₁ α) → ℂ)
    (weight₂ : (β : Fin g₂) → Fin (mult₂ β) → ℂ)
    (hMult₂ : ∀ β, 0 < mult₂ β)
    (hWeight₂ : ∀ β q, (0 : ℂ) < weight₂ β q)
    (Tbar : VerticalSectorAlgebra dim₁ →ₗ[ℂ] VerticalSectorAlgebra dim₂)
    (sigma : Fin g₁ ≃ Fin g₂) (hDim : ∀ i, dim₁ i = dim₂ (sigma i))
    (V : ∀ i, Matrix.unitaryGroup (Fin (dim₂ (sigma i))) ℂ)
    (hSingle : ∀ (i : Fin g₁)
      (X : Matrix (Fin (dim₁ i)) (Fin (dim₁ i)) ℂ),
      Tbar (Pi.single i X) = Pi.single (sigma i)
        ((V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) X *
            (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ))
    (X₁ : VerticalSectorAlgebra dim₁) (X₂ : VerticalSectorAlgebra dim₂)
    (hScaled : Tbar (fun α ↦ verticalMultiplicityTrace weight₁ α • X₁ α) =
      fun β ↦ verticalMultiplicityTrace weight₂ β • X₂ β)
    (i : Fin g₁) :
    X₂ (sigma i) =
      (verticalMultiplicityTrace weight₁ i /
        verticalMultiplicityTrace weight₂ (sigma i)) •
      ((V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (X₁ i) *
          (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ) := by
  have hComponent := congrFun hScaled (sigma i)
  rw [component_eq_of_unitary_single Tbar sigma hDim V hSingle] at hComponent
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul] at hComponent
  have hn : verticalMultiplicityTrace weight₂ (sigma i) ≠ 0 :=
    verticalMultiplicityTrace_ne_zero (sigma i) (hMult₂ (sigma i)) (hWeight₂ (sigma i))
  calc
    X₂ (sigma i) = (verticalMultiplicityTrace weight₂ (sigma i))⁻¹ •
        (verticalMultiplicityTrace weight₂ (sigma i) • X₂ (sigma i)) := by
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = (verticalMultiplicityTrace weight₂ (sigma i))⁻¹ •
        (verticalMultiplicityTrace weight₁ i •
          ((V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ) *
            Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (X₁ i) *
              (V i : Matrix (Fin (dim₂ (sigma i))) (Fin (dim₂ (sigma i))) ℂ)ᴴ)) := by
      rw [hComponent]
    _ = _ := by
      rw [smul_smul, div_eq_mul_inv, mul_comm]

/-- Paired one-site and two-site vertical BNT sectors differ by unitary
conjugation and the ratio of their multiplicity-matrix traces.  The first
conclusion is the identity for an arbitrary horizontal bond contraction; the
second is its tensor-letter specialization.

Source: CPSV16, arXiv:1606.00608, Appendix C.4, lines 2001--2008. -/
theorem transportedVerticalSector_exists_unitaryBlockEquiv_coefficient_eq
    {g₁ g₂ d D : ℕ}
    (h : VerticalSectorHypotheses
      (g₁ := g₁) (g₂ := g₂) (d := d) (D := D)) :
    ∃ sigma : Fin g₁ ≃ Fin g₂, ∃ hDim : ∀ i, h.dim₁ i = h.dim₂ (sigma i),
      ∃ V : ∀ i, Matrix.unitaryGroup (Fin (h.dim₂ (sigma i))) ℂ,
        (∀ (i : Fin g₁) (X : Matrix (Fin D) (Fin D) ℂ),
          MPSTensor.contractBondMatrix (h.A₂ (sigma i)) X =
            (verticalMultiplicityTrace h.weight₁ i /
              verticalMultiplicityTrace h.weight₂ (sigma i)) •
            ((V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i))
                (MPSTensor.contractBondMatrix (h.A₁ i) X) *
              (V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ)ᴴ)) ∧
        ∀ (i : Fin g₁) (ab : Fin D × Fin D),
          h.A₂ (sigma i) ab =
            (verticalMultiplicityTrace h.weight₁ i /
              verticalMultiplicityTrace h.weight₂ (sigma i)) •
            ((V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ) *
              Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i)) (h.A₁ i ab) *
              (V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ)ᴴ) := by
  classical
  obtain ⟨sigma, hDim, V, hVT, _⟩ :=
    transportedVerticalSector_exists_unitaryBlockEquiv h
  have hCoefficient : ∀ (i : Fin g₁) (X : Matrix (Fin D) (Fin D) ℂ),
      MPSTensor.contractBondMatrix (h.A₂ (sigma i)) X =
        (verticalMultiplicityTrace h.weight₁ i /
          verticalMultiplicityTrace h.weight₂ (sigma i)) •
        ((V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ) *
          Matrix.reindexAlgEquiv ℂ ℂ (finCongr (hDim i))
            (MPSTensor.contractBondMatrix (h.A₁ i) X) *
          (V i : Matrix (Fin (h.dim₂ (sigma i))) (Fin (h.dim₂ (sigma i))) ℂ)ᴴ) := by
    intro i X
    let X₁ : VerticalSectorAlgebra h.dim₁ :=
      fun α ↦ MPSTensor.contractBondMatrix (h.A₁ α) X
    let X₂ : VerticalSectorAlgebra h.dim₂ :=
      fun β ↦ MPSTensor.contractBondMatrix (h.A₂ β) X
    have hScaled :
        h.Tbar (fun α ↦ verticalMultiplicityTrace h.weight₁ α • X₁ α) =
          fun β ↦ verticalMultiplicityTrace h.weight₂ β • X₂ β := by
      exact transportedVerticalSectorT_contractBondMatrix_trace_smul
        h.dim₁ h.mult₁ h.weight₁ h.dim₂ h.mult₂ h.weight₂ h.hMult₁ h.hWeight₁
        h.M h.A₁ h.A₂ h.U₁ h.U₂ h.T h.hReconstruct₁ h.hForward₂ X (h.hTphys X)
    exact component_eq_trace_ratio_smul_of_unitary_single
      h.weight₁ h.weight₂ h.hMult₂ h.hWeight₂ h.Tbar
      sigma hDim V hVT X₁ X₂ hScaled i
  refine ⟨sigma, hDim, V, hCoefficient, ?_⟩
  intro i ab
  simpa only [MPSTensor.contractBondMatrix_single_transpose, Prod.mk.eta] using
    hCoefficient i (Matrix.single ab.2 ab.1 1)

end MPOTensor

end

end VerticalSectorCoefficientComparison
