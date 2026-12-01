/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.Operator.Periodic.TraceChainLinearCombination
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import QICLean.Algebra.Polynomial.MatrixPolynomialDegree

/-!
# Common physical polynomial families for polynomial closing matrices

A fixed native core and polynomial closing matrix determine one physical family
before the closing parameter and exterior operators are chosen. Integer
interpolation nodes affect only which existing common physical family is
selected. Their union retains each individual open-boundary bond bound.
The exterior operators remain fixed during interpolation, even when they
are later chosen as functions of the requested parameter.

The displayed open bond is `(B + 2) ^ k`, inherited from the physical family
(a local fix of the printed `B ^ k` documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`). The common spanning
interpolation is documented at:
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf

Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333,
and its use in the soft construction, lines 1373–1420.
-/

open ManyBody (interval)

open Matrix QuantumCircuit
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The union of common families at fixed closing matrices represents every
weighted sum of their polynomial evaluations. The union is chosen before
the exterior operators, polynomial and weights. Auxiliary to ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
private theorem exists_common_physical_closing_nodes_family_fin
    {alpha : Type*} [Fintype alpha] {L q ell a b B k : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q B)
    (C : alpha → Matrix (Fin B) (Fin B) ℂ)
    (hopen : ∀ r : alpha, IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) B (fun w ↦
      MPOTensor.traceChainOperator Acore (C r)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    let Ksites := interval L (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
    let Pmid := fun r ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
      (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
        (MPOTensor.traceChainOperator Acore (C r)))
    let J := interval L (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      (show a + ell ≤ b + ell + 1 by omega) (show b + ell + 1 ≤ L by omega)
    let D := (q * k) ^ (18 * ell + 2 * (k / ell))
    let beta := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let H := fun PL PR r ↦ ∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid r, PR] i
    ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
      N ≤ Fintype.card alpha * D ^ 2 ∧
      (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
        ((B + 2) ^ k) (fun w ↦ W i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
      ∀ PL PR, ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        ∀ Q : Polynomial ℂ, Q.natDegree ≤ k → ∀ c : alpha → ℂ,
        ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
            (ManyBody.ComplConfig beta J) ℂ,
          (∑ r, c r • Polynomial.aeval (H PL PR r) Q) =
            (∑ i, M i ⊗ₖ W i).submatrix tau tau := by
  classical
  intro Ksites eK Pmid J eJ D beta tau H
  have hnodes (r : alpha) := exists_common_physical_aeval_mpo_family_fin
    (L := L) (q := q) (ell := ell) (a := a) (b := b) (B := B) (k := k)
    WL WR hleft hright hab hb hell hq hk
    (MPOTensor.traceChainOperator Acore (C r)) (hopen r)
  choose n Wnode hn hbond hnodePoly using hnodes
  obtain ⟨N, W, hN, hmember, hflatten⟩ :=
    exists_flattened_kronecker_family (μ := ManyBody.ComplConfig beta J) n Wnode
  have hcount : N ≤ Fintype.card alpha * D ^ 2 := by
    calc
      N = ∑ r, n r := hN
      _ ≤ ∑ _r : alpha, D ^ 2 := Finset.sum_le_sum fun r _ ↦ hn r
      _ = _ := by simp
  have hW : ∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
      ((B + 2) ^ k) (fun w ↦ W i
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2)) := by
    intro i
    obtain ⟨r, j, hij⟩ := hmember i
    rw [hij]
    exact hbond r j
  refine ⟨N, W, hcount, hW, ?_⟩
  intro PL PR hPL hPR Q hQ c
  have hnode (r : alpha) :
      ∃ M : Fin (n r) → Matrix (ManyBody.ComplConfig beta J)
          (ManyBody.ComplConfig beta J) ℂ,
        Polynomial.aeval (H PL PR r) Q =
          (∑ i, M i ⊗ₖ Wnode r i).submatrix tau tau :=
    hnodePoly r PL PR hPL hPR Q hQ
  choose Mnode hMnode using hnode
  obtain ⟨M, hM⟩ := hflatten Mnode c
  refine ⟨M, ?_⟩
  calc
    (∑ r, c r • Polynomial.aeval (H PL PR r) Q) =
        ∑ r, c r • (∑ i, Mnode r i ⊗ₖ Wnode r i).submatrix tau tau := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (fun X ↦ c r • X) (hMnode r)
    _ = (∑ r, c r • (∑ i, Mnode r i ⊗ₖ Wnode r i)).submatrix tau tau := by
      ext sigma rho
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply]
    _ = _ := congrArg (fun X ↦ X.submatrix tau tau) hM

/-- One actual physical family represents every polynomial in the closing
parameter, before that parameter, the exterior terms and the polynomial are
chosen. The individual open bond `(B + 2) ^ k` is unchanged by taking the
finite node union. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1311–1333, and the soft construction at lines 1373–1420. No spectral
or running-time conclusion is asserted. -/
theorem exists_common_physical_polynomial_closing_family_fin
    {L q ell a b B k m : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q B)
    (C : Fin (m + 1) → Matrix (Fin B) (Fin B) ℂ)
    (hopen : ∀ z : ℂ, IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) B (fun w ↦
      MPOTensor.traceChainOperator Acore (∑ a, z ^ a.val • C a)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    let Ksites := interval L (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
    let Cpoly := fun z : ℂ ↦ ∑ a, z ^ a.val • C a
    let Pmid := fun z ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
      (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
        (MPOTensor.traceChainOperator Acore (Cpoly z)))
    let J := interval L (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      (show a + ell ≤ b + ell + 1 by omega) (show b + ell + 1 ≤ L by omega)
    let D := (q * k) ^ (18 * ell + 2 * (k / ell))
    let beta := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
    let T := U.trans Phi.symm
    let Tm := T.trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
    ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
      N ≤ (m * k + 1) * D ^ 2 ∧
      (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
        ((B + 2) ^ k) (fun w ↦ W i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
      ∀ (z : ℂ) PL PR, ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        let H := ∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid z, PR] i
        ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
        ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
            (ManyBody.ComplConfig beta J) ℂ,
          Polynomial.aeval H Q = (∑ i, M i ⊗ₖ W i).submatrix tau tau ∧
          Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
              Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) (Polynomial.aeval H Q) ∘L
              Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            ∑ i, TensorProduct.mapL
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W i))
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (n := ManyBody.ComplConfig beta J) (M i)) := by
  classical
  intro Ksites eK Cpoly Pmid J eJ D beta tau U Phi T Tm
  have hnodes := exists_common_physical_closing_nodes_family_fin
    (L := L) (q := q) (ell := ell) (a := a) (b := b) (B := B) (k := k)
    WL WR hleft hright hab hb hell hq hk Acore
    (fun r : Fin (m * k + 1) ↦ Cpoly (r.val : ℂ))
    (fun r : Fin (m * k + 1) ↦ hopen (r.val : ℂ))
  obtain ⟨N, W, hN, hW, hdecomp⟩ := hnodes
  have hcount : N ≤ (m * k + 1) * D ^ 2 := by
    simpa only [Fintype.card_fin] using hN
  let Bcoef := fun a : Fin (m + 1) ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
      (MPOTensor.traceChainOperator Acore (C a)))
  have hPmid (z : ℂ) : Pmid z = ∑ a, z ^ a.val • Bcoef a := by
    let placement := (ManyBody.placeHom (X := fun _ ↦ Fin q) Ksites).toLinearMap.comp
      (ManyBody.placeAlongHom (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding).toLinearMap
    change placement (MPOTensor.traceChainOperator Acore (∑ a, z ^ a.val • C a)) =
      ∑ a, z ^ a.val • placement (MPOTensor.traceChainOperator Acore (C a))
    simp only [MPOTensor.traceChainOperator_sum_smul_closing, map_sum, map_smul]
  let B0 := fun PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ ↦
    (∑ r, WL r) + (∑ r, WR r) + PL + PR
  have hH (z : ℂ) (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
      (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid z, PR] i) =
        B0 PL PR + ∑ a, z ^ a.val • Bcoef a := by
    simp only [Fintype.sum_sumElim, Fin.sum_univ_three]
    change ((∑ r, WL r) + (∑ r, WR r)) + (PL + Pmid z + PR) = _
    rw [hPmid z]
    dsimp only [B0]
    abel
  refine ⟨N, W, hcount, hW, ?_⟩
  intro z PL PR hPL hPR H Q hQ
  have hinterp := Matrix.aeval_polynomial_parameter_eq_sum_lagrange
    (B0 PL PR) Bcoef Q hQ z
  have hinterp' : Polynomial.aeval H Q =
      ∑ r : Fin (m * k + 1),
        (Polynomial.eval z (Lagrange.basis Finset.univ
          (fun s : Fin (m * k + 1) ↦ (s.val : ℂ)) r)) •
          Polynomial.aeval
            (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid (r.val : ℂ), PR] i) Q := by
    simpa only [← hH] using hinterp
  obtain ⟨M, hnode⟩ := hdecomp PL PR hPL hPR Q hQ
    (fun r ↦ Polynomial.eval z (Lagrange.basis Finset.univ
      (fun s : Fin (m * k + 1) ↦ (s.val : ℂ)) r))
  have hmatrix : Polynomial.aeval H Q = (∑ i, M i ⊗ₖ W i).submatrix tau tau :=
    hinterp'.trans hnode
  exact ⟨M, hmatrix, Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
    tau M W (Polynomial.aeval H Q) hmatrix⟩

end TNLean.MPS.AreaLaw
