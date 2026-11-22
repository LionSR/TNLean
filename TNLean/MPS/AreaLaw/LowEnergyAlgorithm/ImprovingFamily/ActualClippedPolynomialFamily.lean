/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import QICLean.Analysis.TensorProduct.MatrixTensorCoordinates
import QICLean.Algebra.OperatorSchmidt.MatrixFactorExchange
import QICLean.Algebra.Combinatorics.TwoWindowSum
import QICLean.ManyBody.Sites.Twirl
import TNLean.MPS.AreaLaw.Chain.FiveRegionHamiltonian
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.RegionalFactors.RegionalMiddleFactors
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.TwoWindowPolynomialMPOFamily
import QICLean.Spectral.LowEnergy.ChebyshevViability
import QICLean.Spectral.Eigenvalue.EuclideanEigenvectorBasis
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.PhysicalLowEnergyCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.Truncation.IndependentFiveRegionResidual

/-!
# Common polynomial families for the actual clipped Hamiltonian

The actual five-region Hamiltonian determines its two-window alphabet. Every middle operator
supported on the retained interval has a finite trace representation. A common polynomial
family can then be transported to the prescribed physical interval, with the exact cardinality
cost of changing the region.

These results support ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, and Theorem `t:ais`, lines 1010–1024.

## A Chebyshev filter between nested spectral spaces

A common polynomial family that contains a Hamiltonian's Chebyshev filter gives,
on every viable subspace, one actual improving step from an upper spectral space to
a nested lower one. This is the filtering step of ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041, used by the physical low-energy families
in `TNLean.MPS.AreaLaw.PhysicalLowEnergyFamily`.

**Local fix (closed cutoffs and filter sign):** The spectral estimates use
closed cutoffs; positivity of the unsquared Chebyshev filter is not claimed.
See the companion notes
https://sirui-lu.com/QICLean/paper-gaps/alvv16_spectral_projector_boundary.pdf and
https://sirui-lu.com/QICLean/paper-gaps/alvv16_chebyshev_filter_positivity.pdf.
-/

section

open ManyBody (interval)

section

open Matrix

open scoped BigOperators Kronecker

section

open scoped BigOperators

section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Matrix QuantumCircuit

/-- The actual clipped five-region sum has the literal two-window alphabet,
with the common scalar energy shift placed in its left bulk term. All
supports follow from the original nearest-neighbour supports. Auxiliary to
ALVV, arXiv:1602.08828v2, `eq:H-mid-cut`, lines 810–821,
`def:hard-trunc`, lines 873–886, and `t:ais`, lines 1010–1024.
No Hamiltonian identity, regional support, positivity or ground data is supplied. -/
private theorem actual_clipped_two_window_alphabet
    (L q a b ell : ℕ) (hell : 1 ≤ ell)
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (Φ : ManyBody.BondInteraction L q)
    (e : Fin 5 → ℝ) (t : ℝ) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
        (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let J := (Finset.univ : Finset (Fin (L - 1))).filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := ∑ i ∈ J, Φ.term i
    let WL : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
      fun r ↦ Φ.term ⟨a + r.val, by omega⟩
    let WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
      fun r ↦ Φ.term ⟨b + r.val, by omega⟩
    let C := fun j : Fin 5 ↦ cfc (fun r : ℝ ↦ min r (e j + t)) (A j)
    let S : ℝ := ∑ j, e j
    let PL := C 0 - (S : ℂ) • 1
    let Pmid := C 2
    let PR := C 4
    let F := Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
    let K : Finset (Fin 5) := {0, 2, 4}
    let B := (∑ j, ((if j ∈ K then C j else A j) - (e j : ℂ) • 1)) + Y
    (∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2))) ∧
    (∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2))) ∧
    ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) ∧
    ManyBody.IsSupportedOn Pmid (interval L (a + 2 * ell) (b + 1)) ∧
    ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) ∧
    (∑ r, F r) = B := by
  classical
  intro k A J Y WL WR C S PL Pmid PR F K B
  let R : Fin 5 → Finset (Fin L) := fun j ↦ interval L (k j.castSucc) (k j.succ)
  have hA (j : Fin 5) : ManyBody.IsSupportedOn (A j) (R j) := by
    change _ ∈ ManyBody.supportedOperators _ _
    apply sum_mem
    intro i hi
    exact (Φ.mem i).mono (internal_bond_support_subset hi)
  have hC (j : Fin 5) : C j ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (R j : Finset (Fin L)) :=
    ManyBody.cfc_mem_supportedOperators _
      (hA j)
  have hPL : PL ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) (R 0 : Finset (Fin L)) :=
    sub_mem (hC 0)
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
  refine ⟨?_, ?_, hPL,
    (hC 2),
    (hC 4), ?_⟩
  · intro r
    exact Φ.mem ⟨a + r.val, by omega⟩
  · intro r
    exact Φ.mem ⟨b + r.val, by omega⟩
  · have htotal : Φ.hamiltonian = (∑ j, A j) + Y := by
      have hraw := Finset.sum_five_internal_regions_add_crossings
        (A := Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (L := L)
        (k1 := a + 1) (k2 := a + 2 * ell) (k3 := b + 1) (k4 := b + 2 * ell)
        (by omega : a + 1 ≤ a + 2 * ell)
        (hab.trans (Nat.le_succ b)) (by omega : b + 1 ≤ b + 2 * ell) Φ.term
      rw [Fin.sum_univ_five]
      change Φ.hamiltonian =
        (∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
          (fun i ↦ 0 ≤ i.val ∧ i.val + 1 < a + 1), Φ.term i) +
        (∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
          (fun i ↦ a + 1 ≤ i.val ∧ i.val + 1 < a + 2 * ell), Φ.term i) +
        (∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
          (fun i ↦ a + 2 * ell ≤ i.val ∧ i.val + 1 < b + 1), Φ.term i) +
        (∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
          (fun i ↦ b + 1 ≤ i.val ∧ i.val + 1 < b + 2 * ell), Φ.term i) +
        (∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
          (fun i ↦ b + 2 * ell ≤ i.val ∧ i.val + 1 < L), Φ.term i) +
        (∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
          (fun i ↦ i.val + 1 ∈
            ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ)), Φ.term i)
      exact hraw
    have hwin : Φ.hamiltonian = A 0 + (∑ r, WL r) + A 2 + (∑ r, WR r) + A 4 :=
      Fin.sum_univ_eq_actual_two_window_alphabet L a b ell hab hb Φ.term
    have hbulk : (∑ r, WL r) + (∑ r, WR r) = A 1 + A 3 + Y := by
      calc
        (∑ r, WL r) + (∑ r, WR r) =
            (A 0 + (∑ r, WL r) + A 2 + (∑ r, WR r) + A 4) -
              A 0 - A 2 - A 4 := by abel
        _ = ((∑ j, A j) + Y) - A 0 - A 2 - A 4 :=
          congrArg (fun X ↦ X - A 0 - A 2 - A 4) (hwin.symm.trans htotal)
        _ = A 1 + A 3 + Y := by
          rw [Fin.sum_univ_five]
          abel
    have hsumc : (∑ j, (e j : ℂ) •
        (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) = (S : ℂ) • 1 := by
      simp only [Complex.coe_smul, ← Finset.sum_smul, S]
    have hB : B = C 0 + A 1 + C 2 + A 3 + C 4 - (S : ℂ) • 1 + Y := by
      dsimp only [B]
      rw [Finset.sum_sub_distrib, hsumc]
      simp [K, Fin.sum_univ_five]
    have hF : (∑ r, F r) = (∑ r, WL r) + (∑ r, WR r) + (PL + Pmid + PR) := by
      simp only [F, Fintype.sum_sumElim, Fin.sum_univ_three]
      rfl
    rw [hF, hbulk, hB]
    dsimp only [PL, Pmid, PR]
    abel
end TNLean.MPS.AreaLaw
end
end

section

open scoped BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Every polynomial of the actual three-bulk clipped Hamiltonian has one
common middle family. The central trace core and the two-window identity
are derived internally from the original supported bonds. The family is
chosen before the polynomial. Auxiliary to ALVV, arXiv:1602.08828v2,
`def:hard-trunc`, lines 873–886, Proposition 5.7, lines 1311–1333, and
Theorem `t:ais`, lines 1010–1024. No efficient central bond or running-time
bound is asserted. The regional energies remain arbitrary here; their
physical values are supplied by the separate low-cluster construction. -/
private theorem exists_actual_clipped_polynomial_family_fin
    (L q a b ell degree : ℕ) (hell : 1 ≤ ell) (hq : 2 ≤ q)
    (hdegree : 1 ≤ degree)
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (Φ : ManyBody.BondInteraction L q)
    (e : Fin 5 → ℝ) (t : ℝ) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
        (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let Cross := (Finset.univ : Finset (Fin (L - 1))).filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := ∑ i ∈ Cross, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let B := (∑ j, ((if j ∈ K then
      cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) - (e j : ℂ) • 1)) + Y
    let J := interval L (a + ell) (b + ell + 1)
    let D := (q * degree) ^ (18 * ell + 2 * (degree / ell))
    ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
      N ≤ D ^ 2 ∧
      ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
        ∃ M : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
          Polynomial.aeval B Q = (∑ r, M r ⊗ₖ W r).submatrix
            ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans
              (Equiv.prodComm _ _))
            ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans
              (Equiv.prodComm _ _)) := by
  classical
  intro k A Cross Y K B J D
  let WL : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    fun r ↦ Φ.term ⟨a + r.val, by omega⟩
  let WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    fun r ↦ Φ.term ⟨b + r.val, by omega⟩
  let C := fun j : Fin 5 ↦ cfc (fun r : ℝ ↦ min r (e j + t)) (A j)
  let PL := C 0 - ((∑ j, e j : ℝ) : ℂ) • 1
  let Pmid := C 2
  let PR := C 4
  obtain ⟨hWL, hWR, hPL, hPmid, hPR, hsum⟩ :=
    actual_clipped_two_window_alphabet L q a b ell hell hab hb Φ e t
  obtain ⟨bond, Acore, C0, hcore⟩ :=
    exists_traceChainOperator_of_supported_interval
      (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega) Pmid hPmid
  let Pcore := ManyBody.place (X := fun _ ↦ Fin q) (interval L (a + 2 * ell) (b + 1))
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) (intervalShiftOrderIso
      (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)).toEquiv.toEmbedding
      (MPOTensor.traceChainOperator Acore C0))
  have hPcore : Pcore = Pmid := hcore.symm
  obtain ⟨N, W, hN, _hW, _hTrace, hdecomp⟩ :=
    exists_common_physical_aeval_mpo_family_fin
      WL WR hWL hWR hab hb hell hq hdegree Acore C0
  refine ⟨N, W, hN, ?_⟩
  intro Q hQ
  obtain ⟨M, hM⟩ := hdecomp PL PR hPL hPR Q hQ
  have hsumCore : (∑ r, Sum.elim (Sum.elim WL WR) ![PL, Pcore, PR] r) = B := by
    rw [hPcore]
    exact hsum
  change Polynomial.aeval (∑ r, Sum.elim (Sum.elim WL WR) ![PL, Pcore, PR] r) Q =
    (∑ r, M r ⊗ₖ W r).submatrix
      ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _))
      ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _)) at hM
  exact ⟨M, hsumCore ▸ hM⟩
end TNLean.MPS.AreaLaw
end

section

open scoped BigOperators Kronecker TensorProduct ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw

/-- The actual clipped Hamiltonian admits one polynomial middle family on
any prescribed set of sites. Transferring the family costs the two configuration
spaces crossing the change of region. The same coefficients give the literal
middle-first continuous tensor decomposition. All tensor coordinates and the
central trace representation are derived, rather than supplied as hypotheses.
Auxiliary to ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333,
and Theorem `t:ais`, lines 1010–1024. The regional energies are arbitrary
inputs; no efficient central bond or running-time assertion is made. -/
theorem exists_actual_regional_clipped_polynomial_family_fin
    (L q a b ell degree : ℕ) (hell : 1 ≤ ell) (hq : 2 ≤ q)
    (hdegree : 1 ≤ degree)
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (Φ : ManyBody.BondInteraction L q)
    (e : Fin 5 → ℝ) (t : ℝ) (Jtarget : Finset (Fin L)) :
    let k : Fin 6 → ℕ := ![0, a + 1, a + 2 * ell, b + 1, b + 2 * ell, L]
    let A : Fin 5 → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := fun j ↦
      ∑ i ∈ (Finset.univ : Finset (Fin (L - 1))).filter
        (fun i ↦ k j.castSucc ≤ i.val ∧ i.val + 1 < k j.succ), Φ.term i
    let Cross := (Finset.univ : Finset (Fin (L - 1))).filter
      (fun i ↦ i.val + 1 ∈
        ({a + 1, a + 2 * ell, b + 1, b + 2 * ell} : Finset ℕ))
    let Y := ∑ i ∈ Cross, Φ.term i
    let K : Finset (Fin 5) := {0, 2, 4}
    let B := (∑ j, ((if j ∈ K then
      cfc (fun r : ℝ ↦ min r (e j + t)) (A j) else A j) - (e j : ℂ) • 1)) + Y
    let J0 := interval L (a + ell) (b + ell + 1)
    let D0 := (q * degree) ^ (18 * ell + 2 * (degree / ell))
    let β := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv β Jtarget).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig β Jtarget) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig β Jtarget) ℂ)).repr
    let T := U.trans Phi.symm
    let Tm := T.trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ (ManyBody.ComplConfig β Jtarget))
      (EuclideanSpace ℂ (ManyBody.RegionConfig β Jtarget)))
    ∃ (N : ℕ) (W : Fin N → Matrix (Jtarget → Fin q) (Jtarget → Fin q) ℂ),
      N ≤ D0 ^ 2 * q ^ (2 * (J0 \ Jtarget).card + 2 * (Jtarget \ J0).card) ∧
      ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
        ∃ M : Fin N → Matrix ({v // v ∉ Jtarget} → Fin q) ({v // v ∉ Jtarget} → Fin q) ℂ,
          Polynomial.aeval B Q = (∑ r, M r ⊗ₖ W r).submatrix tau tau ∧
          Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
              Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
                (Polynomial.aeval B Q) ∘L
              Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            ∑ r, TensorProduct.mapL
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Jtarget → Fin q) (W r))
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := {v // v ∉ Jtarget} → Fin q) (M r)) := by
  classical
  intro k A Cross Y K B J0 D0 β tau U Phi T Tm
  obtain ⟨N0, W0, hN0, hpoly⟩ :=
    exists_actual_clipped_polynomial_family_fin L q a b ell degree hell hq
      hdegree hab hb Φ e t
  obtain ⟨N, W, hN, htransport⟩ :=
    exists_changingRegional_family_fin q J0 Jtarget W0
  refine ⟨N, W, ?_, ?_⟩
  · calc
      N = N0 * q ^ (2 * (J0 \ Jtarget).card + 2 * (Jtarget \ J0).card) := by
        simpa only [Fintype.card_fin] using hN
      _ ≤ D0 ^ 2 * q ^ (2 * (J0 \ Jtarget).card + 2 * (Jtarget \ J0).card) :=
        Nat.mul_le_mul_right _ hN0
  · intro Q hQ
    obtain ⟨M0, hM0⟩ := hpoly Q hQ
    obtain ⟨M, hM⟩ := htransport M0
    have hmatrix : Polynomial.aeval B Q = (∑ r, M r ⊗ₖ W r).submatrix tau tau :=
      hM0.trans hM
    have hconj := Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
      (Z := Fin L → Fin q)
      (X := ManyBody.ComplConfig β Jtarget)
      (Y := ManyBody.RegionConfig β Jtarget) (ι := Fin N)
      tau M W (Polynomial.aeval B Q) hmatrix
    exact ⟨M, hmatrix, hconj⟩
end TNLean.MPS.AreaLaw
end
end

end

section

open ManyBody (interval)

open Matrix

open scoped BigOperators TensorProduct InnerProductSpace Matrix.Norms.L2Operator
  ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw


/-- A common polynomial family gives one actual Chebyshev filter and its
finite tensor decomposition before any viable subspace is chosen. It
improves viability from the upper closed spectral span to the lower one,
without assuming a gap between them. The polynomial family is an explicit
input to this auxiliary; the physical theorem constructs it separately.
ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1037–1041. -/
theorem exists_chebyshev_nested_viability_of_polynomial_family
    {σ ι m e : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype e] [DecidableEq e]
    {N degree : ℕ}
    (B : Matrix σ σ ℂ) (hB : B.IsHermitian)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ σ)) (lam : ι → ℝ)
    (hv : ∀ i, B.toEuclideanLin (v i) = (lam i : ℂ) • v i)
    (W : Fin N → Matrix m m ℂ)
    (Tm : EuclideanSpace ℂ σ ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e))
    (hdecomp : ∀ Q : Polynomial ℂ, Q.natDegree ≤ degree →
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)))
    (eta0 eta1 upper : ℝ) (hsep : eta0 < eta1) (hend : eta1 ≤ upper)
    (hnorm : ‖B‖ ≤ upper) :
    let A : Fin N → EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m := fun r ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W r)
    let lower := (Submodule.spectralSpanLE v lam eta0).map Tm.toLinearEquiv.toLinearMap
    let higher := (Submodule.spectralSpanLE v lam eta1).map Tm.toLinearEquiv.toLinearMap
    let Delta := (2 * Real.exp
      (-2 * (degree : ℝ) * Real.sqrt ((eta1 - eta0) / (upper - eta0)))) ^ 2
    ∃ p : Polynomial ℝ, p.natDegree = degree ∧ p.eval eta0 = 1 ∧
      ∃ M : Fin N → Matrix e e ℂ,
        Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)
              (Polynomial.aeval B (p.map (algebraMap ℝ ℂ))) ∘L
            Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
          ∑ r, TensorProduct.mapL (A r)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r)) ∧
        ∀ (S : Submodule ℂ (EuclideanSpace ℂ m)) (delta : ℝ),
          Submodule.IsViable (F := EuclideanSpace ℂ e) delta S higher → delta < 1 →
          let grow := ⨆ r : Fin N, S.map (A r).toLinearMap
          Module.finrank ℂ grow ≤ N * Module.finrank ℂ S ∧
            Submodule.IsViable (F := EuclideanSpace ℂ e)
              (Delta / (1 - delta) ^ 2) grow lower := by
  intro A lower higher Delta
  -- Coincident endpoints obtain only the canonical coordinates, without a gap.
  obtain ⟨hK, _htrivial, hupper, hmap⟩ :=
    Matrix.exists_canonical_isometric_spectral_data B hB v lam hv eta0 eta0 upper rfl hnorm Tm
  let Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →L[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) :=
    Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B ∘L
      Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHm : (Hm : (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e) →ₗ[ℂ]
      (EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ e)).IsSymmetric := hK
  have hhigher : higher = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta1}) := hmap eta1
  have hlower : lower = Submodule.span ℂ
      (hHm.eigenvectorBasis rfl '' {j | hHm.eigenvalues rfl j ≤ eta0}) := hmap eta0
  obtain ⟨p, hdegree, hp0, hp⟩ :=
    Submodule.exists_isSpectralProjector_chebyshev Hm hHm rfl degree hsep hend hupper
  obtain ⟨M, hM⟩ := hdecomp (p.map (algebraMap ℝ ℂ))
    (Polynomial.natDegree_map_le.trans hdegree.le)
  have hfilter (Q : Polynomial ℂ) : Polynomial.aeval Hm Q =
      Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) (Polynomial.aeval B Q)) :=
    (Polynomial.aeval_algHom_apply
      Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ) B) Q).trans
      (congrArg Tm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom
        (Polynomial.aeval_algHom_apply
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := σ)).toAlgEquiv.toAlgHom B Q))
  refine ⟨p, hdegree, hp0, M, hM, fun S delta hS hdelta ↦ ?_⟩
  rw [hhigher] at hS
  simpa only [hlower, Fintype.card_fin] using
    (Submodule.IsViable.spectralProjector_between_cutoffs
      (𝕜 := ℂ) (M := EuclideanSpace ℂ m) (R := EuclideanSpace ℂ e) hp hsep.le A
      (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := e) (M r))
      ((hfilter _).trans hM) hS hdelta (sq_nonneg _))

end TNLean.MPS.AreaLaw

end
