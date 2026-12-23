/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCyclicWordSpan
import TNLean.MPS.CanonicalForm.Periodic.Overlap.Dichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.FundamentalTheorem.SectorBNT.UnblockedPeriodicExpansion
import QICLean.Kraus.IrreducibleAction
import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction

/-!
# Pairwise and multi-block periodic word-span separation without LCM blocking

Given a family of \(b\) pairwise gauge-phase-inequivalent periodic blocks \(A_j\) of bond
dimensions \(d_j \le D\), blocking all blocks by \(\operatorname{lcm}(m_1, \dots, m_b)\) loses a
superpolynomial Landau factor. This module avoids common-LCM blocking altogether by proving
simultaneous surjectivity directly into the product of cyclic matrix subspaces
\(\prod_j \mathcal{C}(Q^{(j)}, L)\) at an explicit cubic-in-\(D\) length
\(L_{\mathrm{sep}}(D, b) = 6 D^2 + (b - 1)(18 D^2 + D + 1)\):

1. **Sector-shift propagation:** left-canonical normalization shifts the cyclic sector left by
   one step, while pinching a positive-definite Perron fixed point \(\rho\) of the transfer map to
   \(\rho' = \sum_u Q^{(j)}_u \rho Q^{(j)}_u\) shifts the word length down at fixed sector.
2. **Pairwise periodic trace separation:** for \(j \ne k\) and \(S = 18 D^2 + D + 1\), any
   vanishing trace combination \(\operatorname{tr}(X A_j(w)) + \operatorname{tr}(Y A_k(w)) = 0\)
   with \(X \in \mathcal{C}^*(Q^{(j)}, S)\) and \(Y \in \mathcal{C}^*(Q^{(k)}, S)\) forces
   \(X = 0\) and \(Y = 0\) (otherwise sector-shifting, open-chain intersection, and Burnside's
   theorem make the periodic vectors of \(A_j\) and \(A_k\) proportional along arbitrarily large
   multiples of \(m_j m_k\), contradicting eventual linear independence). By trace duality,
   length-\(S\) words span \(\mathcal{C}(Q^{(j)}, S) \times \mathcal{C}(Q^{(k)}, S)\).
3. **Multi-block simultaneous periodic span:** chaining \(b - 1\) rank-one pairwise selectors
   with a length-\(\ge 6 D^2\) single-block tail spans \(\prod_j \mathcal{C}(Q^{(j)}, L)\) for
   every \(L \ge L_{\mathrm{sep}}(D, b)\).

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, direct-sum lemma.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, line 2362 (TI W-state bound).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open MPTensor

namespace MPSTensor

/-- Pairwise periodic separation length \(S(D) = 3 L_0(D) + D + 1 = 18 D^2 + D + 1\). -/
def periodicPairSeparationLength (D : ℕ) : ℕ :=
  3 * periodicWordSpanBound D + D + 1

/-- Multi-block simultaneous periodic span length \(L_0(D) + (b - 1) S(D)\). -/
def periodicMultiBlockSpanLength (D b : ℕ) : ℕ :=
  periodicWordSpanBound D + (b - 1) * periodicPairSeparationLength D

private lemma ofFn_comp_finCongr {α : Type*} {n m : ℕ} (h : n = m) (f : Fin m → α) :
    List.ofFn (f ∘ finCongr h) = List.ofFn f := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, Function.comp_apply, finCongr_apply, Fin.cast_mk]

/-! ### Sector ground space and left/right shift propagation -/

/-- The sector-\(u\) open-chain ground space of \(A\) on length \(M\): all vectors
\(w \mapsto \operatorname{tr}((Q_{u+M} Z Q_u) A(w))\). -/
def sectorGroundSpace {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ) (u : ZMod m) (M : ℕ) :
    Submodule ℂ (NSiteSpace α M) :=
  Submodule.span ℂ (Set.range fun Z : Matrix (Fin D) (Fin D) ℂ ↦
    groundSpaceMap A M (Q (u + (M : ZMod m)) * Z * Q u))

private theorem leftShift_sectorGroundSpace {α : Type*} [Fintype α] {D₁ D₂ m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {Q : ZMod m → Matrix (Fin D₁) (Fin D₁) ℂ}
    (hLeft : IsLeftCanonical A)
    (hShift : ∀ u i, Q u * A i = A i * Q (u + 1))
    {u : ZMod m} {M : ℕ}
    (hSub : sectorGroundSpace A Q u (M + 1) ≤ groundSpace B (M + 1)) :
    sectorGroundSpace A Q (u + 1) M ≤ groundSpace B M := by
  rw [sectorGroundSpace, Submodule.span_le]
  rintro _ ⟨Z, rfl⟩
  have hterm : ∀ i : α,
      groundSpaceMap A M (Q (u + 1 + (M : ZMod m)) * (Z * (A i)ᴴ * A i) * Q (u + 1)) ∈
        groundSpace B M := fun i ↦ by
    have hmem : groundSpaceMap A (M + 1)
        (Q (u + ((M + 1 : ℕ) : ZMod m)) * (Z * (A i)ᴴ) * Q u) ∈ groundSpace B (M + 1) :=
      hSub (Submodule.subset_span ⟨Z * (A i)ᴴ, rfl⟩)
    obtain ⟨W, hW⟩ := hmem
    refine ⟨W * B i, ?_⟩
    funext w
    have hw := congrFun hW (Fin.cons i w)
    simp only [groundSpaceMap_apply, List.ofFn_cons, Kraus.evalWord_cons] at hw ⊢
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hw]
    have hadd : u + ((M + 1 : ℕ) : ZMod m) = u + 1 + (M : ZMod m) := by push_cast; ring
    rw [hadd, Matrix.mul_assoc (A i), Matrix.trace_mul_comm (A i),
      Matrix.mul_assoc (Kraus.evalWord A _), Matrix.mul_assoc (Q _ * (Z * (A i)ᴴ)), hShift u i]
    simp only [Matrix.mul_assoc]
  have hsum : groundSpaceMap A M (Q (u + 1 + (M : ZMod m)) * Z * Q (u + 1)) =
      ∑ i : α, groundSpaceMap A M
        (Q (u + 1 + (M : ZMod m)) * (Z * (A i)ᴴ * A i) * Q (u + 1)) := by
    rw [← map_sum]
    congr 1
    calc Q (u + 1 + (M : ZMod m)) * Z * Q (u + 1)
        = Q (u + 1 + (M : ZMod m)) * (Z * ∑ i : α, (A i)ᴴ * A i) * Q (u + 1) := by
          rw [hLeft, Matrix.mul_one]
      _ = ∑ i : α, Q (u + 1 + (M : ZMod m)) * (Z * (A i)ᴴ * A i) * Q (u + 1) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  dsimp only
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ hterm i

private theorem rightShift_sectorGroundSpace {α : Type*} [Fintype α] {D₁ D₂ m : ℕ} [NeZero m]
    [NeZero D₁] {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {Q : ZMod m → Matrix (Fin D₁) (Fin D₁) ℂ}
    (hIrr : Kraus.IsIrreducibleFamily A) (hLeft : IsLeftCanonical A)
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (hSum : ∑ u : ZMod m, Q u = 1) (hShift : ∀ u i, Q u * A i = A i * Q (u + 1))
    {u : ZMod m} {M : ℕ}
    (hSub : sectorGroundSpace A Q u (M + 1) ≤ groundSpace B (M + 1)) :
    sectorGroundSpace A Q u M ≤ groundSpace B M := by
  have hAne : ∃ i : α, A i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (1 : Matrix (Fin D₁) (Fin D₁) ℂ) = 0 := by
      rw [← hLeft]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    exact one_ne_zero (congrFun (congrFun h0 ⟨0, NeZero.pos D₁⟩) ⟨0, NeZero.pos D₁⟩)
  obtain ⟨ρ, r, hρ, hr, hEig⟩ := exists_posDef_transferMap_eigenvector_of_irreducible A hIrr hAne
  -- Pinch `ρ` to a positive-definite block-diagonal eigenvector `ρt` commuting with every `Q v`.
  let ρt : Matrix (Fin D₁) (Fin D₁) ℂ := ∑ v : ZMod m, Q v * ρ * Q v
  have hρt_pos : ρt.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hProj v).1.eq, hρ.1.eq,
        Matrix.mul_assoc]
    · have hex : ∃ v : ZMod m, Q v *ᵥ x ≠ 0 := by
        by_contra hall
        push Not at hall
        have h1 : x = 0 := by
          calc x = (1 : Matrix (Fin D₁) (Fin D₁) ℂ) *ᵥ x := by simp
            _ = (∑ v : ZMod m, Q v) *ᵥ x := by rw [hSum]
            _ = ∑ v : ZMod m, Q v *ᵥ x := Matrix.sum_mulVec _ _ _
            _ = 0 := Finset.sum_eq_zero fun v _ ↦ hall v
        exact hx h1
      have hterm : ∀ v : ZMod m,
          star x ⬝ᵥ (Q v * ρ * Q v) *ᵥ x = star (Q v *ᵥ x) ⬝ᵥ ρ *ᵥ (Q v *ᵥ x) := fun v ↦ by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1
        rw [Matrix.star_mulVec, (hProj v).1.eq]
      have hsum_dot : star x ⬝ᵥ ρt *ᵥ x = ∑ v : ZMod m, star (Q v *ᵥ x) ⬝ᵥ ρ *ᵥ (Q v *ᵥ x) := by
        simp only [ρt, Matrix.sum_mulVec, dotProduct_sum, hterm]
      rw [hsum_dot]
      have hρ_dot := (Matrix.posDef_iff_dotProduct_mulVec.mp hρ).2
      obtain ⟨v₀, hv₀⟩ := hex
      exact Finset.sum_pos' (fun v _ ↦ by
        by_cases hv : Q v *ᵥ x = 0
        · simp [hv]
        · exact (hρ_dot hv).le) ⟨v₀, Finset.mem_univ v₀, hρ_dot hv₀⟩
  have hρt_comm : ∀ v : ZMod m, Q v * ρt = ρt * Q v := fun v ↦ by
    simp only [ρt, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_eq_single v, Finset.sum_eq_single v]
    · rw [← Matrix.mul_assoc (Q v), (hProj v).2]
    · intro w _ hwv; rw [hOrtho w v hwv, Matrix.mul_zero, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ v) h
    · intro w _ hwv
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hOrtho v w hwv.symm, Matrix.zero_mul,
        Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hρt_eig : ∑ i : α, A i * ρt * (A i)ᴴ = (r : ℂ) • ρt := by
    have hQadj : ∀ v i, (A i)ᴴ * Q v = Q (v + 1) * (A i)ᴴ := fun v i ↦ by
      have h := congrArg Matrix.conjTranspose (hShift v i)
      simpa [Matrix.conjTranspose_mul, (hProj v).1.eq, (hProj (v + 1)).1.eq] using h
    calc ∑ i : α, A i * ρt * (A i)ᴴ
        = ∑ v : ZMod m, ∑ i : α, A i * Q v * ρ * Q v * (A i)ᴴ := by
          simp only [ρt, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ v : ZMod m, Q (v - 1) * (∑ i : α, A i * ρ * (A i)ᴴ) * Q (v - 1) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : Q (v - 1) * A i = A i * Q v := by
            simpa [sub_add_cancel] using hShift (v - 1) i
          have h2 : Q v * (A i)ᴴ = (A i)ᴴ * Q (v - 1) := by
            simpa [sub_add_cancel] using (hQadj (v - 1) i).symm
          rw [← Matrix.mul_assoc (Q (v - 1)), h1, Matrix.mul_assoc, h2]
      _ = ∑ v : ZMod m, Q (v - 1) * ((r : ℂ) • ρ) * Q (v - 1) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          change Q (v - 1) * Kraus.mapLM A ρ * Q (v - 1) = _
          rw [hEig]
      _ = (r : ℂ) • ∑ v : ZMod m, Q (v - 1) * ρ * Q (v - 1) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      _ = (r : ℂ) • ρt := by
          congr 1
          exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod m)) _ _ fun _ ↦ rfl
  have hρt_unit : IsUnit ρt.det := (Matrix.isUnit_iff_isUnit_det ρt).mp hρt_pos.isUnit
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hρt_inv_comm : ∀ v : ZMod m, ρt⁻¹ * Q v = Q v * ρt⁻¹ := fun v ↦ by
    calc ρt⁻¹ * Q v = ρt⁻¹ * (Q v * ρt) * ρt⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hρt_unit, Matrix.mul_one]
      _ = ρt⁻¹ * (ρt * Q v) * ρt⁻¹ := by rw [hρt_comm v]
      _ = Q v * ρt⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρt_unit, Matrix.one_mul]
  have hright_id : ∑ i : α, A i * ((r : ℂ)⁻¹ • (ρt * (A i)ᴴ * ρt⁻¹)) = 1 := by
    calc ∑ i : α, A i * ((r : ℂ)⁻¹ • (ρt * (A i)ᴴ * ρt⁻¹))
        = (r : ℂ)⁻¹ • ((∑ i : α, A i * ρt * (A i)ᴴ) * ρt⁻¹) := by
          simp only [Matrix.mul_smul, ← Finset.smul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = (r : ℂ)⁻¹ • (((r : ℂ) • ρt) * ρt⁻¹) := by rw [hρt_eig]
      _ = 1 := by
          rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr_ne, one_smul,
            Matrix.mul_nonsing_inv _ hρt_unit]
  rw [sectorGroundSpace, Submodule.span_le]
  rintro _ ⟨Z, rfl⟩
  have hQadj : ∀ v i, (A i)ᴴ * Q v = Q (v + 1) * (A i)ᴴ := fun v i ↦ by
    have h := congrArg Matrix.conjTranspose (hShift v i)
    simpa [Matrix.conjTranspose_mul, (hProj v).1.eq, (hProj (v + 1)).1.eq] using h
  have hterm : ∀ i : α,
      groundSpaceMap A M
        (A i * ((r : ℂ)⁻¹ • (ρt * (A i)ᴴ * ρt⁻¹)) * (Q (u + (M : ZMod m)) * Z * Q u)) ∈
        groundSpace B M := fun i ↦ by
    let Z' := (r : ℂ)⁻¹ • (ρt * (A i)ᴴ * ρt⁻¹ * Z)
    have hmem : groundSpaceMap A (M + 1)
        (Q (u + ((M + 1 : ℕ) : ZMod m)) * Z' * Q u) ∈ groundSpace B (M + 1) :=
      hSub (Submodule.subset_span ⟨Z', rfl⟩)
    obtain ⟨W, hW⟩ := hmem
    refine ⟨B i * W, ?_⟩
    funext w
    have hw := congrFun hW (Fin.snoc w i)
    simp only [groundSpaceMap_apply, List.ofFn_snoc, Kraus.evalWord_append,
      Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at hw ⊢
    rw [← Matrix.mul_assoc, hw]
    have hadd : u + ((M + 1 : ℕ) : ZMod m) = u + (M : ZMod m) + 1 := by push_cast; ring
    have hmat : A i * (Q (u + ((M + 1 : ℕ) : ZMod m)) * Z' * Q u) =
        A i * ((r : ℂ)⁻¹ • (ρt * (A i)ᴴ * ρt⁻¹)) * (Q (u + (M : ZMod m)) * Z * Q u) := by
      have hcore : Q (u + (M : ZMod m) + 1) * (ρt * ((A i)ᴴ * (ρt⁻¹ * (Z * Q u)))) =
          ρt * ((A i)ᴴ * (ρt⁻¹ * (Q (u + (M : ZMod m)) * (Z * Q u)))) := by
        calc Q (u + (M : ZMod m) + 1) * (ρt * ((A i)ᴴ * (ρt⁻¹ * (Z * Q u))))
            = ρt * (Q (u + (M : ZMod m) + 1) * (A i)ᴴ * (ρt⁻¹ * (Z * Q u))) := by
              rw [← Matrix.mul_assoc, hρt_comm, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ρt * ((A i)ᴴ * Q (u + (M : ZMod m)) * (ρt⁻¹ * (Z * Q u))) := by
              rw [← hQadj (u + (M : ZMod m)) i]
          _ = ρt * ((A i)ᴴ * (ρt⁻¹ * (Q (u + (M : ZMod m)) * (Z * Q u)))) := by
              rw [Matrix.mul_assoc (A i)ᴴ, ← Matrix.mul_assoc (Q _), ← hρt_inv_comm,
                Matrix.mul_assoc]
      rw [hadd]
      dsimp only [Z']
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [hcore]
    rw [Matrix.mul_assoc (Kraus.evalWord A _), hmat]
  have hsum : groundSpaceMap A M (Q (u + (M : ZMod m)) * Z * Q u) =
      ∑ i : α, groundSpaceMap A M
        (A i * ((r : ℂ)⁻¹ • (ρt * (A i)ᴴ * ρt⁻¹)) * (Q (u + (M : ZMod m)) * Z * Q u)) := by
    rw [← map_sum]
    congr 1
    rw [← Matrix.sum_mul, hright_id, Matrix.one_mul]
  dsimp only
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ hterm i

/-! ### Pairwise periodic trace separation at \(S = 18 D^2 + D + 1\) -/

/-- An irreducible family has scalar commutant by Burnside's theorem. -/
private theorem eq_smul_one_of_commute_of_isIrreducibleFamily {α : Type*} {D : ℕ} [NeZero D]
    {A : MPTensor α (Fin D)} (hIrr : Kraus.IsIrreducibleFamily A)
    {W : Matrix (Fin D) (Fin D) ℂ} (hComm : ∀ i : α, W * A i = A i * W) :
    ∃ c : ℂ, W = c • 1 := by
  have hBurn : Matrix.algSpan A = ⊤ :=
    Matrix.burnside_matrix A (Kraus.isIrreducibleAction_of_isIrreducibleFamily A hIrr)
  have hall : ∀ M : Matrix (Fin D) (Fin D) ℂ, W * M = M * W := by
    intro M
    have hM : M ∈ Matrix.algSpan A := by rw [hBurn]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨i, rfl⟩; exact hComm i
    · intro c; simp [Algebra.algebraMap_eq_smul_one]
    · intro X Y _ _ hX hY; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
    · intro X Y _ _ hX hY
      rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]
  let i0 : Fin D := ⟨0, NeZero.pos D⟩
  refine ⟨W i0 i0, ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst hpq
    have h := congrFun (congrFun (hall (Matrix.single p i0 1)) p) i0
    simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply] using h
  · have h := congrFun (congrFun (hall (Matrix.single q q 1)) p) q
    simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, hpq, Ne.symm hpq] using h

/-- Step 4 of `periodic_pairwise_trace_vanish`: shifting one sector inclusion across `m₁ ≤ D`
sectors gives the inclusion of the whole ground spaces at length `L₀ + 1`. -/
private theorem groundSpace_succ_le_of_sectorGroundSpace_le {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ : ℕ} [NeZero m₁]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hD₁ : D₁ ≤ D) (hm₁ : m₁ ≤ D₁)
    (CA : PeriodicCyclicSpanData A m₁ (periodicWordSpanBound D)) (u₀ : ZMod m₁)
    (hSec : sectorGroundSpace A CA.Q (u₀ + (periodicWordSpanBound D : ZMod m₁))
        (periodicWordSpanBound D + D + 1) ≤ groundSpace B (periodicWordSpanBound D + D + 1)) :
    groundSpace A (periodicWordSpanBound D + 1) ≤
      groundSpace B (periodicWordSpanBound D + 1) := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  let L₀ := periodicWordSpanBound D
  let L₂ := L₀ + D + 1
  have hshift_all : ∀ k : ℕ, k ≤ D →
      sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁) + (k : ZMod m₁)) (L₀ + 1) ≤
        groundSpace B (L₀ + 1) := by
    have hstep : ∀ s t : ℕ, s + t ≤ D →
        sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁) + (s : ZMod m₁)) (L₂ - (s + t)) ≤
          groundSpace B (L₂ - (s + t)) := by
      intro s
      induction s with
      | zero =>
        intro t ht
        induction t with
        | zero => simpa using hSec
        | succ t iht =>
          have hsub : L₂ - t = (L₂ - (t + 1)) + 1 := by dsimp only [L₂]; omega
          have hprev := iht (by omega)
          rw [Nat.zero_add, hsub] at hprev
          rw [Nat.zero_add]
          exact rightShift_sectorGroundSpace
            hA.irreducible hA.leftCanonical CA.proj CA.ortho CA.sum_eq_one CA.shift hprev
      | succ s ihs =>
        intro t ht
        have hsub : L₂ - (s + t) = (L₂ - (s + 1 + t)) + 1 := by dsimp only [L₂]; omega
        have hprev := ihs t (by omega)
        rw [hsub] at hprev
        have hls := leftShift_sectorGroundSpace hA.leftCanonical CA.shift hprev
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, ge_iff_le] using hls
    intro k hk
    have h := hstep k (D - k) (by omega)
    have hlen : L₂ - (k + (D - k)) = L₀ + 1 := by dsimp only [L₂]; omega
    rwa [hlen] at h
  rintro _ ⟨Z, rfl⟩
  have hZ : groundSpaceMap A (L₀ + 1) Z =
      ∑ u : ZMod m₁, groundSpaceMap A (L₀ + 1)
        (CA.Q (u + ((L₀ + 1 : ℕ) : ZMod m₁)) * Z * CA.Q u) := by
    funext σ
    have hmem_σ : Kraus.evalWord A (List.ofFn σ) ∈ cyclicMatrixSubspace CA.Q (L₀ + 1) := by
      simpa [List.length_ofFn] using evalWord_mem_cyclicMatrixSubspace A CA.Q CA.shift
        (List.ofFn σ)
    rw [Finset.sum_apply, groundSpaceMap_apply, Matrix.trace_mul_comm,
      ← trace_dualCyclicProject_mul CA.proj CA.sum_eq_one Z hmem_σ,
      dualCyclicProject, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [groundSpaceMap_apply, Matrix.trace_mul_comm]
  rw [hZ]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  let k : ℕ := (u - (u₀ + (L₀ : ZMod m₁))).val
  have hk_lt : k < m₁ := ZMod.val_lt _
  have hk_le : k ≤ D := by omega
  have hu_eq : u₀ + (L₀ : ZMod m₁) + (k : ZMod m₁) = u := by
    dsimp only [k]; rw [ZMod.natCast_zmod_val]; ring
  rw [← hu_eq]
  exact hshift_all k hk_le (Submodule.subset_span ⟨Z, rfl⟩)

/-- Step 5 of `periodic_pairwise_trace_vanish`: an inclusion of ground spaces at length
`L₀ + 1` propagates to all longer lengths and contradicts eventual linear independence. -/
private theorem false_of_groundSpace_succ_le {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (CB : PeriodicCyclicSpanData B m₂ (periodicWordSpanBound D))
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (hBase : groundSpace A (periodicWordSpanBound D + 1) ≤
      groundSpace B (periodicWordSpanBound D + 1)) : False := by
  classical
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  let L₀ := periodicWordSpanBound D
  have hAll := groundSpace_le_of_groundSpace_le_succ hB.leftCanonical CB hBase
  let p : ℕ := m₁ * m₂
  have : NeZero p := ⟨mul_ne_zero hA.period_pos.ne' hB.period_pos.ne'⟩
  let fam : Fin 2 → Σ n : ℕ, MPTensor α (Fin n) := ![⟨D₁, A⟩, ⟨D₂, B⟩]
  have hLI := periodicBasis_eventuallyLinearlyIndependent
    (dim := fun i : Fin 2 ↦ (fam i).1) (A := fun i : Fin 2 ↦ (fam i).2)
    (period := ![m₁, m₂])
    (fun i ↦ by fin_cases i <;> assumption) p
    (fun i ↦ by
      fin_cases i
      · exact dvd_mul_right m₁ m₂
      · exact dvd_mul_left m₂ m₁)
    (fun i j hij hdim ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact fun hrep => hNe hdim hrep.toGaugePhaseEquiv
      · exact fun hrep => hNe hdim.symm (by cases hdim; exact hrep.symm.toGaugePhaseEquiv)
      · exact (hij rfl).elim)
  obtain ⟨N₀, hN₀⟩ := hLI
  let N : ℕ := p * max N₀ (L₀ + 2)
  have hN_ge : L₀ + 2 ≤ N := by
    have hp1 : 1 ≤ p := NeZero.pos p
    have hle : L₀ + 2 ≤ max N₀ (L₀ + 2) := le_max_right _ _
    calc L₀ + 2 = 1 * (L₀ + 2) := (one_mul _).symm
      _ ≤ p * max N₀ (L₀ + 2) := Nat.mul_le_mul hp1 hle
  have hmpv_mem : (mpv A : NSiteSpace α N) ∈ groundSpace B N :=
    hAll N (by omega) ⟨1, by funext σ; simp [mpv, coeff, groundSpaceMap_apply]⟩
  obtain ⟨W₀, hW₀⟩ := hmpv_mem
  let W := dualCyclicProject CB.Q N W₀
  have hW_mem : W ∈ dualCyclicMatrixSubspace CB.Q N := dualCyclicProject_mem CB.proj CB.ortho N W₀
  have hW_eq : ∀ σ : Fin N → α, Matrix.trace (W * Kraus.evalWord B (List.ofFn σ)) = mpv A σ :=
    fun σ ↦ by
      have hmem_σ : Kraus.evalWord B (List.ofFn σ) ∈ cyclicMatrixSubspace CB.Q N := by
        simpa [List.length_ofFn] using
          evalWord_mem_cyclicMatrixSubspace B CB.Q CB.shift (List.ofFn σ)
      rw [trace_dualCyclicProject_mul CB.proj CB.sum_eq_one W₀ hmem_σ,
        Matrix.trace_mul_comm, ← groundSpaceMap_apply, hW₀]
  have hNmod : (N : ZMod m₂) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_left (dvd_mul_left m₂ m₁) _
  have hW_comm : ∀ i : α, W * B i = B i * W := fun i ↦ by
    apply sub_eq_zero.mp
    apply eq_zero_of_trace_mul_evalWord_eq_zero CB (by omega : L₀ ≤ N - 1)
    · intro u
      have hstep : u + ((N - 1 : ℕ) : ZMod m₂) + 1 = u := by
        have hsub : (N - 1) + 1 = N := Nat.sub_add_cancel (by omega : 1 ≤ N)
        have hcast : ((N - 1 : ℕ) : ZMod m₂) + 1 = (N : ZMod m₂) := by
          simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod m₂) hsub
        rw [add_assoc, hcast, hNmod, add_zero]
      have hW0 : ∀ v : ZMod m₂, CB.Q v * W = W * CB.Q v := fun v ↦ by
        simpa [hNmod] using hW_mem v
      have h1 : CB.Q (u + ((N - 1 : ℕ) : ZMod m₂)) * (W * B i) = (W * B i) * CB.Q u := by
        rw [← Matrix.mul_assoc, hW0, Matrix.mul_assoc, CB.shift, hstep, ← Matrix.mul_assoc]
      have h2 : CB.Q (u + ((N - 1 : ℕ) : ZMod m₂)) * (B i * W) = (B i * W) * CB.Q u := by
        rw [← Matrix.mul_assoc, CB.shift, hstep, Matrix.mul_assoc, hW0, ← Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    · intro w
      rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero]
      let σ₁ : Fin N → α := (Fin.cons i w) ∘ finCongr (by omega : N = (N - 1) + 1)
      let σ₂ : Fin N → α := (Fin.snoc w i) ∘ finCongr (by omega : N = (N - 1) + 1)
      have hL₁ : List.ofFn σ₁ = i :: List.ofFn w :=
        (ofFn_comp_finCongr _ (Fin.cons i w)).trans (List.ofFn_cons i w)
      have hL₂ : List.ofFn σ₂ = List.ofFn w ++ [i] :=
        (ofFn_comp_finCongr _ (Fin.snoc w i)).trans (List.ofFn_snoc w i)
      have hcyc : mpv A σ₁ = mpv A σ₂ := by
        simp only [mpv, coeff, hL₁, hL₂, Kraus.evalWord_cons, Kraus.evalWord_append,
          Kraus.evalWord_nil, Matrix.mul_one]
        exact Matrix.trace_mul_comm _ _
      have h1 : Matrix.trace ((W * B i) * Kraus.evalWord B (List.ofFn w)) = mpv A σ₁ := by
        rw [← hW_eq σ₁, hL₁, Kraus.evalWord_cons, Matrix.mul_assoc]
      have h2 : Matrix.trace ((B i * W) * Kraus.evalWord B (List.ofFn w)) = mpv A σ₂ := by
        rw [← hW_eq σ₂, hL₂, Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
          Matrix.mul_one, Matrix.mul_assoc (B i), Matrix.trace_mul_comm (B i), Matrix.mul_assoc]
      rw [h1, h2, hcyc]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_of_isIrreducibleFamily hB.irreducible hW_comm
  have hprop : mpvState A N = c • mpvState B N := by
    ext σ
    change mpv A σ = c * mpv B σ
    rw [← hW_eq σ, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rfl
  have hlin := hN₀ (max N₀ (L₀ + 2)) (le_max_left _ _)
  have hdep : (1 : ℂ) • mpvState (fam 0).2 N + (-c) • mpvState (fam 1).2 N = 0 := by
    change (1 : ℂ) • mpvState A N + (-c) • mpvState B N = 0
    rw [hprop, one_smul, neg_smul, add_neg_cancel]
  have hsum_zero :
      ∑ i : Fin 2, (![(1 : ℂ), -c] i) • mpvState (fam i).2 (p * max N₀ (L₀ + 2)) = 0 := by
    simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, one_smul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_smul] using hdep
  have hc0 := Fintype.linearIndependent_iff.mp hlin ![1, -c] hsum_zero 0
  exact one_ne_zero hc0

private theorem periodic_pairwise_trace_vanish {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (hD₁ : D₁ ≤ D) (hm₁ : m₁ ≤ D₁)
    (CA : PeriodicCyclicSpanData A m₁ (periodicWordSpanBound D))
    (CB : PeriodicCyclicSpanData B m₂ (periodicWordSpanBound D))
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hX : X ∈ dualCyclicMatrixSubspace CA.Q (periodicPairSeparationLength D))
    (_hY : Y ∈ dualCyclicMatrixSubspace CB.Q (periodicPairSeparationLength D))
    (hzero : ∀ σ : Fin (periodicPairSeparationLength D) → α,
      Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
        Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0) :
    X = 0 := by
  classical
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  let L₀ := periodicWordSpanBound D
  let S := periodicPairSeparationLength D
  let L₂ := L₀ + D + 1
  have hS_split : S = L₀ + L₂ + L₀ := by dsimp only [S, L₂, periodicPairSeparationLength]; omega
  by_contra hXne
  -- Step 1: pick a nonzero sector corner `X₀ = Q(u₀ + S) * X * Q(u₀)`.
  have hX_sum : X = ∑ u : ZMod m₁, CA.Q (u + (S : ZMod m₁)) * X * CA.Q u := by
    calc X = X * (∑ u : ZMod m₁, CA.Q u) := by rw [CA.sum_eq_one, Matrix.mul_one]
      _ = ∑ u : ZMod m₁, X * CA.Q u := Matrix.mul_sum _ _ _
      _ = ∑ u : ZMod m₁, CA.Q (u + (S : ZMod m₁)) * X * CA.Q u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hX u, Matrix.mul_assoc, (CA.proj u).2]
  have hex_u : ∃ u₀ : ZMod m₁, CA.Q (u₀ + (S : ZMod m₁)) * X * CA.Q u₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hXne (hX_sum.trans (Finset.sum_eq_zero fun u _ ↦ hall u))
  obtain ⟨u₀, hu₀⟩ := hex_u
  set X₀ := CA.Q (u₀ + (S : ZMod m₁)) * X * CA.Q u₀
  have hex_pq : ∃ p q : Fin D₁, X₀ p q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu₀ (by ext p q; exact hall p q)
  obtain ⟨p, q, hpq⟩ := hex_pq
  -- Step 2: `T * X * R` with `T, R ∈ cyclicMatrixSubspace CA.Q L₀` lands in `groundSpace B L₂`.
  have hTR_mem : ∀ R T : Matrix (Fin D₁) (Fin D₁) ℂ,
      R ∈ cyclicMatrixSubspace CA.Q L₀ → T ∈ cyclicMatrixSubspace CA.Q L₀ →
      groundSpaceMap A L₂ (T * X * R) ∈ groundSpace B L₂ := by
    have hword : ∀ (w₁ w₃ : Fin L₀ → α),
        groundSpaceMap A L₂ (Kraus.evalWord A (List.ofFn w₃) * X *
          Kraus.evalWord A (List.ofFn w₁)) ∈ groundSpace B L₂ := fun w₁ w₃ ↦ by
      refine ⟨-(Kraus.evalWord B (List.ofFn w₃) * Y * Kraus.evalWord B (List.ofFn w₁)), ?_⟩
      funext w₂
      let σ : Fin S → α :=
        (Fin.append (Fin.append w₁ w₂) w₃) ∘ finCongr hS_split
      have hσ_list : List.ofFn σ = List.ofFn w₁ ++ List.ofFn w₂ ++ List.ofFn w₃ := by
        rw [ofFn_comp_finCongr hS_split, List.ofFn_fin_append, List.ofFn_fin_append]
      have htot := hzero σ
      rw [hσ_list, Kraus.evalWord_append, Kraus.evalWord_append, Kraus.evalWord_append,
        Kraus.evalWord_append] at htot
      have htrace_split : ∀ {n : ℕ} (C : MPTensor α (Fin n)) (Z : Matrix (Fin n) (Fin n) ℂ),
          Matrix.trace (Z * (Kraus.evalWord C (List.ofFn w₁) *
            Kraus.evalWord C (List.ofFn w₂) * Kraus.evalWord C (List.ofFn w₃))) =
            groundSpaceMap C L₂ (Kraus.evalWord C (List.ofFn w₃) * Z *
              Kraus.evalWord C (List.ofFn w₁)) w₂ := fun C Z ↦ by
        have h := Matrix.trace_mul_comm (Z * Kraus.evalWord C (List.ofFn w₁))
          (Kraus.evalWord C (List.ofFn w₂) * Kraus.evalWord C (List.ofFn w₃))
        simpa only [groundSpaceMap_apply, Matrix.mul_assoc] using h
      rw [htrace_split A X, htrace_split B Y] at htot
      rw [map_neg, Pi.neg_apply]
      exact (eq_neg_of_add_eq_zero_left htot).symm
    intro R T hR hT
    rw [← CA.wordSpan_eq L₀ le_rfl] at hR hT
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
    · rintro _ ⟨w₃, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
      · rintro _ ⟨w₁, rfl⟩; exact hword w₁ w₃
      · simp
      · intro R₁ R₂ _ _ h₁ h₂
        simpa [Matrix.mul_add, map_add] using Submodule.add_mem _ h₁ h₂
      · intro c R₁ _ h₁
        simp only [Matrix.mul_smul, map_smul]
        exact Submodule.smul_mem _ c h₁
    · simp
    · intro T₁ T₂ _ _ h₁ h₂
      simpa [Matrix.add_mul, map_add] using Submodule.add_mem _ h₁ h₂
    · intro c T₁ _ h₁
      simp only [Matrix.smul_mul, map_smul]
      exact Submodule.smul_mem _ c h₁
  -- Step 3: deduce `sectorGroundSpace A CA.Q (u₀ + L₀) L₂ ≤ groundSpace B L₂`.
  have hSec : sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁)) L₂ ≤ groundSpace B L₂ := by
    rw [sectorGroundSpace, Submodule.span_le]
    rintro _ ⟨Z, rfl⟩
    have hunit : ∀ a b : Fin D₁,
        groundSpaceMap A L₂
          (CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a b 1 *
            CA.Q (u₀ + (L₀ : ZMod m₁))) ∈ groundSpace B L₂ := fun a b ↦ by
      let T := CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a p 1 *
        CA.Q (u₀ + (S : ZMod m₁))
      let R := CA.Q u₀ * Matrix.single q b 1 * CA.Q (u₀ + (L₀ : ZMod m₁))
      have hT_cyc : T ∈ cyclicMatrixSubspace CA.Q L₀ := by
        intro v
        have hSmod : u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁) + (L₀ : ZMod m₁) =
            u₀ + (S : ZMod m₁) := by rw [hS_split]; push_cast; ring
        by_cases hv : v = u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)
        · subst hv
          simp only [T, hSmod, Matrix.mul_assoc, (CA.proj _).2]
          rw [← Matrix.mul_assoc (CA.Q _), (CA.proj _).2]
        · have hne : u₀ + (S : ZMod m₁) ≠ v + (L₀ : ZMod m₁) := fun h ↦
            hv (add_right_cancel (hSmod.trans h).symm)
          simp only [T, ← Matrix.mul_assoc, CA.ortho _ _ hv, Matrix.zero_mul]
          rw [Matrix.mul_assoc _ (CA.Q (u₀ + (S : ZMod m₁))), CA.ortho _ _ hne, Matrix.mul_zero]
      have hR_cyc : R ∈ cyclicMatrixSubspace CA.Q L₀ := by
        intro v
        by_cases hv : v = u₀
        · subst hv
          simp only [R, Matrix.mul_assoc, (CA.proj _).2]
          rw [← Matrix.mul_assoc (CA.Q _), (CA.proj _).2]
        · have hne : u₀ + (L₀ : ZMod m₁) ≠ v + (L₀ : ZMod m₁) := fun h ↦
            hv (add_right_cancel h).symm
          simp only [R, ← Matrix.mul_assoc, CA.ortho _ _ hv, Matrix.zero_mul]
          rw [Matrix.mul_assoc _ (CA.Q (u₀ + (L₀ : ZMod m₁))), CA.ortho _ _ hne, Matrix.mul_zero]
      have hprod : T * X * R =
          X₀ p q • (CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a b 1 *
            CA.Q (u₀ + (L₀ : ZMod m₁))) := by
        have hmid : Matrix.single a p (1 : ℂ) * X₀ * Matrix.single q b 1 =
            X₀ p q • Matrix.single a b 1 := by
          ext r c
          by_cases hr : a = r <;> by_cases hc : b = c <;>
            simp [Matrix.mul_apply, Matrix.single_apply, hr, hc]
        calc T * X * R
            = CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) *
                (Matrix.single a p 1 * X₀ * Matrix.single q b 1) *
                CA.Q (u₀ + (L₀ : ZMod m₁)) := by
              simp only [T, R, X₀, Matrix.mul_assoc]
          _ = _ := by rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
      have hmem := hTR_mem R T hR_cyc hT_cyc
      rw [hprod, map_smul] at hmem
      simpa [smul_smul, inv_mul_cancel₀ hpq] using Submodule.smul_mem _ (X₀ p q)⁻¹ hmem
    have hdecomp : CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Z * CA.Q (u₀ + (L₀ : ZMod m₁)) =
        ∑ a : Fin D₁, ∑ b : Fin D₁, Z a b •
          (CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a b 1 *
            CA.Q (u₀ + (L₀ : ZMod m₁))) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show Matrix.single a b (Z a b) = Z a b • Matrix.single a b 1 by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]
    dsimp only
    rw [hdecomp, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hunit a b)
  exact false_of_groundSpace_succ_le hA hB CB hNe
    (groundSpace_succ_le_of_sectorGroundSpace_le hA hD₁ hm₁ CA u₀ hSec)

/-- **Pairwise periodic trace separation:**
for two gauge-phase-inequivalent periodic blocks \(A, B\) of bond dimensions at most \(D\) with
cyclic span data at \(L_0 = 6 D^2\), at length \(S = 18 D^2 + D + 1\), the joint word span equals
the full product \(\mathcal{C}(Q_A, S) \times \mathcal{C}(Q_B, S)\). -/
theorem periodic_pairwise_span_of_not_gaugePhaseEquiv {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (hD₁ : D₁ ≤ D) (hm₁ : m₁ ≤ D₁)
    (CA : PeriodicCyclicSpanData A m₁ (periodicWordSpanBound D))
    (CB : PeriodicCyclicSpanData B m₂ (periodicWordSpanBound D))
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    Submodule.span ℂ (Set.range fun σ : Fin (periodicPairSeparationLength D) → α ↦
      (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ))) =
      Submodule.prod (cyclicMatrixSubspace CA.Q (periodicPairSeparationLength D))
        (cyclicMatrixSubspace CB.Q (periodicPairSeparationLength D)) := by
  classical
  let L₀ := periodicWordSpanBound D
  let S := periodicPairSeparationLength D
  have hvanish_symm : ∀ (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ),
      X ∈ dualCyclicMatrixSubspace CA.Q S → Y ∈ dualCyclicMatrixSubspace CB.Q S →
      (∀ σ : Fin S → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
        Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0) → X = 0 ∧ Y = 0 := by
    intro X Y hX hY hzero
    have hX0 := periodic_pairwise_trace_vanish hA hB hD₁ hm₁ CA CB hNe X Y hX hY hzero
    rw [hX0] at hzero
    refine ⟨hX0, eq_zero_of_trace_mul_evalWord_eq_zero CB
      (by dsimp only [S, L₀, periodicPairSeparationLength]; omega) hY ?_⟩
    intro σ
    simpa only [zero_mul, Matrix.trace_zero, zero_add] using hzero σ
  -- Conclude equality of submodules by finite-dimensional Hilbert/Frobenius orthogonal complement.
  let U := Submodule.span ℂ (Set.range fun σ : Fin S → α ↦
    (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ)))
  let V := Submodule.prod (cyclicMatrixSubspace CA.Q S) (cyclicMatrixSubspace CB.Q S)
  have hUV : U ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    have hAσ : Kraus.evalWord A (List.ofFn σ) ∈ cyclicMatrixSubspace CA.Q S := by
      simpa [List.length_ofFn] using
        evalWord_mem_cyclicMatrixSubspace A CA.Q CA.shift (List.ofFn σ)
    have hBσ : Kraus.evalWord B (List.ofFn σ) ∈ cyclicMatrixSubspace CB.Q S := by
      simpa [List.length_ofFn] using
        evalWord_mem_cyclicMatrixSubspace B CB.Q CB.shift (List.ofFn σ)
    exact ⟨hAσ, hBσ⟩
  apply le_antisymm hUV
  -- Show any linear functional on `V` vanishing on `U` is zero (via trace duality).
  by_contra hnot
  obtain ⟨v, hvV, hvU⟩ : ∃ v ∈ V, v ∉ U := by
    by_contra hall; push Not at hall; exact hnot hall
  have hne : (Submodule.mkQ U) v ≠ 0 := (Submodule.Quotient.mk_eq_zero U).not.mpr hvU
  let bq := Module.Basis.ofVectorSpace ℂ ((Matrix (Fin D₁) (Fin D₁) ℂ ×
    Matrix (Fin D₂) (Fin D₂) ℂ) ⧸ U)
  have hne_repr : bq.repr (Submodule.mkQ U v) ≠ 0 := fun h ↦
    hne (bq.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ : ∃ idx, bq.repr (Submodule.mkQ U v) idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hne_repr (Finsupp.ext hall)
  let φ : (Matrix (Fin D₁) (Fin D₁) ℂ × Matrix (Fin D₂) (Fin D₂) ℂ) →ₗ[ℂ] ℂ :=
    (bq.coord idx).comp (Submodule.mkQ U)
  let X₀ : Matrix (Fin D₁) (Fin D₁) ℂ := fun p q ↦ φ (Matrix.single q p 1, 0)
  let Y₀ : Matrix (Fin D₂) (Fin D₂) ℂ := fun p q ↦ φ (0, Matrix.single q p 1)
  have hφ_eq : ∀ P Q, φ (P, Q) = Matrix.trace (X₀ * P) + Matrix.trace (Y₀ * Q) := fun P Q ↦ by
    have hP : (P, (0 : Matrix (Fin D₂) (Fin D₂) ℂ)) =
        ∑ p : Fin D₁, ∑ q : Fin D₁, P p q • (Matrix.single p q 1, 0) :=
      Prod.ext (by ext r c; simp only [Prod.smul_mk, Matrix.smul_single, smul_eq_mul, mul_one,
        smul_zero, Prod.fst_sum, Matrix.sum_apply, Matrix.single_apply, ite_and,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero])
        (by simp [Prod.snd_sum])
    have hQ : ((0 : Matrix (Fin D₁) (Fin D₁) ℂ), Q) =
        ∑ p : Fin D₂, ∑ q : Fin D₂, Q p q • (0, Matrix.single p q 1) :=
      Prod.ext (by simp [Prod.fst_sum])
        (by ext r c; simp [Prod.snd_sum, Matrix.sum_apply, Matrix.single_apply, ite_and])
    rw [show (P, Q) = (P, 0) + (0, Q) from by ext <;> simp, map_add, hP, hQ]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, X₀, Y₀]
    congr 1 <;> [rw [Finset.sum_comm]; rw [Finset.sum_comm]] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let X := dualCyclicProject CA.Q S X₀
  let Y := dualCyclicProject CB.Q S Y₀
  have hφ_on_V : ∀ z ∈ V, φ z = Matrix.trace (X * z.1) + Matrix.trace (Y * z.2) := fun z hz ↦ by
    rw [hφ_eq z.1 z.2, trace_dualCyclicProject_mul CA.proj CA.sum_eq_one X₀ hz.1,
      trace_dualCyclicProject_mul CB.proj CB.sum_eq_one Y₀ hz.2]
  have hzero_XY : ∀ σ : Fin S → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
      Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0 := fun σ ↦ by
    have hmemU : (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ)) ∈ U :=
      Submodule.subset_span ⟨σ, rfl⟩
    rw [← hφ_on_V _ (hUV hmemU)]
    change bq.coord idx (Submodule.Quotient.mk _) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hmemU, map_zero]
  obtain ⟨hX0, hY0⟩ := hvanish_symm X Y (dualCyclicProject_mem CA.proj CA.ortho S X₀)
    (dualCyclicProject_mem CB.proj CB.ortho S Y₀) hzero_XY
  exact hidx (by change φ v = 0; rw [hφ_on_V v hvV, hX0, hY0]; simp)

/-! ### Multi-block simultaneous periodic span at \(L_{\mathrm{sep}} = L_0 + (b - 1) S\) -/

/-- Pick a unit vector in the range of a nonzero orthogonal projection \(P\). -/
private theorem exists_unit_vec_of_proj_ne_zero {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hP : IsOrthogonalProjection P) (hne : P ≠ 0) :
    ∃ e : Fin D → ℂ, P *ᵥ e = e ∧ star e ⬝ᵥ e = 1 := by
  have hex : ∃ j : Fin D, P *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext i j
    have := congrFun (hall j) i
    simpa only [Matrix.zero_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] using this
  obtain ⟨j, hj⟩ := hex
  let v := P *ᵥ Pi.single j 1
  have hPv : P *ᵥ v = v := by simp only [v, Matrix.mulVec_mulVec, hP.2]
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hre : (star v ⬝ᵥ v).re = ∑ i : Fin D, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    obtain ⟨i, hi⟩ : ∃ i : Fin D, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hj (funext hall)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hreal : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) :=
    Complex.ext rfl (by simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero])
  let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  refine ⟨((r⁻¹ : ℝ) : ℂ) • v, by rw [Matrix.mulVec_smul, hPv], ?_⟩
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  rw [hreal]
  have hsq : r * r = (star v ⬝ᵥ v).re := Real.mul_self_sqrt hnorm_pos.le
  exact_mod_cast (by
    rw [← hsq]; field_simp [hr_pos.ne'])

private theorem vecMulVec_mem_cyclicMatrixSubspace {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ} (hProj : ∀ u, IsOrthogonalProjection (Q u))
    (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0) (M : ℕ) (u : ZMod m) (v w : Fin D → ℂ)
    (hv : Q u *ᵥ v = v) (hw : Q (u + (M : ZMod m)) *ᵥ w = w) :
    Matrix.vecMulVec v (star w) ∈ cyclicMatrixSubspace Q M := by
  intro r
  have h1 : Q r * Matrix.vecMulVec v (star w) = Matrix.vecMulVec (Q r *ᵥ v) (star w) := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have h2 : Matrix.vecMulVec v (star w) * Q (r + (M : ZMod m)) =
      Matrix.vecMulVec v (star (Q (r + (M : ZMod m)) *ᵥ w)) := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
      star_sum, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hh := congrFun (congrFun (hProj (r + (M : ZMod m))).1.eq t) c
    simp only [Matrix.conjTranspose_apply] at hh
    rw [← hh]; ring
  rw [h1, h2]
  by_cases hr : r = u
  · subst hr; rw [hv, hw]
  · have hne : r + (M : ZMod m) ≠ u + (M : ZMod m) := fun h ↦ hr (add_right_cancel h)
    have h0v : Q r *ᵥ v = 0 := by rw [← hv, Matrix.mulVec_mulVec, hOrtho r u hr, Matrix.zero_mulVec]
    have h0w : Q (r + (M : ZMod m)) *ᵥ w = 0 := by
      rw [← hw, Matrix.mulVec_mulVec, hOrtho _ _ hne, Matrix.zero_mulVec]
    rw [h0v, h0w]; ext a c; simp [Matrix.vecMulVec_apply]

/-- **Multi-block simultaneous periodic span:**
for any \(b\) pairwise gauge-phase-inequivalent periodic blocks \(A_j\) of bond dimensions
\(d_j \le D\) with cyclic span data at \(L_0 = 6 D^2\), the tuple word evaluations of length
\(L \ge L_{\mathrm{sep}}(D, b)\) span the full product of cyclic matrix subspaces
\(\prod_j \mathcal{C}(Q^{(j)}, L)\). -/
theorem periodic_multiblock_simultaneous_span {α : Type*} [Fintype α] {D b : ℕ}
    {dim period : Fin b → ℕ} [∀ j, NeZero (period j)]
    (A : (j : Fin b) → MPTensor α (Fin (dim j)))
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (hDim : ∀ j, dim j ≤ D) (hPer_le : ∀ j, period j ≤ dim j)
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (periodicWordSpanBound D))
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    {L : ℕ} (hL : periodicMultiBlockSpanLength D b ≤ L)
    (X : ∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ cyclicMatrixSubspace (C j).Q L) :
    X ∈ Submodule.span ℂ (Set.range fun σ : Fin L → α ↦
      fun j : Fin b ↦ Kraus.evalWord (A j) (List.ofFn σ)) := by
  classical
  let L₀ := periodicWordSpanBound D
  let S := periodicPairSeparationLength D
  let spanTuple (n : ℕ) : Submodule ℂ (∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :=
    Submodule.span ℂ (Set.range fun σ : Fin n → α ↦
      fun j : Fin b ↦ Kraus.evalWord (A j) (List.ofFn σ))
  -- Product of tuple spans of lengths `n₁` and `n₂` lands in the tuple span of length `n₁ + n₂`.
  have hmul_span : ∀ {n₁ n₂ : ℕ} {U V : ∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ},
      U ∈ spanTuple n₁ → V ∈ spanTuple n₂ →
      (fun j ↦ U j * V j) ∈ spanTuple (n₁ + n₂) := by
    intro n₁ n₂ U V hU hV
    change U * V ∈ spanTuple (n₁ + n₂)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨σ₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hV
      · rintro _ ⟨σ₂, rfl⟩
        have heq : (fun j ↦ Kraus.evalWord (A j) (List.ofFn σ₁)) *
            (fun j ↦ Kraus.evalWord (A j) (List.ofFn σ₂)) =
            fun j ↦ Kraus.evalWord (A j) (List.ofFn (Fin.append σ₁ σ₂)) := by
          funext j; exact (Kraus.evalWord_append ..).symm.trans (by rw [List.ofFn_fin_append])
        rw [heq]; exact Submodule.subset_span ⟨Fin.append σ₁ σ₂, rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro V₁ V₂ _ _ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c V₁ _ h₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro U₁ U₂ _ _ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    · intro c U₁ _ h₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁
  -- It suffices to realize each single-block component `Pi.single j (X j)`.
  have hX_sum : X = ∑ j : Fin b, Pi.single j (X j) := by
    funext k
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ↓reduceIte]
  rw [hX_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  -- Decompose `X j` into rank-one corner matrices with `Q_j u v = v`, `Q_j (u + L) w = w`.
  have hsingle_rank1 : ∀ (u : ZMod (period j)) (v w : Fin (dim j) → ℂ),
      (C j).Q u *ᵥ v = v → (C j).Q (u + (L : ZMod (period j))) *ᵥ w = w →
      Pi.single j (Matrix.vecMulVec v (star w)) ∈ spanTuple L := by
    intro u v w hv hw
    -- Enumerate the `b - 1` other blocks as a list `others` of length `b - 1`.
    let others : List (Fin b) := (Finset.univ.erase j).toList
    have hlen_others : others.length = b - 1 := by
      simp [others, Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hmem_others : ∀ k : Fin b, k ≠ j → k ∈ others := fun k hkj ↦
      Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    have hne_others : ∀ k ∈ others, k ≠ j := fun k hk ↦
      (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1
    -- Inductive selector construction along any sublist `ls` of `Fin b` not containing `j`.
    have hchain : ∀ (ls : List (Fin b)) (hls : ∀ k ∈ ls, k ≠ j) (u' : ZMod (period j))
        (M : ℕ) (hM : L₀ + ls.length * S ≤ M) (v' w' : Fin (dim j) → ℂ),
        (C j).Q u' *ᵥ v' = v' → (C j).Q (u' + (M : ZMod (period j))) *ᵥ w' = w' →
        ∃ T ∈ spanTuple M,
          T j = Matrix.vecMulVec v' (star w') ∧ ∀ k ∈ ls, T k = 0 := by
      intro ls
      induction ls with
      | nil =>
        intro _ u' M hM v' w' hv' hw'
        have hM_ge : L₀ ≤ M := by simpa using hM
        have hrank_mem : Matrix.vecMulVec v' (star w') ∈ Kraus.wordSpan (A j) M := by
          rw [(C j).wordSpan_eq M hM_ge]
          exact vecMulVec_mem_cyclicMatrixSubspace (C j).proj (C j).ortho M u' v' w' hv' hw'
        -- Lift the length-`M` linear combination from block `j` to `spanTuple M`.
        refine Submodule.span_induction (p := fun Z _ ↦ ∃ T ∈ spanTuple M, T j = Z) ?_ ?_ ?_ ?_
          hrank_mem |> fun ⟨T, hT, hTj⟩ ↦ ⟨T, hT, hTj, by simp⟩
        · rintro _ ⟨σ, rfl⟩
          exact ⟨fun k ↦ Kraus.evalWord (A k) (List.ofFn σ), Submodule.subset_span ⟨σ, rfl⟩, rfl⟩
        · exact ⟨0, Submodule.zero_mem _, rfl⟩
        · rintro Z₁ Z₂ _ _ ⟨T₁, hT₁, h₁⟩ ⟨T₂, hT₂, h₂⟩
          exact ⟨T₁ + T₂, Submodule.add_mem _ hT₁ hT₂, by simp [h₁, h₂]⟩
        · rintro c Z₁ _ ⟨T₁, hT₁, h₁⟩
          exact ⟨c • T₁, Submodule.smul_mem _ c hT₁, by simp [h₁]⟩
      | cons k ls ih =>
        intro hls u' M hM v' w' hv' hw'
        have hkj : k ≠ j := hls k (List.mem_cons_self ..)
        obtain ⟨e, he, he_norm⟩ := exists_unit_vec_of_proj_ne_zero
          ((C j).proj (u' + (S : ZMod (period j)))) ((C j).ne_zero _)
        -- Realize `(vecMulVec v' (star e), 0)` at length `S` on blocks `(j, k)`.
        have hpair := periodic_pairwise_span_of_not_gaugePhaseEquiv
          (hPer j) (hPer k) (hDim j) (hPer_le j) (C j) (C k)
          (fun hdim hGP ↦ hDistinct j k hkj.symm hdim (by simpa [eqRec_eq_cast] using hGP))
        have hve_mem : Matrix.vecMulVec v' (star e) ∈ cyclicMatrixSubspace (C j).Q S :=
          vecMulVec_mem_cyclicMatrixSubspace (C j).proj (C j).ortho S u' v' e hv' he
        have hpair_mem :
            (Matrix.vecMulVec v' (star e), (0 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) ∈
            Submodule.span ℂ (Set.range fun σ : Fin S → α ↦
              (Kraus.evalWord (A j) (List.ofFn σ), Kraus.evalWord (A k) (List.ofFn σ))) := by
          rw [hpair]; exact ⟨hve_mem, Submodule.zero_mem _⟩
        obtain ⟨T₁, hT₁, hT₁j, hT₁k⟩ :
            ∃ T₁ ∈ spanTuple S, T₁ j = Matrix.vecMulVec v' (star e) ∧ T₁ k = 0 := by
          refine Submodule.span_induction
            (p := fun pq _ ↦ ∃ T₁ ∈ spanTuple S, T₁ j = pq.1 ∧ T₁ k = pq.2) ?_ ?_ ?_ ?_ hpair_mem
          · rintro _ ⟨σ, rfl⟩
            exact ⟨fun t ↦ Kraus.evalWord (A t) (List.ofFn σ), Submodule.subset_span ⟨σ, rfl⟩,
              rfl, rfl⟩
          · exact ⟨0, Submodule.zero_mem _, rfl, rfl⟩
          · rintro p₁ p₂ _ _ ⟨U₁, hU₁, h1j, h1k⟩ ⟨U₂, hU₂, h2j, h2k⟩
            exact ⟨U₁ + U₂, Submodule.add_mem _ hU₁ hU₂, by simp [h1j, h2j], by simp [h1k, h2k]⟩
          · rintro c p₁ _ ⟨U₁, hU₁, h1j, h1k⟩
            exact ⟨c • U₁, Submodule.smul_mem _ c hU₁, by simp [h1j], by simp [h1k]⟩
        -- Apply induction hypothesis to tail length `M - S` on `ls`.
        have hMS : S + (M - S) = M :=
          Nat.add_sub_cancel' (by simp only [List.length_cons, Nat.add_mul, one_mul] at hM; omega)
        have htail_ge : L₀ + ls.length * S ≤ M - S := by
          simp only [List.length_cons, Nat.add_mul, one_mul] at hM; omega
        have hw'_mod :
            (C j).Q (u' + (S : ZMod (period j)) + ((M - S : ℕ) : ZMod (period j))) *ᵥ w' =
            w' := by
          have : u' + (S : ZMod (period j)) + ((M - S : ℕ) : ZMod (period j)) =
              u' + (M : ZMod (period j)) := by
            rw [add_assoc, ← Nat.cast_add, hMS]
          rw [this]; exact hw'
        obtain ⟨T₂, hT₂, hT₂j, hT₂ls⟩ :=
          ih (fun t ht ↦ hls t (List.mem_cons_of_mem k ht))
            (u' + (S : ZMod (period j))) (M - S) htail_ge e w' he hw'_mod
        have hmul := hmul_span hT₁ hT₂
        rw [hMS] at hmul
        refine ⟨fun t ↦ T₁ t * T₂ t, hmul, ?_, ?_⟩
        · dsimp only
          rw [hT₁j, hT₂j]
          ext a c
          calc (Matrix.vecMulVec v' (star e) * Matrix.vecMulVec e (star w')) a c
              = ∑ t : Fin (dim j), (v' a * star (e t)) * (e t * star (w' c)) := by
                simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
            _ = v' a * (star e ⬝ᵥ e) * star (w' c) := by
                simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ ↦ by ring
            _ = Matrix.vecMulVec v' (star w') a c := by
                rw [he_norm, mul_one]; rfl
        · intro t ht
          dsimp only
          rcases List.mem_cons.mp ht with rfl | ht'
          · rw [hT₁k, Matrix.zero_mul]
          · rw [hT₂ls t ht', Matrix.mul_zero]
    obtain ⟨T, hT, hTj, hTothers⟩ := hchain others hne_others u L
      (by rw [hlen_others]; exact hL) v w hv hw
    have hTeq : T = Pi.single j (Matrix.vecMulVec v (star w)) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hTj]
      · simp [Pi.single_eq_of_ne hkj, hTothers k (hmem_others k hkj)]
    rwa [← hTeq]
  -- Expand `X j = ∑ u, Q_j u * X j * Q_j (u + L)` into rank-one corner matrices.
  have hXj_decomp : X j = ∑ u : ZMod (period j),
      ∑ r : Fin (dim j), ∑ c : Fin (dim j),
        X j r c • Matrix.vecMulVec ((C j).Q u *ᵥ Pi.single r 1)
          (star ((C j).Q (u + (L : ZMod (period j))) *ᵥ Pi.single c 1)) := by
    have hsum_u :
        X j = ∑ u : ZMod (period j), (C j).Q u * X j * (C j).Q (u + (L : ZMod (period j))) := by
      calc X j = (∑ u : ZMod (period j), (C j).Q u) * X j := by
              rw [(C j).sum_eq_one, Matrix.one_mul]
        _ = ∑ u : ZMod (period j), (C j).Q u * X j := Matrix.sum_mul _ _ _
        _ = ∑ u : ZMod (period j), (C j).Q u * X j * (C j).Q (u + (L : ZMod (period j))) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            calc (C j).Q u * X j
                = ((C j).Q u * (C j).Q u) * X j := by rw [((C j).proj u).2]
              _ = (C j).Q u * ((C j).Q u * X j) := Matrix.mul_assoc _ _ _
              _ = (C j).Q u * (X j * (C j).Q (u + (L : ZMod (period j)))) := by rw [hX j u]
              _ = (C j).Q u * X j * (C j).Q (u + (L : ZMod (period j))) :=
                (Matrix.mul_assoc _ _ _).symm
    conv_lhs => rw [hsum_u]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hh := congrFun (congrFun ((C j).proj (u + (L : ZMod (period j)))).1.eq c) b
    simp only [Matrix.conjTranspose_apply] at hh
    rw [← hh]; ring
  rw [hXj_decomp]
  have hPi_sum : Pi.single (M := fun k : Fin b ↦ Matrix (Fin (dim k)) (Fin (dim k)) ℂ) j
      (∑ u : ZMod (period j), ∑ r : Fin (dim j), ∑ c : Fin (dim j),
        X j r c • Matrix.vecMulVec ((C j).Q u *ᵥ Pi.single r 1)
          (star ((C j).Q (u + (L : ZMod (period j))) *ᵥ Pi.single c 1))) =
      ∑ u : ZMod (period j), ∑ r : Fin (dim j), ∑ c : Fin (dim j),
        X j r c • Pi.single (M := fun k : Fin b ↦ Matrix (Fin (dim k)) (Fin (dim k)) ℂ) j
          (Matrix.vecMulVec ((C j).Q u *ᵥ Pi.single r 1)
            (star ((C j).Q (u + (L : ZMod (period j))) *ᵥ Pi.single c 1))) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.single_eq_same,
        Finset.sum_apply, Pi.smul_apply]
    · simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, ne_eq, hk, not_false_eq_true,
        Pi.single_eq_of_ne, Finset.sum_apply, Pi.smul_apply, smul_zero, Finset.sum_const_zero]
  rw [hPi_sum]
  refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun r _ ↦
    Submodule.sum_mem _ fun c _ ↦ ?_
  refine Submodule.smul_mem _ _ (hsingle_rank1 u _ _ ?_ ?_)
  · rw [Matrix.mulVec_mulVec, ((C j).proj u).2]
  · rw [Matrix.mulVec_mulVec, ((C j).proj (u + (L : ZMod (period j)))).2]

end MPSTensor
