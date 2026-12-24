/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AnomalyObstruction
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Kraus.MixedMap.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
import QICLean.Spectral.Eigenvalue.EigenspaceMap
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import QICLean.Algebra.Polynomial.NewtonGirard

/-!
# Mixed transfer spectrum and continuous simple fixed points

When an MPO tensor `T` fixes the periodic matrix product vectors of a tensor `A`, the
positive powers of the rectangular mixed transfer operator `Kraus.mixedMapLM (actTensor T A) A`
have the same traces as those of `Kraus.mapLM A`. By Newton--Girard and Vandermonde
invertibility, equality of all power traces from degree two onward already forces identical
nonzero characteristic-polynomial root multiplicities and equal degree-one traces.

In particular, invariance at all ring lengths `N ≥ 2` automatically upgrades to all positive
lengths (`FixesMPV`), and any algebraically simple fixed eigenvalue one of `Kraus.mapLM A`
transfers directly to `Kraus.mixedMapLM (actTensor T A) A`. For any convergent sequence of
finite-dimensional operators whose limit has an algebraically simple eigenvalue one, an
explicit rank-completing perturbation `(1 - M) + |w₀⟩⟨φ₀|` is invertible near the limit,
forcing normalized fixed points to converge continuously to the limiting fixed point.

Source context: arXiv:2203.12563, Section 4, lines 1361--1390; arXiv:2502.20257, line 3970.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix BigOperators

namespace TNLean.MPS.MixedTransferSpectrum

section TracePowCharpoly

private theorem trace_pow_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hchar : A.charpoly = B.charpoly) :
    ∀ k : ℕ, 0 < k → Matrix.trace (A ^ k) = Matrix.trace (B ^ k) := by
  have hrev : A.charpolyRev = B.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hchar]
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hA := Matrix.newton_girard_charpolyRev_coeff A m
    have hB := Matrix.newton_girard_charpolyRev_coeff B m
    rw [hrev] at hA
    have heq : ∑ j ∈ Finset.range (m + 1), B.charpolyRev.coeff j * Matrix.trace (A ^ (m + 1 - j)) =
        ∑ j ∈ Finset.range (m + 1), B.charpolyRev.coeff j * Matrix.trace (B ^ (m + 1 - j)) :=
      neg_inj.mp (hA.symm.trans hB)
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    have htail :
        ∑ j ∈ Finset.range m, B.charpolyRev.coeff (j + 1) * Matrix.trace (A ^ (m + 1 - (j + 1))) =
        ∑ j ∈ Finset.range m,
          B.charpolyRev.coeff (j + 1) * Matrix.trace (B ^ (m + 1 - (j + 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ih (m + 1 - (j + 1)) (by omega) (by omega)]
    rw [htail] at heq
    have heq0 := add_left_cancel heq
    have hc0 : B.charpolyRev.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
    simpa only [hc0, one_mul, Nat.sub_zero] using heq0

theorem multiset_map_sum_eq_sum_toFinset_count (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map f).sum = ∑ z ∈ s.toFinset, (s.count z : ℂ) * f z := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ ha) id, Or.inr⟩
      rw [hfin, ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha),
        ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha)]
      have hrest :
          ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℂ) * f x =
          ∑ x ∈ s.toFinset.erase a, (s.count x : ℂ) * f x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp
      rw [hfin, Finset.sum_insert (by simp [ha]), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, Nat.zero_add, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
      rw [Multiset.count_cons_of_ne hxa]

/-- For every complex matrix `A` and every positive exponent `k`, `tr(A^k)` equals the sum of
the `k`-th powers of the roots of `A.charpoly` counted with multiplicity. -/
theorem trace_pow_eq_sum_charpoly_roots {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (A ^ k) = (A.charpoly.roots.map (fun z ↦ z ^ k)).sum := by
  have hsplits := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = Fintype.card n := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  let e : n ≃ Fin A.charpoly.roots.toList.length :=
    (Fintype.equivFin n).trans (finCongr (by rw [Multiset.length_toList, hcard]))
  let d : n → ℂ := fun i ↦ A.charpoly.roots.toList.get (e i)
  have hmult : Finset.univ.val.map d = A.charpoly.roots := by
    have he_val : Finset.univ.val.map e = Finset.univ.val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
        congrArg Finset.val (Finset.map_univ_equiv e)
    have h1 : Finset.univ.val.map d =
        Finset.univ.val.map (fun j : Fin A.charpoly.roots.toList.length ↦
          A.charpoly.roots.toList.get j) := by
      simpa only [d, Multiset.map_map, Function.comp_def] using
        congrArg (Multiset.map (fun j ↦ A.charpoly.roots.toList.get j)) he_val
    rw [h1]
    have h2 : Finset.univ.val.map (fun j : Fin A.charpoly.roots.toList.length ↦
        A.charpoly.roots.toList.get j) = (A.charpoly.roots.toList : Multiset ℂ) := by
      rw [← List.ofFn_get A.charpoly.roots.toList]
      simp [List.ofFn_eq_map]
    simpa only [Multiset.coe_toList] using h2
  have hchar : A.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hsplits.eq_prod_roots_of_monic A.charpoly_monic, Matrix.charpoly_diagonal, ← hmult,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [trace_pow_eq_of_charpoly_eq hchar k hk, Matrix.diagonal_pow, Matrix.trace_diagonal,
    ← hmult, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem trace_pow_eq_sum_finset {p : Type*} [Fintype p] [DecidableEq p]
    (N : Matrix p p ℂ) (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S)
    (hsub : ∀ z ∈ N.charpoly.roots.toFinset, z ≠ 0 → z ∈ S) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (N ^ k) = ∑ z ∈ S, (N.charpoly.rootMultiplicity z : ℂ) * z ^ k := by
  classical
  rw [trace_pow_eq_sum_charpoly_roots N hk,
    multiset_map_sum_eq_sum_toFinset_count N.charpoly.roots (fun z ↦ z ^ k)]
  have h2 : ∑ z ∈ N.charpoly.roots.toFinset, (N.charpoly.roots.count z : ℂ) * z ^ k =
      ∑ z ∈ N.charpoly.roots.toFinset.erase 0, (N.charpoly.roots.count z : ℂ) * z ^ k := by
    by_cases hmem0 : (0 : ℂ) ∈ N.charpoly.roots.toFinset
    · rw [← Finset.add_sum_erase _ _ hmem0, zero_pow hk.ne', mul_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem hmem0]
  rw [h2]
  have h3 : ∑ z ∈ N.charpoly.roots.toFinset.erase 0, (N.charpoly.roots.count z : ℂ) * z ^ k =
      ∑ z ∈ N.charpoly.roots.toFinset.erase 0, (N.charpoly.rootMultiplicity z : ℂ) * z ^ k := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Polynomial.count_roots]
  rw [h3]
  refine Finset.sum_subset (fun z hz ↦ hsub z (Finset.mem_of_mem_erase hz)
    (Finset.ne_of_mem_erase hz)) fun z hzS hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hzS)
  have hnot : z ∉ N.charpoly.roots := fun hmem ↦
    hz (Finset.mem_erase.mpr ⟨hz0, Multiset.mem_toFinset.mpr hmem⟩)
  have hmult0 : N.charpoly.rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr
      (fun hr ↦ absurd ((Polynomial.mem_roots N.charpoly_monic.ne_zero).mpr hr) hnot)
  simp [hmult0]

/-- Equality of `tr(A^k) = tr(B^k)` for all `k ≥ 2` forces equal characteristic-polynomial
multiplicities for every nonzero complex number, even when `A` and `B` have different sizes. -/
theorem charpoly_rootMultiplicity_eq_of_forall_trace_pow_eq_ge_two
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (h : ∀ k : ℕ, 2 ≤ k → Matrix.trace (A ^ k) = Matrix.trace (B ^ k)) :
    ∀ z : ℂ, z ≠ 0 → A.charpoly.rootMultiplicity z = B.charpoly.rootMultiplicity z := by
  classical
  let S : Finset ℂ := (A.charpoly.roots.toFinset ∪ B.charpoly.roots.toFinset).erase 0
  have h0S : (0 : ℂ) ∉ S := Finset.notMem_erase 0 _
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v : Fin S.card → ℂ := fun i ↦ (e i).val
  have hv_inj : Function.Injective v := fun i j hij ↦ e.injective (Subtype.ext hij)
  let c : Fin S.card → ℂ := fun i ↦
    ((A.charpoly.rootMultiplicity (v i) : ℂ) - B.charpoly.rootMultiplicity (v i)) * (v i) ^ 2
  have hvm : Matrix.vecMul c (Matrix.vandermonde v) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, c]
    have hpow : ∀ i : Fin S.card,
        ((A.charpoly.rootMultiplicity (v i) : ℂ) - B.charpoly.rootMultiplicity (v i)) *
          (v i) ^ 2 * (v i) ^ j.val =
        ((A.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2) -
          (B.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2)) := fun i ↦ by
      rw [pow_add]; ring
    simp_rw [hpow, Finset.sum_sub_distrib]
    have hAeq : ∑ i : Fin S.card, (A.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2) =
        ∑ z ∈ S, (A.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2) :=
      (Fintype.sum_equiv e _ (fun x : S ↦
        (A.charpoly.rootMultiplicity x.val : ℂ) * x.val ^ (j.val + 2)) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort S (fun z ↦ (A.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2)))
    have hBeq : ∑ i : Fin S.card, (B.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2) =
        ∑ z ∈ S, (B.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2) :=
      (Fintype.sum_equiv e _ (fun x : S ↦
        (B.charpoly.rootMultiplicity x.val : ℂ) * x.val ^ (j.val + 2)) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort S (fun z ↦ (B.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2)))
    rw [hAeq, hBeq,
      ← trace_pow_eq_sum_finset A S h0S
        (fun z hz hz0 ↦ Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_left _ hz⟩) (by omega),
      ← trace_pow_eq_sum_finset B S h0S
        (fun z hz hz0 ↦ Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_right _ hz⟩) (by omega),
      h (j.val + 2) (by omega), sub_self]
  have hc0 : c = 0 := Matrix.eq_zero_of_vecMul_eq_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj) hvm
  intro z hz0
  by_cases hzS : z ∈ S
  · let i := e.symm ⟨z, hzS⟩
    have hvi : v i = z := by simp [v, i]
    have hci : c i = 0 := congrFun hc0 i
    simp only [c, hvi, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0), hz0, or_false,
      sub_eq_zero, Nat.cast_inj] at hci
    exact hci
  · have hnotA : z ∉ A.charpoly.roots := fun hmem ↦
      hzS (Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hmem)⟩)
    have hnotB : z ∉ B.charpoly.roots := fun hmem ↦
      hzS (Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hmem)⟩)
    rw [Polynomial.rootMultiplicity_eq_zero_iff.mpr
        (fun hr ↦ absurd ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hr) hnotA),
      Polynomial.rootMultiplicity_eq_zero_iff.mpr
        (fun hr ↦ absurd ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mpr hr) hnotB)]

/-- Equality of `tr(A^k) = tr(B^k)` for all `k ≥ 2` also forces `tr(A) = tr(B)`. -/
theorem trace_eq_of_forall_trace_pow_eq_ge_two
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (h : ∀ k : ℕ, 2 ≤ k → Matrix.trace (A ^ k) = Matrix.trace (B ^ k)) :
    Matrix.trace A = Matrix.trace B := by
  classical
  let S : Finset ℂ := (A.charpoly.roots.toFinset ∪ B.charpoly.roots.toFinset).erase 0
  have h0S : (0 : ℂ) ∉ S := Finset.notMem_erase 0 _
  have hmult := charpoly_rootMultiplicity_eq_of_forall_trace_pow_eq_ge_two A B h
  have hA := trace_pow_eq_sum_finset A S h0S
    (fun z hz hz0 ↦ Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_left _ hz⟩) Nat.zero_lt_one
  have hB := trace_pow_eq_sum_finset B S h0S
    (fun z hz hz0 ↦ Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_right _ hz⟩) Nat.zero_lt_one
  simp only [pow_one] at hA hB
  rw [hA, hB]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [hmult z (Finset.ne_of_mem_erase hz)]

/-- Fixing the periodic matrix product vectors at all ring lengths `N ≥ 2` automatically upgrades
to all positive lengths, including `N = 1`. -/
theorem fixesMPV_of_forall_ge_two {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D))
    (hge : ∀ N : ℕ, 2 ≤ N →
      MPOTensor.mpo T N *ᵥ (fun τ : Fin N → α ↦ MPTensor.mpv A τ) =
        fun σ ↦ MPTensor.mpv A σ) :
    MPOTensor.GroupFamily.FixesMPV T A := by
  intro N hN
  by_cases h2 : 2 ≤ N
  · exact hge N h2
  · have hN1 : N = 1 := by omega
    subst hN1
    ext σ
    rw [congrFun (MPOTensor.mpo_mulVec_mpv T A 1) σ]
    let a : α := σ 0
    have hconst : ∀ k : ℕ, 2 ≤ k →
        Matrix.trace ((MPOTensor.actTensor T A a) ^ k) = Matrix.trace ((A a) ^ k) := by
      intro k hk
      have hvec := congrFun (hge k hk) (fun _ : Fin k ↦ a)
      rw [congrFun (MPOTensor.mpo_mulVec_mpv T A k) (fun _ : Fin k ↦ a)] at hvec
      simpa only [MPTensor.mpv, MPTensor.coeff, List.ofFn_const,
        Kraus.evalWord_replicate] using hvec
    have htr := trace_eq_of_forall_trace_pow_eq_ge_two
      (MPOTensor.actTensor T A a) (A a) hconst
    have hσ : σ = fun _ : Fin 1 ↦ a := funext fun i ↦ by fin_cases i; rfl
    rw [hσ]
    simpa only [MPTensor.mpv, MPTensor.coeff, List.ofFn_succ, List.ofFn_zero,
      Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] using htr

/-- When `T` fixes the periodic matrix product vectors of `A`, the rectangular mixed transfer
operator `Kraus.mixedMapLM (actTensor T A) A` and the ordinary transfer operator
`Kraus.mapLM A` have identical characteristic-polynomial multiplicities at every nonzero
eigenvalue. -/
theorem mixedMapLM_actTensor_charpoly_rootMultiplicity_eq
    {α : Type*} [Fintype α] {D₁ D : ℕ} [NeZero D₁] [NeZero D]
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D))
    (hfix : MPOTensor.GroupFamily.FixesMPV T A) {z : ℂ} (hz : z ≠ 0) :
    (Kraus.mixedMapLM (MPOTensor.actTensor T A) A).charpoly.rootMultiplicity z =
      (Kraus.mapLM A).charpoly.rootMultiplicity z := by
  classical
  let b₁ := Matrix.stdBasis ℂ (Fin (D₁ * D)) (Fin D)
  let b₂ := Matrix.stdBasis ℂ (Fin D) (Fin D)
  let M₁ := LinearMap.toMatrixAlgEquiv b₁ (Kraus.mixedMapLM (MPOTensor.actTensor T A) A)
  let M₂ := LinearMap.toMatrixAlgEquiv b₂ (Kraus.mapLM A)
  have hchar₁ : (Kraus.mixedMapLM (MPOTensor.actTensor T A) A).charpoly = M₁.charpoly :=
    (LinearMap.charpoly_toMatrix _ b₁).symm
  have hchar₂ : (Kraus.mapLM A).charpoly = M₂.charpoly :=
    (LinearMap.charpoly_toMatrix _ b₂).symm
  rw [hchar₁, hchar₂]
  refine charpoly_rootMultiplicity_eq_of_forall_trace_pow_eq_ge_two M₁ M₂ (fun k hk ↦ ?_) z hz
  have htr₁ : Matrix.trace (M₁ ^ k) =
      LinearMap.trace ℂ (Matrix (Fin (D₁ * D)) (Fin D) ℂ)
        ((Kraus.mixedMapLM (MPOTensor.actTensor T A) A) ^ k) := by
    rw [← map_pow (LinearMap.toMatrixAlgEquiv b₁), LinearMap.trace_eq_matrix_trace ℂ b₁]
    rfl
  have htr₂ : Matrix.trace (M₂ ^ k) =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) := by
    rw [← map_pow (LinearMap.toMatrixAlgEquiv b₂), LinearMap.trace_eq_matrix_trace ℂ b₂]
    rfl
  rw [htr₁, htr₂, MPSTensor.trace_mixedMapLM_rect_pow_eq_mpvOverlap]
  have htrA : LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) =
      MPTensor.mpvOverlap A A k := by
    simpa only [Kraus.mixedMapLM_self] using
      MPSTensor.trace_mixedMapLM_rect_pow_eq_mpvOverlap A A k
  rw [htrA]
  simp only [MPTensor.mpvOverlap]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← congrFun (MPOTensor.mpo_mulVec_mpv T A k) σ, congrFun (hfix k (by omega)) σ]

end TracePowCharpoly

section SimpleFixedPointContinuity

/-- For a finite-dimensional endomorphism `M` with algebraically simple eigenvalue one, any
nonzero right fixed vector `w` pairs nonvanishingly with any nonzero left fixed functional `φ`. -/
theorem simpleEigenvalue_one_pairing_ne_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (M : V →ₗ[ℂ] V) (hSimple : M.charpoly.rootMultiplicity 1 = 1)
    {w : V} (hw : w ≠ 0) (hMw : M w = w)
    {φ : V →ₗ[ℂ] ℂ} (hφ : φ ≠ 0) (hφM : φ.comp M = φ) :
    φ w ≠ 0 := by
  let T : V →ₗ[ℂ] V := LinearMap.id - M
  have hker : LinearMap.ker T = Submodule.span ℂ {w} := by
    have hle : Submodule.span ℂ {w} ≤ LinearMap.ker T := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change w - M w = 0
      rw [hMw, sub_self]
    have hker_le : LinearMap.ker T ≤ Module.End.maxGenEigenspace M 1 := by
      intro x hx
      have hMx : M x = x := (sub_eq_zero.mp (show x - M x = 0 from hx)).symm
      exact Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hMx))
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      exact (LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple M w hw hMw hSimple).symm ▸
        hker_le hx
    · have hfin := Submodule.finrank_mono hker_le
      rw [LinearMap.finrank_maxGenEigenspace_eq, hSimple] at hfin
      have hge := Submodule.finrank_mono hle
      rw [finrank_span_singleton hw] at hge ⊢
      omega
  have hrange_le : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change φ (x - M x) = 0
    rw [map_sub, show φ (M x) = φ x from DFunLike.congr_fun hφM x, sub_self]
  have hrange_eq : LinearMap.range T = LinearMap.ker φ := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    have hnullT := LinearMap.finrank_range_add_finrank_ker T
    have hnullφ := LinearMap.finrank_range_add_finrank_ker φ
    have hdimKerT : Module.finrank ℂ (LinearMap.ker T) = 1 := by
      rw [hker, finrank_span_singleton hw]
    have hrangeφ : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      have hne : LinearMap.range φ ≠ ⊥ := by
        intro hbot
        apply hφ
        ext x
        have hx : φ x ∈ LinearMap.range φ := ⟨x, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx
        exact hx
      have hpos : 0 < Module.finrank ℂ (LinearMap.range φ) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hle : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
        simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      omega
    omega
  intro hzero
  have hw_mem : w ∈ LinearMap.range T := by
    rw [hrange_eq, LinearMap.mem_ker]
    exact hzero
  obtain ⟨u, hu⟩ := hw_mem
  have hu_gen : u ∈ Module.End.maxGenEigenspace M 1 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    have hMu : M u - u = -w := by
      have hu' : u - M u = w := hu
      calc M u - u = -(u - M u) := by abel
        _ = -w := by rw [hu']
    simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      one_smul, hMu, map_neg, hMw, sub_self, neg_zero]
  rw [← LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple M w hw hMw hSimple] at hu_gen
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_gen
  have hTcu : T (c • w) = 0 := by
    change c • w - M (c • w) = 0
    rw [map_smul, hMw, sub_self]
  exact hw (hu.symm.trans hTcu)

/-- Along a convergent sequence of finite-dimensional operators whose limit has an algebraically
simple eigenvalue one with normalized dual pair `(w₀, φ₀)` (`φ₀ w₀ = 1`), any sequence of nonzero
fixed vectors `w n` eventually satisfies `φ₀ (w n) ≠ 0`, and its normalized multiples
`(φ₀ (w n))⁻¹ • w n` converge to `w₀`. -/
theorem tendsto_normalized_fixedPoint_of_simpleEigenvalue_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : ℕ → V →L[ℂ] V) (M₀ : V →L[ℂ] V) (hM : Tendsto M atTop (𝓝 M₀))
    (hSimple : (M₀ : V →ₗ[ℂ] V).charpoly.rootMultiplicity 1 = 1)
    {w₀ : V} (hM₀w₀ : M₀ w₀ = w₀)
    {φ₀ : V →L[ℂ] ℂ} (hφ₀M₀ : (φ₀ : V →ₗ[ℂ] ℂ).comp (M₀ : V →ₗ[ℂ] V) = (φ₀ : V →ₗ[ℂ] ℂ))
    (hpair : φ₀ w₀ = 1)
    (w : ℕ → V) (hw_ne : ∀ n, w n ≠ 0) (hw_fix : ∀ n, M n (w n) = w n) :
    (∀ᶠ n in atTop, φ₀ (w n) ≠ 0) ∧
      Tendsto (fun n ↦ (φ₀ (w n))⁻¹ • w n) atTop (𝓝 w₀) := by
  let P : V →L[ℂ] V := φ₀.smulRight w₀
  let S : (V →L[ℂ] V) → (V →L[ℂ] V) := fun L ↦ ContinuousLinearMap.id ℂ V - L + P
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hpair
    exact zero_ne_one hpair
  have hS_cont : Continuous S := (continuous_const.sub continuous_id).add continuous_const
  have hS₀_inj : Function.Injective (S M₀) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x - M₀ x + φ₀ x • w₀ = 0 := hx
    have hφx : φ₀ x = 0 := by
      have h1 := congrArg φ₀ hx'
      rw [map_add, map_sub, map_smul, map_zero, hpair, smul_eq_mul, mul_one,
        show φ₀ (M₀ x) = φ₀ x from DFunLike.congr_fun hφ₀M₀ x, sub_self, zero_add] at h1
      exact h1
    rw [hφx, zero_smul, add_zero, sub_eq_zero] at hx'
    have hMx : (M₀ : V →ₗ[ℂ] V) x = x := hx'.symm
    have hx_mem : x ∈ Module.End.maxGenEigenspace (M₀ : V →ₗ[ℂ] V) 1 :=
      Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using hMx))
    rw [← LinearMap.span_singleton_eq_maxGenEigenspace_one_of_simple
      (M₀ : V →ₗ[ℂ] V) w₀ hw₀_ne hM₀w₀ hSimple] at hx_mem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_mem
    rw [map_smul, hpair, smul_eq_mul, mul_one] at hφx
    rw [hφx, zero_smul]
  have hS₀_bij : Function.Bijective (S M₀ : V →ₗ[ℂ] V) :=
    ⟨hS₀_inj, LinearMap.injective_iff_surjective.mp hS₀_inj⟩
  let e₀ : V ≃L[ℂ] V := (LinearEquiv.ofBijective (S M₀ : V →ₗ[ℂ] V) hS₀_bij).toContinuousLinearEquiv
  let u₀ : (V →L[ℂ] V)ˣ :=
    ⟨e₀.toContinuousLinearMap, e₀.symm.toContinuousLinearMap,
      by ext x; exact e₀.apply_symm_apply x,
      by ext x; exact e₀.symm_apply_apply x⟩
  have hu₀_val : (u₀ : V →L[ℂ] V) = S M₀ := rfl
  have hS_tendsto : Tendsto (fun n ↦ S (M n)) atTop (𝓝 (S M₀)) :=
    hS_cont.continuousAt.tendsto.comp hM
  have hev_unit : ∀ᶠ n in atTop, IsUnit (S (M n)) :=
    (Units.isOpen.mem_nhds ⟨u₀, hu₀_val⟩) |> hS_tendsto.eventually
  have hS_apply_w : ∀ n, S (M n) (w n) = φ₀ (w n) • w₀ := fun n ↦ by
    change w n - M n (w n) + φ₀ (w n) • w₀ = φ₀ (w n) • w₀
    rw [hw_fix n, sub_self, zero_add]
  have hS₀_w₀ : S M₀ w₀ = w₀ := by
    change w₀ - M₀ w₀ + φ₀ w₀ • w₀ = w₀
    rw [hM₀w₀, sub_self, zero_add, hpair, one_smul]
  have hinv_tendsto : Tendsto (fun n ↦ Ring.inverse (S (M n))) atTop
      (𝓝 (Ring.inverse (S M₀))) := by
    have hc : ContinuousAt Ring.inverse (S M₀) := by
      rw [← hu₀_val]
      exact NormedRing.inverse_continuousAt u₀
    exact hc.tendsto.comp hS_tendsto
  have hev_ne : ∀ᶠ n in atTop, φ₀ (w n) ≠ 0 := by
    filter_upwards [hev_unit] with n hn hzero
    obtain ⟨u, hu⟩ := hn
    have hSw0 : (u : V →L[ℂ] V) (w n) = 0 := by
      rw [hu, hS_apply_w n, hzero, zero_smul]
    have hw0 : w n = 0 := by
      calc w n = ((u⁻¹ * u : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (w n) := by simp
        _ = ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u : V →L[ℂ] V) (w n)) := rfl
        _ = 0 := by rw [hSw0, map_zero]
    exact hw_ne n hw0
  refine ⟨hev_ne, ?_⟩
  have hinv_w₀ : Tendsto (fun n ↦ Ring.inverse (S (M n)) w₀) atTop
      (𝓝 (Ring.inverse (S M₀) w₀)) :=
    (ContinuousLinearMap.apply ℂ V w₀).continuous.continuousAt.tendsto.comp hinv_tendsto
  have hlim_eq : Ring.inverse (S M₀) w₀ = w₀ := by
    rw [← hu₀_val, Ring.inverse_unit]
    calc ((u₀⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) w₀
        = ((u₀⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u₀ : V →L[ℂ] V) w₀) := by rw [hu₀_val, hS₀_w₀]
      _ = ((u₀⁻¹ * u₀ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) w₀ := rfl
      _ = w₀ := by simp
  rw [hlim_eq] at hinv_w₀
  refine hinv_w₀.congr' ?_
  filter_upwards [hev_unit, hev_ne] with n hn hφn
  obtain ⟨u, hu⟩ := hn
  rw [← hu, Ring.inverse_unit]
  have h1 : (u : V →L[ℂ] V) ((φ₀ (w n))⁻¹ • w n) = w₀ := by
    rw [map_smul, hu, hS_apply_w n, smul_smul, inv_mul_cancel₀ hφn, one_smul]
  calc ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) w₀
      = ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u : V →L[ℂ] V) ((φ₀ (w n))⁻¹ • w n)) := by rw [h1]
    _ = ((u⁻¹ * u : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((φ₀ (w n))⁻¹ • w n) := rfl
    _ = (φ₀ (w n))⁻¹ • w n := by simp

end SimpleFixedPointContinuity

end TNLean.MPS.MixedTransferSpectrum
