/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.TwoWindowPolynomialMPOFamily
import QICLean.ManyBody.Entropy.Cut.RegionalRightContraction
import QICLean.ManyBody.Sites.OperatorSchmidtRank
import TNLean.MPS.AreaLaw.ChebyshevAGSP.SchmidtRank.WindowFrequencyRank
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import TNLean.MPS.AreaLaw.Spectral.TwoWindowPolynomialCutRank

/-!
# The exterior factors of the efficient Chebyshev projector

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Proposition `prop:Cheby-AGSP-eff`
(lines 1311–1333), write a polynomial `K` of the two-window Hamiltonian as `∑ A_i ⊗ B_i`, where the
`A_i` act on a middle interval `J` and the `B_i` on the other sites. The last sentence of the
proposition says that the `B_i` are matrix product operators as well if `H_L` and `H_R` are.

If the `A_i` are linearly independent, every `B_i` is the contraction of `K` with a linear
functional on the operators on `J`. Such a contraction does not increase the operator Schmidt rank
at a cut outside `J`, so the bond dimension of the `B_i` is bounded by the cut ranks of `K`.
-/

public section

open ManyBody (interval mem_interval)
open Matrix
open scoped Kronecker

noncomputable section

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- The contraction of an operator on the chain with a linear functional on the operators on `J`:
an operator on the complement of `J`. -/
private def exteriorContraction (J : Finset (Fin L)) (φ : Matrix (J → Fin q) (J → Fin q) ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ :=
  of fun x y ↦ φ (of fun σ τ ↦ X ((ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (σ, x))
    ((ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm (τ, y)))

/-- Contracting the operators on `J` does not increase the rank at a cut `C` disjoint from `J`. -/
private theorem operatorSchmidtRank_exteriorContraction_le {J C : Finset (Fin L)}
    (hJC : Disjoint J C) (φ : Matrix (J → Fin q) (J → Fin q) ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ : {v // v ∉ J} ↦ Fin q)
        (Finset.univ.filter fun v ↦ v.val ∈ C) (exteriorContraction J φ X)) ≤
      operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) C X) := by
  classical
  set C' : Finset {v // v ∉ J} := Finset.univ.filter fun v ↦ v.val ∈ C with hC'
  obtain ⟨U, V, hX⟩ := hasOperatorSchmidtDecomposition_operatorSchmidtRank
    (ManyBody.cutOperator (X := fun _ ↦ Fin q) C X)
  have hJ (c : C) : c.val ∉ J := fun h ↦ Finset.disjoint_left.mp hJC h c.property
  let f (α : C' → Fin q) : C → Fin q := fun c ↦ α ⟨⟨c, hJ c⟩, by simp [hC', c.property]⟩
  let g (σ : J → Fin q) (β : {v // v ∉ C'} → Fin q) : {v // v ∉ C} → Fin q := fun c ↦
    if h : c.val ∈ J then σ ⟨c, h⟩ else β ⟨⟨c, h⟩, by simpa [hC'] using c.property⟩
  have hsplit (σ : J → Fin q) (α : C' → Fin q) (β : {v // v ∉ C'} → Fin q) :
      (ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm
          (σ, (ManyBody.cutEquiv (fun _ : {v // v ∉ J} ↦ Fin q) C').symm (α, β)) =
        (ManyBody.cutEquiv (fun _ ↦ Fin q) C).symm (f α, g σ β) := by
    funext v
    by_cases hv : v ∈ J
    · have hvC : v ∉ C := Finset.disjoint_left.mp hJC hv
      rw [ManyBody.cutEquiv_symm_apply_mem _ _ hv, ManyBody.cutEquiv_symm_apply_not_mem _ _ hvC]
      simp [g, hv]
    · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]
      by_cases hvC : v ∈ C
      · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hvC,
          ManyBody.cutEquiv_symm_apply_mem _ _ (by simpa [hC'] using hvC)]
      · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hvC,
          ManyBody.cutEquiv_symm_apply_not_mem _ _ (by simpa [hC'] using hvC)]
        simp [g, hv]
  apply operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
  refine ⟨fun t ↦ (U t).submatrix f f,
    fun t ↦ of fun β β' ↦ φ (of fun σ τ ↦ V t (g σ β) (g τ β')), ?_⟩
  ext ⟨α, β⟩ ⟨α', β'⟩
  have hentry : (of fun σ τ ↦ X
      ((ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm
        (σ, (ManyBody.cutEquiv (fun _ : {v // v ∉ J} ↦ Fin q) C').symm (α, β)))
      ((ManyBody.cutEquiv (fun _ ↦ Fin q) J).symm
        (τ, (ManyBody.cutEquiv (fun _ : {v // v ∉ J} ↦ Fin q) C').symm (α', β'))) :
        Matrix (J → Fin q) (J → Fin q) ℂ) =
      ∑ t, U t (f α) (f α') • (of fun σ τ ↦ V t (g σ β) (g τ β') : Matrix _ _ ℂ) := by
    ext σ τ
    rw [of_apply, hsplit, hsplit]
    have h := congrFun (congrFun hX (f α, g σ β)) (f α', g τ β')
    simpa [Matrix.sum_apply] using h
  change φ _ = _
  rw [hentry, map_sum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ map_smul φ _ _

/-- The same bound for a cut `C` that contains `J`. -/
private theorem operatorSchmidtRank_exteriorContraction_le_of_subset {J C : Finset (Fin L)}
    (hJC : J ⊆ C) (φ : Matrix (J → Fin q) (J → Fin q) ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ : {v // v ∉ J} ↦ Fin q)
        (Finset.univ.filter fun v ↦ v.val ∈ C) (exteriorContraction J φ X)) ≤
      operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) C X) := by
  classical
  have h : (Finset.univ.filter fun v : {v // v ∉ J} ↦ v.val ∈ C)ᶜ =
      Finset.univ.filter fun v ↦ v.val ∈ Cᶜ := by
    ext v
    simp
  rw [← Entropy.operatorSchmidtRank_cutOperator_compl_eq,
    ← Entropy.operatorSchmidtRank_cutOperator_compl_eq C, h]
  exact operatorSchmidtRank_exteriorContraction_le
    (Finset.disjoint_left.mpr fun _ hv hv' ↦ Finset.mem_compl.mp hv' (hJC hv)) φ X

namespace TwoWindowCore

variable {ell a b B k χ : ℕ} {S : TwoWindowCore L q ell a b B}

/-- A polynomial family contains a linearly independent polynomial family. -/
private theorem IsPolynomialFamily.exists_linearIndependent {ι : Type*} [Fintype ι]
    {W : ι → Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
      (interval L (a + ell) (b + ell + 1) → Fin q) ℂ} (hW : S.IsPolynomialFamily k χ W) :
    ∃ (N : ℕ) (e : Fin N → ι), LinearIndependent ℂ (W ∘ e) ∧ S.IsPolynomialFamily k χ (W ∘ e) := by
  classical
  obtain ⟨κ, e, he, hspan, hli⟩ := exists_linearIndependent' ℂ W
  have : Finite κ := Finite.of_injective e he
  let : Fintype κ := Fintype.ofFinite κ
  have hfam : S.IsPolynomialFamily k χ (W ∘ e) := by
    refine ⟨(Fintype.card_le_of_injective e he).trans hW.card_le, fun r ↦ hW.isIntervalMPO (e r),
      fun PL PR hPL hPR P hP ↦ ?_⟩
    obtain ⟨M, hM⟩ := hW.isMiddleCombination PL PR hPL hPR P hP
    have hmem (i : ι) : W i ∈ Submodule.span ℂ (Set.range (W ∘ e)) :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem i)
    refine ⟨fun r ↦ ∑ i, c i r • M i, hM.trans ?_⟩
    ext x y
    simp only [submatrix_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← hc i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  let e' := (Fintype.equivFin κ).symm
  exact ⟨_, e ∘ e', hli.comp e' e'.injective, hfam.comp_equiv e'⟩

/-- The rank of a polynomial of the two-window Hamiltonian at a cut outside the middle interval. -/
private theorem operatorSchmidtRank_aeval_exterior_cut_le {B' c : ℕ} (hq : 1 ≤ q)
    {PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hPL : ManyBody.IsSupportedOn PL (interval L 0 (a + 1)))
    (hPR : ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L))
    (hL : IsOpenMPO L q B' PL) (hR : IsOpenMPO L q B' PR) (hcL : c < L)
    (hc : c ≤ a + ell ∨ b + ell + 1 ≤ c) (P : Polynomial ℂ) (hP : P.natDegree ≤ k) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 c)
        (Polynomial.aeval (∑ t, S.family PL PR t) P)) ≤
      q ^ (2 * ell) * (B' + 2) ^ (k + 1) := by
  have h₁ := S.windows_le
  have h₂ := S.right_le
  have h₃ := S.one_le
  have hF : IsTwoWindowFamily a b (S.family PL PR) :=
    ⟨fun r ↦ ManyBody.mem_supportedOperators_iff.mpr (S.left_supported r),
      fun r ↦ ManyBody.mem_supportedOperators_iff.mpr (S.right_supported r),
      ManyBody.mem_supportedOperators_iff.mpr hPL,
      ManyBody.place_mem_supportedOperators (X := fun _ ↦ Fin q) _,
      ManyBody.mem_supportedOperators_iff.mpr hPR⟩
  -- The cut `i` is the nearest one that no window term crosses.
  obtain ⟨i, hi, hdist⟩ : ∃ i, (i ≤ a ∧ i ≤ c ∨ b + 2 * ell + 1 ≤ i ∧ c ≤ i ∧ i ≤ L ∨
      b + 2 * ell + 1 ≤ i ∧ i = c) ∧ Nat.dist i c ≤ ell := by
    unfold Nat.dist
    rcases hc with hc | hc
    · exact ⟨min a c, by omega, by omega⟩
    · exact ⟨max (b + 2 * ell + 1) c, by omega, by omega⟩
  have hrank : operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i)
      (Polynomial.aeval (∑ t, S.family PL PR t) P)) ≤ (B' + 2) ^ (k + 1) := by
    by_cases h0 : i = 0
    · subst h0
      have hempty : interval L 0 0 = ∅ := by ext v; simp
      rw [hempty, operatorSchmidtRank_eq_rank_realignment]
      exact ((rank_le_card_height _).trans_eq (by simp)).trans (Nat.one_le_pow _ _ (by omega))
    by_cases hL' : L ≤ i
    · have huniv : interval L 0 i = Finset.univ := by
        ext v
        simp only [mem_interval, Finset.mem_univ, iff_true, Nat.zero_le, true_and]
        exact v.isLt.trans_le hL'
      rw [huniv, operatorSchmidtRank_eq_rank_realignment]
      exact ((rank_le_card_width _).trans_eq (by simp)).trans (Nat.one_le_pow _ _ (by omega))
    have hcut {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (hX : IsOpenMPO L q B' X) :=
      (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le X).mp hX i (by omega)
        (by omega)
    refine operatorSchmidtRank_aeval_two_window_bulk_cut_le hF (by omega) ?_ k P hP
    rcases hi with hi | hi | hi
    · exact .inl ⟨hi.1, hcut hL⟩
    · exact .inr (.inr ⟨hi.1, hcut hR⟩)
    · exact .inr (.inr ⟨hi.1, hcut hR⟩)
  exact (operatorSchmidtRank_cutOperator_le_pow_dist_mul hq _ i c).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right hq (by omega)) hrank)

end TwoWindowCore

/-- **The exterior factors are matrix product operators** (ALVV, arXiv:1602.08828v2,
Proposition `prop:Cheby-AGSP-eff`, line 1319). With `D = (q k) ^ (18 ℓ + 2 ⌊k / ℓ⌋)` there
are at most `D ^ 2` operators `W r` on the middle interval, of bond dimension at most
`(B + 2) ^ k`, such that for all exterior operators
`H_L`, `H_R` of bond dimension at most `B'` and every polynomial `P` of degree at most `k` one has
`P(H) = ∑ r, M r ⊗ W r`, and the `M r` have bond dimension at most `q ^ (2 ℓ) (B' + 2) ^ (k + 1)`
in the increasing order `e` of the sites outside the interval. -/
theorem exists_common_physical_aeval_mpo_family_exterior {ell a b B B' k : ℕ}
    (S : TwoWindowCore L q ell a b B) (hq : 2 ≤ q) (hk : 1 ≤ k) {m : ℕ}
    (e : Fin m ≃o {v // v ∉ interval L (a + ell) (b + ell + 1)}) :
    ∃ (N : ℕ) (W : Fin N → Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
      (interval L (a + ell) (b + ell + 1) → Fin q) ℂ),
      S.IsPolynomialFamily k ((B + 2) ^ k) W ∧
      ∀ PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        IsOpenMPO L q B' PL → IsOpenMPO L q B' PR →
        ∀ P : Polynomial ℂ, P.natDegree ≤ k →
          ∃ M : Fin N → Matrix ({v // v ∉ interval L (a + ell) (b + ell + 1)} → Fin q)
              ({v // v ∉ interval L (a + ell) (b + ell + 1)} → Fin q) ℂ,
            Polynomial.aeval (∑ t, S.family PL PR t) P = (∑ r, M r ⊗ₖ W r).submatrix
              ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) _).trans (Equiv.prodComm _ _))
              ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) _).trans (Equiv.prodComm _ _)) ∧
            ∀ r, IsOpenMPO m q (q ^ (2 * ell) * (B' + 2) ^ (k + 1))
              ((M r).submatrix (fun σ v ↦ σ (e.symm v)) fun σ v ↦ σ (e.symm v)) := by
  classical
  obtain ⟨_, W₀, hW₀⟩ := exists_common_physical_aeval_mpo_family_fin S hq hk
  obtain ⟨N, e₀, hli, hW⟩ := hW₀.exists_linearIndependent
  refine ⟨N, W₀ ∘ e₀, hW, fun PL PR hPL hPR hL hR P hP ↦ ?_⟩
  obtain ⟨M, hM⟩ := hW.isMiddleCombination PL PR hPL hPR P hP
  refine ⟨M, hM, fun r ↦ ?_⟩
  -- `M r` is the contraction with the functional dual to `W r`.
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
      (interval L (a + ell) (b + ell + 1) → Fin q) ℂ →ₗ[ℂ] ℂ,
      ∀ s, φ ((W₀ ∘ e₀) s) = if s = r then 1 else 0 := by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (FunLike.evalLinearMap ℂ (Fin N →₀ ℂ) r ∘ₗ hli.repr)
    refine ⟨φ, fun s ↦ ?_⟩
    have h := LinearMap.congr_fun hφ ⟨_, Submodule.subset_span ⟨s, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    refine h.trans ?_
    change hli.repr _ r = _
    rw [hli.repr_eq_single s _ rfl, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hMr : M r = exteriorContraction _ φ (Polynomial.aeval (∑ t, S.family PL PR t) P) := by
    ext x y
    have hblock : (of fun σ τ ↦ Polynomial.aeval (∑ t, S.family PL PR t) P
        ((ManyBody.cutEquiv (fun _ ↦ Fin q) _).symm (σ, x))
        ((ManyBody.cutEquiv (fun _ ↦ Fin q) _).symm (τ, y))) =
        ∑ s, M s x y • (W₀ ∘ e₀) s := by
      ext σ τ
      rw [of_apply, hM]
      simp [Matrix.sum_apply]
    change _ = φ _
    rw [hblock, map_sum]
    simp only [map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hsub : (M r).submatrix (fun σ v ↦ σ (e.symm v)) (fun σ v ↦ σ (e.symm v)) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) e.symm.toEquiv.toEmbedding (M r) := by
    ext σ τ
    rw [ManyBody.placeAlong_apply, ite_eq_left fun j hj ↦ (hj (e j) (by simp)).elim]
    rfl
  refine (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le _).mpr fun j hj0 hjm ↦ ?_
  let v := e ⟨j - 1, by omega⟩
  have hv : v < e ⟨j, hjm⟩ := e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
  have hvL : v.val.val + 1 < L := (Nat.succ_le_of_lt hv).trans_lt (e ⟨j, hjm⟩).val.isLt
  have hvJ : v.val.val < a + ell ∨ b + ell + 1 ≤ v.val.val := by
    have := v.property
    rw [mem_interval] at this
    omega
  rw [hsub]
  refine (MPOTensor.operatorSchmidtRank_cutOperator_placeAlong_le e.symm.toEquiv.toEmbedding
    (Finset.univ.filter fun u ↦ u.val ∈ interval L 0 (v.val.val + 1)) _ (fun u ↦ ?_) _).trans ?_
  · have h : u ≤ v ↔ e.symm u ≤ ⟨j - 1, by omega⟩ := (e.symm_apply_le).symm
    simp only [mem_interval, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    change (e.symm u).val < j ↔ _
    rw [Nat.lt_succ_iff]
    change _ ↔ u ≤ v
    rw [h, Fin.le_def]
    dsimp only
    omega
  · rw [hMr]
    refine le_trans ?_ (S.operatorSchmidtRank_aeval_exterior_cut_le (by omega) hPL hPR hL hR
      hvL (by omega) P hP)
    rcases hvJ with hvJ | hvJ
    · refine operatorSchmidtRank_exteriorContraction_le (Finset.disjoint_left.mpr fun u hu hu' ↦ ?_)
        φ _
      rw [mem_interval] at hu hu'
      omega
    · refine operatorSchmidtRank_exteriorContraction_le_of_subset (fun u hu ↦ ?_) φ _
      rw [mem_interval] at hu ⊢
      omega

end TNLean.MPS.AreaLaw
