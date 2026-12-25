/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.TwoWindowPolynomialMPOFamily
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.ManyBody.Sites.SupportedDecomposition
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import TNLean.MPS.Tensor.OpenMPS.OpenMPSProduct

/-!
# Sharp bond-one middle family for ALVV Proposition 5.7

This module establishes the positive side (`B = 1`) of the sharp `B = 1` versus `B ≥ 2`
dichotomy for the middle-factor bond bound of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); see `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.

When the core operator `Mcore` on `K = [a + 2 * ell, b + 1)` has open-boundary matrix product
bond dimension `1`, it factors as a scalar multiple of a single-site product operator. Every
exterior bulk term and every two-local window term is supported outside the strict interior
`Z = [a + 2 * ell + 1, b)`, so the full Hamiltonian takes the bipartite form
`H_ext ⊗ 1_Z + H_mid ⊗ P_Z` across `Zᶜ | Z` with `P_Z` a single-site product operator. Any
polynomial of degree at most `k` therefore expands as a sum of at most `k + 1` tensor products
`Y_r ⊗ P_Z ^ r`. Expanding each `Y_r` in matrix units on the collar `J \ Z` yields a common
middle family on `J = [a + ell, b + ell + 1)` of size `(k + 1) * q ^ (2 * |J \ Z|) ≤ D ^ 2`
whose members are single-site product operators, hence have exact open-boundary MPO bond
dimension `1 = 1 ^ k` without the `+ 2` additive term.

## Main definitions

* `TNLean.MPS.AreaLaw.singleSiteProductOp`: the tensor product of a family of single-site
  operators on a finite site set.

## Main results

* `TNLean.MPS.AreaLaw.exists_singleSiteProductOp_of_isOpenMPS_one`: every bond-one open-boundary
  MPO factors as a scalar multiple of a single-site product operator.
* `TNLean.MPS.AreaLaw.isOpenMPS_one_singleSiteProductOp`: every single-site product operator has
  open-boundary MPO bond dimension `1`.
* `TNLean.MPS.AreaLaw.exists_common_physical_aeval_mpo_family_fin_bond_one`: under the hypotheses
  of `exists_common_physical_aeval_mpo_family_fin` with `B = 1`, the common middle family achieves
  exact open-boundary bond dimension `1` and size at most `D ^ 2`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Single-site product operators and bond-one characterization -/

/-- The tensor product of single-site operators `O v` across a finite set of sites `V`. -/
def singleSiteProductOp {V : Type*} [Fintype V] {q : ℕ}
    (O : V → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (V → Fin q) (V → Fin q) ℂ :=
  fun σ τ ↦ ∏ v : V, O v (σ v) (τ v)

/-- The single-site product of identity matrices is the identity matrix. -/
theorem singleSiteProductOp_one {V : Type*} [Fintype V] {q : ℕ} :
    singleSiteProductOp (fun _ : V ↦ (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  classical
  ext σ τ
  simp only [singleSiteProductOp, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ : ∃ v : V, σ v ≠ τ v := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-- Single-site product operators multiply site-by-site. -/
theorem singleSiteProductOp_mul {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (O₁ O₂ : V → Matrix (Fin q) (Fin q) ℂ) :
    singleSiteProductOp O₁ * singleSiteProductOp O₂ =
      singleSiteProductOp (fun v ↦ O₁ v * O₂ v) := by
  ext σ τ
  simp only [Matrix.mul_apply, singleSiteProductOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Powers of a single-site product operator act site-by-site. -/
theorem singleSiteProductOp_pow {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (O : V → Matrix (Fin q) (Fin q) ℂ) (r : ℕ) :
    singleSiteProductOp O ^ r = singleSiteProductOp (fun v ↦ O v ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero] using singleSiteProductOp_one.symm
  | succ r ih =>
    rw [pow_succ, ih, singleSiteProductOp_mul]
    simp only [pow_succ]

/-- Every open-boundary matrix product operator of bond dimension `1` factors as a scalar multiple
of a single-site product operator. Supporting the `B = 1` case of ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333. -/
theorem exists_singleSiteProductOp_of_isOpenMPS_one {N q : ℕ}
    (M : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (hM : IsOpenMPS N (q * q) 1 (fun w ↦ M
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    ∃ (c : ℂ) (O : Fin N → Matrix (Fin q) (Fin q) ℂ), M = c • singleSiteProductOp O := by
  obtain ⟨c, O, h⟩ := IsOpenMPS.exists_operator_entries_eq_mul_prod hM
  exact ⟨c, O, Matrix.ext h⟩

/-- Every single-site product operator on `Fin N` has open-boundary matrix product bond dimension
`1`. Supporting the `B = 1` case of ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem isOpenMPS_one_singleSiteProductOp {N q : ℕ}
    (O : Fin N → Matrix (Fin q) (Fin q) ℂ) :
    IsOpenMPS N (q * q) 1 (fun w ↦ singleSiteProductOp O
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) :=
  isOpenMPS_one_iff_exists_eq_mul_prod.mpr ⟨1, fun v s ↦
    O v (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2, fun _ ↦ (one_mul _).symm⟩

/-- Every single-site product operator on a set of sites enumerated by `Fin N` has open-boundary
matrix product bond dimension `1`. -/
private theorem isOpenMPS_one_singleSiteProductOp_equiv {N q : ℕ} {V : Type*} [Fintype V]
    (e : Fin N ≃ V) (O : V → Matrix (Fin q) (Fin q) ℂ) :
    IsOpenMPS N (q * q) 1 (fun w ↦ singleSiteProductOp O
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (e.symm v))).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (e.symm v))).2)) := by
  convert isOpenMPS_one_singleSiteProductOp fun u ↦ O (e u) using 2 with w
  exact (Fintype.prod_equiv e _ _ fun u ↦ by simp).symm

/-! ## Polynomial expansion of `1 ⊗ A + C ⊗ B` -/

/-- A polynomial of degree at most `k` in `1 ⊗ A + C ⊗ B` is a combination of the powers
`C ^ r`, `r ≤ k`: evaluate at `X = C ⊗ 1` the same polynomial in `A + B X`, whose coefficients
commute with `C ⊗ 1`. -/
private theorem aeval_one_kronecker_add_kronecker {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A B : Matrix α α ℂ) (C : Matrix β β ℂ) {k : ℕ}
    (P : Polynomial ℂ) (hP : P.natDegree ≤ k) :
    ∃ Y : Fin (k + 1) → Matrix α α ℂ,
      Polynomial.aeval ((1 : Matrix β β ℂ) ⊗ₖ A + C ⊗ₖ B) P =
        ∑ r : Fin (k + 1), (C ^ r.val) ⊗ₖ Y r := by
  let f := (Matrix.rightKroneckerEmbed (m := β) (n := α)).toRingHom
  let x := Matrix.leftKroneckerEmbed (n := α) C
  let φ := Polynomial.eval₂RingHom' f x fun Y ↦
    (Matrix.kronecker_one_mul_one_kronecker_comm C Y).symm
  let Q : Polynomial (Matrix α α ℂ) := Polynomial.C A + Polynomial.C B * Polynomial.X
  let R := Polynomial.aeval Q P
  have hQ : φ Q = (1 : Matrix β β ℂ) ⊗ₖ A + C ⊗ₖ B := by
    simp [φ, Q, f, x, ← Matrix.mul_kronecker_mul]
  have hR : R.natDegree < k + 1 := by
    refine Nat.lt_succ_of_le ?_
    rw [show R = _ from Polynomial.aeval_eq_sum_range (S := Polynomial (Matrix α α ℂ)) Q]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_pow_le_of_le i
        (?_ : Q.natDegree ≤ 1)).trans ?_)
    · exact Polynomial.natDegree_add_le_of_degree_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    · have := Finset.mem_range.mp hi
      omega
  have hφ : φ R = Polynomial.aeval (φ Q) P := by
    refine (Polynomial.hom_eval₂ P (algebraMap ℂ _) φ Q).trans ?_
    refine congrArg (fun g ↦ Polynomial.eval₂ g (φ Q) P) (RingHom.ext fun c ↦ ?_)
    exact (Polynomial.eval₂_C f x).trans
      (AlgHomClass.commutes (Matrix.rightKroneckerEmbed (m := β) (n := α)) c)
  refine ⟨fun r ↦ R.coeff r, ?_⟩
  rw [← hQ, ← hφ]
  refine (Polynomial.eval₂_eq_sum_range' f hR x).trans ((Finset.sum_range _).trans
    (Finset.sum_congr rfl fun r _ ↦ ?_))
  rw [← map_pow]
  simp [f, ← Matrix.mul_kronecker_mul]

/-! ## Common bond-one middle family on the prescribed interval -/

private theorem card_collar_sdiff_strict_core_le {L a b ell : ℕ}
    (hell : 1 ≤ ell) :
    (interval L (a + ell) (b + ell + 1) \ interval L (a + 2 * ell + 1) b).card ≤
      2 * ell + 2 := by
  have hsub :
      interval L (a + ell) (b + ell + 1) \ interval L (a + 2 * ell + 1) b ⊆
        interval L (a + ell) (a + 2 * ell + 1) ∪ interval L b (b + ell + 1) := by
    intro v hv
    rw [Finset.mem_sdiff, mem_interval, mem_interval] at hv
    rw [Finset.mem_union, mem_interval, mem_interval]
    omega
  have h1 := ManyBody.card_interval_le (L := L) (a + ell) (a + 2 * ell + 1)
  have h2 := ManyBody.card_interval_le (L := L) b (b + ell + 1)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

private theorem bond_one_family_card_le_square {q ell k : ℕ}
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (k + 1) * q ^ (4 * ell + 4) ≤ ((q * k) ^ (18 * ell + 2 * (k / ell))) ^ 2 := by
  have hqk : 2 ≤ q * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul hq hk
  have hk1 : k + 1 ≤ q * k := by
    calc
      k + 1 ≤ 2 * k := by omega
      _ ≤ q * k := Nat.mul_le_mul_right k hq
  have hqle : q ≤ q * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hk
  calc
    (k + 1) * q ^ (4 * ell + 4)
        ≤ (q * k) ^ 1 * (q * k) ^ (4 * ell + 4) := by
          rw [pow_one]
          exact Nat.mul_le_mul hk1 (Nat.pow_le_pow_left hqle _)
    _ = (q * k) ^ (4 * ell + 5) := by
          rw [← pow_add]
          congr 1
          omega
    _ ≤ (q * k) ^ ((18 * ell + 2 * (k / ell)) * 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((q * k) ^ (18 * ell + 2 * (k / ell))) ^ 2 := by
          rw [pow_mul]

/-- Placing a scalar multiple of a single-site product operator on a set of sites gives the product
operator with identity factors at the other sites. -/
private theorem place_placeAlong_smul_singleSiteProductOp {L m q : ℕ} {S : Finset (Fin L)}
    (e : Fin m ≃ S) (c : ℂ) (O : Fin m → Matrix (Fin q) (Fin q) ℂ) :
    ManyBody.place (X := fun _ ↦ Fin q) S
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) e.toEmbedding (c • singleSiteProductOp O)) =
      c • singleSiteProductOp fun v ↦ if hv : v ∈ S then O (e.symm ⟨v, hv⟩) else 1 := by
  rw [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong]
  refine Matrix.ext fun (σ τ : Fin L → Fin q) ↦ ?_
  have hprod : ∏ v, (if hv : v ∈ S then O (e.symm ⟨v, hv⟩) else 1) (σ v) (τ v) =
      (∏ u, O u (σ (e u)) (τ (e u))) * ∏ v ∈ Sᶜ, if σ v = τ v then 1 else 0 := by
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S]
    refine congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun u ↦ by simp).symm ?_
    exact Finset.prod_congr rfl fun v hv ↦ by
      rw [dite_eq_right (Finset.mem_compl.mp hv), Matrix.one_apply]
  refine (ManyBody.placeAlong_apply (X := fun _ ↦ Fin q) _ _ σ τ).trans
    (Eq.trans ?_ (congrArg (c * ·) hprod).symm)
  by_cases h : ∀ v ∉ S, σ v = τ v
  · refine (ite_eq_left fun v hv ↦ h v fun hvS ↦ hv (e.symm ⟨v, hvS⟩) (by simp)).trans ?_
    rw [Finset.prod_eq_one fun v hv ↦ ite_eq_left (h v (Finset.mem_compl.mp hv)), mul_one]
    rfl
  · push Not at h
    obtain ⟨v, hvS, hne⟩ := h
    refine (ite_eq_right fun h ↦ hne (h v fun u hu ↦ hvS (hu ▸ (e u).property))).trans ?_
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hvS) (ite_eq_right hne), mul_zero, mul_zero]

/-- A single-site product operator factors across the cut between `Z` and its complement. -/
private theorem cutOperator_smul_singleSiteProductOp {L q : ℕ} (c : ℂ)
    (O : Fin L → Matrix (Fin q) (Fin q) ℂ) (Z : Finset (Fin L)) :
    ManyBody.cutOperator (X := fun _ ↦ Fin q) Z (c • singleSiteProductOp O) =
      (singleSiteProductOp fun v : Z ↦ O v.val) ⊗ₖ
        (c • singleSiteProductOp fun v : {v : Fin L // v ∉ Z} ↦ O v.val) := by
  ext ⟨σZ, σL⟩ ⟨τZ, τL⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, singleSiteProductOp]
  rw [mul_left_comm, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Z)]
  congr 2
  · exact Finset.prod_congr (by ext; simp) fun v _ ↦ by simp [ManyBody.cutEquiv, v.property]
  · exact Finset.prod_congr (by ext; simp) fun v _ ↦ by simp [ManyBody.cutEquiv, v.property]

/-- The product operator on `J` with factors `O v` at the sites of `Z` and matrix units at the
collar sites `J \ Z`. -/
private def collarOp {L q : ℕ} (J Z : Finset (Fin L)) (O : Fin L → Matrix (Fin q) (Fin q) ℂ)
    (η θ : ↥(J \ Z) → Fin q) : Matrix (J → Fin q) (J → Fin q) ℂ :=
  singleSiteProductOp fun v : J ↦
    if hv : v.val ∈ Z then O v.val
    else Matrix.single (η ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩)
      (θ ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩) (1 : ℂ)

private theorem collarOp_apply {L q : ℕ} {J Z : Finset (Fin L)} (hZJ : Z ⊆ J)
    (O : Fin L → Matrix (Fin q) (Fin q) ℂ) (η θ : ↥(J \ Z) → Fin q) (σ τ : Fin L → Fin q) :
    collarOp J Z O η θ (fun v ↦ σ v.val) (fun v ↦ τ v.val) =
      (if η = (fun v ↦ σ v.val) ∧ θ = (fun v ↦ τ v.val) then 1 else 0) *
        ∏ v : Z, O v.val (σ v.val) (τ v.val) := by
  simp only [collarOp, singleSiteProductOp]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : J ↦ v.val ∈ Z), mul_comm]
  congr 1
  · by_cases hmatch : η = (fun v ↦ σ v.val) ∧ θ = (fun v ↦ τ v.val)
    · obtain ⟨rfl, rfl⟩ := hmatch
      rw [ite_eq_left ⟨rfl, rfl⟩]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      simp [v.property]
    · rw [ite_eq_right hmatch]
      have hex : ∃ v : ↥(J \ Z), ¬(η v = σ v.val ∧ θ v = τ v.val) := by
        by_contra hall
        push Not at hall
        exact hmatch ⟨funext fun v ↦ (hall v).1, funext fun v ↦ (hall v).2⟩
      obtain ⟨v, hv⟩ := hex
      have hvJ : v.val ∈ J := (Finset.mem_sdiff.mp v.property).1
      have hvZ : v.val ∉ Z := (Finset.mem_sdiff.mp v.property).2
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨⟨v.val, hvJ⟩, hvZ⟩) ?_
      simp [hvZ, hv]
  · let eJZ : {v : J // v.val ∈ Z} ≃ ↥Z :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩
        invFun := fun z ↦ ⟨⟨z.val, hZJ z.property⟩, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Fintype.prod_equiv eJZ _ _ fun v ↦ ?_
    simp [v.property, eJZ]

/-- **Positive side (`B = 1`) of the sharp dichotomy for ALVV Proposition 5.7:** under the exact
hypotheses of `exists_common_physical_aeval_mpo_family_fin` with `B = 1`, there exists a common
middle family of size `N ≤ D ^ 2` (in fact `N ≤ (k + 1) * q ^ (4 * ell + 4)`) whose members all
have exact open-boundary matrix product bond dimension `1 = 1 ^ k` (without the `+ 2` additive
term from the two windows), representing `Polynomial.aeval (∑ a, F a) P` for every supported
exterior pair `(PL, PR)` and every polynomial `P` of degree at most `k`.

Source: ALVV, arXiv:1602.08828v2, Proposition 5.7 (`prop:Cheby-AGSP-eff`), lines 1311–1333;
documented in `docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`. -/
theorem exists_common_physical_aeval_mpo_family_fin_bond_one {L q ell a b k : ℕ}
    (S : TwoWindowCore L q ell a b 1) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∃ (N : ℕ) (W : Fin N → Matrix (interval L (a + ell) (b + ell + 1) → Fin q)
      (interval L (a + ell) (b + ell + 1) → Fin q) ℂ), S.IsPolynomialFamily k 1 W := by
  classical
  obtain ⟨WL, WR, Mcore, hleft, hright, hab, hb, hell, hMcore⟩ := S
  let β := fun _ : Fin L ↦ Fin q
  let Ksites := interval L (a + 2 * ell) (b + 1)
  let eK := intervalShiftOrderIso
    (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
  let Mphys := ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore
  let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites Mphys
  let J := interval L (a + ell) (b + ell + 1)
  let eJ := intervalShiftOrderIso
    (show a + ell ≤ b + ell + 1 by omega)
    (show b + ell + 1 ≤ L by omega)
  let Z := interval L (a + 2 * ell + 1) b
  let D := (q * k) ^ (18 * ell + 2 * (k / ell))
  have hZJ : Z ⊆ J := fun v hv ↦ by
    rw [mem_interval] at hv ⊢; omega
  obtain ⟨c₀, Ocore, hMcore_eq⟩ := exists_singleSiteProductOp_of_isOpenMPS_one Mcore hMcore
  let Ofull : Fin L → Matrix (Fin q) (Fin q) ℂ := fun v ↦
    if hv : v ∈ Ksites then Ocore (eK.symm ⟨v, hv⟩) else 1
  have hPmid_eq : Pmid = c₀ • singleSiteProductOp Ofull := by
    simp only [Pmid, Mphys, hMcore_eq]
    exact place_placeAlong_smul_singleSiteProductOp eK.toEquiv c₀ Ocore
  let Collar : Finset (Fin L) := J \ Z
  let I := Fin (k + 1) × (↥Collar → Fin q) × (↥Collar → Fin q)
  let Widx : I → Matrix (J → Fin q) (J → Fin q) ℂ := fun ⟨r, η, θ⟩ ↦
    collarOp J Z (fun v ↦ Ofull v ^ r.val) η θ
  have hcardI : Fintype.card I ≤ D ^ 2 := by
    have hcardI : Fintype.card I = (k + 1) * q ^ (2 * Collar.card) := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]
      rw [two_mul, pow_add]
    rw [hcardI]
    have hcol : 2 * Collar.card ≤ 4 * ell + 4 := by
      have h : Collar.card ≤ 2 * ell + 2 := card_collar_sdiff_strict_core_le hell
      omega
    exact (Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_right (by omega) hcol)).trans
      (bond_one_family_card_le_square hell hq hk)
  suffices h : TwoWindowCore.IsPolynomialFamily
      ⟨WL, WR, Mcore, hleft, hright, hab, hb, hell, hMcore⟩ k 1 Widx from
    ⟨_, _, h.comp_equiv (Fintype.equivFin I).symm⟩
  refine ⟨hcardI, fun i ↦ isOpenMPS_one_singleSiteProductOp_equiv eJ.toEquiv _,
    fun PL PR hPL hPR P hP ↦ ?_⟩
  let F := Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
  let eZ := ManyBody.cutEquiv β Z
  let Hext : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
    PL + PR + (∑ r : Fin (2 * ell), WL r) + (∑ r : Fin (2 * ell), WR r)
  have hsumF : ∑ t, F t = Hext + Pmid := by
    simp only [F, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Hext]
    abel
  have hHext_supp : ManyBody.IsSupportedOn Hext Zᶜ := by
    change Hext ∈ ManyBody.supportedOperators β Zᶜ
    have hPL' : PL ∈ ManyBody.supportedOperators β Zᶜ :=
      hPL.mono fun v hv ↦ by
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    have hPR' : PR ∈ ManyBody.supportedOperators β Zᶜ :=
      hPR.mono fun v hv ↦ by
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    have hWL' : (∑ r : Fin (2 * ell), WL r) ∈ ManyBody.supportedOperators β Zᶜ :=
      sum_mem fun r _ ↦ (hleft r).mono fun v hv ↦ by
        have hr := r.isLt
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    have hWR' : (∑ r : Fin (2 * ell), WR r) ∈ ManyBody.supportedOperators β Zᶜ :=
      sum_mem fun r _ ↦ (hright r).mono fun v hv ↦ by
        rw [Finset.mem_compl, mem_interval]; rw [mem_interval] at hv; omega
    exact add_mem (add_mem (add_mem hPL' hPR') hWL') hWR'
  let Aext : Matrix ({v : Fin L // v ∉ Z} → Fin q) ({v : Fin L // v ∉ Z} → Fin q) ℂ := fun y y' ↦
    ManyBody.cutOperator (X := β) Z Hext (fun _ ↦ ⟨0, by omega⟩, y) (fun _ ↦ ⟨0, by omega⟩, y')
  let Bmid : Matrix ({v : Fin L // v ∉ Z} → Fin q) ({v : Fin L // v ∉ Z} → Fin q) ℂ :=
    c₀ • singleSiteProductOp (fun v : {v : Fin L // v ∉ Z} ↦ Ofull v.val)
  let PZ : Matrix (Z → Fin q) (Z → Fin q) ℂ :=
    singleSiteProductOp (fun v : Z ↦ Ofull v.val)
  let φ := Matrix.reindexAlgEquiv ℂ ℂ eZ
  have hH_cut : φ (∑ t, F t) = (1 : Matrix (Z → Fin q) (Z → Fin q) ℂ) ⊗ₖ Aext + PZ ⊗ₖ Bmid := by
    rw [hsumF, map_add, hPmid_eq]
    exact congrArg₂ (· + ·)
      (hHext_supp.cutOperator_eq_one_kronecker disjoint_compl_left fun _ ↦ ⟨0, by omega⟩)
      (cutOperator_smul_singleSiteProductOp c₀ Ofull Z)
  obtain ⟨Y, hY⟩ := aeval_one_kronecker_add_kronecker Aext Bmid PZ P hP
  have haeval_cut : φ (Polynomial.aeval (∑ t, F t) P) =
      ∑ r : Fin (k + 1), (PZ ^ r.val) ⊗ₖ Y r := by
    rw [← Polynomial.aeval_algHom_apply φ, hH_cut, hY]
  let glueZc : ({v : Fin L // v ∉ J} → Fin q) → (↥Collar → Fin q) →
      ({v : Fin L // v ∉ Z} → Fin q) := fun σOut η v ↦
    if hv : v.val ∈ J then η ⟨v.val, Finset.mem_sdiff.mpr ⟨hv, v.property⟩⟩
    else σOut ⟨v.val, hv⟩
  let Midx : I → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ :=
    fun ⟨r, η, θ⟩ σOut τOut ↦ Y r (glueZc σOut η) (glueZc τOut θ)
  refine ⟨Midx, ?_⟩
  ext σ τ
  have hLHS : Polynomial.aeval (∑ t, F t) P σ τ =
      ∑ r : Fin (k + 1), Y r (fun v ↦ σ v.val) (fun v ↦ τ v.val) *
        ∏ v : Z, (Ofull v.val ^ r.val) (σ v.val) (τ v.val) := by
    have hent := congrFun (congrFun haeval_cut (eZ σ)) (eZ τ)
    have h1 : φ (Polynomial.aeval (∑ t, F t) P) (eZ σ) (eZ τ) =
        Polynomial.aeval (∑ t, F t) P σ τ := by
      simp [φ]
    rw [← h1, hent]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, PZ, singleSiteProductOp_pow,
      singleSiteProductOp, mul_comm (Y _ _ _)]
    rfl
  rw [hLHS, Matrix.submatrix_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let η₀ : ↥Collar → Fin q := fun v ↦ σ v.val
  let θ₀ : ↥Collar → Fin q := fun v ↦ τ v.val
  have hWsplit (η θ : ↥Collar → Fin q) :
      Widx (r, η, θ) (fun v : J ↦ σ v.val) (fun v : J ↦ τ v.val) =
        (if η = η₀ ∧ θ = θ₀ then 1 else 0) *
          ∏ v : Z, (Ofull v.val ^ r.val) (σ v.val) (τ v.val) :=
    collarOp_apply hZJ (fun v ↦ Ofull v ^ r.val) η θ σ τ
  have hglueσ :
      glueZc (fun v : {v : Fin L // v ∉ J} ↦ σ v.val) η₀ = fun v ↦ σ v.val := by
    funext v
    by_cases hv : v.val ∈ J <;> simp [glueZc, hv, η₀]
  have hglueτ :
      glueZc (fun v : {v : Fin L // v ∉ J} ↦ τ v.val) θ₀ = fun v ↦ τ v.val := by
    funext v
    by_cases hv : v.val ∈ J <;> simp [glueZc, hv, θ₀]
  refine Eq.symm ((Finset.sum_eq_single (η₀, θ₀) (fun p _ hp ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ _) h).trans ?_)
  · refine (congrArg (Midx (r, p) _ _ * ·) (hWsplit p.1 p.2)).trans ?_
    rw [ite_eq_right fun h ↦ hp (Prod.ext h.1 h.2), zero_mul, mul_zero]
  · refine (congrArg (Midx (r, η₀, θ₀) _ _ * ·) (hWsplit η₀ θ₀)).trans ?_
    rw [ite_eq_left ⟨rfl, rfl⟩, one_mul]
    exact congrArg₂ (fun x y ↦ Y r x y * _) hglueσ hglueτ

end TNLean.MPS.AreaLaw

end
