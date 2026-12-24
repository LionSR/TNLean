/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.RetainedCoreFamilies
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.RegionalFactors.RegionalMiddleFactors
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.RegionalFactors.SelectedMiddleData
public import QICLean.Algebra.OperatorSchmidt.TwoMarkerMiddleFactors
public import QICLean.Algebra.Word.TwoMarkerMiddleWords
public import QICLean.Algebra.OperatorSchmidt.Bounds
public import QICLean.ManyBody.Sites.OperatorSchmidtRank
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Common matrix product families for selected two-marker coefficients

The windows, open-boundary core operator, selected crossings, and ordinary
scalar weights determine one family of middle operators in increasing interval
coordinates. The family is chosen before the supported exterior operators and
before every scalar combination of degrees through the fixed cutoff. The
selected crossing operators themselves remain unweighted.

Each ordered middle word is split into collar-projected blocks indexed by pairs
of configurations on the retained window sites outside the strict core. On
collar cuts each block has operator Schmidt rank at most one; on strict-core
cuts the ordinary middle operator decomposes as a scalar multiple of the core
plus a left-collar sum and a right-collar sum, yielding operator Schmidt rank
at most `(B + 2) ^ k`. The family count is bounded separately, with an
additional coarse estimate in the low-frequency range.

**Local fix (bond base):** Each collar-projected middle block attains the
open-boundary bond `(B + 2) ^ k` rather than the printed `B ^ k`, because the
left-collar and right-collar ordinary sums each contribute one to the
single-factor cut rank across a strict-core cut. Documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.

The statements include zero local and virtual dimensions whenever their
configuration data exist.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333.
-/

@[expose] public section

open ManyBody (disjoint_interval_interval interval mem_interval)

open Matrix WordMultiplicity
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- A placement along `w` followed by a relabelling `ρ` of the sites, read back
through `ρ`, is the placement along `w`. Supporting natural interval coordinates
in ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem submatrix_placeAlong_trans_equiv
    {κ V₁ V₂ : Type*} [Fintype κ] [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {q : ℕ}
    (w : κ ↪ V₁) (ρ : V₁ ≃ V₂) (X : Matrix (κ → Fin q) (κ → Fin q) ℂ) :
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) (w.trans ρ.toEmbedding) X).submatrix
        (fun σ : V₁ → Fin q ↦ σ ∘ ρ.symm) (fun σ : V₁ → Fin q ↦ σ ∘ ρ.symm) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) w X := by
  classical
  ext σ τ
  rw [Matrix.submatrix_apply, ManyBody.placeAlong_apply, ManyBody.placeAlong_apply]
  refine if_congr ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩ ?_ rfl
  · have hρ := h (ρ v) (fun u hu ↦ hv u (ρ.injective (by simpa using hu)))
    simpa using hρ
  · exact h (ρ.symm v) (fun u hu ↦ hv u (by simp [hu]))
  · congr 1 <;> funext u <;> simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      Function.comp_apply, Equiv.symm_apply_apply]

/-- Relabelling sites along an equivalence transports operator support to the
preimage finset. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1324–1333. -/
private theorem isSupportedOn_submatrix_equiv
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₂] {q : ℕ}
    (e : V₁ ≃ V₂) (S : Finset V₂) (X : Matrix (V₂ → Fin q) (V₂ → Fin q) ℂ)
    (hX : ManyBody.IsSupportedOn X S) :
    ManyBody.IsSupportedOn
      (X.submatrix (fun σ : V₁ → Fin q ↦ σ ∘ e.symm)
        (fun σ : V₁ → Fin q ↦ σ ∘ e.symm))
      (Finset.univ.filter (fun v : V₁ ↦ e v ∈ S)) := by
  classical
  let := Fintype.ofEquiv V₁ e
  obtain ⟨K, rfl⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hX
  let S' : Finset V₁ := Finset.univ.filter (fun v : V₁ ↦ e v ∈ S)
  have hD : ∀ v : V₂, v ∈ S ↔ e.symm v ∈ S' := fun v ↦ by
    simp [S']
  let r := ManyBody.regionConfigurationEquiv
    (X := fun _ : V₂ ↦ Fin q) (X' := fun _ : V₁ ↦ Fin q)
    S S' e.symm hD (fun _ ↦ Equiv.refl (Fin q))
  have hcov := Entropy.localLift_relabel
    (n := fun _ : V₂ ↦ q) (n' := fun _ : V₁ ↦ q)
    S S' e.symm hD (fun _ ↦ Equiv.refl (Fin q)) K
  have heq :
      (ManyBody.place S K).submatrix
          (fun σ : V₁ → Fin q ↦ σ ∘ e.symm)
          (fun σ : V₁ → Fin q ↦ σ ∘ e.symm) =
        ManyBody.place S' (Matrix.reindex r r K) := by
    simpa only [Matrix.reindex_apply, ManyBody.siteConfigurationEquiv,
      Equiv.coe_piCongr_symm, Equiv.refl_symm, Equiv.refl_apply, r, Function.comp_def]
      using hcov
  rw [heq]
  exact ManyBody.place_mem_supportedOperators (Matrix.reindex r r K)

/-- A monoid homomorphism maps an ordered two-marker middle factor to the same
word built from the mapped factors. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
private theorem map_twoMarkerMiddleFactor
    {R S : Type*} [Monoid R] [Monoid S] (f : R →* S)
    {k i j rU rV : ℕ} (A : R) (U : Fin rU → R) (V : Fin rV → R)
    (w : TwoMarkerMiddleIndex k i j rU rV) :
    f (twoMarkerMiddleFactor A U V w) =
      twoMarkerMiddleFactor (f A) (f ∘ U) (f ∘ V) w := by
  unfold twoMarkerMiddleFactor
  rw [map_mul, map_pow, map_list_prod, List.map_ofFn]
  congr 3
  funext h
  rw [Function.comp_apply, map_mul, map_pow]
  cases w.val.1 h <;> rfl

/-- When the ordinary middle operator has cut rank at most `R ≥ 1` and every
crossing marker has cut rank at most one, every ordered middle word of total
degree at most `k` has cut rank at most `R ^ k`. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem operatorSchmidtRank_cutOperator_twoMarkerMiddleFactor_le
    {V : Type*} [Fintype V] [DecidableEq V] {q k i j rU rV R : ℕ}
    (C : Finset V)
    (A : Matrix (V → Fin q) (V → Fin q) ℂ)
    (U : Fin rU → Matrix (V → Fin q) (V → Fin q) ℂ)
    (W : Fin rV → Matrix (V → Fin q) (V → Fin q) ℂ)
    (hR : 1 ≤ R)
    (hA : Matrix.operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) C A) ≤ R)
    (hU : ∀ t, Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) C (U t)) ≤ 1)
    (hW : ∀ t, Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) C (W t)) ≤ 1)
    (w : TwoMarkerMiddleIndex k i j rU rV) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) C (twoMarkerMiddleFactor A U W w)) ≤
      R ^ k := by
  classical
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ : V ↦ Fin q) C)
  have hpow (t : ℕ) : Matrix.operatorSchmidtRank (φ (A ^ t)) ≤ R ^ t := by
    rw [map_pow]
    exact (Matrix.operatorSchmidtRank_pow_le (φ A) t).trans (Nat.pow_le_pow_left hA t)
  have hlist :
      ∀ {m : ℕ} (f : Fin m → Matrix (V → Fin q) (V → Fin q) ℂ) (e : Fin m → ℕ),
        (∀ h, Matrix.operatorSchmidtRank (φ (f h)) ≤ R ^ (e h)) →
        Matrix.operatorSchmidtRank (φ (List.ofFn f).prod) ≤ R ^ (∑ h, e h) := by
    intro m
    induction m with
    | zero =>
      intro f e _
      simp only [List.ofFn_zero, List.prod_nil, map_one, Finset.univ_eq_empty,
        Finset.sum_empty, pow_zero]
      exact Matrix.operatorSchmidtRank_one_le
    | succ m ih =>
      intro f e hf
      rw [List.ofFn_succ, List.prod_cons, map_mul, Fin.sum_univ_succ, pow_add]
      exact (Matrix.operatorSchmidtRank_mul_le _ _).trans
        (Nat.mul_le_mul (hf 0) (ih (fun h ↦ f h.succ) (fun h ↦ e h.succ) fun h ↦ hf h.succ))
  have hchunk (h : Fin (i + j)) :
      Matrix.operatorSchmidtRank
          (φ (A ^ (w.val.2 h.castSucc).val * Sum.elim U W (w.val.1 h))) ≤
        R ^ (w.val.2 h.castSucc).val := by
    rw [map_mul]
    have hm : Matrix.operatorSchmidtRank (φ (Sum.elim U W (w.val.1 h))) ≤ 1 := by
      cases hval : w.val.1 h with
      | inl t => exact hU t
      | inr t => exact hW t
    simpa only [Nat.mul_one] using
      (Matrix.operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul (hpow _) hm)
  change Matrix.operatorSchmidtRank (φ (twoMarkerMiddleFactor A U W w)) ≤ R ^ k
  unfold twoMarkerMiddleFactor
  rw [map_mul]
  have hprod := hlist
    (fun h : Fin (i + j) ↦ A ^ (w.val.2 h.castSucc).val * Sum.elim U W (w.val.1 h))
    (fun h : Fin (i + j) ↦ (w.val.2 h.castSucc).val) hchunk
  have hsum : ∑ h : Fin (i + j + 1), (w.val.2 h).val ≤ k := by
    have hw := w.property.2.2
    omega
  calc
    Matrix.operatorSchmidtRank
        (φ ((List.ofFn fun h : Fin (i + j) ↦
          A ^ (w.val.2 h.castSucc).val * Sum.elim U W (w.val.1 h)).prod) *
          φ (A ^ (w.val.2 (Fin.last (i + j))).val))
      ≤ R ^ (∑ h : Fin (i + j), (w.val.2 h.castSucc).val) *
          R ^ (w.val.2 (Fin.last (i + j))).val :=
        (Matrix.operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul hprod (hpow _))
    _ = R ^ (∑ h : Fin (i + j + 1), (w.val.2 h).val) := by
        rw [← pow_add]
        congr 1
        exact (Fin.sum_univ_castSucc (fun h : Fin (i + j + 1) ↦ (w.val.2 h).val)).symm
    _ ≤ R ^ k := Nat.pow_le_pow_right hR hsum

/-- Restriction of a chain configuration to the retained collar sites outside
the strict core `[a, a + L)`. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
private def collarRestrict {N L q : ℕ} (a : ℕ) (σ : Fin N → Fin q) :
    MPOTensor.actualAffineRetainedConfig N L q a :=
  fun v ↦ σ v.val

/-- Diagonal projector fixing the configuration on the retained collar sites
outside `[a, a + L)`. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
private def collarProj {N L q : ℕ} (a : ℕ)
    (η : MPOTensor.actualAffineRetainedConfig N L q a) :
    Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ :=
  Matrix.of fun σ τ ↦ if σ = τ ∧ collarRestrict (L := L) a σ = η then 1 else 0

/-- Collar-projected block `Π_η Ψ Π_θ` of an operator `Ψ` indexed by pairs of
configurations on the retained collar sites outside `[a, a + L)`.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private def collarBlock {N L q : ℕ} (a : ℕ)
    (Ψ : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (η θ : MPOTensor.actualAffineRetainedConfig N L q a) :
    Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ :=
  Matrix.of fun σ τ ↦
    if collarRestrict (L := L) a σ = η ∧ collarRestrict (L := L) a τ = θ then
      Ψ σ τ
    else 0

/-- Summing all collar-projected blocks recovers the operator. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem sum_collarBlock {N L q : ℕ} (a : ℕ)
    (Ψ : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ) :
    ∑ η : MPOTensor.actualAffineRetainedConfig N L q a,
      ∑ θ : MPOTensor.actualAffineRetainedConfig N L q a,
        collarBlock (L := L) a Ψ η θ = Ψ := by
  classical
  ext σ τ
  simp only [Matrix.sum_apply, collarBlock, Matrix.of_apply, ite_and]
  have hinner (η : MPOTensor.actualAffineRetainedConfig N L q a) :
      (∑ θ, if collarRestrict (L := L) a σ = η then
          if collarRestrict (L := L) a τ = θ then Ψ σ τ else 0
        else 0) =
        if collarRestrict (L := L) a σ = η then Ψ σ τ else 0 := by
    by_cases hη : collarRestrict (L := L) a σ = η
    · simp only [hη, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [hη, ↓reduceIte, Finset.sum_const_zero]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every collar block is the two-sided projection `Π_η Ψ Π_θ`. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem collarBlock_eq_mul {N L q : ℕ} (a : ℕ)
    (Ψ : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (η θ : MPOTensor.actualAffineRetainedConfig N L q a) :
    collarBlock (L := L) a Ψ η θ =
      collarProj (L := L) a η * Ψ * collarProj (L := L) a θ := by
  classical
  ext σ τ
  rw [Matrix.mul_apply]
  have hleft (ρ : Fin N → Fin q) :
      (collarProj (L := L) a η * Ψ) σ ρ =
        if collarRestrict (L := L) a σ = η then Ψ σ ρ else 0 := by
    rw [Matrix.mul_apply]
    calc
      ∑ μ, collarProj (L := L) a η σ μ * Ψ μ ρ
        = ∑ μ, if μ = σ then
            (if collarRestrict (L := L) a σ = η then Ψ σ ρ else 0)
          else 0 := by
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            by_cases hμ : μ = σ
            · subst hμ
              simp [collarProj]
            · simp [collarProj, hμ, Ne.symm hμ]
      _ = if collarRestrict (L := L) a σ = η then Ψ σ ρ else 0 := by simp only [Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
  calc
    collarBlock (L := L) a Ψ η θ σ τ
      = if collarRestrict (L := L) a σ = η ∧ collarRestrict (L := L) a τ = θ then
          Ψ σ τ
        else 0 := rfl
    _ = ∑ ρ, if ρ = τ then
          (if collarRestrict (L := L) a σ = η then Ψ σ ρ else 0) *
            (if collarRestrict (L := L) a τ = θ then 1 else 0)
        else 0 := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases h1 : collarRestrict (L := L) a σ = η <;>
            by_cases h2 : collarRestrict (L := L) a τ = θ <;>
            simp [h1, h2]
    _ = ∑ ρ, (collarProj (L := L) a η * Ψ) σ ρ * collarProj (L := L) a θ ρ τ := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [hleft ρ]
          by_cases hρ : ρ = τ
          · subst hρ
            simp [collarProj]
          · simp [collarProj, hρ]

/-- Each collar projector factors across every bipartition and therefore has
operator Schmidt rank at most one. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
private theorem operatorSchmidtRank_cutOperator_collarProj_le_one
    {N L q : ℕ} (a : ℕ) (S : Finset (Fin N))
    (η : MPOTensor.actualAffineRetainedConfig N L q a) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarProj (L := L) a η)) ≤ 1 := by
  classical
  let pL : Matrix (ManyBody.RegionConfig (fun _ : Fin N ↦ Fin q) S)
      (ManyBody.RegionConfig (fun _ : Fin N ↦ Fin q) S) ℂ :=
    Matrix.of fun σL τL ↦
      if σL = τL ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
          (hv : v.val ∈ S), σL ⟨v.val, hv⟩ = η v then 1 else 0
  let pR : Matrix (ManyBody.ComplConfig (fun _ : Fin N ↦ Fin q) S)
      (ManyBody.ComplConfig (fun _ : Fin N ↦ Fin q) S) ℂ :=
    Matrix.of fun σR τR ↦
      if σR = τR ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
          (hv : v.val ∉ S), σR ⟨v.val, hv⟩ = η v then 1 else 0
  have hfac : ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarProj (L := L) a η) =
      pL ⊗ₖ pR := by
    ext ⟨σL, σR⟩ ⟨τL, τR⟩
    let σ : Fin N → Fin q := (ManyBody.cutEquiv (fun _ ↦ Fin q) S).symm (σL, σR)
    let τ : Fin N → Fin q := (ManyBody.cutEquiv (fun _ ↦ Fin q) S).symm (τL, τR)
    have hiff :
        (σ = τ ∧ collarRestrict (L := L) a σ = η) ↔
          (σL = τL ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
            (hv : v.val ∈ S), σL ⟨v.val, hv⟩ = η v) ∧
          (σR = τR ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
            (hv : v.val ∉ S), σR ⟨v.val, hv⟩ = η v) := by
      have heq : σ = τ ↔ σL = τL ∧ σR = τR := by
        simp [σ, τ]
      have hcol :
          collarRestrict (L := L) a σ = η ↔
            (∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
              (hv : v.val ∈ S), σL ⟨v.val, hv⟩ = η v) ∧
            (∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
              (hv : v.val ∉ S), σR ⟨v.val, hv⟩ = η v) := by
        constructor
        · intro h
          refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
          · have h1 := congrFun h v
            simpa [collarRestrict, σ, ManyBody.cutEquiv, hv] using h1
          · have h1 := congrFun h v
            simpa [collarRestrict, σ, ManyBody.cutEquiv, hv] using h1
        · rintro ⟨hL, hR⟩
          funext v
          by_cases hv : v.val ∈ S
          · simpa [collarRestrict, σ, ManyBody.cutEquiv, hv] using hL v hv
          · simpa [collarRestrict, σ, ManyBody.cutEquiv, hv] using hR v hv
      rw [heq, hcol]
      tauto
    change (if σ = τ ∧ collarRestrict (L := L) a σ = η then (1 : ℂ) else 0) =
      (if σL = τL ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
          (hv : v.val ∈ S), σL ⟨v.val, hv⟩ = η v then (1 : ℂ) else 0) *
      (if σR = τR ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
          (hv : v.val ∉ S), σR ⟨v.val, hv⟩ = η v then (1 : ℂ) else 0)
    by_cases h1 : σ = τ ∧ collarRestrict (L := L) a σ = η
    · obtain ⟨hL, hR⟩ := hiff.mp h1
      rw [ite_eq_left h1, ite_eq_left hL, ite_eq_left hR, one_mul]
    · rw [ite_eq_right h1]
      by_cases hL : σL = τL ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
          (hv : v.val ∈ S), σL ⟨v.val, hv⟩ = η v
      · have hR : ¬(σR = τR ∧ ∀ (v : {v : Fin N // ¬(a ≤ v.val ∧ v.val < a + L)})
            (hv : v.val ∉ S), σR ⟨v.val, hv⟩ = η v) :=
          fun hR ↦ h1 (hiff.mpr ⟨hL, hR⟩)
        rw [ite_eq_left hL, ite_eq_right hR, mul_zero]
      · rw [ite_eq_right hL, zero_mul]
  rw [hfac]
  exact Matrix.operatorSchmidtRank_kronecker_le_one pL pR

/-- Projecting onto collar configurations never increases operator Schmidt rank
across any bipartition. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1324–1333. -/
private theorem operatorSchmidtRank_cutOperator_collarBlock_le
    {N L q : ℕ} (a : ℕ) (S : Finset (Fin N))
    (Ψ : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (η θ : MPOTensor.actualAffineRetainedConfig N L q a) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarBlock (L := L) a Ψ η θ)) ≤
      Matrix.operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) S Ψ) := by
  classical
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S)
  change Matrix.operatorSchmidtRank (φ (collarBlock (L := L) a Ψ η θ)) ≤
    Matrix.operatorSchmidtRank (φ Ψ)
  rw [collarBlock_eq_mul, map_mul, map_mul]
  have h1 : Matrix.operatorSchmidtRank (φ (collarProj (L := L) a η)) ≤ 1 :=
    operatorSchmidtRank_cutOperator_collarProj_le_one (L := L) a S η
  have h2 : Matrix.operatorSchmidtRank (φ (collarProj (L := L) a θ)) ≤ 1 :=
    operatorSchmidtRank_cutOperator_collarProj_le_one (L := L) a S θ
  have hL : Matrix.operatorSchmidtRank (φ (collarProj (L := L) a η) * φ Ψ) ≤
      Matrix.operatorSchmidtRank (φ Ψ) := by
    simpa only [one_mul] using
      (Matrix.operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul_right _ h1)
  simpa only [mul_one] using
    (Matrix.operatorSchmidtRank_mul_le _ _).trans (Nat.mul_le_mul hL h2)

/-- Across a cut inside the left collar (`j ≤ a`), every collar block fixes the
left-side configuration and has operator Schmidt rank at most one. Supporting
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem operatorSchmidtRank_cutOperator_collarBlock_left_le_one
    {N L q : ℕ} (a j : ℕ) (hj : j ≤ a)
    (Ψ : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (η θ : MPOTensor.actualAffineRetainedConfig N L q a) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval N 0 j)
          (collarBlock (L := L) a Ψ η θ)) ≤ 1 := by
  classical
  let S := interval N 0 j
  let M := ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarBlock (L := L) a Ψ η θ)
  let ηL : ManyBody.RegionConfig (fun _ : Fin N ↦ Fin q) S :=
    fun v ↦ η ⟨v.val, by have hv := (mem_interval.mp v.property).2; omega⟩
  let θL : ManyBody.RegionConfig (fun _ : Fin N ↦ Fin q) S :=
    fun v ↦ θ ⟨v.val, by have hv := (mem_interval.mp v.property).2; omega⟩
  have hfac : M = Matrix.single ηL θL (1 : ℂ) ⊗ₖ Matrix.operatorBlock M ηL θL := by
    ext ⟨σL, σR⟩ ⟨τL, τR⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.operatorBlock]
    by_cases h : ηL = σL ∧ θL = τL
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, one_mul]
    · rw [ite_eq_right h, zero_mul]
      let σ : Fin N → Fin q := (ManyBody.cutEquiv (fun _ ↦ Fin q) S).symm (σL, σR)
      let τ : Fin N → Fin q := (ManyBody.cutEquiv (fun _ ↦ Fin q) S).symm (τL, τR)
      change (if collarRestrict (L := L) a σ = η ∧ collarRestrict (L := L) a τ = θ
        then Ψ σ τ else 0) = 0
      refine ite_eq_right fun hcol ↦ h ⟨?_, ?_⟩
      · funext v
        have hv := congrFun hcol.1 ⟨v.val, by have hlt := (mem_interval.mp v.property).2; omega⟩
        simpa [ηL, collarRestrict, σ, ManyBody.cutEquiv, v.property] using hv.symm
      · funext v
        have hv := congrFun hcol.2 ⟨v.val, by have hlt := (mem_interval.mp v.property).2; omega⟩
        simpa [θL, collarRestrict, τ, ManyBody.cutEquiv, v.property] using hv.symm
  rw [show ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarBlock (L := L) a Ψ η θ) = M from rfl,
    hfac]
  exact Matrix.operatorSchmidtRank_kronecker_le_one _ _

/-- Across a cut inside the right collar (`a + L ≤ j`), every collar block fixes
the right-side configuration and has operator Schmidt rank at most one.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem operatorSchmidtRank_cutOperator_collarBlock_right_le_one
    {N L q : ℕ} (a j : ℕ) (hj : a + L ≤ j)
    (Ψ : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (η θ : MPOTensor.actualAffineRetainedConfig N L q a) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval N 0 j)
          (collarBlock (L := L) a Ψ η θ)) ≤ 1 := by
  classical
  let S := interval N 0 j
  let M := ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarBlock (L := L) a Ψ η θ)
  let ηR : ManyBody.ComplConfig (fun _ : Fin N ↦ Fin q) S :=
    fun v ↦ η ⟨v.val, by
      have hv : ¬(0 ≤ v.val.val ∧ v.val.val < j) := mt mem_interval.mpr v.property
      omega⟩
  let θR : ManyBody.ComplConfig (fun _ : Fin N ↦ Fin q) S :=
    fun v ↦ θ ⟨v.val, by
      have hv : ¬(0 ≤ v.val.val ∧ v.val.val < j) := mt mem_interval.mpr v.property
      omega⟩
  let Lblk : Matrix (ManyBody.RegionConfig (fun _ : Fin N ↦ Fin q) S)
      (ManyBody.RegionConfig (fun _ : Fin N ↦ Fin q) S) ℂ :=
    Matrix.of fun σL τL ↦ M (σL, ηR) (τL, θR)
  have hfac : M = Lblk ⊗ₖ Matrix.single ηR θR (1 : ℂ) := by
    ext ⟨σL, σR⟩ ⟨τL, τR⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Lblk, Matrix.of_apply]
    by_cases h : ηR = σR ∧ θR = τR
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one]
    · rw [ite_eq_right h, mul_zero]
      let σ : Fin N → Fin q := (ManyBody.cutEquiv (fun _ ↦ Fin q) S).symm (σL, σR)
      let τ : Fin N → Fin q := (ManyBody.cutEquiv (fun _ ↦ Fin q) S).symm (τL, τR)
      change (if collarRestrict (L := L) a σ = η ∧ collarRestrict (L := L) a τ = θ
        then Ψ σ τ else 0) = 0
      refine ite_eq_right fun hcol ↦ h ⟨?_, ?_⟩
      · funext v
        have hv : ¬(0 ≤ v.val.val ∧ v.val.val < j) := mt mem_interval.mpr v.property
        have h1 := congrFun hcol.1 ⟨v.val, by omega⟩
        simpa [ηR, collarRestrict, σ, ManyBody.cutEquiv, v.property] using h1.symm
      · funext v
        have hv : ¬(0 ≤ v.val.val ∧ v.val.val < j) := mt mem_interval.mpr v.property
        have h1 := congrFun hcol.2 ⟨v.val, by omega⟩
        simpa [θR, collarRestrict, τ, ManyBody.cutEquiv, v.property] using h1.symm
  rw [show ManyBody.cutOperator (X := fun _ ↦ Fin q) S (collarBlock (L := L) a Ψ η θ) = M from rfl,
    hfac]
  exact Matrix.operatorSchmidtRank_kronecker_le_one _ _

/-- Bond-dimension bound for each collar-projected middle word operator. -/
private theorem isOpenMPS_collarBlock_twoMarkerMiddleFactor
    {Nnat Lnat q aNat aK Lcore B k i j rU rV : ℕ}
    (hpad : aK + Lcore ≤ Nnat)
    (haNat : aK ≤ aNat) (hcoreEnd : aNat + Lnat ≤ aK + Lcore)
    (CLnat CRnat : Finset (Fin Nnat))
    (hCL : ∀ v ∈ CLnat, v.val < aNat)
    (hCR : 0 < Lnat → ∀ v ∈ CRnat, aNat + Lnat ≤ v.val)
    (Mcore : Matrix (Fin Lcore → Fin q) (Fin Lcore → Fin q) ℂ)
    (hMcoreRank : ∀ cut : ℕ, 0 < cut → cut < Lcore →
      Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval Lcore 0 cut) Mcore) ≤ B)
    (zmid : ℂ) (KL KR : Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ)
    (hKLnat : ManyBody.IsSupportedOn KL CLnat)
    (hKRnat : ManyBody.IsSupportedOn KR CRnat)
    (U : Fin rU → Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ)
    (W : Fin rV → Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ)
    (hU : ∀ t, ManyBody.IsSupportedOn (U t) CLnat)
    (hW : ∀ t, ManyBody.IsSupportedOn (W t) CRnat)
    (w : TwoMarkerMiddleIndex k i j rU rV)
    (η θ : MPOTensor.actualAffineRetainedConfig Nnat Lnat q aNat) :
    let Hnat := ManyBody.placeAlong (X := fun _ ↦ Fin q) (ManyBody.chainWindow aK hpad) Mcore
    let Amat := zmid • Hnat + KL + KR
    let M := collarBlock (L := Lnat) aNat (twoMarkerMiddleFactor Amat U W w) η θ
    IsOpenMPS Nnat (q * q) ((B + 2) ^ k) (fun x ↦ M
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (x v)).2)) := by
  classical
  intro Hnat Amat M
  rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
  intro cut hcut0 hcutN
  have hone : 1 ≤ (B + 2) ^ k := one_le_pow₀ (by omega)
  by_cases hL : cut ≤ aNat
  · exact (operatorSchmidtRank_cutOperator_collarBlock_left_le_one
      (L := Lnat) aNat cut hL _ η θ).trans hone
  · by_cases hR : aNat + Lnat ≤ cut
    · exact (operatorSchmidtRank_cutOperator_collarBlock_right_le_one
        (L := Lnat) aNat cut hR _ η θ).trans hone
    · let S := interval Nnat 0 cut
      have hcutCore : 0 < cut - aK ∧ cut - aK < Lcore := by omega
      have hwin : ∀ u : Fin Lcore,
          ManyBody.chainWindow aK hpad u ∈ S ↔ u ∈ interval Lcore 0 (cut - aK) := by
        intro u
        simp only [S, ManyBody.chainWindow, mem_interval]
        change 0 ≤ aK + u.val ∧ aK + u.val < cut ↔ 0 ≤ u.val ∧ u.val < cut - aK
        omega
      have hHrank : Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q) S Hnat) ≤ B :=
        (MPOTensor.operatorSchmidtRank_cutOperator_placeAlong_le
          (ManyBody.chainWindow aK hpad) (interval Lcore 0 (cut - aK)) S hwin Mcore).trans
          (hMcoreRank (cut - aK) hcutCore.1 hcutCore.2)
      have hCLsub : CLnat ⊆ S := by
        intro v hv
        exact mem_interval.mpr ⟨Nat.zero_le _, lt_of_lt_of_le (hCL v hv) (by omega)⟩
      have hCRdisj : Disjoint CRnat S := by
        rw [Finset.disjoint_left]
        intro v hv hvS
        have hvlt : v.val < cut := (mem_interval.mp hvS).2
        have hvge : aNat + Lnat ≤ v.val := hCR (by omega) v hv
        omega
      have hArank : Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q) S Amat) ≤ B + 2 := by
        let φ := Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ : Fin Nnat ↦ Fin q) S)
        change Matrix.operatorSchmidtRank (φ (zmid • Hnat + KL + KR)) ≤ B + 2
        rw [map_add, map_add, map_smul]
        have h1 : Matrix.operatorSchmidtRank (zmid • φ Hnat) ≤ B :=
          (Matrix.operatorSchmidtRank_smul_le _ _).trans hHrank
        have h2 : Matrix.operatorSchmidtRank (φ KL) ≤ 1 :=
          hKLnat.operatorSchmidtRank_cutOperator_le_one (Or.inl hCLsub)
        have h3 : Matrix.operatorSchmidtRank (φ KR) ≤ 1 :=
          hKRnat.operatorSchmidtRank_cutOperator_le_one (Or.inr hCRdisj)
        have h12 : Matrix.operatorSchmidtRank (zmid • φ Hnat + φ KL) ≤ B + 1 :=
          (Matrix.operatorSchmidtRank_add_le _ _).trans (Nat.add_le_add h1 h2)
        exact ((Matrix.operatorSchmidtRank_add_le _ _).trans
          (Nat.add_le_add h12 h3)).trans_eq (by omega)
      have hPsirank : Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q) S (twoMarkerMiddleFactor Amat U W w)) ≤
          (B + 2) ^ k :=
        operatorSchmidtRank_cutOperator_twoMarkerMiddleFactor_le S Amat U W (by omega) hArank
          (fun t ↦ (hU t).operatorSchmidtRank_cutOperator_le_one (Or.inl hCLsub))
          (fun t ↦ (hW t).operatorSchmidtRank_cutOperator_le_one (Or.inr hCRdisj)) w
      exact (operatorSchmidtRank_cutOperator_collarBlock_le
        (L := Lnat) aNat S _ η θ).trans hPsirank

/-- Pulling back the placed core operator along the middle interval equivalence recovers
the shifted chain window placement. -/
private theorem natPull_placeAlong_middleCore
    {L q ell a b : ℕ} (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (p s : Fin (2 * ell))
    (Mcore : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ) :
    let T := interval L 0 (a + p.val + 1)
    let E := interval L (a + p.val + 1) (b + s.val + 1)
    let hTE : Disjoint T E := disjoint_interval_interval (L := L) 0 _ _
    let Mid := (T ∪ E) \ T
    let Nnat := (b + s.val + 1) - (a + p.val + 1)
    let eM : Fin Nnat ≃ ↥Mid := (intervalShiftOrderIso
      (show a + p.val + 1 ≤ b + s.val + 1 by have hp := p.isLt; omega)
      (show b + s.val + 1 ≤ L by have hs := s.isLt; omega)).toEquiv.trans
      (Equiv.subtypeEquivRight fun x ↦ by
        change x ∈ E ↔ x ∈ (T ∪ E) \ T
        rw [Finset.union_sdiff_cancel_left hTE])
    let eK := intervalShiftOrderIso (show a + 2 * ell ≤ b + 1 by omega)
      (show b + 1 ≤ L by have hs := s.isLt; omega)
    let aK := (a + 2 * ell) - (a + p.val + 1)
    let Lcore := (b + 1) - (a + 2 * ell)
    let hpad : aK + Lcore ≤ Nnat := by have hp := p.isLt; omega
    let inc : ↥(interval L (a + 2 * ell) (b + 1)) ↪ Mid :=
      ⟨fun x ↦ ⟨x.val, by
          change x.val ∈ (T ∪ E) \ T
          rw [Finset.union_sdiff_cancel_left hTE]
          exact mem_interval.mpr (by
            have hx := mem_interval.mp x.property; have hp := p.isLt
            constructor <;> omega)⟩,
        fun _ _ hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)⟩
    Matrix.reindexAlgEquiv ℂ ℂ (Equiv.arrowCongr eM.symm (Equiv.refl (Fin q)))
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) inc
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore)) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) (ManyBody.chainWindow aK hpad) Mcore := by
  intro T E hTE Mid Nnat eM eK aK Lcore hpad inc
  have hp := p.isLt; have hs := s.isLt
  have hemb : eK.toEquiv.toEmbedding.trans inc =
      (ManyBody.chainWindow aK hpad).trans eM.toEmbedding := by
    refine Function.Embedding.ext fun u ↦ Subtype.ext (Fin.ext ?_)
    change a + 2 * ell + u.val = a + p.val + 1 + (aK + u.val)
    dsimp only [aK]; omega
  rw [ManyBody.placeAlong_placeAlong, hemb]
  exact submatrix_placeAlong_trans_equiv (ManyBody.chainWindow aK hpad) eM Mcore

/-- Factoring a Kronecker-summed pulled-back operator through a spanning middle family. -/
private theorem exists_left_factors_of_kronecker_span
    {Ext MidConf NatConf Widx : Type*} [Fintype Widx] {n : ℕ}
    (eM : NatConf → MidConf)
    (X : Matrix (Ext × MidConf) (Ext × MidConf) ℂ)
    (Bword : Widx → Matrix Ext Ext ℂ)
    (Psi : Widx → Matrix MidConf MidConf ℂ)
    (V : Fin n → Matrix NatConf NatConf ℂ)
    (hX : X = ∑ w : Widx, Bword w ⊗ₖ Psi w)
    (hspan : ∀ w : Widx, (Psi w).submatrix eM eM ∈ Submodule.span ℂ (Set.range V)) :
    ∃ B_out : Fin n → Matrix Ext Ext ℂ,
      X.submatrix (fun x : Ext × NatConf ↦ (x.1, eM x.2))
        (fun x : Ext × NatConf ↦ (x.1, eM x.2)) = ∑ r, B_out r ⊗ₖ V r := by
  let readMiddle : Ext × NatConf → Ext × MidConf := fun x ↦ (x.1, eM x.2)
  let Xnat := X.submatrix readMiddle readMiddle
  have hXnat : Xnat = ∑ w : Widx, Bword w ⊗ₖ (Psi w).submatrix eM eM := by
    change X.submatrix readMiddle readMiddle = _
    rw [hX]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, readMiddle]
  have hblocks (x y : Ext) : Matrix.operatorBlock Xnat x y ∈ Submodule.span ℂ (Set.range V) := by
    rw [hXnat, operatorBlock_sum]
    simp_rw [operatorBlock_kronecker_eq_smul]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ (Bword w x y) (hspan w)
  exact Matrix.exists_left_factors_of_operatorBlock_mem_span Xnat V hblocks

/-- One finite family of open-boundary MPOs with bond `(B + 2) ^ k` suffices for
every supported exterior Hamiltonian and every polynomial weight at the fixed
degree and crossing frequencies. The selected crossings remain unweighted.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem exists_common_physical_twoMarkerCoefficient_mpo_family
    {L q ell a b B : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (p s : Fin (2 * ell))
    (Mcore : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ)
    (hMcore : IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) B (fun w ↦ Mcore
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)))
    (z : ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) → ℂ)
    (k i j : ℕ) :
  let Ksites := interval L (a + 2 * ell) (b + 1)
  let T := interval L 0 (a + p.val + 1)
  let E := interval L (a + p.val + 1) (b + s.val + 1)
  let hTE : Disjoint T E := disjoint_interval_interval (L := L) 0 _ _
  let Mid := (T ∪ E) \ T
  let g := ManyBody.threeCutEquiv (fun _ : Fin L ↦ Fin q)
    (Finset.subset_union_left : T ⊆ T ∪ E)
  let e := exteriorMiddleEquiv (T → Fin q) (Mid → Fin q) ({v // v ∉ T ∪ E} → Fin q)
  let Nnat := (b + s.val + 1) - (a + p.val + 1)
  let aNat := (a + 2 * ell + 1) - (a + p.val + 1)
  let Lnat := b - (a + 2 * ell + 1)
  let eE := intervalShiftOrderIso
    (show a + p.val + 1 ≤ b + s.val + 1 by have hp := p.isLt; omega)
    (show b + s.val + 1 ≤ L by have hs := s.isLt; omega)
  let eM : Fin Nnat ≃ ↥((T ∪ E) \ T) := eE.toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_sdiff_cancel_left hTE])
  let eK := intervalShiftOrderIso
    (show a + 2 * ell ≤ b + 1 by omega)
    (show b + 1 ≤ L by have hs := s.isLt; omega)
  let Mphys := ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore
  let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites Mphys
  let O : Finset ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) :=
    (Finset.univ.erase (Sum.inl (Sum.inl p))).erase (Sum.inl (Sum.inr s))
  let RetDim := Fintype.card (MPOTensor.actualAffineRetainedConfig Nnat Lnat q aNat)
  ∃ (n : ℕ)
    (V : Fin n → Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ),
    n ≤ Fintype.card (TwoMarkerMiddleIndex k i j (q * q) (q * q)) * RetDim ^ 2 ∧
    (∀ r, IsOpenMPS Nnat (q * q) ((B + 2) ^ k) (fun w ↦ V r
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) ∧
    ∀ (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ),
      ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
      ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
      let F : ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) →
          Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
        Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
      let Dphys := ∑ t ∈ O, z t • F t
      ∀ cPoly : Fin (k + 1) → ℂ,
        ∃ B_out : Fin n →
            Matrix ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q))
              ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) ℂ,
          ((∑ r : Fin (k + 1),
              cPoly r • twoMarkerCoefficient Dphys (WL p) (WR s) r.val i j).reindex
              (g.trans e) (g.trans e)).submatrix
                (fun x : ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) ×
                    (Fin Nnat → Fin q) ↦ (x.1, x.2 ∘ eM.symm))
                (fun x : ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) ×
                    (Fin Nnat → Fin q) ↦ (x.1, x.2 ∘ eM.symm)) =
            ∑ r, B_out r ⊗ₖ V r := by
  classical
  let cE := a + p.val + 1
  let dE := b + s.val + 1
  let Ksites := interval L (a + 2 * ell) (b + 1)
  let T := interval L 0 cE
  let E := interval L cE dE
  let hTE : Disjoint T E := disjoint_interval_interval (L := L) 0 _ _
  let Mid := (T ∪ E) \ T
  let g := ManyBody.threeCutEquiv (fun _ : Fin L ↦ Fin q)
    (Finset.subset_union_left : T ⊆ T ∪ E)
  let e := exteriorMiddleEquiv (T → Fin q) (Mid → Fin q) ({v // v ∉ T ∪ E} → Fin q)
  let Nnat := dE - cE
  let aNat := (a + 2 * ell + 1) - cE
  let Lnat := b - (a + 2 * ell + 1)
  let eE := intervalShiftOrderIso
    (show cE ≤ dE by have hp := p.isLt; omega)
    (show dE ≤ L by have hs := s.isLt; omega)
  let ρ : E ≃ ↥((T ∪ E) \ T) :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_sdiff_cancel_left hTE]
  let eM : Fin Nnat ≃ ↥((T ∪ E) \ T) := eE.toEquiv.trans ρ
  let eK := intervalShiftOrderIso
    (show a + 2 * ell ≤ b + 1 by omega)
    (show b + 1 ≤ L by have hs := s.isLt; omega)
  let Mphys := ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore
  let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites Mphys
  let O : Finset ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) :=
    (Finset.univ.erase (Sum.inl (Sum.inl p))).erase (Sum.inl (Sum.inr s))
  let Ret := MPOTensor.actualAffineRetainedConfig Nnat Lnat q aNat
  let RetDim := Fintype.card Ret
  let Nmid := fun (e₀ : Mid) (t : Fin (q * q)) ↦
    ManyBody.placeAlong (X := fun _ ↦ Fin q)
      ⟨fun _ : Fin 1 ↦ e₀, fun x y _ ↦ Subsingleton.elim x y⟩
      (Matrix.single
        (fun _ : Fin 1 ↦ (finProdFinEquiv.symm t).1)
        (fun _ : Fin 1 ↦ (finProdFinEquiv.symm t).2) (1 : ℂ))
  with_reducible_and_instances
    obtain ⟨eL, eR, A, KL, KR, _heL, _heR, hA, hKL, hKR, hNL, hNR, hphysical⟩ :=
      exists_physical_twoMarkerCoefficient_prescribed_middle_decomposition
        WL WR hleft hright hab hb p s Mphys z k i j
  let eConf : (Mid → Fin q) ≃ (Fin Nnat → Fin q) :=
    Equiv.arrowCongr eM.symm (Equiv.refl (Fin q))
  let natPull := Matrix.reindexAlgEquiv ℂ ℂ eConf
  let aK := (a + 2 * ell) - cE
  let Lcore := (b + 1) - (a + 2 * ell)
  have hp := p.isLt
  have hs := s.isLt
  have hpad : aK + Lcore ≤ Nnat := by dsimp only [aK, Lcore, Nnat, cE, dE]; omega
  let inc : ↥Ksites ↪ Mid :=
    ⟨fun x ↦ ⟨x.val, by
        change x.val ∈ (T ∪ E) \ T
        rw [Finset.union_sdiff_cancel_left hTE]
        exact mem_interval.mpr (by
          have hx := mem_interval.mp x.property
          constructor <;> omega)⟩,
      fun x y hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)⟩
  let ME := ManyBody.placeAlong (X := fun _ ↦ Fin q) inc Mphys
  let Hnat := ManyBody.placeAlong (X := fun _ ↦ Fin q) (ManyBody.chainWindow aK hpad) Mcore
  have hME : natPull ME = Hnat := natPull_placeAlong_middleCore hab hb p s Mcore
  let CL : Finset Mid := Finset.univ.filter (fun x : Mid ↦ x.val.val < a + 2 * ell + 1)
  let CR : Finset Mid := Finset.univ.filter (fun x : Mid ↦ b ≤ x.val.val)
  let CLnat : Finset (Fin Nnat) := Finset.univ.filter (fun v : Fin Nnat ↦ eM v ∈ CL)
  let CRnat : Finset (Fin Nnat) := Finset.univ.filter (fun v : Fin Nnat ↦ eM v ∈ CR)
  have hKLnat : ManyBody.IsSupportedOn (natPull KL) CLnat :=
    isSupportedOn_submatrix_equiv eM CL KL hKL
  have hKRnat : ManyBody.IsSupportedOn (natPull KR) CRnat :=
    isSupportedOn_submatrix_equiv eM CR KR hKR
  have hNLnat (t : Fin (q * q)) : ManyBody.IsSupportedOn (natPull (Nmid eL t)) CLnat :=
    isSupportedOn_submatrix_equiv eM CL (Nmid eL t) (hNL t)
  have hNRnat (t : Fin (q * q)) : ManyBody.IsSupportedOn (natPull (Nmid eR t)) CRnat :=
    isSupportedOn_submatrix_equiv eM CR (Nmid eR t) (hNR t)
  let Widx := TwoMarkerMiddleIndex k i j (q * q) (q * q)
  let Psi : Widx → Matrix (Mid → Fin q) (Mid → Fin q) ℂ :=
    fun w ↦ twoMarkerMiddleFactor A (Nmid eL) (Nmid eR) w
  let natPsi : Widx → Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ :=
    fun w ↦ natPull (Psi w)
  have hnatPsi_eq (w : Widx) :
      natPsi w = twoMarkerMiddleFactor (natPull A) (natPull ∘ Nmid eL) (natPull ∘ Nmid eR) w :=
    map_twoMarkerMiddleFactor natPull.toRingEquiv.toMulEquiv.toMonoidHom A (Nmid eL) (Nmid eR) w
  have hAnat : natPull A = z (Sum.inr 1) • Hnat + natPull KL + natPull KR := by
    have hA' : A = z (Sum.inr 1) • ME + KL + KR := hA
    rw [hA', map_add, map_add, map_smul, hME]
  let I := Widx × Ret × Ret
  let n := Fintype.card I
  let enum : I ≃ Fin n := Fintype.equivFin I
  let V : Fin n → Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ := fun r ↦
    collarBlock (L := Lnat) aNat (natPsi (enum.symm r).1)
      (enum.symm r).2.1 (enum.symm r).2.2
  have hcount : n ≤ Fintype.card Widx * RetDim ^ 2 := by
    refine le_of_eq ?_
    simp only [n, I, RetDim, Fintype.card_prod, sq]
  have hMcoreRank : ∀ cut : ℕ, 0 < cut → cut < Lcore →
      Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval Lcore 0 cut) Mcore) ≤ B :=
    (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le Mcore).mp hMcore
  have hV : ∀ r, IsOpenMPS Nnat (q * q) ((B + 2) ^ k) (fun w ↦ V r
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
    intro r
    have hCL : ∀ v ∈ CLnat, v.val < aNat := by
      intro v hv
      have hv' : cE + v.val < a + 2 * ell + 1 := by
        simpa [CLnat, CL, eM, ρ, eE, intervalShiftOrderIso] using hv
      dsimp only [aNat, cE] at hv' ⊢
      omega
    have hCR : 0 < Lnat → ∀ v ∈ CRnat, aNat + Lnat ≤ v.val := by
      intro hLpos v hv
      have hv' : b ≤ cE + v.val := by
        simpa [CRnat, CR, eM, ρ, eE, intervalShiftOrderIso] using hv
      dsimp only [aNat, Lnat, cE] at hLpos hv' ⊢
      omega
    have hbase := isOpenMPS_collarBlock_twoMarkerMiddleFactor (Lnat := Lnat) (aNat := aNat)
      (aK := aK) (Lcore := Lcore) hpad
      (by dsimp only [aK, aNat, cE]; omega) (by dsimp only [aK, Lcore, aNat, Lnat, cE]; omega)
      CLnat CRnat hCL hCR Mcore hMcoreRank (z (Sum.inr 1)) (natPull KL) (natPull KR)
      hKLnat hKRnat (natPull ∘ Nmid eL) (natPull ∘ Nmid eR) hNLnat hNRnat
      (enum.symm r).1 (enum.symm r).2.1 (enum.symm r).2.2
    simpa only [V, hnatPsi_eq, hAnat] using hbase
  let Span : Submodule ℂ (Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ) :=
    Submodule.span ℂ (Set.range V)
  have hPsiSpan (w : Widx) : natPsi w ∈ Span := by
    rw [← sum_collarBlock (L := Lnat) aNat (natPsi w)]
    refine Span.sum_mem fun η _ ↦ Span.sum_mem fun θ _ ↦ ?_
    apply Submodule.subset_span
    refine ⟨enum (w, η, θ), ?_⟩
    simp only [V, enum.symm_apply_apply]
  refine ⟨n, V, hcount, hV, ?_⟩
  intro PL PR hPL hPR F Dphys cPoly
  obtain ⟨Bword, hBword⟩ := hphysical PL PR hPL hPR cPoly
  exact exists_left_factors_of_kronecker_span (fun σ : Fin Nnat → Fin q ↦ σ ∘ eM.symm)
    ((∑ r : Fin (k + 1),
      cPoly r • twoMarkerCoefficient Dphys (WL p) (WR s) r.val i j).reindex
        (g.trans e) (g.trans e))
    Bword Psi V hBword hPsiSpan

/-- The common-family count has a single explicit polynomial base under the
positive local-dimension and degree assumptions. This is a coarse supporting
count for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem actual_common_physical_mpo_card_le
    {L a b ell q k i j n : ℕ}
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (p s : Fin (2 * ell)) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hcount : n ≤ Fintype.card (TwoMarkerMiddleIndex k i j (q * q) (q * q)) *
      Fintype.card (MPOTensor.actualAffineRetainedConfig
        ((b + s.val + 1) - (a + p.val + 1))
        (b - (a + 2 * ell + 1)) q
        ((a + 2 * ell + 1) - (a + p.val + 1))) ^ 2) :
    n ≤ (q * (k + 1)) ^ (8 * ell + 2 * (i + j) + 1) := by
  classical
  let E := interval L (a + p.val + 1) (b + s.val + 1)
  let Z := interval L (a + 2 * ell + 1) b
  let C : Finset E := Finset.univ.filter (fun x : E ↦ x.val ∉ Z)
  let Nnat := (b + s.val + 1) - (a + p.val + 1)
  let aNat := (a + 2 * ell + 1) - (a + p.val + 1)
  let Lnat := b - (a + 2 * ell + 1)
  let R := Fintype.card (MPOTensor.actualAffineRetainedConfig Nnat Lnat q aNat)
  let Widx := TwoMarkerMiddleIndex k i j (q * q) (q * q)
  let m := i + j
  let v := k + 1
  have hp := p.isLt
  have hs := s.isLt
  let eNat := intervalComplementEquiv (T := L)
    (c := a + p.val + 1) (d := b + s.val + 1)
    (u := a + 2 * ell + 1) (v := b) (by omega) (by omega) (by omega)
  let eC : C ≃ ↥(E \ Z) :=
    { toFun := fun x ↦ ⟨x.val.val, Finset.mem_sdiff.mpr
        ⟨x.val.property, (Finset.mem_filter.mp x.property).2⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp x.property).2⟩⟩
      left_inv := fun _ ↦ by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ ↦ by apply Subtype.ext; rfl }
  have hsite : Fintype.card
      {r : Fin Nnat // ¬(aNat ≤ r.val ∧ r.val < aNat + Lnat)} = (E \ Z).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (eNat.trans eC)
  have hR : R = q ^ (E \ Z).card := by
    change Fintype.card
      ({r : Fin Nnat // ¬(aNat ≤ r.val ∧ r.val < aNat + Lnat)} → Fin q) = _
    rw [Fintype.card_fun, Fintype.card_fin, hsite]
  have hRle : R ≤ q ^ (4 * ell) := by
    rw [hR]
    exact pow_le_pow_right' hq (card_selected_middle_sdiff_strict_core_le hab p s)
  have hR2 : R ^ 2 ≤ q ^ (8 * ell) := by
    calc
      R ^ 2 ≤ (q ^ (4 * ell)) ^ 2 := Nat.pow_le_pow_left hRle 2
      _ = q ^ (8 * ell) := by
        rw [← pow_mul, show 4 * ell * 2 = 8 * ell by omega]
  have hwords : Fintype.card Widx ≤ 2 ^ m * q ^ (2 * m) * v ^ (m + 1) := by
    simpa only [pow_two] using card_twoMarkerMiddleIndex_square_le k i j q
  have htwo : 2 ^ m ≤ v ^ m := Nat.pow_le_pow_left (by dsimp only [v]; omega) m
  have hwords' : Fintype.card Widx ≤ q ^ (2 * m) * v ^ (2 * m + 1) := by
    calc
      Fintype.card Widx ≤ 2 ^ m * q ^ (2 * m) * v ^ (m + 1) := hwords
      _ ≤ v ^ m * q ^ (2 * m) * v ^ (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htwo)
      _ = q ^ (2 * m) * (v ^ m * v ^ (m + 1)) := by ac_rfl
      _ = q ^ (2 * m) * v ^ (2 * m + 1) := by
        rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
  have hfactored : Fintype.card Widx * R ^ 2 ≤
      q ^ (8 * ell + 2 * m) * v ^ (2 * m + 1) := by
    calc
      Fintype.card Widx * R ^ 2 ≤
          (q ^ (2 * m) * v ^ (2 * m + 1)) * q ^ (8 * ell) :=
        Nat.mul_le_mul hwords' hR2
      _ = (q ^ (8 * ell) * q ^ (2 * m)) * v ^ (2 * m + 1) := by ac_rfl
      _ = q ^ (8 * ell + 2 * m) * v ^ (2 * m + 1) := by rw [← pow_add]
  have hqexp : q ^ (8 * ell + 2 * m) ≤ q ^ (8 * ell + 2 * m + 1) :=
    pow_le_pow_right' hq (by omega)
  have hvexp : v ^ (2 * m + 1) ≤ v ^ (8 * ell + 2 * m + 1) :=
    pow_le_pow_right' (by dsimp only [v]; omega) (by omega)
  change n ≤ Fintype.card Widx * R ^ 2 at hcount
  calc
    n ≤ q ^ (8 * ell + 2 * m) * v ^ (2 * m + 1) := hcount.trans hfactored
    _ ≤ q ^ (8 * ell + 2 * m + 1) * v ^ (8 * ell + 2 * m + 1) :=
      Nat.mul_le_mul hqexp hvexp
    _ = (q * v) ^ (8 * ell + 2 * m + 1) := (Nat.mul_pow _ _ _).symm

/-- A coarse low-frequency consequence of the fixed-family cardinal estimate.
This supports ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem actual_common_physical_mpo_card_low_frequency_le
    {q k ell i j n : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hell : 1 ≤ ell)
    (hi : i ≤ k / (2 * ell)) (hj : j ≤ k / (2 * ell))
    (hcount : n ≤ (q * (k + 1)) ^ (8 * ell + 2 * (i + j) + 1)) :
    n ≤ (q * k) ^ (20 * ell + 4 * (k / ell)) := by
  have hsum : i + j ≤ 2 * (k / (2 * ell)) := by omega
  have hmul : (i + j) * ell ≤ k := by
    calc
      (i + j) * ell ≤ (2 * (k / (2 * ell))) * ell :=
        Nat.mul_le_mul_right ell hsum
      _ = (k / (2 * ell)) * (2 * ell) := by ac_rfl
      _ ≤ k := Nat.div_mul_le_self k (2 * ell)
  have hfreq : i + j ≤ k / ell :=
    (Nat.le_div_iff_mul_le (by omega : 0 < ell)).mpr hmul
  have hqk : 2 ≤ q * k := by
    have h := Nat.mul_le_mul hq hk
    simpa only [Nat.mul_one] using h
  have hbase : q * (k + 1) ≤ (q * k) ^ 2 := by
    calc
      q * (k + 1) ≤ q * (2 * k) := Nat.mul_le_mul_left q (by omega)
      _ = 2 * (q * k) := by ac_rfl
      _ ≤ (q * k) * (q * k) := Nat.mul_le_mul_right (q * k) hqk
      _ = (q * k) ^ 2 := (pow_two _).symm
  calc
    n ≤ (q * (k + 1)) ^ (8 * ell + 2 * (i + j) + 1) := hcount
    _ ≤ ((q * k) ^ 2) ^ (8 * ell + 2 * (i + j) + 1) :=
      Nat.pow_le_pow_left hbase _
    _ = (q * k) ^ (2 * (8 * ell + 2 * (i + j) + 1)) := (pow_mul _ _ _).symm
    _ ≤ (q * k) ^ (20 * ell + 4 * (k / ell)) :=
      pow_le_pow_right' (by omega) (by omega)

end TNLean.MPS.AreaLaw

end
