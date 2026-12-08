/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBlockPermutation

/-!
# Scalar gauge normalization and regular-module uniqueness for multiplicity-free fusion rings

Provides the general multiplicity-free (`M a x y ≤ 1`) scalar `GL`-gauge toolkit used to classify
coupled-pentagon `L`-symbols across both Fibonacci / Yang–Lee and `Rep(S₃)`:

* `MPSTensor.MPOSymmetry.scalarMultiBlockGauge` and
  `MPSTensor.MPOSymmetry.regaugeMultiBlockLSymbols_scalarMultiBlockGauge`: scalar `GL`-gauge
  families on multiplicity-free multi-block actions.
* `MPSTensor.MPOSymmetry.entry_ne_zero_of_mul_eq_one_subsingleton`: nonvanishing of entries in
  invertible `1 × 1` blocks.
* `MPSTensor.MPOSymmetry.multiBlockLSymbolPermGaugeEquiv_of_unique_orbit`: transport of a single
  `GL`-orbit across a block permutation `σ : Equiv.Perm (Fin s)`.
* `MPSTensor.MPOSymmetry.exists_unitNormalized_multiBlockGaugeEquiv`: unit normalization by scalar
  `GL`-gauge for any multiplicity-free module of a fusion ring with unit-normalized `F`-symbols.
* `MPSTensor.MPOSymmetry.exists_multiBlockLSymbolGaugeEquiv_regular_of_le_one`: unique `GL`-orbit
  on the regular module of every multiplicity-free fusion ring with unit-normalized `F`-symbols.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 6.1 (lines 517–605, 1933–1993).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section MultiplicityFreeGauge

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private def scalarMatGL {n : ℕ} (hn : n ≤ 1) (z : ℂ) (hz : z ≠ 0) : GL (Fin n) ℂ where
  val := Matrix.of fun _ _ ↦ z
  inv := Matrix.of fun _ _ ↦ z⁻¹
  val_inv := by
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    change (∑ k : Fin n, z * z⁻¹) = (1 : Matrix (Fin n) (Fin n) ℂ) i i
    rw [Finset.sum_eq_single i (fun k _ hk ↦ (hk (Fin.ext (by omega))).elim) (by simp),
      Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hz
  inv_val := by
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    change (∑ k : Fin n, z⁻¹ * z) = (1 : Matrix (Fin n) (Fin n) ℂ) i i
    rw [Finset.sum_eq_single i (fun k _ hk ↦ (hk (Fin.ext (by omega))).elim) (by simp),
      Matrix.one_apply_eq]
    exact inv_mul_cancel₀ hz

/-- Scalar `GL`-gauge family on a multiplicity-free (`M a x y ≤ 1`) multi-block action, scaling
each 1-dimensional multiplicity space `(a, x, y)` by `g a x y ≠ 0`. -/
def scalarMultiBlockGauge (hM1 : ∀ a x y, M a x y ≤ 1) (g : Fin r → Fin s → Fin s → ℂ)
    (hg : ∀ a x y, g a x y ≠ 0) : ∀ a x y, GL (Fin (M a x y)) ℂ :=
  fun a x y ↦ scalarMatGL (hM1 a x y) (g a x y) (hg a x y)

/-- Explicit entry formula for regauging a multiplicity-free `MultiBlockLSymbols` family by
`scalarMultiBlockGauge`. -/
theorem regaugeMultiBlockLSymbols_scalarMultiBlockGauge (hM1 : ∀ a x y, M a x y ≤ 1)
    (g : Fin r → Fin s → Fin s → ℂ) (hg : ∀ a x y, g a x y ≠ 0)
    (L : MultiBlockLSymbols Nf M) (a b : Fin r) (x y : Fin s)
    (p : SequentialActionMultiplicity M a b x y)
    (q : FusionActionMultiplicity Nf M a b x y) :
    regaugeMultiBlockLSymbols (scalarMultiBlockGauge hM1 g hg) L a b x y p q =
      g a p.1 y * g b x p.1 * (g q.1 x y)⁻¹ * L a b x y p q := by
  unfold regaugeMultiBlockLSymbols
  have hsub : ∀ {u : Fin r} {v w : Fin s} (i₁ i₂ : Fin (M u v w)), i₁ = i₂ :=
    fun {u v w} i₁ i₂ ↦ Fin.ext (by have := hM1 u v w; omega)
  rw [Finset.sum_eq_single p.2.1 (fun i' _ hi ↦ (hi (hsub i' p.2.1)).elim) (by simp),
    Finset.sum_eq_single p.2.2 (fun j' _ hj ↦ (hj (hsub j' p.2.2)).elim) (by simp),
    Finset.sum_eq_single q.2.1 (fun k' _ hk ↦ (hk (hsub k' q.2.1)).elim) (by simp)]
  rfl

/-- An entry of an invertible matrix between subsingleton index types is nonzero. -/
theorem entry_ne_zero_of_mul_eq_one_subsingleton {α β : Type*} [Fintype β]
    [DecidableEq α] [Subsingleton β]
    {A : Matrix α β ℂ} {K : Matrix β α ℂ} (hAK : A *ₘ K = 1) (p : α) (q : β) :
    A p q ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun hAK p) p
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [Finset.sum_eq_single q (fun r _ hr ↦ (hr (Subsingleton.elim r q)).elim) (by simp), h0,
    zero_mul] at h1
  exact zero_ne_one h1

/-- Transport of a unique `GL`-orbit across a block permutation `σ : Equiv.Perm (Fin s)`. -/
theorem multiBlockLSymbolPermGaugeEquiv_of_unique_orbit {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (σ : Equiv.Perm (Fin s)) (hM : M₀ = permuteMultiplicity σ M₁)
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F)
    (hUniq : ∀ L' : MultiBlockLSymbols Nf M₁,
      L' ∈ MultiBlockCoupledPentagonLocus F → MultiBlockLSymbolGaugeEquiv L' L₁) :
    MultiBlockLSymbolPermGaugeEquiv L₀ L₁ := by
  subst hM
  have hM' : permuteMultiplicity σ.symm (permuteMultiplicity σ M₁) = M₁ := by
    funext a x y; simp [permuteMultiplicity]
  have hCast : ∀ {M' : Fin r → Fin s → Fin s → ℕ} (h : M' = M₁)
      (L : MultiBlockLSymbols Nf M'),
      L ∈ MultiBlockCoupledPentagonLocus F →
      (h ▸ L : MultiBlockLSymbols Nf M₁) ∈ MultiBlockCoupledPentagonLocus F := by
    rintro _ rfl L hL; exact hL
  let L₂ : MultiBlockLSymbols Nf M₁ := hM' ▸ permuteMultiBlockLSymbols σ.symm L₀
  have hL₂_mem : L₂ ∈ MultiBlockCoupledPentagonLocus F :=
    hCast hM' (permuteMultiBlockLSymbols σ.symm L₀)
      ⟨isInvertibleMultiBlockLSymbol_permute σ.symm hL₀.1,
        multiBlockCoupledPentagon_permute σ.symm hL₀.2⟩
  have h20 : MultiBlockLSymbolPermGaugeEquiv L₂ L₀ := by
    refine ⟨σ.symm, hM'.symm, ?_⟩
    have hrec : ∀ {M' : Fin r → Fin s → Fin s → ℕ} (h : M' = M₁)
        (L : MultiBlockLSymbols Nf M'),
        h.symm ▸ (h ▸ L : MultiBlockLSymbols Nf M₁) = L := by
      rintro _ rfl _; rfl
    rw [hrec hM' (permuteMultiBlockLSymbols σ.symm L₀)]
    exact MultiBlockLSymbolGaugeEquiv.refl _
  have h21 : MultiBlockLSymbolPermGaugeEquiv L₂ L₁ :=
    ⟨Equiv.refl _, rfl, hUniq L₂ hL₂_mem⟩
  exact h20.symm.trans h21

/-- **Unit normalization on any multiplicity-free module:** if `L` belongs to
`MultiBlockCoupledPentagonLocus F` on a multiplicity-free module `M` of a fusion ring with unit
`e`, `M e x y = δ_{x,y}`, and `F^{e,e,c}_c = F^{a,e,e}_a = 1`, then `L` is `GL`-gauge equivalent
to a solution `L'` whose unit blocks `L' e c` and `L' a e` are identically `1`. -/
theorem exists_unitNormalized_multiBlockGaugeEquiv {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (hM1 : ∀ a x y, M a x y ≤ 1) {F : FusionFSymbols Nf}
    (hFee : ∀ c p q, F e e c c p q = 1) (hFae : ∀ a p q, F a e e a p q = 1)
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    ∃ L' : MultiBlockLSymbols Nf M,
      L' ∈ MultiBlockCoupledPentagonLocus F ∧
      MultiBlockLSymbolGaugeEquiv L' L ∧
      (∀ c x y p q, L' e c x y p q = 1) ∧
      (∀ a x y p q, L' a e x y p q = 1) := by
  have hsubM : ∀ {u : Fin r} {v w : Fin s} (i₁ i₂ : Fin (M u v w)), i₁ = i₂ :=
    fun {u v w} i₁ i₂ ↦ Fin.ext (by have := hM1 u v w; omega)
  have hMe_eq : ∀ {u v : Fin s}, Fin (M e u v) → u = v := fun {u v} i ↦ by
    by_contra hne; have h0 : M e u v = 0 := by rw [hMe]; simp [hne]
    exact Nat.not_lt_zero i.val (h0 ▸ i.isLt)
  have hNf_el : ∀ {b c : Fin r}, Fin (Nf e b c) → c = b := fun {b c} μ ↦ by
    by_contra hne; have h0 : Nf e b c = 0 := by rw [(hN.isFusionUnit b c).1]; simp [hne]
    exact Nat.not_lt_zero μ.val (h0 ▸ μ.isLt)
  have hNf_er : ∀ {a c : Fin r}, Fin (Nf a e c) → c = a := fun {a c} μ ↦ by
    by_contra hne; have h0 : Nf a e c = 0 := by rw [(hN.isFusionUnit a c).2]; simp [hne]
    exact Nat.not_lt_zero μ.val (h0 ▸ μ.isLt)
  have hsubNf_e : ∀ {b c : Fin r} (μ₁ μ₂ : Fin (Nf e b c)), μ₁ = μ₂ := fun {b c} μ₁ μ₂ ↦ by
    have hle : Nf e b c ≤ 1 := by rw [(hN.isFusionUnit b c).1]; split_ifs <;> omega
    exact Fin.ext (by omega)
  have hsubNf_er : ∀ {a c : Fin r} (μ₁ μ₂ : Fin (Nf a e c)), μ₁ = μ₂ := fun {a c} μ₁ μ₂ ↦ by
    have hle : Nf a e c ≤ 1 := by rw [(hN.isFusionUnit a c).2]; split_ifs <;> omega
    exact Fin.ext (by omega)
  have hi0 : ∀ u : Fin s, Fin (M e u u) := fun u ↦ ⟨0, by rw [hMe]; simp⟩
  have hμ0 : ∀ u : Fin r, Fin (Nf e u u) := fun u ↦ ⟨0, by rw [(hN.isFusionUnit u u).1]; simp⟩
  have hν0 : ∀ u : Fin r, Fin (Nf u e u) := fun u ↦ ⟨0, by rw [(hN.isFusionUnit u u).2]; simp⟩
  have hL_ec_ne : ∀ (c : Fin r) (x y : Fin s) (p : SequentialActionMultiplicity M e c x y)
      (q : FusionActionMultiplicity Nf M e c x y), L e c x y p q ≠ 0 := by
    intro c x y p q
    obtain ⟨K, hLK, _⟩ := hL.1 e c x y
    have hsubQ : Subsingleton (FusionActionMultiplicity Nf M e c x y) :=
      ⟨fun ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩ ↦ by
        have hc₁ : c₁ = c := hNf_el μ₁; have hc₂ : c₂ = c := hNf_el μ₂
        subst hc₁; subst hc₂; rw [hsubM k₁ k₂, hsubNf_e μ₁ μ₂]⟩
    exact entry_ne_zero_of_mul_eq_one_subsingleton hLK p q
  have hL_ae_ne : ∀ (a : Fin r) (x y : Fin s) (p : SequentialActionMultiplicity M a e x y)
      (q : FusionActionMultiplicity Nf M a e x y), L a e x y p q ≠ 0 := by
    intro a x y p q
    obtain ⟨K, hLK, _⟩ := hL.1 a e x y
    have hsubQ : Subsingleton (FusionActionMultiplicity Nf M a e x y) :=
      ⟨fun ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩ ↦ by
        have hc₁ : c₁ = a := hNf_er μ₁; have hc₂ : c₂ = a := hNf_er μ₂
        subst hc₁; subst hc₂; rw [hsubM k₁ k₂, hsubNf_er μ₁ μ₂]⟩
    exact entry_ne_zero_of_mul_eq_one_subsingleton hLK p q
  let diag (u : Fin s) : ℂ := L e e u u ⟨u, hi0 u, hi0 u⟩ ⟨e, hi0 u, hμ0 e⟩
  have hdiag_ne : ∀ u : Fin s, diag u ≠ 0 := fun u ↦ hL_ec_ne e u u _ _
  have hL_ec_eq : ∀ (c : Fin r) (x y : Fin s) (p : SequentialActionMultiplicity M e c x y)
      (q : FusionActionMultiplicity Nf M e c x y), L e c x y p q = diag y := by
    intro c x y ⟨z, i, j⟩ ⟨c', k, μ⟩
    have hz : z = y := hMe_eq i; have hc' : c' = c := hNf_el μ
    subst z; subst c'
    have hpent := hL.2 e e c c c x y y y (hi0 y) (hi0 y) j k (hμ0 c) (hμ0 c)
    rw [Finset.sum_eq_single e (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun η _ ↦ (hv (hNf_el η)).elim) (by simp),
      Finset.sum_eq_single (hi0 y) (fun n _ hn ↦ (hn (hsubM n _)).elim) (by simp),
      Finset.sum_eq_single (hμ0 e) (fun η _ hη ↦ (hη (hsubNf_e η _)).elim) (by simp),
      Finset.sum_eq_single (hμ0 c) (fun χ' _ hχ ↦ (hχ (hsubNf_e χ' _)).elim) (by simp),
      Finset.sum_eq_single j (fun l _ hl ↦ (hl (hsubM l j)).elim) (by simp),
      hFee, mul_one] at hpent
    have hne := hL_ec_ne c x y ⟨y, hi0 y, j⟩ ⟨c, k, hμ0 c⟩
    have hsq : diag y * L e c x y ⟨y, hi0 y, j⟩ ⟨c, k, hμ0 c⟩ =
        L e c x y ⟨y, hi0 y, j⟩ ⟨c, k, hμ0 c⟩ * L e c x y ⟨y, hi0 y, j⟩ ⟨c, k, hμ0 c⟩ := by
      simpa only [diag, hsubM j k] using hpent
    rw [hsubM i (hi0 y), hsubNf_e μ (hμ0 c)]
    exact (mul_right_cancel₀ hne hsq).symm
  have hL_ae_eq : ∀ (a : Fin r) (x y : Fin s) (p : SequentialActionMultiplicity M a e x y)
      (q : FusionActionMultiplicity Nf M a e x y), L a e x y p q = diag x := by
    intro a x y ⟨z, i, j⟩ ⟨c', k, μ⟩
    have hz : z = x := (hMe_eq j).symm; have hc' : c' = a := hNf_er μ
    subst z; subst c'
    have hpent := hL.2 a e e a e x y x x i (hi0 x) (hi0 x) k (hμ0 e) (hν0 a)
    rw [Finset.sum_eq_single a (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun η _ ↦ (hv (hNf_er η)).elim) (by simp),
      Finset.sum_eq_single i (fun n _ hn ↦ (hn (hsubM n i)).elim) (by simp),
      Finset.sum_eq_single (hν0 a) (fun η _ hη ↦ (hη (hsubNf_er η _)).elim) (by simp),
      Finset.sum_eq_single (hν0 a) (fun χ' _ hχ ↦ (hχ (hsubNf_er χ' _)).elim) (by simp),
      Finset.sum_eq_single (hi0 x) (fun l _ hl ↦ (hl (hsubM l _)).elim) (by simp),
      hFae, mul_one] at hpent
    have hne := hL_ae_ne a x y ⟨x, i, hi0 x⟩ ⟨a, k, hν0 a⟩
    have hsq : L a e x y ⟨x, i, hi0 x⟩ ⟨a, k, hν0 a⟩ * L a e x y ⟨x, i, hi0 x⟩ ⟨a, k, hν0 a⟩ =
        diag x * L a e x y ⟨x, i, hi0 x⟩ ⟨a, k, hν0 a⟩ := by
      simpa only [diag, hsubM i k] using hpent
    rw [hsubM j (hi0 x), hsubNf_er μ (hν0 a)]
    exact mul_right_cancel₀ hne hsq
  let g : Fin r → Fin s → Fin s → ℂ := fun a u _ ↦ if a = e then (diag u)⁻¹ else 1
  have hg : ∀ a u v, g a u v ≠ 0 := fun a u _ ↦ by
    dsimp only [g]; split_ifs
    · exact inv_ne_zero (hdiag_ne u)
    · exact one_ne_zero
  let G := scalarMultiBlockGauge hM1 g hg
  refine ⟨regaugeMultiBlockLSymbols G L, multiBlockCoupledPentagon_regauge_invariant F G L hL,
    ⟨G, rfl⟩, ?_, ?_⟩
  · intro c x y ⟨z, i, j⟩ ⟨c', k, μ⟩
    rw [regaugeMultiBlockLSymbols_scalarMultiBlockGauge, hL_ec_eq c x y ⟨z, i, j⟩ ⟨c', k, μ⟩]
    have hz : z = y := hMe_eq i; have hc' : c' = c := hNf_el μ
    subst z; subst c'
    simp only [g, ↓reduceIte]
    by_cases hc : c = e <;> simp [hc, hdiag_ne]
  · intro a x y ⟨z, i, j⟩ ⟨c', k, μ⟩
    rw [regaugeMultiBlockLSymbols_scalarMultiBlockGauge, hL_ae_eq a x y ⟨z, i, j⟩ ⟨c', k, μ⟩]
    have hz : z = x := (hMe_eq j).symm; have hc' : c' = a := hNf_er μ
    subst z; subst c'
    simp only [g, ↓reduceIte]
    by_cases ha : a = e <;> simp [ha, hdiag_ne]

/-- **Unique `GL`-orbit on the regular module of any multiplicity-free fusion ring:** for any
multiplicity-free fusion ring `Nf` with unit `e` and unit-normalized `F : FusionFSymbols Nf`, any
two solutions `L₁, L₂ ∈ MultiBlockCoupledPentagonLocus (M := Nf) F` are `GL`-gauge equivalent.
Setting `x = e` in the coupled pentagon after normalizing `L^{a,b}_{e,c} = 1` forces
`L a b c y * F a b c y = 1` on every block. -/
theorem exists_multiBlockLSymbolGaugeEquiv_regular_of_le_one {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hN1 : ∀ a b c, Nf a b c ≤ 1)
    {F : FusionFSymbols Nf}
    (hFee : ∀ c p q, F e e c c p q = 1) (hFae : ∀ a p q, F a e e a p q = 1)
    {L₁ L₂ : MultiBlockLSymbols Nf Nf}
    (hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus F) (hL₂ : L₂ ∈ MultiBlockCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv L₁ L₂ := by
  have hMe : ∀ x y : Fin r, Nf e x y = if x = y then 1 else 0 := fun x y ↦ by
    rw [(hN.isFusionUnit x y).1]; simp only [eq_comm]
  have hsubN : ∀ {u v w : Fin r} (i₁ i₂ : Fin (Nf u v w)), i₁ = i₂ :=
    fun {u v w} i₁ i₂ ↦ Fin.ext (by have := hN1 u v w; omega)
  have hN_er : ∀ {a c : Fin r}, Fin (Nf a e c) → c = a := fun {a c} μ ↦ by
    by_contra hne; have h0 : Nf a e c = 0 := by rw [(hN.isFusionUnit a c).2]; simp [hne]
    exact Nat.not_lt_zero μ.val (h0 ▸ μ.isLt)
  have hν0 : ∀ u : Fin r, Fin (Nf u e u) := fun u ↦ ⟨0, by rw [(hN.isFusionUnit u u).2]; simp⟩
  have hcanon : ∀ L : MultiBlockLSymbols Nf Nf, L ∈ MultiBlockCoupledPentagonLocus F →
      ∃ L' : MultiBlockLSymbols Nf Nf,
        L' ∈ MultiBlockCoupledPentagonLocus F ∧ MultiBlockLSymbolGaugeEquiv L' L ∧
        ∀ (a b c y : Fin r) (p : SequentialActionMultiplicity Nf a b c y)
          (f : Fin r) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f y)),
          (∑ q : FusionActionMultiplicity Nf Nf a b c y,
            L' a b c y p q * F a b c y ⟨q.1, q.2.2, q.2.1⟩ ⟨f, μ, ν⟩) =
            if p.1 = f then 1 else 0 := by
    intro L hL
    obtain ⟨L₀, hL₀, hEq₀, hU₁, hU₂⟩ :=
      exists_unitNormalized_multiBlockGaugeEquiv hN hMe hN1 hFee hFae hL
    have hL₀_e_ne : ∀ (a b c : Fin r) (hab : 0 < Nf a b c),
        L₀ a b e c ⟨b, ⟨0, hab⟩, hν0 b⟩ ⟨c, hν0 c, ⟨0, hab⟩⟩ ≠ 0 := by
      intro a b c hab
      obtain ⟨K, hLK, _⟩ := hL₀.1 a b e c
      have hsubQ : Subsingleton (FusionActionMultiplicity Nf Nf a b e c) :=
        ⟨fun ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩ ↦ by
          have hc₁ : c₁ = c := (hN_er k₁).symm; have hc₂ : c₂ = c := (hN_er k₂).symm
          subst hc₁; subst hc₂; rw [hsubN k₁ k₂, hsubN μ₁ μ₂]⟩
      exact entry_ne_zero_of_mul_eq_one_subsingleton hLK _ _
    let g : Fin r → Fin r → Fin r → ℂ := fun a b c ↦
      if a = e ∨ b = e then 1
      else if hab : 0 < Nf a b c then
        (L₀ a b e c ⟨b, ⟨0, hab⟩, hν0 b⟩ ⟨c, hν0 c, ⟨0, hab⟩⟩)⁻¹
      else 1
    have hg : ∀ a b c, g a b c ≠ 0 := fun a b c ↦ by
      dsimp only [g]; split_ifs with h1 h2
      · exact one_ne_zero
      · exact inv_ne_zero (hL₀_e_ne a b c h2)
      · exact one_ne_zero
    let G := scalarMultiBlockGauge hN1 g hg
    let L' := regaugeMultiBlockLSymbols G L₀
    have hL'_mem : L' ∈ MultiBlockCoupledPentagonLocus F :=
      multiBlockCoupledPentagon_regauge_invariant F G L₀ hL₀
    have hL'_e : ∀ (a b c : Fin r) (p : SequentialActionMultiplicity Nf a b e c)
        (q : FusionActionMultiplicity Nf Nf a b e c), L' a b e c p q = 1 := by
      intro a b c ⟨z, i, j⟩ ⟨c', k, μ⟩
      have hz : z = b := hN_er j; have hc' : c' = c := (hN_er k).symm
      subst z; subst c'
      change regaugeMultiBlockLSymbols G L₀ a b e c ⟨b, i, j⟩ ⟨c, k, μ⟩ = 1
      rw [regaugeMultiBlockLSymbols_scalarMultiBlockGauge]
      have hgb : g b e b = 1 := by simp [g]
      have hgc : g c e c = 1 := by simp [g]
      rw [hgb, hgc, mul_one, inv_one, mul_one]
      by_cases hae : a = e
      · subst hae; simp [g, hU₁]
      · by_cases hbe : b = e
        · subst hbe; simp [g, hU₂]
        · have hab : 0 < Nf a b c := Nat.pos_of_ne_zero (Fin.pos i).ne'
          simp only [g, hae, hbe, or_self, ↓reduceIte, hab, ↓reduceDIte]
          rw [hsubN i ⟨0, hab⟩, hsubN j (hν0 b), hsubN k (hν0 c), hsubN μ ⟨0, hab⟩,
            inv_mul_cancel₀ (hL₀_e_ne a b c hab)]
    refine ⟨L', hL'_mem, MultiBlockLSymbolGaugeEquiv.trans ⟨G, rfl⟩ hEq₀, ?_⟩
    intro a b c y ⟨z, i, j⟩ f μ ν
    have hpent := hL'_mem.2 a b c y f e y z c i j (hν0 c) (hν0 y) μ ν
    have hLHS : (∑ q : FusionActionMultiplicity Nf Nf a b c y,
        L' a b c y ⟨z, i, j⟩ q * F a b c y ⟨q.1, q.2.2, q.2.1⟩ ⟨f, μ, ν⟩) =
        ∑ v : Fin r, ∑ n : Fin (Nf v c y), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c y),
          L' a b c y ⟨z, i, j⟩ ⟨v, n, η⟩ * L' v c e y ⟨c, n, hν0 c⟩ ⟨y, hν0 y, χ'⟩ *
            F a b c y ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Finset.sum_eq_single n (fun χ' _ hχ ↦ (hχ (hsubN χ' n)).elim) (by simp),
        hL'_e v c y _ _, mul_one]
    rw [hLHS, hpent]
    by_cases hzf : z = f
    · subst hzf; simp only [↓reduceIte]
      rw [Finset.sum_eq_single (hν0 z) (fun l _ hl ↦ (hl (hsubN l _)).elim) (by simp),
        hL'_e b c z _ _, hL'_e a z y _ _, mul_one]
    · simp only [hzf, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ (hzf (hN_er l)).elim
  obtain ⟨L₁', hL₁', hEq₁, hF₁⟩ := hcanon L₁ hL₁
  obtain ⟨L₂', hL₂', hEq₂, hF₂⟩ := hcanon L₂ hL₂
  have hEq' : L₁' = L₂' := by
    funext a b c y
    obtain ⟨K₂, _, hK₂L₂⟩ := hL₂'.1 a b c y
    let Fmat : Matrix (FusionActionMultiplicity Nf Nf a b c y)
        (SequentialActionMultiplicity Nf a b c y) ℂ :=
      Matrix.of fun q p ↦ F a b c y ⟨q.1, q.2.2, q.2.1⟩ ⟨p.1, p.2.2, p.2.1⟩
    have h1F : L₁' a b c y *ₘ Fmat = 1 := by
      ext ⟨z, i, j⟩ ⟨f, i', j'⟩
      change (∑ q, L₁' a b c y ⟨z, i, j⟩ q * F a b c y ⟨q.1, q.2.2, q.2.1⟩ ⟨f, j', i'⟩) =
        (1 : Matrix (SequentialActionMultiplicity Nf a b c y)
          (SequentialActionMultiplicity Nf a b c y) ℂ) ⟨z, i, j⟩ ⟨f, i', j'⟩
      rw [hF₁ a b c y ⟨z, i, j⟩ f j' i', Matrix.one_apply]
      by_cases hzf : z = f
      · subst hzf; rw [hsubN i i', hsubN j j']; simp
      · have hne : (⟨z, i, j⟩ : SequentialActionMultiplicity Nf a b c y) ≠ ⟨f, i', j'⟩ :=
          fun h ↦ hzf (Sigma.mk.inj_iff.mp h).1
        simp [hzf, hne]
    have h2F : L₂' a b c y *ₘ Fmat = 1 := by
      ext ⟨z, i, j⟩ ⟨f, i', j'⟩
      change (∑ q, L₂' a b c y ⟨z, i, j⟩ q * F a b c y ⟨q.1, q.2.2, q.2.1⟩ ⟨f, j', i'⟩) =
        (1 : Matrix (SequentialActionMultiplicity Nf a b c y)
          (SequentialActionMultiplicity Nf a b c y) ℂ) ⟨z, i, j⟩ ⟨f, i', j'⟩
      rw [hF₂ a b c y ⟨z, i, j⟩ f j' i', Matrix.one_apply]
      by_cases hzf : z = f
      · subst hzf; rw [hsubN i i', hsubN j j']; simp
      · have hne : (⟨z, i, j⟩ : SequentialActionMultiplicity Nf a b c y) ≠ ⟨f, i', j'⟩ :=
          fun h ↦ hzf (Sigma.mk.inj_iff.mp h).1
        simp [hzf, hne]
    have hK₂F : K₂ = Fmat := by
      calc K₂ = K₂ *ₘ (L₂' a b c y *ₘ Fmat) := by rw [h2F, Matrix.mul_one]
        _ = (K₂ *ₘ L₂' a b c y) *ₘ Fmat := (Matrix.mul_assoc _ _ _).symm
        _ = Fmat := by rw [hK₂L₂, Matrix.one_mul]
    calc L₁' a b c y = L₁' a b c y *ₘ (K₂ *ₘ L₂' a b c y) := by rw [hK₂L₂, Matrix.mul_one]
      _ = (L₁' a b c y *ₘ Fmat) *ₘ L₂' a b c y := by rw [hK₂F, Matrix.mul_assoc]
      _ = L₂' a b c y := by rw [h1F, Matrix.one_mul]
  exact hEq₁.symm.trans (hEq' ▸ hEq₂)

end MultiplicityFreeGauge

end MPSTensor.MPOSymmetry
