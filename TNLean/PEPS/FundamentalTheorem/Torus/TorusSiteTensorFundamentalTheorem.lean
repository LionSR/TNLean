/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Torus.SquareFundamentalTheorem
public import TNLean.PEPS.Tensor.Torus.TorusOperatorString
import TNLean.PEPS.FundamentalTheorem.Torus.TorusArcWindowFundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Torus.Window.CornerRegion
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.BlockRangeCoincidence

/-!
# The Fundamental Theorem for one normal site tensor on all tori

A site tensor `a` with four virtual legs defines a PEPS on the torus of every size. Two normal
site tensors define the same PEPS for all sizes if and only if they are related by one horizontal
matrix `X` and one vertical matrix `Y`, which are unique up to scalars.

* `gaugeSiteTensor`: the action of `X⁻¹ ⊗ Y⁻¹ ⊗ X ⊗ Y` on the virtual legs.
* `torusSiteState_forall_eq_iff_exists_gaugeSiteTensor`: the theorem for all sizes.
* `IsNormalSiteTensor.gaugeSiteTensor_unique`: uniqueness.

## References

* arXiv:2011.12127, lines 1949–1962
* arXiv:1804.04964, `Papers/1804.04964/paper_normal.tex`, lines 2297–2444
-/

@[expose] public section

open ManyBody (Edge)
open scoped Matrix

namespace TNLean.PEPS

variable {width height d D Da Db L K : ℕ} [NeZero width] [NeZero height]

private theorem eq_one_of_forall_pow_mul_eq_one {lam : ℂ} {m n : ℕ}
    (h : ∀ i j : ℕ, lam ^ ((m + i) * (n + j)) = 1) : lam = 1 := by
  have hrow : ∀ i, lam ^ (m + i) = 1 := fun i ↦ by
    have h1 : lam ^ ((m + i) * (n + 0 + 1)) = 1 := h i 1
    rwa [mul_add, pow_add, h i 0, one_mul, mul_one] at h1
  have h1 : lam ^ (m + 0 + 1) = 1 := hrow 1
  rwa [pow_add, hrow 0, one_mul, pow_one] at h1

/-- The action `(X⁻¹ ⊗ Y⁻¹ ⊗ X ⊗ Y)` on the virtual legs of a site tensor whose legs
are listed as top, right, down, left: `Y` on top, `X⁻¹` on the right, `Y⁻¹` below and `X` on the
left. Source: arXiv:2011.12127, line 1961. -/
noncomputable def gaugeSiteTensor (X Y : GL (Fin D) ℂ)
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ :=
  fun t r u l s ↦ ∑ ξ : Fin 4 → Fin D,
    Y.val t (ξ 0) * (X⁻¹).val (ξ 1) r * (Y⁻¹).val (ξ 2) u * X.val l (ξ 3) *
      b (ξ 0) (ξ 1) (ξ 2) (ξ 3) s

/-- The PEPS of a site tensor on the torus with arbitrary positive periods `width` and `height`:
one horizontal and one vertical bond starts at every site, and parallel bonds and self-loops at
the periods two and one are kept. -/
def torusSiteState (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ)
    (σ : TorusVertex width height → Fin d) : ℂ :=
  torusBondNetwork (fun v c ↦ a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v)) 1 1

/-- For periods at least three this is the PEPS on the simple torus graph. -/
theorem torusSiteState_eq_stateCoeff [Fact (2 < width)] [Fact (2 < height)]
    (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) (σ : TorusVertex width height → Fin d) :
    torusSiteState a σ = stateCoeff (torusSiteTensor a) σ :=
  (stateCoeff_torusSiteTensor_eq_torusBondNetwork a σ).symm

/-- A gauge on the bonds does not change the state, at any period: on every bond a matrix meets
its inverse. Source: arXiv:2011.12127, line 1443. -/
theorem torusSiteState_gaugeSiteTensor (X Y : GL (Fin D) ℂ)
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) (σ : TorusVertex width height → Fin d) :
    torusSiteState (gaugeSiteTensor X Y b) σ = torusSiteState b σ := by
  let φ : (TorusVertex width height → Fin D × Fin D × Fin D × Fin D) ≃
      (TorusVertex width height → Fin 4 → Fin D) :=
    { toFun := fun β v ↦
        ![(β v).2.2.2, (β v).1, (β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1]
      invFun := fun C v ↦ (C v 1, C (v.1 + 1, v.2) 3, C (v.1, v.2 + 1) 2, C v 0)
      left_inv := fun β ↦ funext fun v ↦ by simp
      right_inv := fun C ↦ funext fun v ↦ by funext i; fin_cases i <;> simp }
  have hbond : ∀ (Z : GL (Fin D) ℂ) (i j : Fin D),
      (1 : Matrix (Fin D) (Fin D) ℂ) j i = ∑ k, (Z⁻¹).val i k * Z.val k j := fun Z i j ↦ by
    rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply,
      Matrix.one_apply]
    simp only [eq_comm]
  have hweight : ∀ β : TorusVertex width height → Fin D × Fin D × Fin D × Fin D,
      ∏ v, (1 : Matrix (Fin D) (Fin D) ℂ) (β v).2.1 (β v).1 *
          (1 : Matrix (Fin D) (Fin D) ℂ) (β v).2.2.2 (β v).2.2.1 =
        ∑ hb : TorusVertex width height → Fin D, ∑ vb : TorusVertex width height → Fin D,
          ∏ v, Y.val (vb v) (φ β v 0) * (X⁻¹).val (φ β v 1) (hb v) *
            (Y⁻¹).val (φ β v 2) (vb (v.1, v.2 - 1)) * X.val (hb (v.1 - 1, v.2)) (φ β v 3) :=
      fun β ↦ by
    rw [Finset.prod_congr rfl fun v _ ↦ by
      rw [hbond X (β v).1 (β v).2.1, hbond Y (β v).2.2.1 (β v).2.2.2]]
    simp only [Finset.prod_mul_distrib, Fintype.prod_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun hb _ ↦ Finset.sum_congr rfl fun vb _ ↦ ?_
    have h1 := prod_torus_sub_fst (width := width) (height := height)
      fun _ u ↦ X.val (hb u) (β u).2.1
    have h2 := prod_torus_sub_snd (width := width) (height := height)
      fun _ u ↦ (Y⁻¹).val (β u).2.2.1 (vb u)
    change _ = (∏ v, Y.val (vb v) (β v).2.2.2) * (∏ v, (X⁻¹).val (β v).1 (hb v)) *
      (∏ v : TorusVertex width height,
        (Y⁻¹).val (β (v.1, v.2 - 1)).2.2.1 (vb (v.1, v.2 - 1))) *
      ∏ v : TorusVertex width height, X.val (hb (v.1 - 1, v.2)) (β (v.1 - 1, v.2)).2.1
    rw [h1, h2]
    ring
  unfold torusSiteState
  rw [torusBondNetwork_one]
  unfold torusBondNetwork
  simp only [gaugeSiteTensor, Fintype.prod_sum, Pi.one_apply, hweight, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun hb _ ↦ Eq.trans ?_ Finset.sum_comm) Finset.sum_comm
  refine Finset.sum_congr rfl fun vb _ ↦ (Fintype.sum_equiv φ _ _ fun β ↦ ?_).symm
  exact Finset.prod_mul_distrib.symm

/-- A scalar on the site tensor becomes its power at the number of sites. -/
theorem torusSiteState_const_mul {a b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ}
    {lam : ℂ} (h : ∀ t r u l s, a t r u l s = lam * b t r u l s)
    (σ : TorusVertex width height → Fin d) :
    torusSiteState a σ = lam ^ (width * height) * torusSiteState b σ := by
  simp only [torusSiteState, torusBondNetwork, h, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [Fact (2 < width)] [Fact (2 < height)]

private theorem uniform (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    TorusUniformBondDim (torusSiteTensor (width := width) (height := height) b).bondDim
      ((torusSiteTensor (width := width) (height := height) b).bondDim (torusRightEdge 0))
      ((torusSiteTensor (width := width) (height := height) b).bondDim (torusUpEdge 0)) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem fourLegBondDim_eq (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) (i : Fin 4) :
    torusFourLegBondDim (torusSiteTensor (width := width) (height := height) b) i = D := by
  fin_cases i <;> rfl

private def cfg (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    (Fin 4 → Fin D) ≃ ((i : Fin 4) →
      Fin (torusFourLegBondDim (torusSiteTensor (width := width) (height := height) b) i)) :=
  Equiv.piCongrRight fun i ↦ finCongr (fourLegBondDim_eq b i).symm

private theorem component_cfg (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ)
    (p : TorusVertex width height) (ξ : Fin 4 → Fin D) (s : Fin d) :
    (torusSiteTensor b).component p (torusFourLegConfigEquiv _ (uniform b) p (cfg b ξ)) s =
      b (ξ 0) (ξ 1) (ξ 2) (ξ 3) s := by
  have h := fun i ↦ torusFourLegConfigEquiv_apply_leg _ (uniform b) p (cfg b ξ) i
  change b (torusFourLegConfigEquiv _ (uniform b) p (cfg b ξ) (torusIncidentLeg p 0))
    (torusFourLegConfigEquiv _ (uniform b) p (cfg b ξ) (torusIncidentLeg p 1))
    (torusFourLegConfigEquiv _ (uniform b) p (cfg b ξ) (torusIncidentLeg p 2))
    (torusFourLegConfigEquiv _ (uniform b) p (cfg b ξ) (torusIncidentLeg p 3)) s = _
  rw [h 0, h 1, h 2, h 3]
  rfl

private theorem gaugeVertex_cfg (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ)
    (X Y : GL (Fin D) ℂ) (p : TorusVertex width height) (η : Fin 4 → Fin D) (s : Fin d) :
    gaugeVertex (torusSiteTensor b) (torusEdgeGaugeOfHV _ (uniform b) X Y) p
      (torusFourLegConfigEquiv _ (uniform b) p (cfg b η)) s =
      gaugeSiteTensor X Y b (η 0) (η 1) (η 2) (η 3) s := by
  refine (gaugeVertex_torusEdgeGaugeOfHV_fourLeg _ (uniform b) X Y p (cfg b η) s).trans ?_
  rw [← (cfg b).sum_comp]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [component_cfg]
  rfl

private theorem isTorusTranslationInvariant_torusSiteTensor
    (b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) :
    IsTorusTranslationInvariant (torusSiteTensor (width := width) (height := height) b) := by
  have h := isTorusTranslationInvariant_torusFourLegTensor
    (torusSiteTensor (width := width) (height := height) b) (uniform b)
    fun x ↦ b ((cfg b).symm x 0) ((cfg b).symm x 1) ((cfg b).symm x 2) ((cfg b).symm x 3)
  convert h using 1
  refine congrArg (Tensor.mk _) ?_
  funext p η s
  obtain ⟨ξ, rfl⟩ := ((cfg b).trans (torusFourLegConfigEquiv _ (uniform b) p)).surjective η
  exact (component_cfg b p ξ s).trans (by simp)

/-- The local relation at one site is the relation of the two tensors on every torus. -/
private theorem forall_component_eq_iff {a b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ}
    {X Y : GL (Fin D) ℂ} {lam : ℂ} :
    (∀ (v : TorusVertex width height)
      (η : LocalVirtualConfig (torusSiteTensor (width := width) (height := height) a) v)
      (s : Fin d), (torusSiteTensor a).component v η s =
        lam * gaugeVertex (torusSiteTensor b) (torusEdgeGaugeOfHV _ (uniform b) X Y) v η s) ↔
      ∀ t r u l s, a t r u l s = lam * gaugeSiteTensor X Y b t r u l s := by
  constructor
  · intro h t r u l s
    have h1 := h 0 (torusFourLegConfigEquiv _ (uniform b) 0 (cfg b ![t, r, u, l])) s
    rw [gaugeVertex_cfg] at h1
    exact (component_cfg a 0 ![t, r, u, l] s).symm.trans h1
  · intro h v η s
    obtain ⟨ξ, rfl⟩ := ((cfg b).trans (torusFourLegConfigEquiv _ (uniform b) v)).surjective η
    refine (component_cfg a v ξ s).trans ((h _ _ _ _ s).trans ?_)
    exact congrArg (lam * ·) (gaugeVertex_cfg b X Y v ξ s).symm

/-- **Normal site tensors with the same state on one torus.** If the `L × K` windows of `a` and
`b` are injective and the two PEPS agree on one torus with periods at least `2L + 1` and `2K + 1`,
then the bond dimensions agree and `a` is a multiple of the image of `b` under a gauge, with a
scalar whose power at the number of sites is one.
Source: arXiv:2011.12127, lines 1951–1956; arXiv:1804.04964, lines 2297–2313. -/
theorem exists_gaugeSiteTensor_of_sameState
    {a : Fin Da → Fin Da → Fin Da → Fin Da → Fin d → ℂ}
    {b : Fin Db → Fin Db → Fin Db → Fin Db → Fin d → ℂ}
    (ha : IsNormalTorusArcWindowPEPS L K (torusSiteTensor (width := width) (height := height) a))
    (hb : IsNormalTorusArcWindowPEPS L K (torusSiteTensor (width := width) (height := height) b))
    (hL : 0 < L) (hK : 0 < K) (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height)
    (hab : SameState (torusSiteTensor (width := width) (height := height) a) (torusSiteTensor b)) :
    ∃ (hD : Da = Db) (X Y : GL (Fin Db) ℂ) (lam : ℂ), lam ^ (width * height) = 1 ∧
      ∀ t r u l s, a t r u l s =
        lam * gaugeSiteTensor X Y b (t.cast hD) (r.cast hD) (u.cast hD) (l.cast hD) s := by
  obtain ⟨hbond, Z, lam, hZ, hrel, hlam⟩ :=
    exists_translationCovariantGauge_of_normalArcWindows_sameState _ _ ha hb
      (isTorusTranslationInvariant_torusSiteTensor a)
      (isTorusTranslationInvariant_torusSiteTensor b) hab hL hK hw hh
  obtain rfl : Da = Db := congrFun hbond (torusRightEdge 0)
  rw [eq_torusEdgeGaugeOfHV_of_isTranslationCovariant
    (isTorusTranslationInvariant_torusSiteTensor b) Fact.out Fact.out hZ] at hrel
  exact ⟨rfl, _, _, lam, hlam, forall_component_eq_iff.1 hrel⟩

/-- A normal PEPS tensor has a nonzero state. -/
theorem IsNormalTorusArcWindowPEPS.exists_stateCoeff_ne_zero
    {A : Tensor (torusGraph width height) d} (hA : IsNormalTorusArcWindowPEPS L K A)
    (hL : 0 < L) (hK : 0 < K) (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height) :
    ∃ σ, stateCoeff A σ ≠ 0 := by
  have hU := regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos
  exact exists_stateCoeff_ne_zero_of_regionInjective A (windowCornerRegion L K)
    (hA.windowCornerRegion_injective hU hL hK hw hh)
    (hA.compl_windowCornerRegion_injective hU hL hK hw hh) hA.bondDim_pos

/-- Windows that contain injective windows are injective. -/
theorem IsNormalTorusArcWindowPEPS.mono {A : Tensor (torusGraph width height) d}
    (hA : IsNormalTorusArcWindowPEPS L K A) (hL : 0 < L) (hK : 0 < K) {L' K' : ℕ}
    (hLL : L ≤ L') (hKK : K ≤ K') (hw : L' ≤ width) (hh : K' ≤ height) :
    IsNormalTorusArcWindowPEPS L' K' A where
  arcWindow_injective _ := hA.arcRectangle_injective
    (regionInjectivityUnionClosure_of_overlap A hA.bondDim_pos) hL hK hLL hKK hw hh
  bondDim_pos := hA.bondDim_pos

/-- The matrices of a gauge acting on a normal site tensor are unique up to nonzero scalars.
Source: arXiv:2011.12127, line 1961; arXiv:1804.04964, lines 2297–2313. -/
theorem gaugeSiteTensor_unique {b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ}
    (hb : IsNormalTorusArcWindowPEPS L K (torusSiteTensor (width := width) (height := height) b))
    (hL : 0 < L) (hK : 0 < K) (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height)
    {X Y X' Y' : GL (Fin D) ℂ} {lam : ℂ}
    (h : ∀ t r u l s, gaugeSiteTensor X' Y' b t r u l s = lam * gaugeSiteTensor X Y b t r u l s) :
    lam ^ (width * height) = 1 ∧
      ∃ cx cy : ℂˣ, X'.val = (cx : ℂ) • X.val ∧ Y'.val = (cy : ℂ) • Y.val := by
  have hlam : lam ^ (width * height) = 1 := by
    obtain ⟨σ, hσ⟩ := hb.exists_stateCoeff_ne_zero hL hK hw hh
    refine mul_right_cancel₀ hσ ?_
    rw [one_mul, ← torusSiteState_eq_stateCoeff, ← torusSiteState_gaugeSiteTensor X Y b σ,
      ← torusSiteState_const_mul h, torusSiteState_gaugeSiteTensor,
      torusSiteState_gaugeSiteTensor]
  refine ⟨hlam, ?_⟩
  have hunique := torusGauge_unique_scalar_of_normalArcWindows hb
    (isTorusTranslationInvariant_torusSiteTensor b) hL hK hw hh
    (A := torusSiteTensor (gaugeSiteTensor X' Y' b)) rfl
    (torusEdgeGaugeOfHV _ (uniform b) X Y) (torusEdgeGaugeOfHV _ (uniform b) X' Y')
    (forall_component_eq_iff.2 h) hlam
    (forall_component_eq_iff.2 fun _ _ _ _ _ ↦ (one_mul _).symm) (one_pow _)
  exact exists_smul_of_torusEdgeGaugeOfHV_smul _ (uniform b) Fact.out Fact.out
    (hunique (torusRightEdge 0)) (hunique (torusUpEdge 0))

/-- A site tensor is normal if, for some `L, K ≥ 1`, every `L × K` window is injective on every
torus with periods at least `2L + 1` and `2K + 1`.
Source: arXiv:2011.12127, line 1951: "every `H × L` region is injective". -/
def IsNormalSiteTensor (a : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ) : Prop :=
  ∃ L K : ℕ, 0 < L ∧ 0 < K ∧ ∀ (w h : ℕ) [NeZero w] [NeZero h] [Fact (2 < w)] [Fact (2 < h)],
    2 * L + 1 ≤ w → 2 * K + 1 ≤ h →
      IsNormalTorusArcWindowPEPS L K (torusSiteTensor (width := w) (height := h) a)

/-- Normal site tensors with the same state on all tori of periods at least three are related by a
gauge: the scalar of the theorem on one torus is one, since its powers at all large numbers of
sites are one. -/
theorem IsNormalSiteTensor.exists_gaugeSiteTensor_of_sameState
    {a : Fin Da → Fin Da → Fin Da → Fin Da → Fin d → ℂ}
    {b : Fin Db → Fin Db → Fin Db → Fin Db → Fin d → ℂ}
    (ha : IsNormalSiteTensor a) (hb : IsNormalSiteTensor b)
    (hab : ∀ (w h : ℕ) [NeZero w] [NeZero h] [Fact (2 < w)] [Fact (2 < h)],
      SameState (torusSiteTensor (width := w) (height := h) a) (torusSiteTensor b)) :
    ∃ (hD : Da = Db) (X Y : GL (Fin Db) ℂ), ∀ t r u l s, a t r u l s =
      gaugeSiteTensor X Y b (t.cast hD) (r.cast hD) (u.cast hD) (l.cast hD) s := by
  obtain ⟨L, K, hL, hK, ha⟩ := ha
  obtain ⟨L', K', hL', hK', hb⟩ := hb
  obtain ⟨M, hLM, hLM'⟩ : ∃ M, L ≤ M ∧ L' ≤ M := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Q, hKQ, hKQ'⟩ : ∃ M, K ≤ M ∧ K' ≤ M := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h2 : ∀ m k : ℕ, Fact (2 < 2 * m + 3 + k) := fun m k ↦ ⟨by omega⟩
  obtain ⟨rfl, X, Y, lam, -, hrel⟩ := TNLean.PEPS.exists_gaugeSiteTensor_of_sameState
    (width := 2 * M + 3 + 0) (height := 2 * Q + 3 + 0)
    ((ha _ _ (by omega) (by omega)).mono hL hK hLM hKQ (by omega) (by omega))
    ((hb _ _ (by omega) (by omega)).mono hL' hK' hLM' hKQ' (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega) (hab _ _)
  replace hrel : ∀ t r u l s, a t r u l s = lam * gaugeSiteTensor X Y b t r u l s := hrel
  have hpow : ∀ i j : ℕ, lam ^ ((2 * M + 3 + i) * (2 * Q + 3 + j)) = 1 := fun i j ↦ by
    obtain ⟨σ, hσ⟩ := (hb (2 * M + 3 + i) (2 * Q + 3 + j) (by omega)
      (by omega)).exists_stateCoeff_ne_zero hL' hK' (by omega) (by omega)
    refine mul_right_cancel₀ hσ ?_
    have h1 := hab (2 * M + 3 + i) (2 * Q + 3 + j) σ
    rwa [← torusSiteState_eq_stateCoeff, torusSiteState_const_mul hrel,
      torusSiteState_gaugeSiteTensor, torusSiteState_eq_stateCoeff, ← one_mul (stateCoeff _ σ),
      ← mul_assoc, mul_one] at h1
  have hlam : lam = 1 := eq_one_of_forall_pow_mul_eq_one hpow
  exact ⟨rfl, X, Y, fun t r u l s ↦ by rw [hrel, hlam, one_mul]; rfl⟩

/-- **Normal site tensors with the same state for all sizes.** Two normal site tensors define the
same PEPS on all tori if and only if they have the same bond dimension and
`Aⁱ = Bⁱ (X⁻¹ ⊗ Y⁻¹ ⊗ X ⊗ Y)` for some invertible `X` and `Y`. The matrices are unique up to
scalars by `IsNormalSiteTensor.gaugeSiteTensor_unique`.
Source: arXiv:2011.12127, lines 1960–1962. -/
theorem torusSiteState_forall_eq_iff_exists_gaugeSiteTensor
    {a : Fin Da → Fin Da → Fin Da → Fin Da → Fin d → ℂ}
    {b : Fin Db → Fin Db → Fin Db → Fin Db → Fin d → ℂ}
    (ha : IsNormalSiteTensor a) (hb : IsNormalSiteTensor b) :
    (∀ (w h : ℕ) [NeZero w] [NeZero h] (σ : TorusVertex w h → Fin d),
      torusSiteState a σ = torusSiteState b σ) ↔
    ∃ (hD : Da = Db) (X Y : GL (Fin Db) ℂ), ∀ t r u l s, a t r u l s =
      gaugeSiteTensor X Y b (t.cast hD) (r.cast hD) (u.cast hD) (l.cast hD) s := by
  constructor
  · refine fun hab ↦ ha.exists_gaugeSiteTensor_of_sameState hb fun w h _ _ _ _ σ ↦ ?_
    rw [← torusSiteState_eq_stateCoeff, hab, torusSiteState_eq_stateCoeff]
  · rintro ⟨rfl, X, Y, h⟩ w h' _ _ σ
    obtain rfl : a = gaugeSiteTensor X Y b := by funext t r u l s; exact h t r u l s
    exact torusSiteState_gaugeSiteTensor X Y b σ

/-- If two gauges of a normal site tensor agree up to a scalar, the scalar is one and the
matrices agree up to nonzero scalars. Source: arXiv:2011.12127, line 1961. -/
theorem IsNormalSiteTensor.gaugeSiteTensor_unique
    {b : Fin D → Fin D → Fin D → Fin D → Fin d → ℂ} (hb : IsNormalSiteTensor b)
    {X Y X' Y' : GL (Fin D) ℂ} {lam : ℂ}
    (h : ∀ t r u l s, gaugeSiteTensor X' Y' b t r u l s = lam * gaugeSiteTensor X Y b t r u l s) :
    lam = 1 ∧ ∃ cx cy : ℂˣ, X'.val = (cx : ℂ) • X.val ∧ Y'.val = (cy : ℂ) • Y.val := by
  obtain ⟨L, K, hL, hK, hb⟩ := hb
  have h2 : ∀ m k : ℕ, Fact (2 < 2 * m + 3 + k) := fun m k ↦ ⟨by omega⟩
  have hu := fun i j ↦ TNLean.PEPS.gaugeSiteTensor_unique (width := 2 * L + 3 + i)
    (height := 2 * K + 3 + j) (hb _ _ (by omega) (by omega)) hL hK (by omega) (by omega) h
  exact ⟨eq_one_of_forall_pow_mul_eq_one fun i j ↦ (hu i j).1, (hu 0 0).2⟩

end TNLean.PEPS
