/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Normal.EdgeGaugeUniqueness
public import TNLean.PEPS.FundamentalTheorem.Torus.TorusAbsorbedCovariance
public import TNLean.PEPS.FundamentalTheorem.Torus.Window.WindowComplement
import TNLean.PEPS.FundamentalTheorem.Torus.TorusEdgeWitnessFamilies
import TNLean.PEPS.FundamentalTheorem.Torus.TorusFundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Torus.Window.CornerRegion
import TNLean.PEPS.FundamentalTheorem.Torus.Window.CrossTensorTransfer
import TNLean.PEPS.Graph.Torus.TorusEdgeCoordinates

/-!
# The Fundamental Theorem and gauge uniqueness from normal arc windows

Two translation-invariant PEPS tensors defining the same state have equal bond dimensions
and differ by a translation-covariant bond gauge and one scalar. The scalar raised to the
number of torus vertices is one. The horizontal and vertical reference gauges are obtained
from the staircase insertion correspondence, and the local relation follows by comparing
two injective regions that differ by one vertex.

For uniqueness (`torusGauge_unique_scalar_of_normalArcWindows`), if two invertible edge
gauge families give the same local tensor relation with volume-one scalar powers, normal
positive-length arc windows for the second tensor imply that the edge matrices are
proportional at every edge, at torus sizes 2L + 1 by 2K + 1 or larger. The proof translates
a punctured corner rectangle so that the chosen edge crosses its boundary.

All positive window lengths are allowed, including a unit side. Existence, normalization,
and uniqueness are assembled in `fundamentalTheorem_normalTorusArcWindowPEPS` for the normal
translation-invariant PEPS corollary in arXiv:1804.04964, lines 2297--2444 of
`Papers/1804.04964/paper_normal.tex`. The complete derivation is recorded in
`docs/paper-gaps/peps_normal_ft_2d_overlap.tex`.

**Local fix (nonzero virtual spaces):** the source treats the virtual bond spaces as nonzero
(arXiv:1804.04964, lines 582 and 1037 of `Papers/1804.04964/paper_normal.tex`) without listing
this among the corollary's hypotheses. The theorems here take the tensor hypothesis
`IsNormalTorusArcWindowPEPS`, whose field `bondDim_pos` carries the convention, and state no
separate positivity hypothesis. See `docs/paper-gaps/peps_injective_ft_section3_route.tex`.
-/

@[expose] public section

section

open ManyBody (Edge)

namespace TNLean.PEPS

open scoped Matrix

variable {width height d L K : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]

/-- Equal-state normal translation-invariant tensors have a translation-covariant bond
gauge and a scalar whose power at the torus volume is one, at the minimal size bounds.
The bond dimensions, reference gauges and local proportionality are all derived.

Source: arXiv:1804.04964, normal TI PEPS corollary, lines 2368--2444 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem exists_translationCovariantGauge_of_normalArcWindows_sameState
    (A B : Tensor (torusGraph width height) d)
    (hA : IsNormalTorusArcWindowPEPS L K A) (hB : IsNormalTorusArcWindowPEPS L K B)
    (hATI : IsTorusTranslationInvariant A) (hBTI : IsTorusTranslationInvariant B)
    (hAB : SameState A B) (hL : 0 < L) (hK : 0 < K)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height) :
    ∃ (hbond : A.bondDim = B.bondDim)
      (X : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ)
      (lam : ℂ),
      IsTranslationCovariantGaugeFamily B X ∧
      (∀ (v : TorusVertex width height)
        (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
        (σ : Fin d),
        A.component v η σ =
          lam * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ) ∧
      lam ^ (width * height) = 1 := by
  have hbond := bondDim_eq_of_normalArcWindows_sameState A B hA hB hATI hBTI hAB
    hL hK hxw hyh
  obtain ⟨hA, hposA⟩ := hA
  obtain ⟨hB, hposB⟩ := hB
  obtain ⟨hEh, Zh, wh, _, hmemh⟩ := exists_staircaseWindowEdgeCoeffIdentityWitness
    (a := 1) (b := 0) A B hA hB hATI hBTI hAB hposA hposB hL hK
    (by omega) (by omega) (by omega) hxw hyh
  let eh := horizontalStaircaseReferenceEdge
    (((1 : ℕ) : ZMod width), ((0 : ℕ) : ZMod height)) L K
  have heh : IsHorizontalTorusEdge eh :=
    isHorizontalTorusEdge_torusRightEdge _
  obtain ⟨ev, hev, hEv, Zv, wv, hmemv⟩ :=
    exists_verticalEdgeCoeffIdentityWitness_of_normalArcWindows A B hA hB hATI hBTI hAB
      hposA hposB hL hK hxw hyh
  obtain ⟨X, hXcov, hedge⟩ :=
    exists_torusCovariantAbsorbedGaugeFamily_of_edgeReferenceWitnesses hATI hBTI
      (by omega) (by omega) hbond hposA eh ev heh hev Zh Zh Zv Zv wh wv hmemh hmemv
  obtain ⟨lam, hComp, hPow⟩ := exists_scalar_of_normalArcWindows_absorbedGauge
    A B hA hB hATI hBTI hAB hposA hposB (by omega) (by omega) hxw hyh
      hbond X hXcov hedge
  exact ⟨hbond, X, lam, hXcov, hComp, hPow⟩

end TNLean.PEPS

end

section

open ManyBody (Edge)

namespace TNLean.PEPS
variable {width height L K : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]

/-- The rightward edge from the omitted corner crosses the punctured rectangle. -/
private theorem isRegionBoundaryEdge_windowCornerRegion_right (hL : 0 < L)
    (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height) :
    ManyBody.IsRegionBoundaryEdge (G := torusGraph width height) (windowCornerRegion L K)
      (torusRightEdge (windowCornerVertex L K : TorusVertex width height)) := by
  have h1 : (windowCornerVertex L K : TorusVertex width height).1.val = L :=
    ZMod.val_cast_of_lt (by omega)
  have h2 : (windowCornerVertex L K : TorusVertex width height).2.val = K :=
    ZMod.val_cast_of_lt (by omega)
  obtain ⟨hf, hs⟩ := torusRightEdge_endpoints_of_lt
    (p := windowCornerVertex L K) (by rw [h1]; omega)
  rw [ManyBody.IsRegionBoundaryEdge, hf, hs]
  refine Or.inr ⟨windowCornerVertex_notMem hw hh, ?_⟩
  rw [mem_windowCornerRegion]
  have h3 : ((windowCornerVertex L K : TorusVertex width height).1 + 1).val =
      L + 1 := by
    rw [show (windowCornerVertex L K : TorusVertex width height).1 + 1 =
        ((L + 1 : ℕ) : ZMod width) by simp [windowCornerVertex]]
    exact ZMod.val_cast_of_lt (by omega)
  dsimp only
  omega

variable {d : ℕ}

/-- Every torus edge is a boundary edge of an injective translated corner region whose
complement is also injective, for a translation-invariant normal torus tensor at positive
window lengths and the minimal torus sizes.

Source: arXiv:1804.04964, proof of the normal TI PEPS corollary, lines 2320--2444 of
`Papers/1804.04964/paper_normal.tex`. -/
private theorem exists_injective_region_boundary_of_normalArcWindows
    (B : Tensor (torusGraph width height) d)
    (hB : IsNormalTorusArcWindowPEPS L K B) (hBTI : IsTorusTranslationInvariant B)
    (hL : 0 < L) (hK : 0 < K)
    (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height)
    (e : Edge (torusGraph width height)) :
    ∃ R : Finset (TorusVertex width height), ManyBody.IsRegionBoundaryEdge R e ∧
      RegionBlockedTensorInjective B R ∧ RegionBlockedTensorInjective B (Finset.univ \ R) := by
  classical
  let R : Finset (TorusVertex width height) := windowCornerRegion L K
  let q : TorusVertex width height := windowCornerVertex L K
  have hU := regionInjectivityUnionClosure_of_overlap B hB.bondDim_pos
  have hR : RegionBlockedTensorInjective B R :=
    hB.windowCornerRegion_injective hU hL hK hw hh
  have hCR : RegionBlockedTensorInjective B (Finset.univ \ R) :=
    hB.compl_windowCornerRegion_injective hU hL hK hw hh
  have htr (a : ZMod width) (b : ZMod height) (e₀ : Edge (torusGraph width height))
      (hb : ManyBody.IsRegionBoundaryEdge R e₀) (he : ManyBody.Edge.map (translate a b) e₀ = e) :
      ∃ Q : Finset (TorusVertex width height), ManyBody.IsRegionBoundaryEdge Q e ∧
        RegionBlockedTensorInjective B Q ∧
        RegionBlockedTensorInjective B (Finset.univ \ Q) := by
    have hmapinj (Q : Finset (TorusVertex width height))
        (hQ : RegionBlockedTensorInjective B Q) :
        RegionBlockedTensorInjective B (Region.map (translate a b) Q) :=
      regionBlockedTensorInjective_translate hBTI a b Q hQ
    refine ⟨Region.map (translate a b) R, ?_, hmapinj R hR, ?_⟩
    · rw [← he]
      exact (isRegionBoundaryEdge_map (translate a b) R e₀).mpr hb
    · rw [← Region_map_compl]
      exact hmapinj _ hCR
  rcases torusEdge_horizontal_or_vertical e with he | he
  · obtain ⟨p, rfl⟩ := isHorizontalTorusEdge_eq_rightEdge he
    apply htr (p.1 - q.1) (p.2 - q.2) (torusRightEdge q)
      (isRegionBoundaryEdge_windowCornerRegion_right hL hw hh)
    rw [← translateEdge_eq_map, translateEdge_torusRightEdge]
    congr 1
    apply Prod.ext <;> simp
  · obtain ⟨p, rfl⟩ := isVerticalTorusEdge_eq_upEdge he
    apply htr (p.1 - q.1) (p.2 - q.2) (torusUpEdge q)
      (isRegionBoundaryEdge_windowCornerRegion hK hw hh)
    rw [← translateEdge_eq_map, translateEdge_torusUpEdge]
    congr 1
    apply Prod.ext <;> simp

/-- If two edge gauge families give local tensor relations with volume-one scalar powers,
their matrices are proportional at each edge. Only the second tensor needs to be a normal
torus tensor at positive window lengths (`IsNormalTorusArcWindowPEPS`) and translation
invariant. The torus sizes are the minimal window bounds.

Source: arXiv:1804.04964, Theorem 3 and the normal TI PEPS corollary, lines 1471 and
2297–2318 of `Papers/1804.04964/paper_normal.tex` (uniqueness up to a multiplicative constant). -/
theorem torusGauge_unique_scalar_of_normalArcWindows
    {A B : Tensor (torusGraph width height) d}
    (hB : IsNormalTorusArcWindowPEPS L K B) (hBTI : IsTorusTranslationInvariant B)
    (hL : 0 < L) (hK : 0 < K)
    (hw : 2 * L + 1 ≤ width) (hh : 2 * K + 1 ≤ height)
    (hbond : A.bondDim = B.bondDim)
    (X X' : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ)
    {lam lam' : ℂ}
    (hPV : ∀ (v : TorusVertex width height)
      (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
      (σ : Fin d),
      A.component v η σ =
        lam * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (hlam : lam ^ (width * height) = 1)
    (hPV' : ∀ (v : TorusVertex width height)
      (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
      (σ : Fin d),
      A.component v η σ =
        lam' * gaugeVertex B X' v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ)
    (hlam' : lam' ^ (width * height) = 1)
    (e : Edge (torusGraph width height)) :
    ∃ c : ℂˣ, (X' e : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) =
      (c : ℂ) • (X e : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) := by
  obtain ⟨R, hf, hR, hCR⟩ :=
    exists_injective_region_boundary_of_normalArcWindows B hB hBTI hL hK hw hh e
  have hprod {a : ℂ} (ha : a ^ (width * height) = 1) :
      ∏ _v : TorusVertex width height, a = 1 := by
    rw [Finset.prod_const, Finset.card_univ, card_torusVertex, ha]
  exact absorbedGauge_unique_scalar_of_region A B hbond R ⟨e, hf⟩ hR hCR hB.bondDim_pos X X'
    (edgeAbsorbed_of_perVertex A B hbond X _ (hprod hlam) hPV e)
    (edgeAbsorbed_of_perVertex A B hbond X' _ (hprod hlam') hPV' e)

end TNLean.PEPS

end

section

open ManyBody (Edge)

namespace TNLean.PEPS

open scoped Matrix

variable {width height d L K : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]

/-- The normal translation-invariant PEPS Fundamental Theorem at the minimal torus sizes:
the tensors differ by a covariant bond gauge and a volume-one scalar, and any other
local gauge relation has proportional matrices on every edge.

Source: arXiv:1804.04964, the normal TI PEPS corollary at lines 2297--2318 and
its proof at lines 2320--2444 of `Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalTorusArcWindowPEPS
    (A B : Tensor (torusGraph width height) d)
    (hA : IsNormalTorusArcWindowPEPS L K A) (hB : IsNormalTorusArcWindowPEPS L K B)
    (hATI : IsTorusTranslationInvariant A) (hBTI : IsTorusTranslationInvariant B)
    (hAB : SameState A B) (hL : 0 < L) (hK : 0 < K)
    (hxw : 2 * L + 1 ≤ width) (hyh : 2 * K + 1 ≤ height) :
    ∃ (hbond : A.bondDim = B.bondDim)
      (X : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ)
      (lam : ℂ),
      IsTranslationCovariantGaugeFamily B X ∧
      (∀ (v : TorusVertex width height)
        (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
        (σ : Fin d),
        A.component v η σ =
          lam * gaugeVertex B X v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ) ∧
      lam ^ (width * height) = 1 ∧
      ∀ (X' : (e : Edge (torusGraph width height)) → GL (Fin (B.bondDim e)) ℂ)
        (lam' : ℂ),
        (∀ (v : TorusVertex width height)
          (η : (ie : IncidentEdge (torusGraph width height) v) → Fin (A.bondDim ie.val))
          (σ : Fin d),
          A.component v η σ =
            lam' * gaugeVertex B X' v (fun ie => Fin.cast (congr_fun hbond ie.val) (η ie)) σ) →
        ∀ e : Edge (torusGraph width height), ∃ c : ℂˣ,
          (X' e : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) =
            (c : ℂ) • (X e : Matrix (Fin (B.bondDim e)) (Fin (B.bondDim e)) ℂ) := by
  obtain ⟨hbond, X, lam, hXcov, hPV, hPow⟩ :=
    exists_translationCovariantGauge_of_normalArcWindows_sameState A B hA hB hATI hBTI
      hAB hL hK hxw hyh
  refine ⟨hbond, X, lam, hXcov, hPV, hPow, ?_⟩
  intro X' lam' hPV' e
  have hposA := hA.bondDim_pos
  have hU := regionInjectivityUnionClosure_of_overlap A hposA
  have hR := hA.windowCornerRegion_injective hU (by omega) (by omega) hxw hyh
  have hCR := hA.compl_windowCornerRegion_injective hU (by omega) (by omega) hxw hyh
  have hPow' := lambda_pow_card_torus_eq_one A B (windowCornerRegion L K)
    hR hCR hposA hAB X' hbond lam' hPV'
  exact torusGauge_unique_scalar_of_normalArcWindows hB hBTI (by omega) (by omega) hxw hyh
    hbond X X' hPV hPow hPV' hPow' e

end TNLean.PEPS

end
