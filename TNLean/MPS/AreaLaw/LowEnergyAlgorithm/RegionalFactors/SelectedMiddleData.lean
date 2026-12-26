/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.ManyBody.Sites.ThreeRegion.Cut
import TNLean.MPS.AreaLaw.Chain.ThreeRegionSupport
public import TNLean.MPS.AreaLaw.Chain.TwoCutEdgeSupports

/-!
# Fixed middle data for two selected windows

The selected middle interval contains the supplied central operator and
has at most four times the window half-width outside the strict core.
The actual crossings have product decompositions with the literal one-site
matrix units at the two middle endpoints.

The middle factors and these crossing decompositions are chosen from the
two windows and the central operator before the exterior bulk operators.
Every weighted ordinary middle sum is the corresponding multiple of the
canonically placed central operator plus a collar-supported remainder.

The geometry may place the two selected endpoints at the same site.
Zero local dimension is included whenever the stated configuration data
exist. No commutativity or matrix product representation is assumed.

## References

Supporting locality algebra for ALVV, arXiv:1602.08828v2,
equation H-mid-cut, lines 810–821, and Proposition 5.7, lines 1324–1333.
-/

@[expose] public section

open ManyBody (card_interval_le disjoint_interval_interval interval interval_mono mem_interval)

open Matrix
open scoped BigOperators Kronecker

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- The original central support and its strict interior lie in every selected
middle interval. ALVV, arXiv:1602.08828v2, equation H-mid-cut, lines 810–821. -/
theorem core_and_strict_core_subset_selected_middle {L a b ℓ : ℕ}
    (p s : Fin (2 * ℓ)) :
    interval L (a + 2 * ℓ) (b + 1) ⊆
        interval L (a + p.val + 1) (b + s.val + 1) ∧
      interval L (a + 2 * ℓ + 1) b ⊆
        interval L (a + p.val + 1) (b + s.val + 1) := by
  have hp := p.isLt
  constructor <;> exact interval_mono (by omega) (by omega)

/-- The two selected collars have at most four times the window half-width
in total, without imposing disjointness. ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
theorem card_selected_middle_sdiff_strict_core_le {L a b ℓ : ℕ}
    (p s : Fin (2 * ℓ)) :
    (interval L (a + p.val + 1) (b + s.val + 1) \
      interval L (a + 2 * ℓ + 1) b).card ≤ 4 * ℓ := by
  have hp := p.isLt
  have hs := s.isLt
  calc
    _ ≤ (interval L (a + p.val + 1) (a + 2 * ℓ + 1) ∪ interval L b (b + s.val + 1)).card :=
      Finset.card_le_card fun x ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_union, mem_interval]
        omega
    _ ≤ (a + 2 * ℓ + 1 - (a + p.val + 1)) + (b + s.val + 1 - b) :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add (card_interval_le _ _) (card_interval_le _ _))
    _ ≤ 4 * ℓ := by omega

/-- The matrix unit at the site `e₀` with the pair of labels `z`, placed among the sites `E`. -/
abbrev siteMatrixUnit {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ} (e₀ : E)
    (z : Fin (q * q)) : Matrix (E → Fin q) (E → Fin q) ℂ :=
  ManyBody.placeAlong (X := fun _ ↦ Fin q)
    ⟨fun _ : Fin 1 ↦ e₀, fun a b _ ↦ Subsingleton.elim a b⟩
    (Matrix.single (fun _ : Fin 1 ↦ (finProdFinEquiv.symm z).1)
      (fun _ : Fin 1 ↦ (finProdFinEquiv.symm z).2) (1 : ℂ))

/-- Every operator supported at one site is a combination of the matrix units at that site.
Supporting locality algebra for ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem mem_span_siteMatrixUnit
    {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ} (e₀ : E)
    (W : Matrix (E → Fin q) (E → Fin q) ℂ)
    (hW : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) W {e₀}) :
    W ∈ Submodule.span ℂ (Set.range (siteMatrixUnit (q := q) e₀)) := by
  classical
  let w : Fin 1 ↪ E := ⟨fun _ : Fin 1 ↦ e₀, fun a b _ ↦ Subsingleton.elim a b⟩
  obtain ⟨X, rfl⟩ := ManyBody.exists_eq_placeAlong_of_mem_supportedOperators
    (X := fun _ ↦ Fin q) w (A := W)
    (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr
      (Finset.mem_map_of_mem w (Finset.mem_univ 0))) hW)
  change (ManyBody.placeAlongHom (X := fun _ ↦ Fin q) w).toLinearMap X ∈ _
  rw [Matrix.matrix_eq_sum_single X, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [map_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by simp, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i 0, j 0), ?_⟩)
  have h (i : Fin 1 → Fin q) : (fun _ ↦ i 0) = i :=
    funext fun t ↦ congrArg i (Subsingleton.elim _ _)
  simp only [siteMatrixUnit, Equiv.symm_apply_apply, h]
  rfl

/-- Both selected crossing supports meet the retained middle in their literal
boundary points, and those points lie in the left and right collars,
respectively. All site and interval bounds are derived from the original
two-window hypotheses. ALVV, arXiv:1602.08828v2, equation H-mid-cut and
Proposition 5.7, lines 810–821 and 1324–1333. -/
private theorem exists_selected_middle_collar_endpoints {L a b ℓ : ℕ}
    (hab : a + 2 * ℓ ≤ b) (hb : b + 2 * ℓ ≤ L - 1)
    (p s : Fin (2 * ℓ)) :
    let u := a + p.val
    let v := b + s.val
    let T := interval L 0 (u + 1)
    let E := interval L (u + 1) (v + 1)
    let Mid := (T ∪ E) \ T
    let CL : Finset Mid := Finset.univ.filter (fun x : Mid ↦ x.val.val < a + 2 * ℓ + 1)
    let CR : Finset Mid := Finset.univ.filter (fun x : Mid ↦ b ≤ x.val.val)
    ∃ eL eR : Mid,
      eL.val.val = u + 1 ∧ eR.val.val = v ∧
      Finset.univ.filter (fun x : Mid ↦ x.val ∈ interval L u (u + 2)) ⊆ {eL} ∧
      Finset.univ.filter (fun x : Mid ↦ x.val ∈ interval L v (v + 2)) ⊆ {eR} ∧
      eL ∈ CL ∧ eR ∈ CR := by
  classical
  intro u v T E Mid CL CR
  have hp := p.isLt
  have hs := s.isLt
  have hmem (x : Fin L) : x ∈ Mid ↔ u + 1 ≤ x.val ∧ x.val < v + 1 := by
    simp only [Mid, T, E, Finset.mem_sdiff, Finset.mem_union, mem_interval]
    omega
  refine ⟨⟨⟨u + 1, by omega⟩, (hmem _).mpr (by dsimp only; omega)⟩,
    ⟨⟨v, by omega⟩, (hmem _).mpr (by dsimp only; omega)⟩, rfl, rfl, fun x hx ↦ ?_, fun x hx ↦ ?_,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩ <;>
  · have hxM := (hmem x.val).mp x.property
    have hxD := mem_interval.mp (Finset.mem_filter.mp hx).2
    refine Finset.mem_singleton.mpr (Subtype.ext (Fin.ext ?_))
    dsimp only
    omega

/-- The actual core and the two windows determine fixed selected middle
and crossing factors. All supported exterior bulk operators are quantified
after these choices. The core is placed by the literal site inclusions;
no physical-site ordering or matrix product hypothesis is supplied.
ALVV, arXiv:1602.08828v2, equation H-mid-cut, lines 810–821, and
Proposition 5.7, lines 1324–1333. -/
theorem exists_physical_selected_window_fixed_middle_data
    {L q ℓ a b : ℕ}
    (WL WR : Fin (2 * ℓ) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ℓ ≤ b) (hb : b + 2 * ℓ ≤ L - 1)
    (p s : Fin (2 * ℓ))
    (M : Matrix ((interval L (a + 2 * ℓ) (b + 1)) → Fin q)
      ((interval L (a + 2 * ℓ) (b + 1)) → Fin q) ℂ) :
    let K := interval L (a + 2 * ℓ) (b + 1)
    let T := interval L 0 (a + p.val + 1)
    let E := interval L (a + p.val + 1) (b + s.val + 1)
    let hTE : Disjoint T E := disjoint_interval_interval (L := L) 0 _ _
    let Mid := (T ∪ E) \ T
    let g := ManyBody.threeCutEquiv (fun _ : Fin L ↦ Fin q)
      (Finset.subset_union_left : T ⊆ T ∪ E)
    let CL : Finset Mid := Finset.univ.filter (fun x : Mid ↦ x.val.val < a + 2 * ℓ + 1)
    let CR : Finset Mid := Finset.univ.filter (fun x : Mid ↦ b ≤ x.val.val)
    let hKE : K ⊆ Mid := (core_and_strict_core_subset_selected_middle
      (L := L) (a := a) (b := b) p s).1.trans (Finset.union_sdiff_cancel_left hTE).ge
    let ME := ManyBody.placeAlong (X := fun _ ↦ Fin q)
      ⟨fun x : K ↦ (⟨x.val, hKE x.property⟩ : Mid),
        fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩ M
    let Pmid := ManyBody.place (X := fun _ ↦ Fin q) K M
    let O : Finset ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) :=
      (Finset.univ.erase (Sum.inl (Sum.inl p))).erase (Sum.inl (Sum.inr s))
    ∃ (eL eR : Mid)
      (HM : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) →
        Matrix (Mid → Fin q) (Mid → Fin q) ℂ)
      (UL : Matrix ((T → Fin q) × (Mid → Fin q))
        ((T → Fin q) × (Mid → Fin q)) ℂ)
      (VR : Matrix ((Mid → Fin q) × ({v // v ∉ T ∪ E} → Fin q))
        ((Mid → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) ℂ)
      (AL : Fin (q * q) → Matrix (T → Fin q) (T → Fin q) ℂ)
      (BR : Fin (q * q) →
        Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ),
      eL.val.val = a + p.val + 1 ∧ eR.val.val = b + s.val ∧
      HM (Sum.inr 1) = ME ∧
      (WL p).submatrix g.symm g.symm = UL ⊗ₖ
        (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ) ∧
      (WR s).submatrix g.symm g.symm =
        ((1 : Matrix (T → Fin q) (T → Fin q) ℂ) ⊗ₖ VR).reindex
          (Equiv.prodAssoc (T → Fin q) (Mid → Fin q)
            ({v // v ∉ T ∪ E} → Fin q)).symm
          (Equiv.prodAssoc (T → Fin q) (Mid → Fin q)
            ({v // v ∉ T ∪ E} → Fin q)).symm ∧
      UL = ∑ z, AL z ⊗ₖ siteMatrixUnit eL z ∧
      VR = ∑ z, siteMatrixUnit eR z ⊗ₖ BR z ∧
      (∀ z, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (siteMatrixUnit eL z) CL) ∧
      (∀ z, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (siteMatrixUnit eR z) CR) ∧
      (∀ z : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) → ℂ,
        ∃ KL KR : Matrix (Mid → Fin q) (Mid → Fin q) ℂ,
          (∑ i ∈ O, z i • HM i) = z (Sum.inr 1) • ME + KL + KR ∧
            ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) KL CL ∧
            ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) KR CR) ∧
      ∀ (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ),
        ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ℓ) L) →
        let F : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) →
            Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
        ∃ (HL : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) →
            Matrix (T → Fin q) (T → Fin q) ℂ)
          (HR : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) →
            Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ),
          (∀ r, r ≠ Sum.inl (Sum.inl p) → r ≠ Sum.inl (Sum.inr s) →
            (F r).submatrix g.symm g.symm = regionalSum T E (HL r) (HM r) (HR r)) ∧
          HL (Sum.inr 1) = 0 ∧ HR (Sum.inr 1) = 0 := by
  classical
  intro K T E hTE Mid g CL CR hKE ME Pmid O
  have hAB : T ⊆ T ∪ E := Finset.subset_union_left
  obtain ⟨eL, eR, heL, heR, hDEL, hDER, heLC, heRC⟩ :=
    exists_selected_middle_collar_endpoints hab hb p s
  have hF₀ : IsTwoWindowFamily a b (Sum.elim (Sum.elim WL WR) ![0, Pmid, 0]) :=
    ⟨hleft, hright, zero_mem _, ManyBody.place_mem_supportedOperators (X := fun _ ↦ Fin q) M,
      zero_mem _⟩
  obtain ⟨HL₀, HM, HR₀, UL, VR, ⟨hlocal₀, hUL, hVR, -, -⟩,
      hMleftBulk, hMrightBulk, hLmiddleZero, hRmiddleZero, hLzero, hRzero, hLsupp, hRsupp⟩ :=
    exists_threeCut_two_window_factors_with_collars hF₀ hab hb p s
  have hPmid : Pmid.submatrix g.symm g.symm = regionalSum T E 0 (HM (Sum.inr 1)) 0 := by
    have h := hlocal₀ (Sum.inr 1) (by simp) (by simp)
    rwa [hLmiddleZero, hRmiddleZero] at h
  have hmiddle : HM (Sum.inr 1) = ME := by
    apply eq_of_threeCut_middle_lift_eq T (T ∪ E) eL
    have hplace : ManyBody.place (X := fun _ ↦ Fin q) Mid ME = Pmid := by
      rw [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong]
      exact ManyBody.placeAlong_subtype (X := fun _ ↦ Fin q) K M
    rw [← place_submatrix_threeCut hAB ME, hplace]
    simpa only [regionalSum, Matrix.zero_kronecker, Matrix.kronecker_zero, zero_add,
      add_zero] using hPmid.symm
  obtain ⟨AL, hAL⟩ := Matrix.exists_left_factors_of_operatorBlock_mem_span UL (siteMatrixUnit eL)
    fun x y ↦ mem_span_siteMatrixUnit eL _
      ((operatorBlock_isSupportedOn_of_threeCut_left hAB _ _ (hleft p) UL hUL x y).mono hDEL)
  obtain ⟨BR, hBR⟩ := Matrix.exists_right_factors_of_left_blocks_mem_span VR (siteMatrixUnit eR)
    fun x y ↦ mem_span_siteMatrixUnit eR _
      ((interval_isSupportedOn_of_threeCut_right hAB _ _ (hright s) VR hVR x y).mono hDER)
  have hNsupport (S : Finset Mid) (e₀ : Mid) (he₀ : e₀ ∈ S) (z : Fin (q * q)) :
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (siteMatrixUnit e₀ z) S :=
    ManyBody.supportedOperators_mono (fun x hx ↦ by
        obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hx
        exact he₀)
      (ManyBody.placeAlong_mem_supportedOperators (X := fun _ ↦ Fin q) _ _)
  refine ⟨eL, eR, HM, UL, VR, AL, BR, heL, heR, hmiddle, hUL, hVR,
    hAL, hBR, hNsupport CL eL heLC, hNsupport CR eR heRC, fun z ↦ ?_, ?_⟩
  · simpa only [hmiddle] using
      exists_weighted_ordinary_middle_eq_central_add_supported HM p s z CL CR
        hMleftBulk hMrightBulk hLzero (fun r _ ↦ hLsupp r) hRzero (fun r _ ↦ hRsupp r)
  intro PL PR hPL hPR F
  have hp := p.isLt
  have hs := s.isLt
  obtain ⟨BL, hBL⟩ := ManyBody.exists_reindex_threeCutEquiv_eq_kronecker_one_kronecker_one
    hAB (interval_mono (by omega) (by omega)) hPL
  obtain ⟨BR', hBR'⟩ := ManyBody.exists_reindex_threeCutEquiv_eq_one_kronecker hAB
    (fun x hx ↦ by
      have hx' := mem_interval.mp hx
      simp only [Finset.mem_compl, Finset.mem_union, T, E, mem_interval]
      omega) hPR
  refine ⟨Sum.elim (fun r ↦ HL₀ (Sum.inl r)) ![BL, 0, 0],
    Sum.elim (fun r ↦ HR₀ (Sum.inl r)) ![0, 0, BR'], ?_, rfl, rfl⟩
  rintro (r | j) hrp hrs
  · exact hlocal₀ (Sum.inl r) hrp hrs
  · fin_cases j
    · simpa [F, regionalSum, hMleftBulk] using hBL
    · exact hPmid
    · simpa [F, regionalSum, hMrightBulk] using hBR'

end TNLean.MPS.AreaLaw

end
