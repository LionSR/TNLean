/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.Automorphism.NearestNeighborBlocking
import TNLean.QCA.SupportAlgebra.SiteDependentGNVWIndex

/-!
# Arbitrary regrouping invariance and multi-blocking uniqueness of the GNVW index

Regrouping any site-dependent chain along a strictly increasing map \(f \colon \mathbb Z \to
\mathbb Z\) into cells \(C_n = [f(n), f(n+1)) \cap \mathbb Z\) of dimension
\(D_f(n) = \prod_{y \in C_n} d(y)\) preserves nearest-neighbour propagation and the GNVW index.
Specializing to constant dimensions yields uniform \(L\)-blocking invariance and uniqueness
across all nearest-neighbour blocking lengths.

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, lines 1317--1346.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2308--2334.
-/

open scoped BigOperators ComplexOrder Kronecker

namespace SiteDependentChain

section CompletionTransport

variable {A B C : Type*} [NormedRing A] [NormedRing B] [NormedRing C] [NormedAlgebra ℂ A]
  [NormedAlgebra ℂ B] [NormedAlgebra ℂ C] [StarRing A] [StarRing B] [StarRing C]
  [NormedStarGroup A] [NormedStarGroup B] [NormedStarGroup C] [StarModule ℂ A] [StarModule ℂ B]
  [StarModule ℂ C] {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] [Algebra ℂ R]
  [Algebra ℂ S] [Algebra ℂ T] [StarRing R] [StarRing S] [StarRing T] [StarModule ℂ S]
  [StarModule ℂ T]

private noncomputable def complHom
    (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B) :
    UniformSpace.Completion A →⋆ₐ[ℂ] UniformSpace.Completion B := e.toStarAlgHom

omit [StarModule ℂ A] [StarModule ℂ B] in
private lemma complHom_eq (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B) :
    complHom e = e.toStarAlgHom := rfl

private lemma mem_starRange_iff {f : R →⋆ₐ[ℂ] S} {x : S} :
    x ∈ f.range ↔ ∃ a, f a = x := Iff.rfl

private lemma starRange_comp (g : S →⋆ₐ[ℂ] T) (f : R →⋆ₐ[ℂ] S) :
    (g.comp f).range = f.range.map g := by
  ext x; simp only [mem_starRange_iff, StarSubalgebra.mem_map, StarAlgHom.comp_apply]
  exact ⟨fun ⟨a, h⟩ ↦ ⟨f a, ⟨a, rfl⟩, h⟩,
    fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ ⟨a, h⟩⟩

private lemma map_complHom_symm_map
    (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B)
    (U : StarSubalgebra ℂ (UniformSpace.Completion A)) :
    (U.map (complHom e)).map (complHom e.symm) = U := by
  ext x; simp only [StarSubalgebra.mem_map, complHom, StarAlgEquiv.toStarAlgHom_apply]
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [e.symm_apply_apply],
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma starRange_trans
    (e₁ : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B)
    (e₂ : UniformSpace.Completion B ≃⋆ₐ[ℂ] UniformSpace.Completion C)
    (f : R →⋆ₐ[ℂ] UniformSpace.Completion A) :
    ((complHom (e₁.trans e₂)).comp f).range =
      (((complHom e₁).comp f).range).map (complHom e₂) := by
  rw [show complHom (e₁.trans e₂) = (complHom e₂).comp (complHom e₁) from rfl,
    starRange_comp, ← StarSubalgebra.map_map, ← starRange_comp]

private noncomputable def complEquivMap
    (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B)
    (U : StarSubalgebra ℂ (UniformSpace.Completion A)) :
    ↥U ≃⋆ₐ[ℂ] ↥(U.map (complHom e)) :=
  U.equivMapOfInjective (complHom e) (EquivLike.injective e)

end CompletionTransport

/-! ### Arbitrary site-dependent cell regrouping -/

section RegroupingConstruction

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-- The finite cell \([f(n), f(n+1)) \cap \mathbb Z\) (GNVW, arXiv:0910.3675v2, Section 7.2). -/
def regroupCell (f : ℤ → ℤ) (n : ℤ) : Finset ℤ := Finset.Ico (f n) (f (n + 1))

/-- Expansion of a supercell region \(\Lambda \subset \mathbb Z\) into original sites. -/
def regroupExpand (f : ℤ → ℤ) (Λ : Finset ℤ) : Finset ℤ := Λ.biUnion (regroupCell f)

/-- Supercell dimension \(D_f(n) = \prod_{y \in [f(n), f(n+1))} d(y)\)
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
def regroupDim (d : ℤ → ℕ) (f : ℤ → ℤ) (n : ℤ) : ℕ := ∏ y ∈ regroupCell f n, d y

instance instNeZeroRegroupDim (d : ℤ → ℕ) [∀ y, NeZero (d y)] (f : ℤ → ℤ) (n : ℤ) :
    NeZero (regroupDim d f n) := ⟨Finset.prod_ne_zero_iff.mpr fun y _ ↦ NeZero.ne (d y)⟩

private lemma strictMono_int_add_le {f : ℤ → ℤ} (hf : StrictMono f) (m : ℤ) (k : ℕ) :
    f m + k ≤ f (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hf (lt_add_one (m + k)); push_cast at this ⊢
    rw [show m + (k + 1 : ℤ) = m + k + 1 by ring]; omega

private lemma existsUnique_mem_regroupCell {f : ℤ → ℤ} (hf : StrictMono f) (y : ℤ) :
    ∃! n : ℤ, y ∈ regroupCell f n := by
  let k : ℕ := (y - f 0).natAbs + 1
  have hL := strictMono_int_add_le hf (-(k : ℤ)) k; rw [neg_add_cancel] at hL
  have hU := strictMono_int_add_le hf 0 k; rw [zero_add] at hU
  obtain ⟨n, hfn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z ↦ f z ≤ y)
    ⟨k, fun z hz ↦ by_contra fun _ ↦ by have := hf (show (k : ℤ) < z by omega); omega⟩
    ⟨-(k : ℤ), by omega⟩
  have hfn1 : y < f (n + 1) := by_contra fun _ ↦ by have := hmax (n + 1) (by omega); omega
  refine ⟨n, Finset.mem_Ico.mpr ⟨hfn, hfn1⟩, fun m hm ↦ by_contra fun hne ↦ ?_⟩
  simp only [regroupCell, Finset.mem_Ico] at hm
  rcases lt_or_gt_of_ne hne with _ | _
  · exact absurd (hf.monotone (show m + 1 ≤ n by omega)) (by omega)
  · exact absurd (hf.monotone (show n + 1 ≤ m by omega)) (by omega)

private noncomputable def regroupCellOf {f : ℤ → ℤ} (hf : StrictMono f) (y : ℤ) : ℤ :=
  Classical.choose (existsUnique_mem_regroupCell hf y)

private lemma regroupCellOf_eq_iff {f : ℤ → ℤ} (hf : StrictMono f) {y n : ℤ} :
    regroupCellOf hf y = n ↔ y ∈ regroupCell f n :=
  ⟨fun h ↦ h ▸ (Classical.choose_spec (existsUnique_mem_regroupCell hf y)).1,
    fun h ↦ ((Classical.choose_spec (existsUnique_mem_regroupCell hf y)).2 n h).symm⟩

private lemma mem_regroupExpand_iff {f : ℤ → ℤ} (hf : StrictMono f)
    {Λ : Finset ℤ} {y : ℤ} : y ∈ regroupExpand f Λ ↔ regroupCellOf hf y ∈ Λ := by
  simp only [regroupExpand, Finset.mem_biUnion]
  exact ⟨fun ⟨_, hn, hy⟩ ↦ (regroupCellOf_eq_iff hf).mpr hy ▸ hn,
    fun h ↦ ⟨regroupCellOf hf y, h, (regroupCellOf_eq_iff hf).mp rfl⟩⟩

private lemma regroupExpand_mono {f : ℤ → ℤ} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    regroupExpand f Λ ⊆ regroupExpand f Γ := Finset.biUnion_subset_biUnion_of_subset_left _ h

private lemma regroupExpand_Ico {f : ℤ → ℤ} (hf : StrictMono f) (a b : ℤ) :
    regroupExpand f (Finset.Ico a b) = Finset.Ico (f a) (f b) := by
  ext y; rw [mem_regroupExpand_iff hf, Finset.mem_Ico, Finset.mem_Ico]
  have hy := Finset.mem_Ico.mp ((regroupCellOf_eq_iff hf).mp (rfl : regroupCellOf hf y = _))
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(hf.monotone ha).trans hy.1,
      hy.2.trans_le (hf.monotone (by omega))⟩,
    fun ⟨ha, hb⟩ ↦ ⟨by_contra fun _ ↦ ?_, by_contra fun _ ↦ ?_⟩⟩
  · exact absurd (hf.monotone (show regroupCellOf hf y + 1 ≤ a by omega)) (by omega)
  · exact absurd (hf.monotone (show b ≤ regroupCellOf hf y by omega)) (by omega)

private lemma regroupExpand_comp {f p : ℤ → ℤ} (hf : StrictMono f) (Λ : Finset ℤ) :
    regroupExpand f (regroupExpand p Λ) = regroupExpand (f ∘ p) Λ := by
  simp only [regroupExpand, Finset.biUnion_biUnion, regroupCell]
  exact Finset.biUnion_congr rfl fun n _ ↦ regroupExpand_Ico hf (p n) (p (n + 1))

private lemma regionSumset_regroupExpand_subset {f : ℤ → ℤ} (hf : StrictMono f)
    (Λ : Finset ℤ) : SpinChain.regionSumset (regroupExpand f Λ) (Finset.Icc (-1) 1) ⊆
      regroupExpand f (SpinChain.regionSumset Λ (Finset.Icc (-1) 1)) := by
  intro z hz; obtain ⟨y, hy, a, ha, rfl⟩ := (SpinChain.mem_regionSumset z _ _).mp hz
  rw [mem_regroupExpand_iff hf] at hy ⊢; rw [SpinChain.mem_regionSumset]
  have hyn := Finset.mem_Ico.mp ((regroupCellOf_eq_iff hf).mp (rfl : regroupCellOf hf y = _))
  have hzm := Finset.mem_Ico.mp ((regroupCellOf_eq_iff hf).mp (rfl : regroupCellOf hf (y + a) = _))
  have ha' := Finset.mem_Icc.mp ha
  refine ⟨regroupCellOf hf y, hy, regroupCellOf hf (y + a) - regroupCellOf hf y,
    Finset.mem_Icc.mpr ⟨by_contra fun _ ↦ ?_, by_contra fun _ ↦ ?_⟩, by ring⟩
  · have := hf.monotone (show regroupCellOf hf (y + a) + 1 ≤ regroupCellOf hf y - 1 by omega)
    have := hf (show regroupCellOf hf y - 1 < regroupCellOf hf y by omega); omega
  · have := hf (show regroupCellOf hf y + 1 < regroupCellOf hf y + 2 by omega)
    have := hf.monotone (show regroupCellOf hf y + 2 ≤ regroupCellOf hf (y + a) by omega); omega

private noncomputable def cellConfigEquiv (d : ℤ → ℕ) (f : ℤ → ℤ) (n : ℤ) :
    Fin (regroupDim d f n) ≃ Config d (regroupCell f n) :=
  ((Fintype.equivFin _).trans (finCongr (card_config d (regroupCell f n)))).symm

private noncomputable def regroupConfigEquiv (d : ℤ → ℕ) {f : ℤ → ℤ} (hf : StrictMono f)
    (Λ : Finset ℤ) : Config (regroupDim d f) Λ ≃ Config d (regroupExpand f Λ) where
  toFun cfg y := cellConfigEquiv d f (regroupCellOf hf y.1)
    (cfg ⟨regroupCellOf hf y.1, (mem_regroupExpand_iff hf).mp y.2⟩)
    ⟨y.1, (regroupCellOf_eq_iff hf).mp rfl⟩
  invFun cfg n := (cellConfigEquiv d f n.1).symm fun y ↦
    cfg ⟨y.1, Finset.mem_biUnion.mpr ⟨n.1, n.2, y.2⟩⟩
  left_inv cfg := by
    funext n; apply (cellConfigEquiv d f n.1).injective; rw [Equiv.apply_symm_apply]; funext y
    exact (show ∀ (m : ℤ) (hm : m ∈ Λ) (hy : y.1 ∈ regroupCell f m), m = n.1 →
      cellConfigEquiv d f m (cfg ⟨m, hm⟩) ⟨y.1, hy⟩ = cellConfigEquiv d f n.1 (cfg n) y
      from by rintro m _ _ rfl; rfl) _ _ _ ((regroupCellOf_eq_iff hf).mpr y.2)
  right_inv cfg := by funext y; simp only [Equiv.apply_symm_apply]

private noncomputable def regroupLocalEquiv (d : ℤ → ℕ) {f : ℤ → ℤ} (hf : StrictMono f)
    (Λ : Finset ℤ) :
    LocalAlgebra (regroupDim d f) Λ ≃⋆ₐ[ℂ] LocalAlgebra d (regroupExpand f Λ) :=
  CStarMatrix.reindexₐ ℂ ℂ (regroupConfigEquiv d hf Λ)

private lemma regroupLocalEquiv_localInclusion (d : ℤ → ℕ) {f : ℤ → ℤ}
    (hf : StrictMono f) {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ)
    (A : LocalAlgebra (regroupDim d f) Λ) :
    regroupLocalEquiv d hf Γ (localInclusion hΛΓ A) =
      localInclusion (regroupExpand_mono hΛΓ) (regroupLocalEquiv d hf Λ A) := by
  apply CStarMatrix.ext; intro x y
  let e Δ := regroupConfigEquiv d hf Δ
  change ManyBody.subregionPlace hΛΓ (CStarMatrix.ofMatrix.symm A) ((e Γ).symm x)
      ((e Γ).symm y) = ManyBody.subregionPlace (regroupExpand_mono hΛΓ)
      (CStarMatrix.ofMatrix.symm (regroupLocalEquiv d hf Λ A)) x y
  rw [ManyBody.subregionPlace_apply, ManyBody.subregionPlace_apply]
  refine if_congr ⟨fun hxy w hw ↦ ?_, fun hxy n hn ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) rfl
  · have hEq := hxy ⟨regroupCellOf hf w.1, (mem_regroupExpand_iff hf).mp w.2⟩
      fun hm ↦ hw ((mem_regroupExpand_iff hf).mpr hm)
    simpa only [e, regroupConfigEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply] using
      congrFun (congrArg (cellConfigEquiv d f (regroupCellOf hf w.1)) hEq)
        ⟨w.1, (regroupCellOf_eq_iff hf).mp rfl⟩
  · apply (cellConfigEquiv d f n.1).injective
    simp only [e, regroupConfigEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]; funext w
    exact hxy ⟨w.1, Finset.mem_biUnion.mpr ⟨n.1, n.2, w.2⟩⟩ fun hm ↦
      hn (((regroupCellOf_eq_iff hf).mpr w.2) ▸ (mem_regroupExpand_iff hf).mp hm)

private noncomputable def regroupAlgebraicEquiv (d : ℤ → ℕ) [∀ y, NeZero (d y)]
    {f : ℤ → ℤ} (hf : StrictMono f) :
    AlgebraicLocalAlgebra (regroupDim d f) ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra d :=
  let fwd := algebraicLocalAlgebraLift
    (fun Λ ↦ (localObservable d (regroupExpand f Λ)).comp
      (regroupLocalEquiv d hf Λ).toStarAlgHom)
    fun _ _ hΛΓ A ↦ by
      simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply]
      rw [regroupLocalEquiv_localInclusion d hf hΛΓ A, localObservable_localInclusion]
  StarAlgEquiv.ofBijective fwd ⟨(AddMonoidHomClass.isometry_of_norm fwd fun x ↦
      x.induction _ fun Λ A ↦ StarAlgEquiv.norm_map (regroupLocalEquiv d hf Λ) A).injective,
    fun x ↦ by
      induction x using DirectLimit.induction with | _ Δ B =>
      have hsub : Δ ⊆ regroupExpand f (Δ.image (regroupCellOf hf)) :=
        fun _ hy ↦ (mem_regroupExpand_iff hf).mpr (Finset.mem_image_of_mem _ hy)
      refine ⟨localObservable _ _ ((regroupLocalEquiv d hf _).symm (localInclusion hsub B)), ?_⟩
      simp only [fwd, algebraicLocalAlgebraLift_localObservable, StarAlgHom.comp_apply,
        StarAlgEquiv.toStarAlgHom_apply, StarAlgEquiv.apply_symm_apply,
        localObservable_localInclusion]; rfl⟩

/-- Canonical regrouping star-algebra isomorphism
\(\Phi_f \colon \mathcal A(D_f) \xrightarrow{\sim} \mathcal A(d)\)
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
noncomputable def regroupQuasiLocalEquiv (d : ℤ → ℕ) [∀ y, NeZero (d y)] {f : ℤ → ℤ}
    (hf : StrictMono f) : QuasiLocalAlgebra (regroupDim d f) ≃⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  have hnorm (x : AlgebraicLocalAlgebra (regroupDim d f)) :
      ‖regroupAlgebraicEquiv d hf x‖ = ‖x‖ :=
    x.induction _ fun Λ A ↦ StarAlgEquiv.norm_map (regroupLocalEquiv d hf Λ) A
  UniformSpace.Completion.mapStarAlgEquiv (regroupAlgebraicEquiv d hf)
    (AddMonoidHomClass.isometry_of_norm (regroupAlgebraicEquiv d hf) hnorm).continuous
    (AddMonoidHomClass.isometry_of_norm (regroupAlgebraicEquiv d hf).symm fun x ↦ by
      simpa only [StarAlgEquiv.apply_symm_apply] using
        (hnorm ((regroupAlgebraicEquiv d hf).symm x)).symm).continuous

/-- `regroupQuasiLocalEquiv` maps the finite-region algebra on \(\Lambda\) onto the algebra on
`regroupExpand f Λ`. -/
theorem regroupQuasiLocalEquiv_range (d : ℤ → ℕ) [∀ y, NeZero (d y)] {f : ℤ → ℤ}
    (hf : StrictMono f) (Λ : Finset ℤ) :
    ((regroupQuasiLocalEquiv d hf).toStarAlgHom.comp
        (quasiLocalObservable (regroupDim d f) Λ)).range =
      (quasiLocalObservable d (regroupExpand f Λ)).range := by
  have hobs A : regroupQuasiLocalEquiv d hf (quasiLocalObservable (regroupDim d f) Λ A) =
      quasiLocalObservable d (regroupExpand f Λ) (regroupLocalEquiv d hf Λ A) := by
    unfold regroupQuasiLocalEquiv
    exact UniformSpace.Completion.mapStarAlgEquiv_coe (regroupAlgebraicEquiv d hf) _ _ _
  ext x; simp only [mem_starRange_iff, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply]
  exact ⟨fun ⟨A, h⟩ ↦ ⟨regroupLocalEquiv d hf Λ A, (hobs A).symm.trans h⟩,
    fun ⟨B, h⟩ ↦ ⟨(regroupLocalEquiv d hf Λ).symm B,
      by rw [hobs, StarAlgEquiv.apply_symm_apply, h]⟩⟩

private lemma regroupQuasiLocalEquiv_map (d : ℤ → ℕ) [∀ y, NeZero (d y)] {f : ℤ → ℤ}
    (hf : StrictMono f) (Λ : Finset ℤ) :
    (quasiLocalObservable (regroupDim d f) Λ).range.map (complHom (regroupQuasiLocalEquiv d hf)) =
      (quasiLocalObservable d (regroupExpand f Λ)).range := by
  rw [← starRange_comp]; exact regroupQuasiLocalEquiv_range d hf Λ

/-- Conjugate \(\omega\) along \(\Phi_f\) to \(\omega_f = \Phi_f^{-1} \circ \omega \circ \Phi_f\)
on \(\mathcal A(D_f)\) (GNVW, arXiv:0910.3675v2, Section 7.2). -/
noncomputable def regroupAut {d : ℤ → ℕ} [∀ y, NeZero (d y)] {f : ℤ → ℤ}
    (hf : StrictMono f) (ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d) :
    QuasiLocalAlgebra (regroupDim d f) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (regroupDim d f) :=
  ((regroupQuasiLocalEquiv d hf).trans ω).trans (regroupQuasiLocalEquiv d hf).symm

end RegroupingConstruction

/-! ### Support splitting, interval telescoping, and regrouping invariance -/

/-- One-site integer shift \(n \mapsto n + 1\). -/
def shiftOne (n : ℤ) : ℤ := n + 1

/-- `shiftOne` is strictly increasing. -/
theorem strictMono_shiftOne : StrictMono shiftOne := fun _ _ h ↦ by unfold shiftOne; omega

section RegroupingIndex

open PropagatesWithin

variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}

private lemma range_mono {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) :
    (quasiLocalObservable d Λ).range ≤ (quasiLocalObservable d Γ).range := fun _ ⟨A, h⟩ ↦
  ⟨localInclusion hΛΓ A, (quasiLocalObservable_localInclusion d hΛΓ A).trans h⟩

private lemma regroup_range_image {f : ℤ → ℤ} (hf : StrictMono f)
    (ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d) (Λ : Finset ℤ) :
    (((complHom (regroupAut hf ω)).comp (quasiLocalObservable (regroupDim d f) Λ)).range).map
        (complHom (regroupQuasiLocalEquiv d hf)) =
      ((complHom ω).comp (quasiLocalObservable d (regroupExpand f Λ))).range := by
  let Φ := regroupQuasiLocalEquiv d hf
  rw [← starRange_comp, show (complHom Φ).comp ((complHom (regroupAut hf ω)).comp
      (quasiLocalObservable (regroupDim d f) Λ)) = (complHom ω).comp ((complHom Φ).comp
        (quasiLocalObservable (regroupDim d f) Λ)) from StarAlgHom.ext fun _ ↦
      Φ.apply_symm_apply _, starRange_comp, starRange_comp, regroupQuasiLocalEquiv_map d hf Λ,
    ← starRange_comp]

/-- Nearest-neighbour propagation is preserved by arbitrary strictly increasing regrouping
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.regroup {f : ℤ → ℤ} (hf : StrictMono f)
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    PropagatesWithin (regroupAut hf ω) (Finset.Icc (-1) 1) := by
  rintro Λ _ ⟨A, rfl⟩; let Φ := regroupQuasiLocalEquiv d hf
  refine mem_starRange_iff.mp <| (show ((complHom (regroupAut hf ω)).comp
      (quasiLocalObservable (regroupDim d f) Λ)).range ≤ (quasiLocalObservable (regroupDim d f)
        (SpinChain.regionSumset Λ (Finset.Icc (-1) 1))).range by
    rw [← map_complHom_symm_map Φ ((complHom (regroupAut hf ω)).comp _).range,
      regroup_range_image hf ω Λ, ← map_complHom_symm_map Φ (quasiLocalObservable _ _).range,
      regroupQuasiLocalEquiv_map d hf _]
    refine StarSubalgebra.map_mono fun _ hz ↦ ?_
    obtain ⟨B, rfl⟩ := mem_starRange_iff.mp hz
    exact range_mono (regionSumset_regroupExpand_subset hf Λ) (hω _ _ ⟨B, rfl⟩)) ⟨A, rfl⟩

private lemma range_Ico_union {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (quasiLocalObservable d (Finset.Ico a c)).range =
      (quasiLocalObservable d (Finset.Ico a b)).range ⊔
        (quasiLocalObservable d (Finset.Ico b c)).range := by
  have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  rw [show Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c by
    ext y; simp only [Finset.mem_Ico, Finset.mem_union]; omega]
  simp only [quasiLocalObservable, starRange_comp, ← StarSubalgebra.map_sup,
    ← range_localObservable_union d hd]

private lemma embeddedEvenSupportAlgebra_eq_of_split
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ)
    {FL FR : StarSubalgebra ℂ (QuasiLocalAlgebra d)}
    (hFL : FL ≤ (quasiLocalObservable d (SpinChain.leftPair x)).range)
    (hFR : FR ≤ (quasiLocalObservable d (SpinChain.rightPair x)).range)
    (hEq : ((complHom ω).comp (quasiLocalObservable d (SpinChain.evenPair x))).range =
      FL ⊔ FR) : embeddedEvenSupportAlgebra hω x = FL := by
  have hcm Λ {F : StarSubalgebra ℂ (QuasiLocalAlgebra d)}
      (hF : F ≤ (quasiLocalObservable d Λ).range) :
      (F.comap (matrixToQuasiLocalObservable d Λ)).map
        (matrixToQuasiLocalObservable d Λ) = F := by
    ext z; simp only [StarSubalgebra.mem_map, StarSubalgebra.mem_comap]
    refine ⟨by rintro ⟨_, ha, rfl⟩; exact ha, fun hz ↦ ?_⟩
    obtain ⟨A, rfl⟩ := mem_starRange_iff.mp (hF hz)
    have hA : matrixToQuasiLocalObservable d Λ (CStarMatrix.ofMatrixStarAlgEquiv.symm A) = _ :=
      congrArg (quasiLocalObservable d Λ) (CStarMatrix.ofMatrixStarAlgEquiv.apply_symm_apply A)
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv.symm A, hA.symm ▸ hz, hA⟩
  let hLP := SpinChain.disjoint_leftPair_rightPair x
  let φ := bipartiteMatrixToQuasiLocalObservable (d := d) hLP
  let fL := matrixToQuasiLocalObservable d (SpinChain.leftPair x)
  let fR := matrixToQuasiLocalObservable d (SpinChain.rightPair x)
  let rhs := (FL.comap fL).map (Matrix.leftKroneckerEmbed (n := Config d _)) ⊔
    (FR.comap fR).map (Matrix.rightKroneckerEmbed (m := Config d _))
  have hMapEq : (evenPairLocalImage hω x).map φ = rhs.map φ := by
    rw [StarSubalgebra.map_sup, StarSubalgebra.map_map, StarSubalgebra.map_map,
      show φ.comp (Matrix.leftKroneckerEmbed (n := Config d _)) = fL from
        StarAlgHom.ext (bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed hLP),
      show φ.comp (Matrix.rightKroneckerEmbed (m := Config d _)) = fR from
        StarAlgHom.ext (bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed hLP),
      hcm _ hFL, hcm _ hFR, evenPairLocalImage, StarSubalgebra.map_map, ← starRange_comp, ← hEq]
    congr 1; ext A
    change quasiLocalObservable d _ ((bipartiteLocalAlgebraEquiv hLP).symm
      (bipartiteLocalAlgebraEquiv hLP
        (hω.localRestrictionTo (SpinChain.regionSumset_evenPair x) A))) = _
    rw [StarAlgEquiv.symm_apply_apply]
    exact hω.quasiLocalObservable_localRestrictionTo (SpinChain.regionSumset_evenPair x) A
  have hmem {U V : StarSubalgebra ℂ _} (h : U.map φ = V.map φ) : U ≤ V := fun X hX ↦ by
    obtain ⟨Y, hY, hYX⟩ := StarSubalgebra.mem_map.mp
      (show φ X ∈ V.map φ by rw [← h]; exact ⟨X, hX, rfl⟩)
    exact ((quasiLocalObservable_injective d _).comp
      (bipartiteLocalAlgebraEquiv hLP).symm.injective) hYX ▸ hY
  have hL : evenSupportAlgebra hω x = FL.comap fL := by
    rw [evenSupportAlgebra, le_antisymm (hmem hMapEq) (hmem hMapEq.symm)]
    refine le_antisymm ?_ fun a ha ↦ ?_
    · rw [Matrix.left_support_algebra_le_iff_le_kronecker_submodule,
        Matrix.leftKroneckerEmbed_sup_rightKroneckerEmbed_toSubmodule]
      exact Submodule.map₂_le_map₂ le_rfl le_top
    · let j0 : Config d (SpinChain.rightPair x) := Classical.choice inferInstance
      exact (show Matrix.bipartiteSlice (Matrix.leftKroneckerEmbed a) j0 j0 = a by
        ext i k; simp [Matrix.bipartiteSlice_apply, Matrix.leftKroneckerEmbed_apply,
          Matrix.kroneckerMap_apply]) ▸ Matrix.bipartite_slice_mem_left_support_algebra _
        ((le_sup_left : StarSubalgebra.map _ _ ≤ _) ⟨a, ha, rfl⟩) j0 j0
  rw [embeddedEvenSupportAlgebra, hL, hcm _ hFL]

private noncomputable def rangeLocalMatrixEquiv
    (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    ↥((quasiLocalObservable d Λ).range) ≃⋆ₐ[ℂ]
      Matrix (Fin (∏ y ∈ Λ, d y)) (Fin (∏ y ∈ Λ, d y)) ℂ :=
  ((StarAlgEquiv.ofInjective _ (quasiLocalObservable_injective d Λ)).symm.trans
    CStarMatrix.ofMatrixStarAlgEquiv.symm).trans (Matrix.matrixReindexStarAlgEquiv
      ((Fintype.equivFin (Config d Λ)).trans (finCongr (card_config d Λ))))

private lemma evenSupport_le_leftPair (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedEvenSupportAlgebra hω x ≤ (quasiLocalObservable d (SpinChain.leftPair x)).range :=
  fun _ ⟨M, _, h⟩ ↦ ⟨CStarMatrix.ofMatrix M, h⟩

private lemma oddSupport_le_rightPair (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedOddSupportAlgebra hω x ≤ (quasiLocalObservable d (SpinChain.rightPair x)).range :=
  fun _ ⟨M, _, h⟩ ↦ ⟨CStarMatrix.ofMatrix M, h⟩

private noncomputable def suppEmbEquiv (Λ : Finset ℤ)
    (S : StarSubalgebra ℂ (Matrix (Config d Λ) (Config d Λ) ℂ)) :
    ↥S ≃⋆ₐ[ℂ] ↥(S.map (matrixToQuasiLocalObservable d Λ)) :=
  S.equivMapOfInjective _
    ((quasiLocalObservable_injective d Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.injective)

private lemma propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv
    {d₁ d₂ : ℤ → ℕ} [∀ y, NeZero (d₁ y)] [∀ y, NeZero (d₂ y)]
    {ω₁ : QuasiLocalAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₁}
    (ω₂ : QuasiLocalAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₂)
    (hω₁ : PropagatesWithin ω₁ (Finset.Icc (-1) 1))
    (Ψ : QuasiLocalAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₂)
    (hΨ : ∀ Λ : Finset ℤ, ((complHom Ψ).comp (quasiLocalObservable d₁ Λ)).range =
      (quasiLocalObservable d₂ Λ).range) (hconj : ∀ x, Ψ (ω₁ x) = ω₂ (Ψ x)) :
    ∃ hω₂ : PropagatesWithin ω₂ (Finset.Icc (-1) 1),
      gnvwIndex hω₁ = gnvwIndex hω₂ := by
  have hmap Λ : ((quasiLocalObservable d₁ Λ).range).map (complHom Ψ) =
      (quasiLocalObservable d₂ Λ).range := by rw [← starRange_comp, hΨ Λ]
  have hω₂ : PropagatesWithin ω₂ (Finset.Icc (-1) 1) := fun Λ _ ⟨A, hA⟩ ↦ by
    obtain ⟨B, hB⟩ := mem_starRange_iff.mp (hΨ Λ ▸ mem_starRange_iff.mpr ⟨A, rfl⟩)
    change Ψ (quasiLocalObservable d₁ Λ B) = _ at hB
    obtain ⟨C, hC⟩ := hω₁ Λ _ ⟨B, rfl⟩
    exact mem_starRange_iff.mp <| show ω₂ _ ∈ _ by
      rw [← hA, ← hB, ← hconj, ← hC, ← hΨ _]; exact ⟨C, rfl⟩
  refine ⟨hω₂, ?_⟩
  have hd0 : d₁ 0 = d₂ 0 := by
    let e0 : ↥((quasiLocalObservable d₁ {0}).range.map (complHom Ψ)) ≃⋆ₐ[ℂ]
        Matrix (Fin (∏ y ∈ ({0} : Finset ℤ), d₂ y)) _ ℂ := by
      rw [hmap {0}]; exact rangeLocalMatrixEquiv d₂ {0}
    simpa only [Finset.prod_singleton] using Matrix.matrixAlgEquiv_fin_eq
      (((rangeLocalMatrixEquiv d₁ {0}).symm.trans ((complEquivMap Ψ _).trans e0)).toAlgEquiv)
  have hEvenEq := embeddedEvenSupportAlgebra_eq_of_split hω₂ 0
    ((StarSubalgebra.map_mono (evenSupport_le_leftPair hω₁ 0)).trans_eq (hmap _))
    ((StarSubalgebra.map_mono (oddSupport_le_rightPair hω₁ 0)).trans_eq (hmap _)) (by
      rw [← StarSubalgebra.map_sup, ← hω₁.range_image_evenPair_eq_adjacentSupportJoin 0,
        ← complHom_eq ω₁, ← starRange_comp,
        show (complHom Ψ).comp ((complHom ω₁).comp (quasiLocalObservable d₁ _)) =
          (complHom ω₂).comp ((complHom Ψ).comp (quasiLocalObservable d₁ _)) from
          StarAlgHom.ext fun _ ↦ hconj _, starRange_comp, starRange_comp, hΨ _])
  obtain ⟨e1⟩ := (supportAlgebraMatrixSize_spec hω₁).2.1 0
  let eSwap : ↥(embeddedEvenSupportAlgebra hω₂ 0) ≃⋆ₐ[ℂ]
      ↥(embeddedEvenSupportAlgebra hω₁ 0) := by
    rw [hEvenEq]; exact (complEquivMap Ψ _).symm
  apply Subtype.ext; change (gnvwIndex hω₁ : ℚ) = _
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv hω₂ 0
      ((suppEmbEquiv _ _).trans (eSwap.trans ((suppEmbEquiv _ _).symm.trans e1))),
    coe_gnvwIndex_eq_even hω₁ 0, mul_zero, hd0]

private lemma gnvwIndex_regroup_comp {f p g : ℤ → ℤ} (hf : StrictMono f) (hp : StrictMono p)
    (hg : StrictMono g) (hfg : ∀ n, f (p n) = g n)
    (hfp : PropagatesWithin (regroupAut hp (regroupAut hf ω)) (Finset.Icc (-1) 1)) :
    ∃ hgω : PropagatesWithin (regroupAut hg ω) (Finset.Icc (-1) 1),
      gnvwIndex hfp = gnvwIndex hgω := by
  let Φ₁ := regroupQuasiLocalEquiv (regroupDim d f) hp
  let Φ₂ := regroupQuasiLocalEquiv d hf; let Φg := regroupQuasiLocalEquiv d hg
  refine propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv (regroupAut hg ω) hfp
    ((Φ₁.trans Φ₂).trans Φg.symm) (fun Λ ↦ ?_) fun x ↦ by
      simp only [Φ₁, Φ₂, Φg, regroupAut, StarAlgEquiv.trans_apply,
        StarAlgEquiv.apply_symm_apply]
  rw [starRange_trans _ Φg.symm, starRange_trans Φ₁ Φ₂, starRange_comp,
    regroupQuasiLocalEquiv_map _ hp Λ, regroupQuasiLocalEquiv_map d hf _, regroupExpand_comp hf Λ,
    show regroupExpand (f ∘ p) Λ = regroupExpand g Λ from
      congrArg (regroupExpand · Λ) (funext hfg),
    ← regroupQuasiLocalEquiv_map d hg Λ, map_complHom_symm_map Φg]

private lemma pair_eq_Ico (k : ℤ) : SpinChain.evenPair k = Finset.Ico (2 * k) (2 * k + 2) ∧
    SpinChain.leftPair k = Finset.Ico (2 * k - 1) (2 * k + 1) ∧
    SpinChain.rightPair k = Finset.Ico (2 * k + 1) (2 * k + 3) :=
  ⟨by ext y; simp [SpinChain.evenPair]; omega, by ext y; simp [SpinChain.leftPair]; omega,
   by ext y; simp [SpinChain.rightPair]; omega⟩

private lemma range_image_Ico_even (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    {k m : ℤ} (hkm : k + 1 < m) :
    ((complHom ω).comp (quasiLocalObservable d (Finset.Ico (2 * k) (2 * m)))).range =
      embeddedEvenSupportAlgebra hω k ⊔
        (quasiLocalObservable d (Finset.Ico (2 * k + 1) (2 * m - 1))).range ⊔
        embeddedOddSupportAlgebra hω (m - 1) := by
  have hr (j : ℤ) : embeddedOddSupportAlgebra hω (j - 1) ⊔ embeddedEvenSupportAlgebra hω j =
      (quasiLocalObservable d (Finset.Ico (2 * j - 1) (2 * j + 1))).range := by
    have h := hω.adjacentSupportJoin_eq_range_rightPair (j - 1)
    rwa [show j - 1 + 1 = j by ring, (pair_eq_Ico (j - 1)).2.2,
      show 2 * (j - 1) + 1 = 2 * j - 1 by ring, show 2 * (j - 1) + 3 = 2 * j + 1 by ring] at h
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - k - 2 by omega)
  obtain rfl : m = k + n + 2 := by omega
  clear hkm hn; induction n with
  | zero =>
    rw [show 2 * (k + (0 : ℕ) + 2) = 2 * k + 4 by ring,
      show 2 * k + 4 - 1 = 2 * (k + 1) + 1 by ring, show k + (0 : ℕ) + 2 - 1 = k + 1 by ring,
      starRange_comp, range_Ico_union (by omega : 2 * k ≤ 2 * k + 2) (by omega),
      StarSubalgebra.map_sup, ← starRange_comp, ← starRange_comp, ← (pair_eq_Ico k).1,
      show Finset.Ico (2 * k + 2) (2 * k + 4) = SpinChain.evenPair (k + 1) by
        rw [(pair_eq_Ico (k + 1)).1]; congr 1 <;> ring,
      complHom_eq ω, hω.range_image_evenPair_eq_adjacentSupportJoin k,
      hω.range_image_evenPair_eq_adjacentSupportJoin (k + 1), show 2 * k + 1 = 2 * (k + 1) - 1 by
        ring, ← hr (k + 1), show k + 1 - 1 = k by ring]; simp only [sup_assoc]
  | succ r ih =>
    let j := k + r + 2
    rw [show 2 * (k + (r + 1 : ℕ) + 2) = 2 * j + 2 by push_cast [j]; ring,
      show 2 * j + 2 - 1 = 2 * j + 1 by ring, show k + (r + 1 : ℕ) + 2 - 1 = j by
        push_cast [j]; ring, starRange_comp,
      range_Ico_union (by omega : 2 * k ≤ 2 * j) (by omega), StarSubalgebra.map_sup,
      ← starRange_comp, ← starRange_comp, ← (pair_eq_Ico j).1, ih, complHom_eq ω,
      hω.range_image_evenPair_eq_adjacentSupportJoin j,
      show k + (r : ℤ) + 2 - 1 = j - 1 from rfl,
      show 2 * (k + (r : ℤ) + 2) - 1 = 2 * j - 1 from rfl,
      range_Ico_union (a := 2 * k + 1) (b := 2 * j - 1) (c := 2 * j + 1) (by omega) (by omega),
      ← hr j]; simp only [sup_assoc]

private lemma commute_of_range_disjoint {S T : StarSubalgebra ℂ (QuasiLocalAlgebra d)}
    {Λ Γ : Finset ℤ} (hS : S ≤ (quasiLocalObservable d Λ).range)
    (hT : T ≤ (quasiLocalObservable d Γ).range) (hdisj : Disjoint Λ Γ) (a : S) (b : T) :
    Commute (a : QuasiLocalAlgebra d) b :=
  QuasiLocalSupportedIn.commute_of_disjoint (hS a.2) (hT b.2) hdisj

/-- One-site shift invariance of the site-dependent GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_shiftOne (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    gnvwIndex (hω.regroup strictMono_shiftOne) = gnvwIndex hω := by
  let hω1 := hω.regroup strictMono_shiftOne
  let Φ₁ := regroupQuasiLocalEquiv d strictMono_shiftOne
  let Q Λ := (quasiLocalObservable d Λ).range; let R0 := embeddedEvenSupportAlgebra hω 0
  let W Λ := ((complHom ω).comp (quasiLocalObservable d Λ)).range
  let S3 := (embeddedOddSupportAlgebra hω1 1).map (complHom Φ₁)
  let : Nontrivial (QuasiLocalAlgebra d) := (quasiLocalObservable_injective d ∅).nontrivial
  have hΦ Λ := regroupQuasiLocalEquiv_map d strictMono_shiftOne Λ
  have hShift (j : ℤ) : W (Finset.Ico (2 * j + 1) (2 * j + 3)) =
      (embeddedEvenSupportAlgebra hω1 j).map (complHom Φ₁) ⊔
        (embeddedOddSupportAlgebra hω1 j).map (complHom Φ₁) := by
    dsimp only [W]
    rw [show Finset.Ico (2 * j + 1) (2 * j + 3) = regroupExpand shiftOne (SpinChain.evenPair j) by
        rw [(pair_eq_Ico j).1, regroupExpand_Ico strictMono_shiftOne]; simp only [shiftOne]
        congr 1; ring, ← regroup_range_image strictMono_shiftOne ω,
      complHom_eq (regroupAut strictMono_shiftOne ω),
      hω1.range_image_evenPair_eq_adjacentSupportJoin j, StarSubalgebra.map_sup]
  have hsub {p q : ℤ} (h1 : 0 ≤ p) (h2 : q ≤ 5) :
      W (Finset.Ico p q) ≤ W (Finset.Ico 0 5) := by
    dsimp only [W]; rw [starRange_comp, starRange_comp]
    exact StarSubalgebra.map_mono (range_mono (Finset.Ico_subset_Ico h1 h2))
  have h5 : (Q (Finset.Ico 0 5)).map (complHom ω) = R0 ⊔ Q (Finset.Ico 1 4) ⊔ S3 := by
    rw [← starRange_comp]; apply le_antisymm
    · have hmid : Q (Finset.Ico 1 4) ≤ R0 ⊔ Q (Finset.Ico 1 4) ⊔ S3 :=
        le_sup_right.trans le_sup_left
      rw [starRange_comp, range_Ico_union (by omega : (0 : ℤ) ≤ 3) (by omega),
        range_Ico_union (by omega : (0 : ℤ) ≤ 2) (by omega), StarSubalgebra.map_sup,
        StarSubalgebra.map_sup, ← starRange_comp, ← starRange_comp, ← starRange_comp]
      refine sup_le (sup_le ?_ (le_trans (fun _ hx ↦ by
        obtain ⟨A, rfl⟩ := mem_starRange_iff.mp hx
        exact range_mono (by decide) (hω _ _ ⟨A, rfl⟩)) hmid)) ?_
      · rw [show Finset.Ico (0 : ℤ) 2 = SpinChain.evenPair 0 by decide, complHom_eq ω,
          hω.range_image_evenPair_eq_adjacentSupportJoin 0]
        exact sup_le (le_sup_left.trans le_sup_left)
          ((oddSupport_le_rightPair hω 0).trans ((range_mono (by decide)).trans hmid))
      · rw [show Finset.Ico (3 : ℤ) 5 = Finset.Ico (2 * 1 + 1) (2 * 1 + 3) by decide]
        exact (hShift 1).trans_le <| sup_le (((StarSubalgebra.map_mono (evenSupport_le_leftPair
          hω1 1)).trans_eq (hΦ _)).trans ((range_mono (by decide)).trans hmid)) le_sup_right
    · have hE := (range_image_Ico_even hω (k := 0) (m := 2) (by omega)).symm.trans_le
        (hsub le_rfl (by omega))
      have hS2 : Q (Finset.Ico 2 4) ≤ W (Finset.Ico 0 5) := by
        rw [congrArg Q (by decide : Finset.Ico (2 : ℤ) 4 =
            regroupExpand shiftOne (SpinChain.rightPair 0))]
        dsimp only [Q]
        rw [← hΦ, ← hω1.adjacentSupportJoin_eq_range_rightPair 0, StarSubalgebra.map_sup]
        exact sup_le ((le_sup_right.trans_eq (hShift 0).symm).trans (hsub (by decide) (by decide)))
          ((le_sup_left.trans_eq (hShift 1).symm).trans (hsub (by decide) (by decide)))
      refine sup_le (sup_le ((le_sup_left.trans le_sup_left).trans hE) ?_)
        ((le_sup_right.trans_eq (hShift 1).symm).trans (hsub (by decide) (by decide)))
      rw [show Q (Finset.Ico 1 4) = Q (Finset.Ico 1 3) ⊔ Q (Finset.Ico 3 4) from
        range_Ico_union (by omega) (by omega)]
      exact sup_le ((le_sup_right.trans le_sup_left).trans hE) ((range_mono (by decide)).trans hS2)
  let r0 := supportAlgebraMatrixSize hω 0; let s3 := supportAlgebraMatrixSize hω1 3
  let M := ∏ y ∈ Finset.Ico (1 : ℤ) 4, d y
  have : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun y _ ↦ NeZero.ne (d y)⟩
  obtain ⟨eR0⟩ := (supportAlgebraMatrixSize_spec hω).2.1 0
  obtain ⟨eS3⟩ := (supportAlgebraMatrixSize_spec hω1).2.2.1 1
  have hLsup : R0 ≤ Q (Finset.Ico (-1) 1) :=
    (evenSupport_le_leftPair hω 0).trans_eq (congrArg Q (by decide))
  have hUsup : S3 ≤ Q (Finset.Ico 4 6) := (StarSubalgebra.map_mono
    (oddSupport_le_rightPair hω1 1)).trans_eq <| (hΦ _).trans (congrArg Q (by decide))
  have hTotal := StarSubalgebra.commutingSupEquivMatrix _ _
    (commute_of_range_disjoint (sup_le (hLsup.trans (range_mono (by decide)))
      (range_mono (by decide)) : _ ≤ Q (Finset.Ico (-1) 4)) hUsup (by decide))
    (StarSubalgebra.commutingSupEquivMatrix _ _ (commute_of_range_disjoint hLsup le_rfl (by decide))
      ((suppEmbEquiv _ _).symm.trans eR0) (rangeLocalMatrixEquiv d (Finset.Ico 1 4)))
    ((complEquivMap Φ₁ _).symm.trans ((suppEmbEquiv _ _).symm.trans eS3))
  let e5 : ↥(R0 ⊔ Q (Finset.Ico 1 4) ⊔ S3) ≃⋆ₐ[ℂ]
      Matrix (Fin (∏ y ∈ Finset.Ico (0 : ℤ) 5, d y)) _ ℂ := by
    rw [← h5]; exact (complEquivMap ω _).symm.trans (rangeLocalMatrixEquiv d (Finset.Ico 0 5))
  have hcancel : r0 * s3 = d 0 * d 4 := Nat.eq_of_mul_eq_mul_right (NeZero.pos M) <| by
    have h : r0 * M * s3 = ∏ y ∈ Finset.Ico (0 : ℤ) 5, d y :=
      Matrix.matrixAlgEquiv_fin_eq (hTotal.symm.trans e5).toAlgEquiv
    rw [show ∏ y ∈ Finset.Ico (0 : ℤ) 5, d y = d 0 * M * d 4 by
        rw [show Finset.Ico (0 : ℤ) 5 = insert 0 (insert 4 (Finset.Ico 1 4)) by decide,
          Finset.prod_insert (by decide), Finset.prod_insert (by decide)]; ring,
      mul_right_comm r0 M s3, mul_right_comm (d 0) M (d 4)] at h; exact h
  apply Subtype.ext
  rw [coe_gnvwIndex_eq_odd hω1 1, coe_gnvwIndex_eq_even hω 0, mul_zero,
    show 2 * (1 : ℤ) + 1 = 3 by norm_num, show regroupDim d shiftOne 3 = d 4 by
      rw [regroupDim, show regroupCell shiftOne 3 = {4} by decide, Finset.prod_singleton],
    div_eq_div_iff (by exact_mod_cast NeZero.ne s3) (by exact_mod_cast NeZero.ne (d 0))]
  exact_mod_cast (show d 4 * d 0 = r0 * s3 by rw [Nat.mul_comm, hcancel])

/-- Wide-cell regrouping invariance with even outer boundary sites: if every cell
\([g(n), g(n+1))\) has length at least \(4\) and \(g(0), g(2)\) are even, then regrouping
along \(g\) preserves the site-dependent GNVW index (GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_regroup_of_gap_four_even_ends
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {g : ℤ → ℤ}
    (hg4 : ∀ n : ℤ, g n + 4 ≤ g (n + 1)) (hg : StrictMono g)
    (hg0 : g 0 % 2 = 0) (hg2 : g 2 % 2 = 0) :
    gnvwIndex (hω.regroup hg) = gnvwIndex hω := by
  let : Nontrivial (QuasiLocalAlgebra d) := (quasiLocalObservable_injective d ∅).nontrivial
  let k := g 0 / 2; let b := g 1; let m := g 2 / 2; let Φ := regroupQuasiLocalEquiv d hg
  let Q Λ := (quasiLocalObservable d Λ).range
  have ha : g 0 = 2 * k := by omega
  have hc : g 2 = 2 * m := by omega
  have hbd : 2 * k + 4 ≤ b ∧ b + 4 ≤ 2 * m ∧ g (-1) + 4 ≤ 2 * k ∧ 2 * m + 4 ≤ g 3 :=
    ⟨ha ▸ hg4 0, hc ▸ hg4 1, by simpa [ha] using hg4 (-1), hc ▸ hg4 2⟩
  let FL := embeddedEvenSupportAlgebra hω k ⊔ Q (Finset.Ico (2 * k + 1) b)
  let FR := Q (Finset.Ico b (2 * m - 1)) ⊔ embeddedOddSupportAlgebra hω (m - 1)
  have hmapSymm Λ : (Q (regroupExpand g Λ)).map (complHom Φ.symm) =
      (quasiLocalObservable (regroupDim d g) Λ).range := by
    dsimp only [Q]; rw [← regroupQuasiLocalEquiv_map d hg Λ, map_complHom_symm_map Φ]
  have hEvenG := embeddedEvenSupportAlgebra_eq_of_split (hω.regroup hg) 0
    (FL := FL.map (complHom Φ.symm)) (FR := FR.map (complHom Φ.symm))
    ((StarSubalgebra.map_mono <| by
      rw [show SpinChain.leftPair 0 = Finset.Ico (-1) 1 by decide, regroupExpand_Ico hg]
      exact sup_le ((evenSupport_le_leftPair hω k).trans (range_mono <| by
        rw [(pair_eq_Ico k).2.1]; exact Finset.Ico_subset_Ico (by omega) (by omega)))
        (range_mono (Finset.Ico_subset_Ico (by omega) le_rfl))).trans_eq (hmapSymm _))
    ((StarSubalgebra.map_mono <| by
      rw [show SpinChain.rightPair 0 = Finset.Ico 1 3 by decide, regroupExpand_Ico hg]
      exact sup_le (range_mono (Finset.Ico_subset_Ico le_rfl (by omega)))
        ((oddSupport_le_rightPair hω _).trans (range_mono <| by
          rw [(pair_eq_Ico _).2.2]; exact Finset.Ico_subset_Ico (by omega) (by omega)))).trans_eq
      (hmapSymm _)) (by
      rw [← StarSubalgebra.map_sup, ← show ((complHom ω).comp
          (quasiLocalObservable d (Finset.Ico (2 * k) (2 * m)))).range = FL ⊔ FR by
            rw [range_image_Ico_even hω (by omega),
              range_Ico_union (by omega : 2 * k + 1 ≤ b) (by omega)]
            simp only [FL, FR, Q, sup_assoc],
        ← show regroupExpand g (SpinChain.evenPair 0) = Finset.Ico (2 * k) (2 * m) by
            rw [show SpinChain.evenPair 0 = Finset.Ico 0 2 by decide, regroupExpand_Ico hg, ha, hc],
        ← regroup_range_image hg ω (SpinChain.evenPair 0), map_complHom_symm_map Φ])
  obtain ⟨eLk⟩ := (supportAlgebraMatrixSize_spec hω).2.1 k
  let M0 := ∏ y ∈ Finset.Ico (2 * k + 1) b, d y
  have : NeZero M0 := ⟨Finset.prod_ne_zero_iff.mpr fun y _ ↦ NeZero.ne (d y)⟩
  let eFL := StarSubalgebra.commutingSupEquivMatrix _ _
    (commute_of_range_disjoint (evenSupport_le_leftPair hω k) le_rfl
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [(pair_eq_Ico k).2.1] at h1; simp only [Finset.mem_Ico] at h1 h2; omega))
    ((suppEmbEquiv _ _).symm.trans eLk) (rangeLocalMatrixEquiv d (Finset.Ico (2 * k + 1) b))
  let eSwap : ↥(embeddedEvenSupportAlgebra (hω.regroup hg) 0) ≃⋆ₐ[ℂ] ↥FL := by
    rw [hEvenG]; exact (complEquivMap Φ.symm FL).symm
  have hDg0 : regroupDim d g 0 = d (2 * k) * M0 := by
    rw [regroupDim, regroupCell, zero_add, ha, show Finset.Ico (2 * k) (g 1) = insert (2 * k)
      (Finset.Ico (2 * k + 1) b) by ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp)]
  apply Subtype.ext
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv (hω.regroup hg) 0
      ((suppEmbEquiv _ _).trans (eSwap.trans eFL)), mul_zero, hDg0, coe_gnvwIndex_eq_even hω k]
  change ((supportAlgebraMatrixSize hω (2 * k) * M0 : ℕ) : ℚ) /
      ((d (2 * k) * M0 : ℕ) : ℚ) = _
  push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast NeZero.ne M0)

/-- Arbitrary strictly increasing regrouping invariance of the site-dependent GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2). -/
theorem PropagatesWithin.gnvwIndex_regroup (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    {f : ℤ → ℤ} (hf : StrictMono f) : gnvwIndex (hω.regroup hf) = gnvwIndex hω := by
  have hsame {h : ℤ → ℤ} (hh4 : ∀ n : ℤ, h n + 4 ≤ h (n + 1)) (hh : StrictMono h)
      (hpar : h 0 % 2 = h 2 % 2) : gnvwIndex (hω.regroup hh) = gnvwIndex hω := by
    by_cases h0 : h 0 % 2 = 0
    · exact gnvwIndex_regroup_of_gap_four_even_ends hω hh4 hh h0 (hpar ▸ h0)
    · let h' n := h n - 1
      have hh' : StrictMono h' := fun _ _ hlt ↦ sub_lt_sub_right (hh hlt) 1
      obtain ⟨_, hcomp⟩ := gnvwIndex_regroup_comp strictMono_shiftOne hh' hh
        (fun n ↦ by simp [shiftOne, h']) ((hω.regroup strictMono_shiftOne).regroup hh')
      exact hcomp.symm.trans <| (gnvwIndex_regroup_of_gap_four_even_ends
        (hω.regroup strictMono_shiftOne) (fun n ↦ by dsimp only [h']; have := hh4 n; omega) hh'
        (by dsimp only [h']; omega) (by dsimp only [h']; omega)).trans (gnvwIndex_shiftOne hω)
  have hlin (s t : ℤ) (hs : 1 ≤ s) (hpar : f (4 * t) % 2 = f (4 * (s * 2 + t)) % 2) :
      gnvwIndex (hω.regroup hf) = gnvwIndex hω := by
    let p n := 4 * (s * n + t)
    have hp4 : ∀ n : ℤ, p n + 4 ≤ p (n + 1) := fun n ↦ by dsimp only [p]; nlinarith
    have hp : StrictMono p := fun _ _ hlt ↦ by dsimp only [p]; nlinarith
    have hfp4 : ∀ n : ℤ, (f ∘ p) n + 4 ≤ (f ∘ p) (n + 1) := fun n ↦ by
      have h1 := strictMono_int_add_le hf (p n) 4; push_cast at h1
      exact h1.trans (hf.monotone (hp4 n))
    obtain ⟨_, hcomp⟩ := gnvwIndex_regroup_comp hf hp (hf.comp hp) (fun _ ↦ rfl)
      ((hω.regroup hf).regroup hp)
    exact (gnvwIndex_regroup_of_gap_four_even_ends (hω.regroup hf) hp4 hp
      (by dsimp only [p]; omega) (by dsimp only [p]; omega)).symm.trans <|
      hcomp.trans (hsame hfp4 (hf.comp hp) (by simpa [p] using hpar))
  exact if h08 : f 0 % 2 = f 8 % 2 then hlin 1 0 le_rfl (by simpa using h08)
    else if h816 : f 8 % 2 = f 16 % 2 then hlin 1 2 le_rfl (by simpa using h816)
    else hlin 2 0 (by omega) (by norm_num; omega)

end RegroupingIndex

private lemma homogQuasiLocalEquiv_range (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (Λ : Finset ℤ) :
    ((complHom (homogQuasiLocalEquiv α)).comp (SpinChain.quasiLocalObservable α Λ)).range =
      (quasiLocalObservable (fun _ ↦ Fintype.card α) Λ).range := by
  let d0 : ℤ → ℕ := fun _ ↦ Fintype.card α
  let g := (complHom (homogQuasiLocalEquiv α)).comp (SpinChain.quasiLocalObservable α Λ)
  have hle : g.range ≤ (quasiLocalObservable d0 Λ).range := fun _ ⟨A, h⟩ ↦
    ⟨_, (homogQuasiLocalEquiv_quasiLocalObservable α Λ A).symm.trans h⟩
  let eOut := StarAlgEquiv.ofInjective _ (quasiLocalObservable_injective d0 Λ)
  let e1 : Matrix (SpinChain.Config α Λ) _ ℂ ≃⋆ₐ[ℂ] _ := CStarMatrix.ofMatrixStarAlgEquiv
  let e2 : Matrix (Config d0 Λ) _ ℂ ≃⋆ₐ[ℂ] _ := CStarMatrix.ofMatrixStarAlgEquiv
  let f := e2.symm.toStarAlgHom.comp (eOut.symm.toStarAlgHom.comp
    ((g.codRestrict _ fun A ↦ hle ⟨A, rfl⟩).comp e1.toStarAlgHom))
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by
    rw [Module.finrank_matrix, Module.finrank_matrix, SpinChain.card_config, card_config,
      Finset.prod_const])).mp (e2.symm.injective.comp <| eOut.symm.injective.comp fun _ _ h ↦
        e1.injective <| SpinChain.quasiLocalObservable_injective α Λ <|
          EquivLike.injective (homogQuasiLocalEquiv α) (congrArg Subtype.val h))
  refine le_antisymm hle fun _ ⟨B, hB⟩ ↦ ?_
  obtain ⟨M, hM⟩ := hsurj (e2.symm B)
  have h := congrArg (fun x ↦ (eOut x).1)
    (e2.symm.injective hM : eOut.symm (g.codRestrict _ (fun A ↦ hle ⟨A, rfl⟩) (e1 M)) = B)
  rw [StarAlgEquiv.apply_symm_apply] at h; exact mem_starRange_iff.mpr ⟨e1 M, h.trans hB⟩

private lemma strictMono_mul_nat (L : ℕ) [NeZero L] :
    StrictMono (fun n : ℤ ↦ (L : ℤ) * n) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left h (by exact_mod_cast NeZero.pos L)

private lemma expandedRegion_eq_regroupExpand (L : ℕ) [NeZero L] (Λ : Finset ℤ) :
    SpinChain.expandedRegion L Λ = regroupExpand (fun n ↦ (L : ℤ) * n) Λ := by
  have hL : 0 < (L : ℤ) := by exact_mod_cast NeZero.pos L
  ext z; rw [SpinChain.mem_expandedRegion, Int.divModEquiv_apply,
    mem_regroupExpand_iff (strictMono_mul_nat L), show regroupCellOf (strictMono_mul_nat L) z =
      z / (L : ℤ) by rw [regroupCellOf_eq_iff (strictMono_mul_nat L), regroupCell, Finset.mem_Ico]
                     have := Int.emod_add_mul_ediv z (L : ℤ); have := Int.emod_nonneg z hL.ne'
                     have := Int.emod_lt_of_pos z hL; constructor <;> linarith]

end SiteDependentChain

/-! ### Homogeneous uniform blocking invariance and multi-blocking uniqueness -/

namespace SpinChain

open SiteDependentChain (complHom starRange_comp starRange_trans map_complHom_symm_map
  mem_starRange_iff homogQuasiLocalEquiv homogQuasiLocalEquiv_range strictMono_mul_nat
  expandedRegion_eq_regroupExpand regroupQuasiLocalEquiv regroupQuasiLocalEquiv_map regroupAut
  propagatesWithin_homogConjugate gnvwIndex_homogConjugate_eq
  propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv gnvwIndex_regroup_comp)

/-- Blocking a symmetric radius-\(R\) propagation interval by \(L \ge \max(R, 1)\) produces
nearest-neighbour propagation. -/
theorem blockedNeighborhood_symmetric_Icc_subset {R L : ℕ} [NeZero L] (hRL : R ≤ L) :
    blockedNeighborhood L (Finset.Icc (-(R : ℤ)) (R : ℤ)) ⊆ Finset.Icc (-1) 1 := by
  intro b hb; obtain ⟨r, s, n, hn, hrs⟩ := (mem_blockedNeighborhood_iff_exists_eq L _ b).mp hb
  rw [Finset.mem_Icc] at hn ⊢
  have : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have : (R : ℤ) ≤ L := by exact_mod_cast hRL
  have : (0 : ℤ) ≤ r ∧ (r : ℤ) < L ∧ (0 : ℤ) ≤ s ∧ (s : ℤ) < L :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast r.isLt, Nat.cast_nonneg _, by exact_mod_cast s.isLt⟩
  constructor <;> nlinarith

section HomogeneousBlocking

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}

private lemma gnvwIndex_blocked_eq_regroup {L : ℕ} [NeZero L]
    (hL : PropagatesWithin (blockedAutomorphism α L ω) (Finset.Icc (-1) 1)) :
    ∃ hR : SiteDependentChain.PropagatesWithin (regroupAut (strictMono_mul_nat L)
          ((homogQuasiLocalEquiv α).symm.trans (ω.trans (homogQuasiLocalEquiv α))))
        (Finset.Icc (-1) 1),
      PropagatesWithin.gnvwIndex hL = SiteDependentChain.PropagatesWithin.gnvwIndex hR := by
  let Hα := homogQuasiLocalEquiv α; let Hβ := homogQuasiLocalEquiv (Fin L → α)
  let Φ := regroupQuasiLocalEquiv (fun _ ↦ Fintype.card α) (strictMono_mul_nat L)
  let Ψ := ((Hβ.symm.trans (quasiLocalBlocking α L)).trans Hα).trans Φ.symm
  obtain ⟨hR, hEq⟩ := propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv
    (regroupAut (strictMono_mul_nat L) (Hα.symm.trans (ω.trans Hα)))
    (propagatesWithin_homogConjugate hL) Ψ (fun Λ ↦ by
      have hblk : ((complHom (quasiLocalBlocking α L)).comp
          (quasiLocalObservable (Fin L → α) Λ)).range =
          (quasiLocalObservable α (expandedRegion L Λ)).range := by
        ext x; simp only [mem_starRange_iff, StarAlgHom.comp_apply, complHom,
          StarAlgEquiv.toStarAlgHom_apply]
        exact ⟨fun ⟨A, h⟩ ↦ ⟨localBlocking α L Λ A,
            (quasiLocalBlocking_quasiLocalObservable α L Λ A).symm.trans h⟩,
          fun ⟨B, h⟩ ↦ ⟨(localBlocking α L Λ).symm B, by
            rw [quasiLocalBlocking_quasiLocalObservable, StarAlgEquiv.apply_symm_apply, h]⟩⟩
      rw [starRange_trans _ Φ.symm, starRange_trans _ Hα, starRange_trans Hβ.symm _,
        starRange_comp, ← homogQuasiLocalEquiv_range (Fin L → α) Λ, starRange_comp,
        map_complHom_symm_map Hβ, ← starRange_comp, hblk, ← starRange_comp,
        homogQuasiLocalEquiv_range, expandedRegion_eq_regroupExpand L Λ,
        ← regroupQuasiLocalEquiv_map _ (strictMono_mul_nat L) Λ, map_complHom_symm_map Φ])
    fun x ↦ by
      simp only [Ψ, Hα, Hβ, Φ, regroupAut, blockedAutomorphism, StarAlgEquiv.trans_apply,
        StarAlgEquiv.apply_symm_apply, StarAlgEquiv.symm_apply_apply]
  exact ⟨hR, (gnvwIndex_homogConjugate_eq hL).symm.trans hEq⟩

/-- Uniform \(L\)-blocking of a nearest-neighbour homogeneous QCA still propagates within
\(\{-1, 0, 1\}\). -/
theorem PropagatesWithin.blockedNearestNeighbor (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (L : ℕ) [NeZero L] : PropagatesWithin (blockedAutomorphism α L ω) (Finset.Icc (-1) 1) :=
  hω.blocked.mono <| by simpa only [Nat.cast_one] using
    blockedNeighborhood_symmetric_Icc_subset (R := 1) (L := L) (Nat.pos_of_ne_zero (NeZero.ne L))

/-- Uniform \(L\)-blocking invariance of the homogeneous GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2; CPSV17, arXiv:1703.09188, Appendix). -/
theorem PropagatesWithin.gnvwIndex_blocked (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (L : ℕ) [NeZero L] :
    PropagatesWithin.gnvwIndex (hω.blockedNearestNeighbor L) = PropagatesWithin.gnvwIndex hω := by
  obtain ⟨_, hEq⟩ := gnvwIndex_blocked_eq_regroup (hω.blockedNearestNeighbor L)
  exact hEq.trans <| (SiteDependentChain.PropagatesWithin.gnvwIndex_regroup
    (propagatesWithin_homogConjugate hω) (strictMono_mul_nat L)).trans
    (gnvwIndex_homogConjugate_eq hω)

/-- Multi-blocking uniqueness: any two positive block lengths \(k_1, k_2 \ge 1\) under which
\(\omega\) becomes nearest-neighbour yield the same GNVW index
(GNVW, arXiv:0910.3675v2, Section 7.2; CPSV17, arXiv:1703.09188, Appendix). -/
theorem gnvwIndex_blocked_eq_of_propagatesWithin {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (h₁ : PropagatesWithin (blockedAutomorphism α k₁ ω) (Finset.Icc (-1) 1))
    (h₂ : PropagatesWithin (blockedAutomorphism α k₂ ω) (Finset.Icc (-1) 1)) :
    PropagatesWithin.gnvwIndex h₁ = PropagatesWithin.gnvwIndex h₂ := by
  obtain ⟨hR₁, heq₁⟩ := gnvwIndex_blocked_eq_regroup h₁
  obtain ⟨hR₂, heq₂⟩ := gnvwIndex_blocked_eq_regroup h₂
  have : NeZero (k₁ * k₂) := ⟨mul_ne_zero (NeZero.ne k₁) (NeZero.ne k₂)⟩
  obtain ⟨_, h12⟩ := gnvwIndex_regroup_comp (strictMono_mul_nat k₁) (strictMono_mul_nat k₂)
    (strictMono_mul_nat (k₁ * k₂)) (fun _ ↦ by push_cast; ring) (hR₁.regroup _)
  obtain ⟨_, h21⟩ := gnvwIndex_regroup_comp (strictMono_mul_nat k₂) (strictMono_mul_nat k₁)
    (strictMono_mul_nat (k₁ * k₂)) (fun _ ↦ by push_cast; ring) (hR₂.regroup _)
  exact heq₁.trans <| (hR₁.gnvwIndex_regroup _).symm.trans <|
    h12.trans <| h21.symm.trans <| (hR₂.gnvwIndex_regroup _).trans heq₂.symm

/-- Well-definedness of the GNVW index for any finite-propagation QCA: there is a unique positive
rational agreed upon by every nearest-neighbour blocking length
(GNVW, arXiv:0910.3675v2, Section 7.2; CPSV17, arXiv:1703.09188, Appendix). -/
theorem HasFinitePropagation.existsUnique_blocked_gnvwIndex (hω : HasFinitePropagation ω) :
    ∃! q : {q : ℚ // 0 < q}, ∀ (k : ℕ) [NeZero k]
      (hk : PropagatesWithin (blockedAutomorphism α k ω) (Finset.Icc (-1) 1)),
      PropagatesWithin.gnvwIndex hk = q := by
  obtain ⟨k₀, _, hprop₀⟩ := hω.exists_blocked_nearest_neighbor
  refine ⟨PropagatesWithin.gnvwIndex hprop₀, fun k _ hk ↦
    gnvwIndex_blocked_eq_of_propagatesWithin hk hprop₀, fun q hq ↦ (hq k₀ hprop₀).symm⟩

end HomogeneousBlocking

end SpinChain
