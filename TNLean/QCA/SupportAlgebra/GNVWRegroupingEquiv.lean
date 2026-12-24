/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.SupportAlgebra.SiteChainGNVWIndex
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant
import QICLean.Algebra.MatrixAlgebra.SkolemNoether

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

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

namespace SiteDependentChain

section CompletionTransport

variable {A B C : Type*} [NormedRing A] [NormedRing B] [NormedRing C] [NormedAlgebra ℂ A]
  [NormedAlgebra ℂ B] [NormedAlgebra ℂ C] [StarRing A] [StarRing B] [StarRing C]
  [NormedStarGroup A] [NormedStarGroup B] [NormedStarGroup C] [StarModule ℂ A] [StarModule ℂ B]
  [StarModule ℂ C] {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] [Algebra ℂ R]
  [Algebra ℂ S] [Algebra ℂ T] [StarRing R] [StarRing S] [StarRing T] [StarModule ℂ S]
  [StarModule ℂ T]

/-- Underlying star-algebra homomorphism of a completion equivalence. -/
noncomputable def complHom
    (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B) :
    UniformSpace.Completion A →⋆ₐ[ℂ] UniformSpace.Completion B := e.toStarAlgHom

omit [StarModule ℂ A] [StarModule ℂ B] in
lemma complHom_eq (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B) :
    complHom e = e.toStarAlgHom := rfl

lemma mem_starRange_iff {f : R →⋆ₐ[ℂ] S} {x : S} :
    x ∈ f.range ↔ ∃ a, f a = x := Iff.rfl

lemma starRange_comp [StarModule ℂ R] (g : S →⋆ₐ[ℂ] T) (f : R →⋆ₐ[ℂ] S) :
    (g.comp f).range = f.range.map g := by
  rw [StarAlgHom.range_eq_map_top, ← StarSubalgebra.map_map, ← StarAlgHom.range_eq_map_top]

lemma map_complHom_symm_map
    (e : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B)
    (U : StarSubalgebra ℂ (UniformSpace.Completion A)) :
    (U.map (complHom e)).map (complHom e.symm) = U := by
  rw [StarSubalgebra.map_map,
    show (complHom e.symm).comp (complHom e) = StarAlgHom.id ℂ _ from
      StarAlgHom.ext e.symm_apply_apply,
    StarSubalgebra.map_id]

lemma starRange_trans [StarModule ℂ R]
    (e₁ : UniformSpace.Completion A ≃⋆ₐ[ℂ] UniformSpace.Completion B)
    (e₂ : UniformSpace.Completion B ≃⋆ₐ[ℂ] UniformSpace.Completion C)
    (f : R →⋆ₐ[ℂ] UniformSpace.Completion A) :
    ((complHom (e₁.trans e₂)).comp f).range =
      (((complHom e₁).comp f).range).map (complHom e₂) := by
  rw [show complHom (e₁.trans e₂) = (complHom e₂).comp (complHom e₁) from rfl,
    starRange_comp, ← StarSubalgebra.map_map, ← starRange_comp]

/-- Equivalence between a star-subalgebra and its image under a completion equivalence. -/
noncomputable def complEquivMap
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

lemma strictMono_int_add_le {f : ℤ → ℤ} (hf : StrictMono f) (m : ℤ) (k : ℕ) :
    f m + k ≤ f (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hf (lt_add_one (m + k)); push_cast at this ⊢
    rw [show m + (k + 1 : ℤ) = m + k + 1 by ring]; omega

lemma existsUnique_mem_regroupCell {f : ℤ → ℤ} (hf : StrictMono f) (y : ℤ) :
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

noncomputable def regroupCellOf {f : ℤ → ℤ} (hf : StrictMono f) (y : ℤ) : ℤ :=
  Classical.choose (existsUnique_mem_regroupCell hf y)

lemma regroupCellOf_eq_iff {f : ℤ → ℤ} (hf : StrictMono f) {y n : ℤ} :
    regroupCellOf hf y = n ↔ y ∈ regroupCell f n :=
  ⟨fun h ↦ h ▸ (Classical.choose_spec (existsUnique_mem_regroupCell hf y)).1,
    fun h ↦ ((Classical.choose_spec (existsUnique_mem_regroupCell hf y)).2 n h).symm⟩

lemma mem_regroupExpand_iff {f : ℤ → ℤ} (hf : StrictMono f)
    {Λ : Finset ℤ} {y : ℤ} : y ∈ regroupExpand f Λ ↔ regroupCellOf hf y ∈ Λ := by
  simp only [regroupExpand, Finset.mem_biUnion]
  exact ⟨fun ⟨_, hn, hy⟩ ↦ (regroupCellOf_eq_iff hf).mpr hy ▸ hn,
    fun h ↦ ⟨regroupCellOf hf y, h, (regroupCellOf_eq_iff hf).mp rfl⟩⟩

private lemma regroupExpand_mono {f : ℤ → ℤ} {Λ Γ : Finset ℤ} (h : Λ ⊆ Γ) :
    regroupExpand f Λ ⊆ regroupExpand f Γ := Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma regroupExpand_Ico {f : ℤ → ℤ} (hf : StrictMono f) (a b : ℤ) :
    regroupExpand f (Finset.Ico a b) = Finset.Ico (f a) (f b) := by
  ext y; rw [mem_regroupExpand_iff hf, Finset.mem_Ico, Finset.mem_Ico]
  have hy := Finset.mem_Ico.mp ((regroupCellOf_eq_iff hf).mp (rfl : regroupCellOf hf y = _))
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(hf.monotone ha).trans hy.1,
      hy.2.trans_le (hf.monotone (by omega))⟩,
    fun ⟨ha, hb⟩ ↦ ⟨by_contra fun _ ↦ ?_, by_contra fun _ ↦ ?_⟩⟩
  · exact absurd (hf.monotone (show regroupCellOf hf y + 1 ≤ a by omega)) (by omega)
  · exact absurd (hf.monotone (show b ≤ regroupCellOf hf y by omega)) (by omega)

lemma regroupExpand_comp {f p : ℤ → ℤ} (hf : StrictMono f) (Λ : Finset ℤ) :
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

/-- The labels of a regrouped cell are the configurations of its sites. -/
noncomputable def cellConfigEquiv (d : ℤ → ℕ) (f : ℤ → ℤ) (n : ℤ) :
    Fin (regroupDim d f n) ≃ Config d (regroupCell f n) :=
  ((Fintype.equivFin _).trans (finCongr (card_config d (regroupCell f n)))).symm

/-- The configurations of regrouped cells are the configurations of all their sites. -/
noncomputable def regroupConfigEquiv (d : ℤ → ℕ) {f : ℤ → ℤ} (hf : StrictMono f)
    (Λ : Finset ℤ) : Config (regroupDim d f) Λ ≃ Config d (regroupExpand f Λ) where
  toFun cfg y := cellConfigEquiv d f (regroupCellOf hf y.val)
    (cfg ⟨regroupCellOf hf y.val, (mem_regroupExpand_iff hf).mp y.property⟩)
    ⟨y.val, (regroupCellOf_eq_iff hf).mp rfl⟩
  invFun cfg n := (cellConfigEquiv d f n.val).symm fun y ↦
    cfg ⟨y.val, Finset.mem_biUnion.mpr ⟨n.val, n.property, y.property⟩⟩
  left_inv cfg := by
    funext n; apply (cellConfigEquiv d f n.val).injective; rw [Equiv.apply_symm_apply]; funext y
    exact (show ∀ (m : ℤ) (hm : m ∈ Λ) (hy : y.val ∈ regroupCell f m), m = n.val →
      cellConfigEquiv d f m (cfg ⟨m, hm⟩) ⟨y.val, hy⟩ = cellConfigEquiv d f n.val (cfg n) y
      from by rintro m _ _ rfl; rfl) _ _ _ ((regroupCellOf_eq_iff hf).mpr y.property)
  right_inv cfg := by funext y; simp only [Equiv.apply_symm_apply]

/-- The observables of a region of regrouped cells are the observables of all their sites. -/
noncomputable def regroupLocalEquiv (d : ℤ → ℕ) {f : ℤ → ℤ} (hf : StrictMono f)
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
  · have hEq := hxy ⟨regroupCellOf hf w.val, (mem_regroupExpand_iff hf).mp w.property⟩
      fun hm ↦ hw ((mem_regroupExpand_iff hf).mpr hm)
    simpa only [e, regroupConfigEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply] using
      congrFun (congrArg (cellConfigEquiv d f (regroupCellOf hf w.val)) hEq)
        ⟨w.val, (regroupCellOf_eq_iff hf).mp rfl⟩
  · apply (cellConfigEquiv d f n.val).injective
    simp only [e, regroupConfigEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]; funext w
    exact hxy ⟨w.val, Finset.mem_biUnion.mpr ⟨n.val, n.property, w.property⟩⟩ fun hm ↦
      hn (((regroupCellOf_eq_iff hf).mpr w.property) ▸ (mem_regroupExpand_iff hf).mp hm)

/-- Regrouping sites into cells gives an isomorphism of the algebras of local observables. -/
noncomputable def regroupAlgebraicEquiv (d : ℤ → ℕ) [∀ y, NeZero (d y)]
    {f : ℤ → ℤ} (hf : StrictMono f) :
    AlgebraicLocalAlgebra (regroupDim d f) ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra d :=
  let fwd := algebraicLocalAlgebraLift (X := fun y : ℤ ↦ Fin (regroupDim d f y))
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
  completionEquivOfNormPreserving (regroupAlgebraicEquiv d hf) fun x ↦
    x.induction _ fun Λ A ↦ StarAlgEquiv.norm_map (regroupLocalEquiv d hf Λ) A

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
  ext x
  exact ⟨fun ⟨A, h⟩ ↦ ⟨regroupLocalEquiv d hf Λ A, (hobs A).symm.trans h⟩,
    fun ⟨B, h⟩ ↦ ⟨(regroupLocalEquiv d hf Λ).symm B,
      (hobs _).trans (by rw [StarAlgEquiv.apply_symm_apply]; exact h)⟩⟩

lemma regroupQuasiLocalEquiv_map (d : ℤ → ℕ) [∀ y, NeZero (d y)] {f : ℤ → ℤ}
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

open SpinSystem.PropagatesWithin

variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}

lemma regroup_range_image {f : ℤ → ℤ} (hf : StrictMono f)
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
    exact range_quasiLocalObservable_mono _ (regionSumset_regroupExpand_subset hf Λ)
      (hω _ _ ⟨B, rfl⟩)) ⟨A, rfl⟩

lemma range_Ico_union {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (quasiLocalObservable d (Finset.Ico a c)).range =
      (quasiLocalObservable d (Finset.Ico a b)).range ⊔
        (quasiLocalObservable d (Finset.Ico b c)).range := by
  have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  rw [show Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c by
    ext y; simp only [Finset.mem_Ico, Finset.mem_union]; omega]
  exact range_quasiLocalObservable_union _ hd

lemma embeddedEvenSupportAlgebra_eq_of_split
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
  let φ := bipartiteMatrixToQuasiLocalObservable (X := fun y : ℤ ↦ Fin (d y)) hLP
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
      hcm _ hFL, hcm _ hFR, evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable, ← hEq]
    rfl
  have hmem {U V : StarSubalgebra ℂ _} (h : U.map φ = V.map φ) : U ≤ V := fun X hX ↦ by
    obtain ⟨Y, hY, hYX⟩ := StarSubalgebra.mem_map.mp
      (show φ X ∈ V.map φ by rw [← h]; exact ⟨X, hX, rfl⟩)
    exact ((quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) _).comp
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

noncomputable def rangeLocalMatrixEquiv
    (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    ↥((quasiLocalObservable d Λ).range) ≃⋆ₐ[ℂ]
      Matrix (Fin (∏ y ∈ Λ, d y)) (Fin (∏ y ∈ Λ, d y)) ℂ :=
  ((StarAlgEquiv.ofInjective _
      (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d y)) Λ)).symm.trans
    CStarMatrix.ofMatrixStarAlgEquiv.symm).trans (Matrix.reindexStarAlgEquiv ℂ ℂ
      ((Fintype.equivFin (Config d Λ)).trans (finCongr (card_config d Λ))))

lemma evenSupport_le_leftPair (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedEvenSupportAlgebra hω x ≤ (quasiLocalObservable d (SpinChain.leftPair x)).range :=
  fun _ ⟨M, _, h⟩ ↦ ⟨CStarMatrix.ofMatrix M, h⟩

lemma oddSupport_le_rightPair (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    embeddedOddSupportAlgebra hω x ≤ (quasiLocalObservable d (SpinChain.rightPair x)).range :=
  fun _ ⟨M, _, h⟩ ↦ ⟨CStarMatrix.ofMatrix M, h⟩

lemma gnvwIndex_eq_of_regionPreservingEquiv
    {d₁ d₂ : ℤ → ℕ} [∀ y, NeZero (d₁ y)] [∀ y, NeZero (d₂ y)]
    {ω₁ : QuasiLocalAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₁}
    {ω₂ : QuasiLocalAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₂}
    (hω₁ : PropagatesWithin ω₁ (Finset.Icc (-1) 1))
    (hω₂ : PropagatesWithin ω₂ (Finset.Icc (-1) 1))
    (Ψ : QuasiLocalAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₂) (hd0 : d₁ 0 = d₂ 0)
    (hΨ : ∀ Λ : Finset ℤ, ((complHom Ψ).comp (quasiLocalObservable d₁ Λ)).range =
      (quasiLocalObservable d₂ Λ).range) (hconj : ∀ x, Ψ (ω₁ x) = ω₂ (Ψ x)) :
    gnvwIndex hω₁ = gnvwIndex hω₂ := by
  have hmap Λ : ((quasiLocalObservable d₁ Λ).range).map (complHom Ψ) =
      (quasiLocalObservable d₂ Λ).range := by rw [← starRange_comp, hΨ Λ]
  have hEvenEq := embeddedEvenSupportAlgebra_eq_of_split hω₂ 0
    ((StarSubalgebra.map_mono (evenSupport_le_leftPair hω₁ 0)).trans_eq (hmap _))
    ((StarSubalgebra.map_mono (oddSupport_le_rightPair hω₁ 0)).trans_eq (hmap _)) (by
      rw [← StarSubalgebra.map_sup, ← hω₁.range_image_evenPair_eq_adjacentSupportJoin 0,
        ← complHom_eq ω₁, ← starRange_comp,
        show (complHom Ψ).comp ((complHom ω₁).comp (quasiLocalObservable d₁ _)) =
          (complHom ω₂).comp ((complHom Ψ).comp (quasiLocalObservable d₁ _)) from
          StarAlgHom.ext fun _ ↦ hconj _, starRange_comp (complHom ω₂),
        starRange_comp (complHom ω₂), hΨ _])
  obtain ⟨e1⟩ := (supportAlgebraMatrixSize_spec hω₁).2.1 0
  let eSwap : ↥(embeddedEvenSupportAlgebra hω₂ 0) ≃⋆ₐ[ℂ]
      ↥(embeddedEvenSupportAlgebra hω₁ 0) := by
    rw [hEvenEq]; exact (complEquivMap Ψ _).symm
  apply Subtype.ext; change (gnvwIndex hω₁ : ℚ) = _
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv hω₂ 0
      ((supportEmbeddingEquiv _ _).trans (eSwap.trans ((supportEmbeddingEquiv _ _).symm.trans e1))),
    coe_gnvwIndex_eq_even hω₁ 0, mul_zero, hd0]

lemma propagatesWithin_and_gnvwIndex_of_regionPreservingEquiv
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
  have hd0 : d₁ 0 = d₂ 0 := by
    let e0 : ↥((quasiLocalObservable d₁ {0}).range.map (complHom Ψ)) ≃⋆ₐ[ℂ]
        Matrix (Fin (∏ y ∈ ({0} : Finset ℤ), d₂ y)) _ ℂ := by
      rw [hmap {0}]; exact rangeLocalMatrixEquiv d₂ {0}
    simpa only [Finset.prod_singleton] using Matrix.matrixAlgEquiv_fin_eq
      (((rangeLocalMatrixEquiv d₁ {0}).symm.trans ((complEquivMap Ψ _).trans e0)).toAlgEquiv)
  exact ⟨hω₂, gnvwIndex_eq_of_regionPreservingEquiv hω₁ hω₂ Ψ hd0 hΨ hconj⟩

lemma gnvwIndex_regroup_comp {f p g : ℤ → ℤ} (hf : StrictMono f) (hp : StrictMono p)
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


end RegroupingIndex

end SiteDependentChain
