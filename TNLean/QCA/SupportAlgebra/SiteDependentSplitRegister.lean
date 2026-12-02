/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.SupportAlgebra.SiteDependentGNVWIndex

/-!
# Heterogeneous split-register QCA realizing arbitrary rational GNVW index

For arbitrary positive integers \(p, q \ge 1\) and an arbitrary site-dependent stationary
dimension profile \(c \colon \mathbb Z \to \mathbb N\) (`∀ y, NeZero (c y)`), consider the
heterogeneous cell structure \(d(y) = p \cdot c(y) \cdot q\). Splitting each cell into three
sub-registers \(\mathbb C^p \otimes \mathbb C^{c(y)} \otimes \mathbb C^q\), shifting the
\(p\)-register left by one site, keeping the site-dependent \(c(y)\)-register fixed, and shifting
the \(q\)-register right by one site defines a nearest-neighbour star-automorphism of the
site-dependent quasi-local C⋆-algebra \(\mathcal A(d)\).

Direct computation of its even support algebra at cut \(0\) shows that
\(\mathcal R_0 \cong M_{p^2 c(0)}(\mathbb C)\), whence its site-dependent GNVW index equals
\(p / q \in \mathbb Q_{>0}\), independently of the profile \(c\). Instantiating with \(p = 3\),
\(q = 2\), and the alternating profile \(c(2x) = 1\), \(c(2x+1) = 2\) yields a concrete
non-homogeneous chain with \(d(2x) = 6\), \(d(2x+1) = 12\) and non-integer GNVW index \(3 / 2\).

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, equation `dimtransfer`,
  lines 1317--1329.
-/

open scoped BigOperators ComplexOrder Kronecker

namespace SiteDependentChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

/-! ### Split-register cell structure and sub-cell shift -/

/-- Site-dependent dimension function \(d(y) = p \cdot c(y) \cdot q\) combining a left-moving
register of dimension \(p\), an arbitrary site-dependent stationary register \(c(y)\), and a
right-moving register of dimension \(q\). -/
def splitDim (p q : ℕ) (c : ℤ → ℕ) (y : ℤ) : ℕ := p * c y * q

instance instNeZeroSplitDim (p q : ℕ) [NeZero p] [NeZero q] (c : ℤ → ℕ) [∀ y, NeZero (c y)]
    (y : ℤ) : NeZero (splitDim p q c y) := by
  unfold splitDim; infer_instance

private def subDim (p q : ℕ) (c : ℤ → ℕ) : ℤ × Fin 3 → ℕ
  | (_, ⟨0, _⟩) => p
  | (y, ⟨1, _⟩) => c y
  | (_, ⟨2, _⟩) => q

private instance instNeZeroSubDim (p q : ℕ) [NeZero p] [NeZero q] (c : ℤ → ℕ) [∀ y, NeZero (c y)]
    (s : ℤ × Fin 3) : NeZero (subDim p q c s) := by
  rcases s with ⟨y, ⟨i, hi⟩⟩
  match i with
  | 0 => exact ‹NeZero p›
  | 1 => exact ‹∀ y, NeZero (c y)› y
  | 2 => exact ‹NeZero q›

private abbrev SubConfig (p q : ℕ) (c : ℤ → ℕ) (S : Finset (ℤ × Fin 3)) :=
  ManyBody.RegionConfig (fun s : ℤ × Fin 3 ↦ Fin (subDim p q c s)) S

private abbrev SubLocalAlg (p q : ℕ) (c : ℤ → ℕ) (S : Finset (ℤ × Fin 3)) :=
  CStarMatrix (SubConfig p q c S) (SubConfig p q c S) ℂ

private def shiftSubcell : ℤ × Fin 3 ≃ ℤ × Fin 3 where
  toFun
    | (y, ⟨0, _⟩) => (y - 1, ⟨0, by omega⟩)
    | (y, ⟨1, _⟩) => (y, ⟨1, by omega⟩)
    | (y, ⟨2, _⟩) => (y + 1, ⟨2, by omega⟩)
  invFun
    | (y, ⟨0, _⟩) => (y + 1, ⟨0, by omega⟩)
    | (y, ⟨1, _⟩) => (y, ⟨1, by omega⟩)
    | (y, ⟨2, _⟩) => (y - 1, ⟨2, by omega⟩)
  left_inv := by rintro ⟨y, ⟨i, hi⟩⟩; match i with | 0 => simp | 1 => rfl | 2 => simp
  right_inv := by rintro ⟨y, ⟨i, hi⟩⟩; match i with | 0 => simp | 1 => rfl | 2 => simp

private lemma subDim_shiftSubcell (p q : ℕ) (c : ℤ → ℕ) (s : ℤ × Fin 3) :
    subDim p q c (shiftSubcell s) = subDim p q c s := by
  rcases s with ⟨y, ⟨i, hi⟩⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl

private lemma subDim_shiftSubcell_symm (p q : ℕ) (c : ℤ → ℕ) (s : ℤ × Fin 3) :
    subDim p q c (shiftSubcell.symm s) = subDim p q c s := by
  rcases s with ⟨y, ⟨i, hi⟩⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl

private lemma shiftSubcell_nn (s : ℤ × Fin 3) :
    (shiftSubcell s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1 := by
  rcases s with ⟨y, ⟨i, hi⟩⟩
  match i with
  | 0 => simp [shiftSubcell]
  | 1 => simp [shiftSubcell]
  | 2 => simp [shiftSubcell]

private lemma shiftSubcell_symm_nn (s : ℤ × Fin 3) :
    (shiftSubcell.symm s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1 := by
  rcases s with ⟨y, ⟨i, hi⟩⟩
  match i with
  | 0 => simp [shiftSubcell]
  | 1 => simp [shiftSubcell]
  | 2 => simp [shiftSubcell]

private def siteTupleEquiv (p q : ℕ) (c : ℤ → ℕ) (y : ℤ) :
    Fin (splitDim p q c y) ≃ ((k : Fin 3) → Fin (subDim p q c (y, k))) :=
  (finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr (Equiv.refl _))).trans
    { toFun := fun t ⟨i, hi⟩ ↦ match i, hi with
        | 0, _ => t.1.1
        | 1, _ => t.1.2
        | 2, _ => t.2
      invFun := fun f ↦ ((f ⟨0, by omega⟩, f ⟨1, by omega⟩), f ⟨2, by omega⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl }

private def regionSubcellEquiv (p q : ℕ) (c : ℤ → ℕ) (Λ : Finset ℤ) :
    Config (splitDim p q c) Λ ≃ SubConfig p q c (Λ ×ˢ (Finset.univ : Finset (Fin 3))) where
  toFun cfg s := siteTupleEquiv p q c s.1.1 (cfg ⟨s.1.1, (Finset.mem_product.mp s.2).1⟩) s.1.2
  invFun scfg y := (siteTupleEquiv p q c y.1).symm fun k ↦
    scfg ⟨(y.1, k), Finset.mem_product.mpr ⟨y.2, Finset.mem_univ k⟩⟩
  left_inv cfg := by funext y; exact (siteTupleEquiv p q c y.1).symm_apply_apply (cfg y)
  right_inv scfg := by funext ⟨⟨y, k⟩, hyk⟩; simp only [Equiv.apply_symm_apply]

private noncomputable def regionSubcellAlgEquiv (p q : ℕ) (c : ℤ → ℕ) (Λ : Finset ℤ) :
    LocalAlgebra (splitDim p q c) Λ ≃⋆ₐ[ℂ]
      SubLocalAlg p q c (Λ ×ˢ (Finset.univ : Finset (Fin 3))) :=
  CStarMatrix.reindexₐ ℂ ℂ (regionSubcellEquiv p q c Λ)

private noncomputable def subcellInclusion {p q : ℕ} {c : ℤ → ℕ} {S T : Finset (ℤ × Fin 3)}
    (hST : S ⊆ T) : SubLocalAlg p q c S →⋆ₐ[ℂ] SubLocalAlg p q c T :=
  (CStarMatrix.ofMatrixStarAlgEquiv : Matrix _ _ ℂ ≃⋆ₐ[ℂ] SubLocalAlg p q c T).toStarAlgHom.comp
    ((ManyBody.subregionPlaceHom (X := fun s ↦ Fin (subDim p q c s)) S T hST).comp
      (CStarMatrix.ofMatrixStarAlgEquiv :
        Matrix _ _ ℂ ≃⋆ₐ[ℂ] SubLocalAlg p q c S).symm.toStarAlgHom)

private lemma subcellInclusion_comp {p q : ℕ} {c : ℤ → ℕ} {R S T : Finset (ℤ × Fin 3)}
    (hRS : R ⊆ S) (hST : S ⊆ T) (A : SubLocalAlg p q c R) :
    subcellInclusion hST (subcellInclusion hRS A) = subcellInclusion (hRS.trans hST) A :=
  ManyBody.subregionPlace_subregionPlace (X := fun s ↦ Fin (subDim p q c s)) hRS hST A

private lemma regionSubcellAlgEquiv_localInclusion {p q : ℕ} {c : ℤ → ℕ} {Λ Γ : Finset ℤ}
    (hΛΓ : Λ ⊆ Γ) (A : LocalAlgebra (splitDim p q c) Λ) :
    regionSubcellAlgEquiv p q c Γ (localInclusion hΛΓ A) =
      subcellInclusion (Finset.product_subset_product_left hΛΓ)
        (regionSubcellAlgEquiv p q c Λ A) := by
  apply CStarMatrix.ext; intro x y
  change ManyBody.subregionPlace (X := fun z ↦ Fin (splitDim p q c z)) hΛΓ
      (CStarMatrix.ofMatrix.symm A)
      ((regionSubcellEquiv p q c Γ).symm x) ((regionSubcellEquiv p q c Γ).symm y) =
    ManyBody.subregionPlace (X := fun s ↦ Fin (subDim p q c s))
      (Finset.product_subset_product_left hΛΓ)
      (CStarMatrix.ofMatrix.symm (regionSubcellAlgEquiv p q c Λ A)) x y
  rw [ManyBody.subregionPlace_apply, ManyBody.subregionPlace_apply]
  refine if_congr ⟨fun hxy s hs ↦ ?_, fun hxy w hw ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) rfl
  · have hwΛ : s.1.1 ∉ Λ := fun hm ↦ hs (Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩)
    have hEq := hxy ⟨s.1.1, (Finset.mem_product.mp s.2).1⟩ hwΛ
    simpa [regionSubcellEquiv] using congrFun (congrArg (siteTupleEquiv p q c s.1.1) hEq) s.1.2
  · apply (siteTupleEquiv p q c w.1).injective; funext k
    have hk : (w.1, k) ∉ Λ ×ˢ (Finset.univ : Finset (Fin 3)) :=
      fun hm ↦ hw (Finset.mem_product.mp hm).1
    simpa [regionSubcellEquiv] using
      hxy ⟨(w.1, k), Finset.mem_product.mpr ⟨w.2, Finset.mem_univ k⟩⟩ hk

private def subcellPermConfigEquiv {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3) (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (S : Finset (ℤ × Fin 3)) :
    SubConfig p q c S ≃ SubConfig p q c (S.map σ.toEmbedding) where
  toFun cfg t := Fin.cast (by rw [← hdim (σ.symm t.1), Equiv.apply_symm_apply]) <|
    cfg ⟨σ.symm t.1, by
      obtain ⟨s, hs, hst⟩ := Finset.mem_map.mp t.2
      rwa [← hst, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]⟩
  invFun scfg s := Fin.cast (hdim s.1) <|
    scfg ⟨σ s.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩
  left_inv cfg := by
    funext s; apply Fin.ext; simp only [Fin.val_cast]
    have hs : (⟨σ.symm (σ s.1), by rw [σ.symm_apply_apply]; exact s.2⟩ : {t // t ∈ S}) = s :=
      Subtype.ext (σ.symm_apply_apply s.1)
    exact congrArg (fun u ↦ (cfg u).1) hs
  right_inv scfg := by
    funext t; apply Fin.ext; simp only [Fin.val_cast]
    have ht : (⟨σ (σ.symm t.1), by rw [σ.apply_symm_apply]; exact t.2⟩ :
        {u // u ∈ S.map σ.toEmbedding}) = t :=
      Subtype.ext (σ.apply_symm_apply t.1)
    exact congrArg (fun u ↦ (scfg u).1) ht

private noncomputable def subcellPermAlgEquiv {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3) (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (S : Finset (ℤ × Fin 3)) :
    SubLocalAlg p q c S ≃⋆ₐ[ℂ] SubLocalAlg p q c (S.map σ.toEmbedding) :=
  CStarMatrix.reindexₐ ℂ ℂ (subcellPermConfigEquiv σ hdim S)

private lemma subcellPermAlgEquiv_subcellInclusion {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3) (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    {S T : Finset (ℤ × Fin 3)} (hST : S ⊆ T) (A : SubLocalAlg p q c S) :
    subcellPermAlgEquiv σ hdim T (subcellInclusion hST A) =
      subcellInclusion (Finset.map_subset_map.mpr hST) (subcellPermAlgEquiv σ hdim S A) := by
  apply CStarMatrix.ext; intro x y
  change ManyBody.subregionPlace (X := fun s ↦ Fin (subDim p q c s)) hST
      (CStarMatrix.ofMatrix.symm A)
      ((subcellPermConfigEquiv σ hdim T).symm x) ((subcellPermConfigEquiv σ hdim T).symm y) =
    ManyBody.subregionPlace (X := fun s ↦ Fin (subDim p q c s)) (Finset.map_subset_map.mpr hST)
      (CStarMatrix.ofMatrix.symm (subcellPermAlgEquiv σ hdim S A)) x y
  rw [ManyBody.subregionPlace_apply, ManyBody.subregionPlace_apply]
  refine if_congr ⟨fun hxy t ht ↦ ?_, fun hxy s hs ↦ ?_⟩
    (congrArg₂ (CStarMatrix.ofMatrix.symm A) (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)) rfl
  · obtain ⟨s, hsT, hst⟩ := Finset.mem_map.mp t.2
    have hsS : s ∉ S := fun hm ↦ ht (Finset.mem_map.mpr ⟨s, hm, hst⟩)
    have htEq : t = ⟨σ s, Finset.mem_map.mpr ⟨s, hsT, rfl⟩⟩ := Subtype.ext hst.symm
    subst htEq
    exact (Fin.cast_inj (hdim s)).mp (hxy ⟨s, hsT⟩ hsS)
  · have ht : σ s.1 ∉ S.map σ.toEmbedding := by
      intro hm; obtain ⟨s', hs', hss'⟩ := Finset.mem_map.mp hm
      exact hs (σ.injective hss' ▸ hs')
    exact congrArg (Fin.cast (hdim s.1)) (hxy ⟨σ s.1, Finset.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩ ht)

private lemma map_subcell_subset_regionSumset (σ : ℤ × Fin 3 ≃ ℤ × Fin 3)
    (hnn : ∀ s : ℤ × Fin 3, (σ s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1) (Λ : Finset ℤ) :
    (Λ ×ˢ (Finset.univ : Finset (Fin 3))).map σ.toEmbedding ⊆
      SpinChain.regionSumset Λ (Finset.Icc (-1) 1) ×ˢ (Finset.univ : Finset (Fin 3)) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
  rw [SpinChain.mem_regionSumset]
  exact ⟨s.1, (Finset.mem_product.mp hs).1, (σ s).1 - s.1, hnn s, by
    simp only [Equiv.coe_toEmbedding]; ring⟩

private noncomputable def subcellShiftLocalHom {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3) (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (hnn : ∀ s : ℤ × Fin 3, (σ s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1) (Λ : Finset ℤ) :
    LocalAlgebra (splitDim p q c) Λ →⋆ₐ[ℂ]
      LocalAlgebra (splitDim p q c) (SpinChain.regionSumset Λ (Finset.Icc (-1) 1)) :=
  (regionSubcellAlgEquiv p q c _).symm.toStarAlgHom.comp <|
    (subcellInclusion (map_subcell_subset_regionSumset σ hnn Λ)).comp <|
      (subcellPermAlgEquiv σ hdim _).toStarAlgHom.comp
        (regionSubcellAlgEquiv p q c Λ).toStarAlgHom

private lemma subcellShiftLocalHom_localInclusion {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3) (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (hnn : ∀ s : ℤ × Fin 3, (σ s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1)
    {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (A : LocalAlgebra (splitDim p q c) Λ) :
    subcellShiftLocalHom σ hdim hnn Γ (localInclusion hΛΓ A) =
      localInclusion (SpinChain.regionSumset_mono_left (Finset.Icc (-1) 1) hΛΓ)
        (subcellShiftLocalHom σ hdim hnn Λ A) := by
  apply EquivLike.injective (regionSubcellAlgEquiv p q c _)
  simp only [subcellShiftLocalHom, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    StarAlgEquiv.apply_symm_apply]
  rw [regionSubcellAlgEquiv_localInclusion, regionSubcellAlgEquiv_localInclusion,
    StarAlgEquiv.apply_symm_apply, subcellPermAlgEquiv_subcellInclusion,
    subcellInclusion_comp, subcellInclusion_comp]

private noncomputable def subcellShiftAlgHom {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3) (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (hnn : ∀ s : ℤ × Fin 3, (σ s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1) :
    AlgebraicLocalAlgebra (splitDim p q c) →⋆ₐ[ℂ] AlgebraicLocalAlgebra (splitDim p q c) :=
  algebraicLocalAlgebraLift
    (fun Λ ↦ (localObservable (splitDim p q c) (SpinChain.regionSumset Λ (Finset.Icc (-1) 1))).comp
      (subcellShiftLocalHom σ hdim hnn Λ))
    (fun _ _ hΛΓ A ↦ by
      simp only [StarAlgHom.comp_apply]
      rw [subcellShiftLocalHom_localInclusion σ hdim hnn hΛΓ A, localObservable_localInclusion])

private lemma subcellShiftAlgHom_cancel {p q : ℕ} {c : ℤ → ℕ}
    (σ : ℤ × Fin 3 ≃ ℤ × Fin 3)
    (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (hdim' : ∀ s, subDim p q c (σ.symm s) = subDim p q c s)
    (hnn : ∀ s : ℤ × Fin 3, (σ s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1)
    (hnn' : ∀ s : ℤ × Fin 3, (σ.symm s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1) :
    (subcellShiftAlgHom (p := p) (q := q) (c := c) σ.symm hdim' hnn').comp
        (subcellShiftAlgHom σ hdim hnn) =
      StarAlgHom.id ℂ (AlgebraicLocalAlgebra (splitDim p q c)) := by
  apply algebraicLocalAlgebra_starAlgHom_ext; intro Λ; ext A
  have hsub : Λ ⊆ SpinChain.regionSumset
      (SpinChain.regionSumset Λ (Finset.Icc (-1) 1)) (Finset.Icc (-1) 1) := by
    intro y hy
    rw [SpinChain.mem_regionSumset]
    refine ⟨y, ?_, 0, by norm_num, by ring⟩
    rw [SpinChain.mem_regionSumset]
    exact ⟨y, hy, 0, by norm_num, by ring⟩
  simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, subcellShiftAlgHom,
    algebraicLocalAlgebraLift_localObservable]
  rw [← localObservable_localInclusion (splitDim p q c) hsub A]
  apply congrArg (localObservable (splitDim p q c) _)
  apply EquivLike.injective (regionSubcellAlgEquiv p q c _)
  simp only [subcellShiftLocalHom, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    StarAlgEquiv.apply_symm_apply]
  rw [regionSubcellAlgEquiv_localInclusion, subcellPermAlgEquiv_subcellInclusion,
    subcellInclusion_comp]
  apply CStarMatrix.ext; intro x y
  change ManyBody.subregionPlace (X := fun s ↦ Fin (subDim p q c s)) _
      (CStarMatrix.ofMatrix.symm (subcellPermAlgEquiv σ.symm hdim' _
        (subcellPermAlgEquiv σ hdim _ (regionSubcellAlgEquiv p q c Λ A)))) x y =
    ManyBody.subregionPlace (X := fun s ↦ Fin (subDim p q c s)) _
      (CStarMatrix.ofMatrix.symm (regionSubcellAlgEquiv p q c Λ A)) x y
  rw [ManyBody.subregionPlace_apply, ManyBody.subregionPlace_apply]
  have hmem : ∀ s : ℤ × Fin 3,
      s ∈ ((Λ ×ˢ (Finset.univ : Finset (Fin 3))).map σ.toEmbedding).map σ.symm.toEmbedding ↔
        s ∈ Λ ×ˢ (Finset.univ : Finset (Fin 3)) := fun s ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩; simpa using hs₀,
      fun hs ↦ ⟨σ s, ⟨s, hs, rfl⟩, Equiv.symm_apply_apply σ s⟩⟩
  refine if_congr ⟨fun h w hw ↦ h w ((hmem w.1).not.mpr hw),
      fun h w hw ↦ h w ((hmem w.1).not.mp hw)⟩ ?_ rfl
  change CStarMatrix.ofMatrix.symm (regionSubcellAlgEquiv p q c Λ A) _ _ =
    CStarMatrix.ofMatrix.symm (regionSubcellAlgEquiv p q c Λ A) _ _
  refine congrArg₂ _ (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · apply Fin.ext; simp only [subcellPermConfigEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]
    have hs : (⟨σ.symm (σ s.1), by
        rw [σ.symm_apply_apply]; exact Finset.product_subset_product_left hsub s.2⟩ :
        {t // t ∈ SpinChain.regionSumset (SpinChain.regionSumset Λ (Finset.Icc (-1) 1))
          (Finset.Icc (-1) 1) ×ˢ (Finset.univ : Finset (Fin 3))}) =
        ⟨s.1, Finset.product_subset_product_left hsub s.2⟩ :=
      Subtype.ext (σ.symm_apply_apply s.1)
    exact congrArg (fun u ↦ (x u).1) hs
  · apply Fin.ext; simp only [subcellPermConfigEquiv, Equiv.coe_fn_symm_mk, Fin.val_cast]
    have hs : (⟨σ.symm (σ s.1), by
        rw [σ.symm_apply_apply]; exact Finset.product_subset_product_left hsub s.2⟩ :
        {t // t ∈ SpinChain.regionSumset (SpinChain.regionSumset Λ (Finset.Icc (-1) 1))
          (Finset.Icc (-1) 1) ×ˢ (Finset.univ : Finset (Fin 3))}) =
        ⟨s.1, Finset.product_subset_product_left hsub s.2⟩ :=
      Subtype.ext (σ.symm_apply_apply s.1)
    exact congrArg (fun u ↦ (y u).1) hs

private noncomputable def splitRegisterAlgEquiv (p q : ℕ) (c : ℤ → ℕ) :
    AlgebraicLocalAlgebra (splitDim p q c) ≃⋆ₐ[ℂ] AlgebraicLocalAlgebra (splitDim p q c) where
  __ := subcellShiftAlgHom (p := p) (q := q) (c := c) shiftSubcell
    (subDim_shiftSubcell p q c) shiftSubcell_nn
  invFun := subcellShiftAlgHom (p := p) (q := q) (c := c) shiftSubcell.symm
    (subDim_shiftSubcell_symm p q c) shiftSubcell_symm_nn
  left_inv x := DFunLike.congr_fun
    (subcellShiftAlgHom_cancel shiftSubcell (subDim_shiftSubcell p q c)
      (subDim_shiftSubcell_symm p q c) shiftSubcell_nn shiftSubcell_symm_nn) x
  right_inv x := DFunLike.congr_fun
    (subcellShiftAlgHom_cancel shiftSubcell.symm (subDim_shiftSubcell_symm p q c)
      (subDim_shiftSubcell p q c) shiftSubcell_symm_nn shiftSubcell_nn) x
  map_smul' := map_smul (subcellShiftAlgHom (p := p) (q := q) (c := c) shiftSubcell
    (subDim_shiftSubcell p q c) shiftSubcell_nn)

private lemma subcellShiftAlgHom_isometry (p q : ℕ) [NeZero p] [NeZero q]
    (c : ℤ → ℕ) [∀ y, NeZero (c y)] (σ : ℤ × Fin 3 ≃ ℤ × Fin 3)
    (hdim : ∀ s, subDim p q c (σ s) = subDim p q c s)
    (hnn : ∀ s : ℤ × Fin 3, (σ s).1 - s.1 ∈ Finset.Icc (-1 : ℤ) 1) :
    Isometry (subcellShiftAlgHom (p := p) (q := q) (c := c) σ hdim hnn) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  induction x using DirectLimit.induction with
  | _ Λ A =>
    change ‖subcellShiftLocalHom σ hdim hnn Λ A‖ = ‖A‖
    simp only [subcellShiftLocalHom, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
      StarAlgEquiv.norm_map]
    have hInj : Function.Injective (subcellInclusion (p := p) (q := q) (c := c)
        (map_subcell_subset_regionSumset σ hnn Λ)) :=
      fun _ _ h ↦ ManyBody.subregionPlace_injective (X := fun s ↦ Fin (subDim p q c s)) _ h
    exact (NonUnitalStarAlgHom.norm_map
      (subcellInclusion (p := p) (q := q) (c := c) (map_subcell_subset_regionSumset σ hnn Λ))
      hInj _).trans (by simp only [StarAlgEquiv.norm_map])

/-- Nearest-neighbour split-register QCA on the heterogeneous spin chain with site-dependent
dimensions \(d(y) = p \cdot c(y) \cdot q\). -/
noncomputable def splitRegisterQCA (p q : ℕ) [NeZero p] [NeZero q]
    (c : ℤ → ℕ) [∀ y, NeZero (c y)] :
    QuasiLocalAlgebra (splitDim p q c) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (splitDim p q c) :=
  UniformSpace.Completion.mapStarAlgEquiv (splitRegisterAlgEquiv p q c)
    (show Isometry (splitRegisterAlgEquiv p q c) from
      subcellShiftAlgHom_isometry p q c shiftSubcell (subDim_shiftSubcell p q c)
        shiftSubcell_nn).continuous
    (show Isometry (splitRegisterAlgEquiv p q c).symm from
      subcellShiftAlgHom_isometry p q c shiftSubcell.symm (subDim_shiftSubcell_symm p q c)
        shiftSubcell_symm_nn).continuous

/-- The split-register QCA propagates within \(\{-1, 0, 1\}\). -/
theorem splitRegisterQCA_propagatesWithin (p q : ℕ) [NeZero p] [NeZero q]
    (c : ℤ → ℕ) [∀ y, NeZero (c y)] :
    PropagatesWithin (splitRegisterQCA p q c) (Finset.Icc (-1) 1) := by
  rintro Λ _ ⟨A, rfl⟩
  refine ⟨subcellShiftLocalHom shiftSubcell (subDim_shiftSubcell p q c) shiftSubcell_nn Λ A, ?_⟩
  change quasiLocalObservable (splitDim p q c) _ _ =
    UniformSpace.Completion.mapStarAlgEquiv (splitRegisterAlgEquiv p q c) _ _
      (localObservable (splitDim p q c) Λ A : QuasiLocalAlgebra (splitDim p q c))
  rw [UniformSpace.Completion.mapStarAlgEquiv_coe]; rfl

/-! ### Exact GNVW index computation for the heterogeneous split-register QCA -/

private lemma cast_subConfig_apply {p q : ℕ} {c : ℤ → ℕ} {S T : Finset (ℤ × Fin 3)}
    (hST : S = T) (f : SubConfig p q c T) (w : {t // t ∈ S}) :
    (Equiv.cast (congrArg (SubConfig p q c) hST)).symm f w = f ⟨w.1, hST ▸ w.2⟩ := by
  subst hST; rfl

/-- The GNVW index of the heterogeneous split-register QCA on \(d(y) = p \cdot c(y) \cdot q\)
equals \(p / q \in \mathbb Q_{>0}\), independently of the arbitrary site-dependent stationary
profile \(c \colon \mathbb Z \to \mathbb N\). -/
theorem gnvwIndex_splitRegisterQCA (p q : ℕ) [NeZero p] [NeZero q]
    (c : ℤ → ℕ) [∀ y, NeZero (c y)] :
    PropagatesWithin.gnvwIndex (splitRegisterQCA_propagatesWithin p q c) =
      ⟨(p : ℚ) / (q : ℚ), div_pos (by exact_mod_cast NeZero.pos p)
        (by exact_mod_cast NeZero.pos q)⟩ := by
  classical
  let hω := splitRegisterQCA_propagatesWithin p q c
  let actL : Finset (ℤ × Fin 3) := {(-1, 0), (0, 0), (0, 1)}
  let actR : Finset (ℤ × Fin 3) := {(1, 1), (1, 2), (2, 2)}
  let Lsub := SpinChain.leftPair 0 ×ˢ (Finset.univ : Finset (Fin 3))
  let Rsub := SpinChain.rightPair 0 ×ˢ (Finset.univ : Finset (Fin 3))
  have hactL : actL ⊆ Lsub := by decide
  have hactR : actR ⊆ Rsub := by decide
  have hImgSet : (SpinChain.evenPair 0 ×ˢ (Finset.univ : Finset (Fin 3))).map
      shiftSubcell.toEmbedding = actL ∪ actR := by decide
  have hdisjLR : Disjoint actL actR := by decide
  have hactLRSub : actL ∪ actR ⊆
      (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0) ×ˢ (Finset.univ : Finset (Fin 3)) := by decide
  let specL := Lsub \ actL
  let specR := Rsub \ actR
  have hLU : Lsub = actL ∪ specL := (Finset.union_sdiff_of_subset hactL).symm
  have hRU : Rsub = actR ∪ specR := (Finset.union_sdiff_of_subset hactR).symm
  let eL : Config (splitDim p q c) (SpinChain.leftPair 0) ≃
      SubConfig p q c actL × SubConfig p q c specL :=
    (regionSubcellEquiv p q c (SpinChain.leftPair 0)).trans <|
      (Equiv.cast (congrArg (SubConfig p q c) hLU)).trans
        (ManyBody.regionUnionEquiv Finset.disjoint_sdiff)
  let eR : Config (splitDim p q c) (SpinChain.rightPair 0) ≃
      SubConfig p q c actR × SubConfig p q c specR :=
    (regionSubcellEquiv p q c (SpinChain.rightPair 0)).trans <|
      (Equiv.cast (congrArg (SubConfig p q c) hRU)).trans
        (ManyBody.regionUnionEquiv Finset.disjoint_sdiff)
  let hLP := SpinChain.disjoint_leftPair_rightPair 0
  let eImg (A : LocalAlgebra (splitDim p q c) (SpinChain.evenPair 0)) :
      Matrix (SubConfig p q c actL × SubConfig p q c actR)
        (SubConfig p q c actL × SubConfig p q c actR) ℂ :=
    Matrix.reindex (ManyBody.regionUnionEquiv hdisjLR) (ManyBody.regionUnionEquiv hdisjLR)
      (CStarMatrix.ofMatrix.symm (hImgSet ▸
        subcellPermAlgEquiv shiftSubcell (subDim_shiftSubcell p q c) _
          (regionSubcellAlgEquiv p q c _ A)))
  have hEntry (A : LocalAlgebra (splitDim p q c) (SpinChain.evenPair 0))
      (aL aL' : SubConfig p q c actL) (sL sL' : SubConfig p q c specL)
      (aR aR' : SubConfig p q c actR) (sR sR' : SubConfig p q c specR) :
      Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)
          (bipartiteLocalAlgebraEquiv hLP
            (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A))
          ((aL, sL), (aR, sR)) ((aL', sL'), (aR', sR')) =
        if sL = sL' ∧ sR = sR' then eImg A (aL, aR) (aL', aR') else 0 := by
    have hlocEq : hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A =
        (regionSubcellAlgEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)).symm
          (subcellInclusion hactLRSub (hImgSet ▸
            subcellPermAlgEquiv shiftSubcell (subDim_shiftSubcell p q c) _
              (regionSubcellAlgEquiv p q c _ A))) := by
      apply quasiLocalObservable_injective (splitDim p q c)
      rw [hω.quasiLocalObservable_localRestrictionTo]
      have hTarget : SpinChain.regionSumset (SpinChain.evenPair 0) (Finset.Icc (-1) 1) =
          SpinChain.leftPair 0 ∪ SpinChain.rightPair 0 := SpinChain.regionSumset_evenPair 0
      have hLift : ∀ {T₁ T₂ : Finset ℤ} (qT : T₁ = T₂)
          {S₁ S₂ : Finset (ℤ × Fin 3)} (qS : S₁ = S₂)
          (h1 : S₁ ⊆ T₁ ×ˢ Finset.univ) (h2 : S₂ ⊆ T₂ ×ˢ Finset.univ)
          (M : SubLocalAlg p q c S₁),
          quasiLocalObservable (splitDim p q c) T₁
              ((regionSubcellAlgEquiv p q c T₁).symm (subcellInclusion h1 M)) =
            quasiLocalObservable (splitDim p q c) T₂
              ((regionSubcellAlgEquiv p q c T₂).symm (subcellInclusion h2 (qS ▸ M))) := by
        intro T₁ T₂ qT S₁ S₂ qS h1 h2 M; subst qT; subst qS; rfl
      have hQCA : splitRegisterQCA p q c (quasiLocalObservable (splitDim p q c) _ A) =
          quasiLocalObservable (splitDim p q c) _
            (subcellShiftLocalHom shiftSubcell
              (subDim_shiftSubcell p q c) shiftSubcell_nn _ A) := by
        change UniformSpace.Completion.mapStarAlgEquiv (splitRegisterAlgEquiv p q c) _ _
            (localObservable (splitDim p q c) _ A : QuasiLocalAlgebra (splitDim p q c)) = _
        rw [UniformSpace.Completion.mapStarAlgEquiv_coe]; rfl
      rw [hQCA]
      exact hLift hTarget hImgSet _ hactLRSub _
    let u := regionSubcellEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)
      ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (aL, sL), eR.symm (aR, sR)))
    let v := regionSubcellEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)
      ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (aL', sL'), eR.symm (aR', sR')))
    have hEval : Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)
        (bipartiteLocalAlgebraEquiv hLP
          (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A))
        ((aL, sL), (aR, sR)) ((aL', sL'), (aR', sR')) =
        ManyBody.subregionPlace (X := fun s ↦ Fin (subDim p q c s)) hactLRSub
          (CStarMatrix.ofMatrix.symm (hImgSet ▸
            subcellPermAlgEquiv shiftSubcell (subDim_shiftSubcell p q c) _
              (regionSubcellAlgEquiv p q c _ A))) u v := by
      change CStarMatrix.ofMatrix.symm
          (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A)
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (aL, sL), eR.symm (aR, sR)))
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (aL', sL'), eR.symm (aR', sR'))) = _
      rw [hlocEq]; rfl
    rw [hEval, ManyBody.subregionPlace_apply]
    have hProjL : ∀ (xL : SubConfig p q c actL) (yL : SubConfig p q c specL)
        (xR : SubConfig p q c actR) (yR : SubConfig p q c specR) (s : {w // w ∈ Lsub}),
        regionSubcellEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (xL, yL), eR.symm (xR, yR)))
          ⟨s.1, Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp s.2).1,
            Finset.mem_univ _⟩⟩ =
          if hs : s.1 ∈ actL then xL ⟨s.1, hs⟩ else yL ⟨s.1, Finset.mem_sdiff.mpr ⟨s.2, hs⟩⟩ := by
      intro xL yL xR yR s
      have h1 : regionSubcellEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (xL, yL), eR.symm (xR, yR)))
          ⟨s.1, Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp s.2).1,
            Finset.mem_univ _⟩⟩ =
          regionSubcellEquiv p q c (SpinChain.leftPair 0) (eL.symm (xL, yL)) s := by
        simp [regionSubcellEquiv, ManyBody.regionUnionEquiv, (Finset.mem_product.mp s.2).1]
      rw [h1]
      have h2 : regionSubcellEquiv p q c (SpinChain.leftPair 0) (eL.symm (xL, yL)) =
          (Equiv.cast (congrArg (SubConfig p q c) hLU)).symm
            ((ManyBody.regionUnionEquiv Finset.disjoint_sdiff).symm (xL, yL)) := by simp [eL]
      rw [h2, cast_subConfig_apply hLU]; rfl
    have hProjR : ∀ (xL : SubConfig p q c actL) (yL : SubConfig p q c specL)
        (xR : SubConfig p q c actR) (yR : SubConfig p q c specR) (s : {w // w ∈ Rsub}),
        regionSubcellEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (xL, yL), eR.symm (xR, yR)))
          ⟨s.1, Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_product.mp s.2).1,
            Finset.mem_univ _⟩⟩ =
          if hs : s.1 ∈ actR then xR ⟨s.1, hs⟩ else yR ⟨s.1, Finset.mem_sdiff.mpr ⟨s.2, hs⟩⟩ := by
      intro xL yL xR yR s
      have hnotL := hLP.notMem_of_mem_right_finset (Finset.mem_product.mp s.2).1
      have h1 : regionSubcellEquiv p q c (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm (xL, yL), eR.symm (xR, yR)))
          ⟨s.1, Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_product.mp s.2).1,
            Finset.mem_univ _⟩⟩ =
          regionSubcellEquiv p q c (SpinChain.rightPair 0) (eR.symm (xR, yR)) s := by
        simp [regionSubcellEquiv, ManyBody.regionUnionEquiv, hnotL]
      rw [h1]
      have h2 : regionSubcellEquiv p q c (SpinChain.rightPair 0) (eR.symm (xR, yR)) =
          (Equiv.cast (congrArg (SubConfig p q c) hRU)).symm
            ((ManyBody.regionUnionEquiv Finset.disjoint_sdiff).symm (xR, yR)) := by simp [eR]
      rw [h2, cast_subConfig_apply hRU]; rfl
    have hCond : (∀ w : {t // t ∈ (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0) ×ˢ Finset.univ},
        w.1 ∉ actL ∪ actR → u w = v w) ↔ sL = sL' ∧ sR = sR' := by
      constructor
      · intro h; refine ⟨funext fun s ↦ ?_, funext fun s ↦ ?_⟩
        · have hsL := (Finset.mem_sdiff.mp s.2).1; have hsNotL := (Finset.mem_sdiff.mp s.2).2
          have hsNotR : s.1 ∉ actR := fun hm ↦ hLP.notMem_of_mem_left_finset
            (Finset.mem_product.mp hsL).1 (Finset.mem_product.mp (hactR hm)).1
          have hEq := h ⟨s.1, Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_product.mp hsL).1, Finset.mem_univ _⟩⟩
            (by simp [hsNotL, hsNotR])
          simpa only [u, v, hProjL _ _ _ _ ⟨s.1, hsL⟩, hsNotL, ↓reduceDIte] using hEq
        · have hsR := (Finset.mem_sdiff.mp s.2).1; have hsNotR := (Finset.mem_sdiff.mp s.2).2
          have hsNotL : s.1 ∉ actL := fun hm ↦ hLP.notMem_of_mem_right_finset
            (Finset.mem_product.mp hsR).1 (Finset.mem_product.mp (hactL hm)).1
          have hEq := h ⟨s.1, Finset.mem_product.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_product.mp hsR).1, Finset.mem_univ _⟩⟩
            (by simp [hsNotL, hsNotR])
          simpa only [u, v, hProjR _ _ _ _ ⟨s.1, hsR⟩, hsNotR, ↓reduceDIte] using hEq
      · rintro ⟨rfl, rfl⟩ w hw
        dsimp only [u, v]
        rcases Finset.mem_union.mp (Finset.mem_product.mp w.2).1 with hwL | hwR
        · have hw1 : w.1 ∈ Lsub := Finset.mem_product.mpr ⟨hwL, Finset.mem_univ _⟩
          have hw2 : w.1 ∉ actL := fun hm ↦ hw (Finset.mem_union_left _ hm)
          rw [hProjL aL sL aR sR ⟨w.1, hw1⟩, hProjL aL' sL aR' sR ⟨w.1, hw1⟩]
          simp only [hw2, ↓reduceDIte]
        · have hw1 : w.1 ∈ Rsub := Finset.mem_product.mpr ⟨hwR, Finset.mem_univ _⟩
          have hw2 : w.1 ∉ actR := fun hm ↦ hw (Finset.mem_union_right _ hm)
          rw [hProjR aL sL aR sR ⟨w.1, hw1⟩, hProjR aL' sL aR' sR ⟨w.1, hw1⟩]
          simp only [hw2, ↓reduceDIte]
    refine if_congr hCond ?_ rfl
    refine congrArg₂ _ (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · dsimp only [u]
      by_cases hw : w.1 ∈ actL
      · rw [hProjL aL sL aR sR ⟨w.1, hactL hw⟩]
        simp only [ManyBody.regionUnionEquiv, Equiv.coe_fn_symm_mk, hw, ↓reduceDIte]
      · have hwR : w.1 ∈ actR := (Finset.mem_union.mp w.2).resolve_left hw
        rw [hProjR aL sL aR sR ⟨w.1, hactR hwR⟩]
        simp only [ManyBody.regionUnionEquiv, Equiv.coe_fn_symm_mk, hw, hwR, ↓reduceDIte]
    · dsimp only [v]
      by_cases hw : w.1 ∈ actL
      · rw [hProjL aL' sL' aR' sR' ⟨w.1, hactL hw⟩]
        simp only [ManyBody.regionUnionEquiv, Equiv.coe_fn_symm_mk, hw, ↓reduceDIte]
      · have hwR : w.1 ∈ actR := (Finset.mem_union.mp w.2).resolve_left hw
        rw [hProjR aL' sL' aR' sR' ⟨w.1, hactR hwR⟩]
        simp only [ManyBody.regionUnionEquiv, Equiv.coe_fn_symm_mk, hw, hwR, ↓reduceDIte]
  have hSuppEq : (PropagatesWithin.evenSupportAlgebra hω 0).map
      (Matrix.matrixReindexStarAlgEquiv eL).toStarAlgHom =
      (Matrix.leftKroneckerEmbed (m := SubConfig p q c actL)
        (n := SubConfig p q c specL)).range := by
    rw [PropagatesWithin.evenSupportAlgebra,
      ← Matrix.leftSupportAlgebra_map_matrixReindexStarAlgEquiv _ eL eR]
    apply le_antisymm
    · rw [Matrix.left_support_algebra_le_iff]
      rintro _ ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩ ⟨aR, sR⟩ ⟨aR', sR'⟩
      refine ⟨if sR = sR' then Matrix.bipartiteSlice (eImg A) aR aR' else 0, ?_⟩
      ext ⟨aL, sL⟩ ⟨aL', sL'⟩
      have hE := hEntry A aL aL' sL sL' aR aR' sR sR'
      change Matrix.leftKroneckerEmbed
          (if sR = sR' then Matrix.bipartiteSlice (eImg A) aR aR' else 0) (aL, sL) (aL', sL') =
        Matrix.bipartiteSlice
          (Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)
            (bipartiteLocalAlgebraEquiv hLP
              (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A)))
          (aR, sR) (aR', sR') (aL, sL) (aL', sL')
      simp only [Matrix.bipartiteSlice_apply, Matrix.leftKroneckerEmbed_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [hE]
      by_cases h1 : sL = sL' <;> by_cases h2 : sR = sR' <;> simp [h1, h2]
    · rintro _ ⟨K, rfl⟩
      let Msub : SubLocalAlg p q c (actL ∪ actR) :=
        CStarMatrix.ofMatrixStarAlgEquiv
          (Matrix.reindex (ManyBody.regionUnionEquiv hdisjLR).symm
            (ManyBody.regionUnionEquiv hdisjLR).symm (Matrix.leftKroneckerEmbed K))
      let A : LocalAlgebra (splitDim p q c) (SpinChain.evenPair 0) :=
        (regionSubcellAlgEquiv p q c _).symm
          ((subcellPermAlgEquiv shiftSubcell (subDim_shiftSubcell p q c) _).symm
            (hImgSet.symm ▸ Msub))
      let B := (Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR))
        (bipartiteLocalAlgebraEquiv hLP
          (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A))
      have hBmem : B ∈ (PropagatesWithin.evenPairLocalImage hω 0).map
          (Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)).toStarAlgHom :=
        ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩
      let aR0 : SubConfig p q c actR := Classical.arbitrary _
      let sR0 : SubConfig p q c specR := Classical.arbitrary _
      have hSlice :
          Matrix.bipartiteSlice B (aR0, sR0) (aR0, sR0) = Matrix.leftKroneckerEmbed K := by
        ext ⟨aL, sL⟩ ⟨aL', sL'⟩
        have hE := hEntry A aL aL' sL sL' aR0 aR0 sR0 sR0
        simp only [Matrix.bipartiteSlice_apply, Matrix.leftKroneckerEmbed_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, and_true] at hE ⊢
        dsimp only [B]
        rw [hE]
        have hM : eImg A = Matrix.leftKroneckerEmbed K := by
          dsimp only [eImg, A]
          simp only [StarAlgEquiv.apply_symm_apply]
          have hCast : ∀ {X Y : Finset (ℤ × Fin 3)} (qXY : X = Y) (Z : SubLocalAlg p q c Y),
              qXY ▸ (qXY.symm ▸ Z) = Z := fun qXY _ ↦ by subst qXY; rfl
          rw [hCast hImgSet]
          change Matrix.reindex (ManyBody.regionUnionEquiv hdisjLR)
              (ManyBody.regionUnionEquiv hdisjLR)
              (Matrix.reindex (ManyBody.regionUnionEquiv hdisjLR).symm
                (ManyBody.regionUnionEquiv hdisjLR).symm (Matrix.leftKroneckerEmbed K)) =
            Matrix.leftKroneckerEmbed K
          simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
            Matrix.submatrix_id_id]
        rw [hM]; simp [Matrix.leftKroneckerEmbed_apply, Matrix.kroneckerMap_apply]
      change Matrix.leftKroneckerEmbed K ∈ _
      rw [← hSlice]
      exact Matrix.bipartite_slice_mem_left_support_algebra _ hBmem (aR0, sR0) (aR0, sR0)
  have hCard : Fintype.card (SubConfig p q c actL) = p * p * c 0 := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin]
    rw [Finset.prod_coe_sort actL (subDim p q c)]
    have h1 : ((-1 : ℤ), (0 : Fin 3)) ∉ ({(0, 0), (0, 1)} : Finset (ℤ × Fin 3)) := by decide
    have h2 : ((0 : ℤ), (0 : Fin 3)) ≠ ((0 : ℤ), (1 : Fin 3)) := by decide
    simp only [actL, Finset.prod_insert h1, Finset.prod_pair h2, subDim, mul_assoc]
  have hInj : Function.Injective (Matrix.leftKroneckerEmbed
      (m := SubConfig p q c actL) (n := SubConfig p q c specL)) := by
    intro X Y hXY; ext i j
    let s0 : SubConfig p q c specL := Classical.arbitrary _
    simpa [Matrix.leftKroneckerEmbed_apply, Matrix.kroneckerMap_apply] using
      congrFun (congrFun hXY (i, s0)) (j, s0)
  let e1 := (PropagatesWithin.evenSupportAlgebra hω 0).equivMapOfInjective
    (Matrix.matrixReindexStarAlgEquiv eL).toStarAlgHom
    (Matrix.matrixReindexStarAlgEquiv eL).injective
  let e2 : ↥((Matrix.leftKroneckerEmbed (m := SubConfig p q c actL)
      (n := SubConfig p q c specL)).range) ≃⋆ₐ[ℂ]
      Matrix (Fin (p * p * c 0)) (Fin (p * p * c 0)) ℂ :=
    (StarAlgEquiv.ofInjective _ hInj).symm.trans
      (Matrix.matrixReindexStarAlgEquiv
        ((Fintype.equivFin (SubConfig p q c actL)).trans (finCongr hCard)))
  let eEven : ↥(PropagatesWithin.evenSupportAlgebra hω 0) ≃⋆ₐ[ℂ]
      Matrix (Fin (p * p * c 0)) (Fin (p * p * c 0)) ℂ :=
    e1.trans (by rw [hSuppEq]; exact e2)
  apply Subtype.ext
  change (PropagatesWithin.gnvwIndex hω : ℚ) = (p : ℚ) / (q : ℚ)
  rw [PropagatesWithin.coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv hω 0 eEven]
  simp only [mul_zero, splitDim, Nat.cast_mul]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hc0 : (c 0 : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne (c 0)
  field_simp

/-- Concrete non-constant stationary profile alternating between \(1\) and \(2\). -/
def alternatingProfile (y : ℤ) : ℕ := if y % 2 = 0 then 1 else 2

instance instNeZeroAlternatingProfile (y : ℤ) : NeZero (alternatingProfile y) := by
  unfold alternatingProfile; split_ifs <;> exact ⟨by omega⟩

/-- Concrete heterogeneous example: on the alternating chain with \(d(2x) = 6\) and
\(d(2x+1) = 12\), the split-register QCA has non-integer rational GNVW index \(3 / 2\). -/
theorem gnvwIndex_alternating_example :
    (∀ x : ℤ, splitDim 3 2 alternatingProfile (2 * x) = 6 ∧
      splitDim 3 2 alternatingProfile (2 * x + 1) = 12) ∧
    (PropagatesWithin.gnvwIndex (splitRegisterQCA_propagatesWithin 3 2 alternatingProfile) : ℚ) =
      3 / 2 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h1 : alternatingProfile (2 * x) = 1 := by simp [alternatingProfile]
    have h2 : alternatingProfile (2 * x + 1) = 2 := by
      simp [alternatingProfile, Int.mul_add_emod_self_left]
    simp [splitDim, h1, h2]
  · exact congrArg Subtype.val (gnvwIndex_splitRegisterQCA 3 2 alternatingProfile)

end SiteDependentChain
