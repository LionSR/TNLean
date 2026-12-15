/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import TNLean.QCA.QuasiLocal.QuasiLocalTranslation
import TNLean.QCA.SupportAlgebra.SiteIndexedSupportAlgebra

/-!
# Arbitrary-dimensional non-invertible QCA support-algebra covariance

For an additive lattice \(V\) and finite nonempty alphabet \(\alpha\), we build the local
C⋆-algebras \(\mathcal A(\Lambda)\), their direct limit \(\mathcal A_{\mathrm{loc}}(V)\), its
completion \(\mathcal A(V)\), and translations \((\tau_a)_{a\in V}\). For any unital
star-algebra homomorphism \(\gamma\colon\mathcal A\to\mathcal A\) on a translation-covariant net
(no invertibility assumed) with \(\gamma(\mathcal A(\Lambda))\subseteq
\mathcal A(\Lambda+\mathcal N)\) and \(\gamma\circ\tau_a=\tau_a\circ\gamma\), we define
\(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta))\), prove independence of
the complement, and prove
\(\tau_a(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta)))
=\operatorname{Spp}(\gamma(\mathcal A(\Lambda+a)),\mathcal A(\Delta+a))\).
Specializing to \(\mathbb Z^s\) proves Schumacher--Werner's identity
\(\operatorname{Spp}(\gamma(\mathcal A(\Box+q_1-q)),\mathcal A(\Box+q_1))
=\tau_{q_1-q}(\mathcal B_q)\),
and instantiating on `SpinChain.QuasiLocalAlgebra` recovers non-invertible two-site covariance.

## References
* Schumacher--Werner, quant-ph/0405174, lines 262--318, 920--941, 1137--1169, 1199--1226.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2285--2328.
-/

open scoped BigOperators ComplexOrder Kronecker Pointwise
open SpinSystem

namespace SpinLattice

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

private lemma bipartiteEquiv_symm_left {V α : Type*} [DecidableEq V] [Fintype α] [DecidableEq α]
    {Δ Γ : Finset V} (hΔΓ : Disjoint Δ Γ) (A : Matrix (Δ → α) (Δ → α) ℂ) :
    (bipartiteLocalAlgebraEquiv (X := fun _ : V ↦ α) hΔΓ).symm
        (Matrix.leftKroneckerEmbed (n := Γ → α) A) =
      localInclusion (X := fun _ : V ↦ α) Finset.subset_union_left
        (CStarMatrix.ofMatrixStarAlgEquiv A) :=
  EquivLike.injective (bipartiteLocalAlgebraEquiv (X := fun _ : V ↦ α) hΔΓ) <| by
    rw [StarAlgEquiv.apply_symm_apply, bipartiteLocalAlgebraEquiv_localInclusion_left]; rfl

private lemma bipartiteEquiv_symm_right {V α : Type*} [DecidableEq V] [Fintype α] [DecidableEq α]
    {Δ Γ : Finset V} (hΔΓ : Disjoint Δ Γ) (B : Matrix (Γ → α) (Γ → α) ℂ) :
    (bipartiteLocalAlgebraEquiv (X := fun _ : V ↦ α) hΔΓ).symm
        (Matrix.rightKroneckerEmbed (m := Δ → α) B) =
      localInclusion (X := fun _ : V ↦ α) Finset.subset_union_right
        (CStarMatrix.ofMatrixStarAlgEquiv B) :=
  EquivLike.injective (bipartiteLocalAlgebraEquiv (X := fun _ : V ↦ α) hΔΓ) <| by
    rw [StarAlgEquiv.apply_symm_apply, bipartiteLocalAlgebraEquiv_localInclusion_right]; rfl

/-! ### Translation-covariant nets of local observable algebras -/

/-- A translation-covariant net of finite-region local observable algebras faithfully embedded in
a unital complex star-algebra `𝒜` (SW lines 262--293). -/
structure LocalObservableNet (V α 𝒜 : Type*) [AddCommGroup V] [DecidableEq V]
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] where
  embed (Λ : Finset V) : LocalAlgebra (fun _ : V ↦ α) Λ →⋆ₐ[ℂ] 𝒜
  embed_injective (Λ : Finset V) : Function.Injective (embed Λ)
  embed_localInclusion {Λ Γ : Finset V} (h : Λ ⊆ Γ) (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    embed Γ (localInclusion h A) = embed Λ A
  translate (a : V) : 𝒜 ≃⋆ₐ[ℂ] 𝒜
  translate_embed (a : V) (Λ : Finset V) (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    translate a (embed Λ A) = embed (translateRegion a Λ) (localTranslation α a Λ A)

/-- The canonical net in \(\mathcal A_{\mathrm{loc}}(V)\) (SW lines 273--293). -/
noncomputable def algebraicLocalNet (V α : Type*) [AddCommGroup V] [DecidableEq V]
    [Fintype α] [DecidableEq α] [Nonempty α] :
    LocalObservableNet V α (AlgebraicLocalAlgebra (fun _ : V ↦ α)) where
  embed := localObservable (fun _ : V ↦ α)
  embed_injective := localObservable_injective (fun _ : V ↦ α)
  embed_localInclusion := localObservable_localInclusion (fun _ : V ↦ α)
  translate := algebraicLocalTranslation V α
  translate_embed := algebraicLocalTranslation_localObservable V α

/-- The canonical net in the quasi-local C⋆-algebra \(\mathcal A(V)\) (SW lines 273--293). -/
noncomputable def quasiLocalNet (V α : Type*) [AddCommGroup V] [DecidableEq V]
    [Fintype α] [DecidableEq α] [Nonempty α] :
    LocalObservableNet V α (QuasiLocalAlgebra (fun _ : V ↦ α)) where
  embed := quasiLocalObservable (fun _ : V ↦ α)
  embed_injective := quasiLocalObservable_injective (fun _ : V ↦ α)
  embed_localInclusion := quasiLocalObservable_localInclusion (fun _ : V ↦ α)
  translate := quasiLocalTranslation V α
  translate_embed := quasiLocalTranslation_quasiLocalObservable V α

/-! ### Non-invertible QCA homomorphisms and embedded support algebras -/

namespace LocalObservableNet
variable {V α 𝒜 : Type*} [AddCommGroup V] [DecidableEq V]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]

/-- Canonical embedding of plain finite-region matrices into `𝒜` (SW lines 270--285). -/
noncomputable def matrixEmbed (N : LocalObservableNet V α 𝒜) (Λ : Finset V) :
    Matrix (ManyBody.RegionConfig (fun _ : V ↦ α) Λ)
      (ManyBody.RegionConfig (fun _ : V ↦ α) Λ) ℂ →⋆ₐ[ℂ] 𝒜 :=
  (N.embed Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom

/-- Finite propagation \(\gamma(\mathcal A(\Lambda))\subseteq\mathcal A(\Lambda+\mathcal N)\)
for an arbitrary unital star-algebra homomorphism \(\gamma\) (no invertibility; SW lines 309--318).
-/
def PropagatesWithin (N : LocalObservableNet V α 𝒜)
    (γ : 𝒜 →⋆ₐ[ℂ] 𝒜) (𝓝 : Finset V) : Prop :=
  ∀ (Λ : Finset V) (A : LocalAlgebra (fun _ : V ↦ α) Λ),
    γ (N.embed Λ A) ∈ Set.range (N.embed (Λ + 𝓝))

/-- Translation covariance \(\gamma\circ\tau_a=\tau_a\circ\gamma\) for an arbitrary unital
star-algebra homomorphism \(\gamma\) (no invertibility; SW lines 309--318). -/
def TranslationCovariant (N : LocalObservableNet V α 𝒜)
    (γ : 𝒜 →⋆ₐ[ℂ] 𝒜) : Prop :=
  ∀ (a : V) (x : 𝒜), γ (N.translate a x) = N.translate a (γ x)

/-- Ambient compression formula for a first-factor matrix coefficient on disjoint regions
\(\Delta,\Gamma\):
\(\iota_\Delta(A^{\mathrm L}_{ij})=\sum_k \iota_\Gamma(e^\Gamma_{ki})\,\iota_{\Delta\cup\Gamma}(A)\,
\iota_\Gamma(e^\Gamma_{jk})\) (SW lines 1137--1169). -/
theorem matrixEmbed_bipartiteSlice_eq_sum (N : LocalObservableNet V α 𝒜)
    {Δ Γ : Finset V} (hΔΓ : Disjoint Δ Γ) (A : LocalAlgebra (fun _ : V ↦ α) (Δ ∪ Γ))
    (i j : ManyBody.RegionConfig (fun _ : V ↦ α) Γ) :
    N.matrixEmbed Δ (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΔΓ A) i j) =
      ∑ k : ManyBody.RegionConfig (fun _ : V ↦ α) Γ,
        N.matrixEmbed Γ (Matrix.single k i (1 : ℂ)) *
          N.embed (Δ ∪ Γ) A * N.matrixEmbed Γ (Matrix.single j k (1 : ℂ)) := by
  rw [matrixEmbed, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    ← N.embed_localInclusion (show Δ ⊆ Δ ∪ Γ from Finset.subset_union_left),
    ← bipartiteEquiv_symm_left hΔΓ, Matrix.leftKroneckerEmbed_bipartiteSlice_eq_sum,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, map_mul, map_mul, map_mul, bipartiteEquiv_symm_right, bipartiteEquiv_symm_right,
      StarAlgEquiv.symm_apply_apply, N.embed_localInclusion, N.embed_localInclusion]; rfl

private lemma translate_matrixEmbed_single (N : LocalObservableNet V α 𝒜) (a : V)
    (Θ : Finset V) (p q : ManyBody.RegionConfig (fun _ : V ↦ α) Θ) :
    N.translate a (N.matrixEmbed Θ (Matrix.single p q (1 : ℂ))) =
      N.matrixEmbed (translateRegion a Θ)
        (Matrix.single (configTranslation α a Θ p) (configTranslation α a Θ q) (1 : ℂ)) := by
  rw [matrixEmbed, StarAlgHom.comp_apply, N.translate_embed, matrixEmbed, StarAlgHom.comp_apply]
  congr 1
  change CStarMatrix.ofMatrixStarAlgEquiv (Matrix.reindex (configTranslation α a Θ)
    (configTranslation α a Θ) (Matrix.single p q (1 : ℂ))) = _
  rw [Matrix.reindex_apply, Matrix.submatrix_single_equiv, Equiv.symm_symm]; rfl
private def compressionGenerators (N : LocalObservableNet V α 𝒜) (γ : 𝒜 →⋆ₐ[ℂ] 𝒜)
    (Λ Θ : Finset V) : Set 𝒜 :=
  {g | ∃ (B : LocalAlgebra (fun _ : V ↦ α) Λ) (i j : ManyBody.RegionConfig (fun _ : V ↦ α) Θ),
    g = ∑ k : ManyBody.RegionConfig (fun _ : V ↦ α) Θ,
      N.matrixEmbed Θ (Matrix.single k i (1 : ℂ)) *
        γ (N.embed Λ B) * N.matrixEmbed Θ (Matrix.single j k (1 : ℂ))}
private theorem image_compressionGenerators (N : LocalObservableNet V α 𝒜)
    {γ : 𝒜 →⋆ₐ[ℂ] 𝒜} (hcov : N.TranslationCovariant γ) (a : V) (Λ Θ : Finset V) :
    N.translate a '' N.compressionGenerators γ Λ Θ =
      N.compressionGenerators γ (translateRegion a Λ) (translateRegion a Θ) := by
  have htr (B : LocalAlgebra (fun _ : V ↦ α) Λ)
      (i j : ManyBody.RegionConfig (fun _ : V ↦ α) Θ) :
      N.translate a (∑ k : ManyBody.RegionConfig (fun _ : V ↦ α) Θ,
          N.matrixEmbed Θ (Matrix.single k i (1 : ℂ)) *
            γ (N.embed Λ B) * N.matrixEmbed Θ (Matrix.single j k (1 : ℂ))) =
        ∑ k, N.matrixEmbed (translateRegion a Θ)
            (Matrix.single k (configTranslation α a Θ i) (1 : ℂ)) *
          γ (N.embed (translateRegion a Λ) (localTranslation α a Λ B)) *
          N.matrixEmbed (translateRegion a Θ)
            (Matrix.single (configTranslation α a Θ j) k (1 : ℂ)) := by
    rw [map_sum, ← Equiv.sum_comp (configTranslation α a Θ)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_mul, N.translate_matrixEmbed_single, N.translate_matrixEmbed_single,
        ← hcov a (N.embed Λ B), N.translate_embed]
  ext g; simp only [Set.mem_image, compressionGenerators, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨_, ⟨B, i, j, rfl⟩, rfl⟩; exact ⟨_, _, _, htr B i j⟩, ?_⟩
  rintro ⟨B, i, j, rfl⟩
  refine ⟨_, ⟨(localTranslation α a Λ).symm B, (configTranslation α a Θ).symm i,
    (configTranslation α a Θ).symm j, rfl⟩, ?_⟩
  rw [htr, Equiv.apply_symm_apply, Equiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]

namespace PropagatesWithin
variable {N : LocalObservableNet V α 𝒜} {γ : 𝒜 →⋆ₐ[ℂ] 𝒜} {𝓝 : Finset V}

/-- Finite-region restriction into any \(\Omega\supseteq\Lambda+\mathcal N\) (SW lines 309--318).
-/
noncomputable def localRestrictionTo (hγ : N.PropagatesWithin γ 𝓝) {Λ Ω : Finset V}
    (hΩ : Λ + 𝓝 ⊆ Ω) : LocalAlgebra (fun _ : V ↦ α) Λ →⋆ₐ[ℂ] LocalAlgebra (fun _ : V ↦ α) Ω :=
  (localInclusion (X := fun _ : V ↦ α) hΩ).comp <|
    (StarAlgEquiv.ofInjective (N.embed (Λ + 𝓝))
      (N.embed_injective (Λ + 𝓝))).symm.toStarAlgHom.comp
      ((γ.comp (N.embed Λ)).codRestrict (N.embed (Λ + 𝓝)).range fun A ↦ hγ Λ A)

private lemma embed_localRestrictionTo (hγ : N.PropagatesWithin γ 𝓝) {Λ Ω : Finset V}
    (hΩ : Λ + 𝓝 ⊆ Ω) (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    N.embed Ω (hγ.localRestrictionTo hΩ A) = γ (N.embed Λ A) := by
  rw [localRestrictionTo, StarAlgHom.comp_apply, N.embed_localInclusion]
  exact congrArg Subtype.val ((StarAlgEquiv.ofInjective (N.embed (Λ + 𝓝))
    (N.embed_injective (Λ + 𝓝))).apply_symm_apply ⟨γ (N.embed Λ A), hγ Λ A⟩)

/-- Embedded support algebra \(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta))\)
for a disjoint decomposition \(\Lambda+\mathcal N\subseteq\Delta\cup\Gamma\) (SW lines 1137--1169).
-/
noncomputable def embeddedSupportAlgebraOn (hγ : N.PropagatesWithin γ 𝓝)
    (Λ Δ Γ : Finset V) (hΔΓ : Disjoint Δ Γ) (hΩ : Λ + 𝓝 ⊆ Δ ∪ Γ) :
    StarSubalgebra ℂ 𝒜 :=
  (Matrix.leftSupportAlgebra ((hγ.localRestrictionTo hΩ).range.map
    (bipartiteLocalAlgebraEquiv hΔΓ).toStarAlgHom)).map (N.matrixEmbed Δ)

private lemma embeddedSupportAlgebraOn_eq_adjoin (hγ : N.PropagatesWithin γ 𝓝)
    (Λ Δ Γ : Finset V) (hΔΓ : Disjoint Δ Γ) (hΩ : Λ + 𝓝 ⊆ Δ ∪ Γ) :
    hγ.embeddedSupportAlgebraOn Λ Δ Γ hΔΓ hΩ =
      StarAlgebra.adjoin ℂ (N.compressionGenerators γ Λ Γ) := by
  have hslice (B : LocalAlgebra (fun _ : V ↦ α) Λ)
      (i j : ManyBody.RegionConfig (fun _ : V ↦ α) Γ) :=
    N.matrixEmbed_bipartiteSlice_eq_sum hΔΓ (hγ.localRestrictionTo hΩ B) i j
  simp_rw [hγ.embed_localRestrictionTo] at hslice
  rw [embeddedSupportAlgebraOn, Matrix.leftSupportAlgebra, StarAlgHom.map_adjoin]; congr 1; ext g
  simp only [Set.mem_image, Matrix.leftCoefficientSet, Set.mem_ofPred_eq, compressionGenerators,
    StarSubalgebra.mem_map]
  exact ⟨by rintro ⟨_, ⟨_, ⟨_, ⟨B, rfl⟩, rfl⟩, i, j, rfl⟩, rfl⟩
            exact ⟨B, i, j, hslice B i j⟩,
    by rintro ⟨B, i, j, rfl⟩
       exact ⟨_, ⟨_, ⟨hγ.localRestrictionTo hΩ B, ⟨B, rfl⟩, rfl⟩, i, j, rfl⟩,
         hslice B i j⟩⟩
private lemma subset_union_sdiff_target (Λ Δ 𝓝 : Finset V) :
    Λ + 𝓝 ⊆ Δ ∪ ((Λ + 𝓝) \ Δ) := by
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

/-- Canonical embedded support algebra
\(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta))\subseteq\mathcal A(\Delta)\)
(SW lines 1137--1169 and 1199--1206). -/
noncomputable def embeddedSupportAlgebra (hγ : N.PropagatesWithin γ 𝓝)
    (Λ Δ : Finset V) : StarSubalgebra ℂ 𝒜 :=
  hγ.embeddedSupportAlgebraOn Λ Δ ((Λ + 𝓝) \ Δ) Finset.disjoint_sdiff
    (subset_union_sdiff_target Λ Δ 𝓝)

omit [AddCommGroup V] [Nonempty α] in
private lemma bipartiteSlice_localInclusion_union_right {Δ Γ₀ Γ : Finset V}
    (hΔΓ₀ : Disjoint Δ Γ₀) (hΔΓ : Disjoint Δ Γ) (hsub : Γ₀ ⊆ Γ)
    (A₀ : LocalAlgebra (fun _ : V ↦ α) (Δ ∪ Γ₀))
    (i j : ManyBody.RegionConfig (fun _ : V ↦ α) Γ) :
    Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΔΓ
        (localInclusion (Finset.union_subset_union_right hsub) A₀)) i j =
      if ∀ w : Γ, w.val ∉ Γ₀ → i w = j w then
        Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΔΓ₀ A₀)
          (fun k ↦ i ⟨k.val, hsub k.property⟩) (fun k ↦ j ⟨k.val, hsub k.property⟩) else 0 := by
  ext p q
  change CStarMatrix.ofMatrix.symm
      (localInclusion (Finset.union_subset_union_right hsub) A₀)
      ((ManyBody.regionUnionEquiv hΔΓ).symm (p, i))
      ((ManyBody.regionUnionEquiv hΔΓ).symm (q, j)) = _
  rw [localInclusion_apply, Matrix.ite_apply, Matrix.zero_apply]
  refine if_congr ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩ rfl rfl
  · have hwΔ := hΔΓ.notMem_of_mem_right_finset w.property
    simpa [ManyBody.regionUnionEquiv, hwΔ] using
      h ⟨w.val, Finset.mem_union_right Δ w.property⟩ (by simp [hwΔ, hw])
  · have hwΔ : w.val ∉ Δ := fun hm ↦ hw (Finset.mem_union_left Γ₀ hm)
    simpa [ManyBody.regionUnionEquiv, hwΔ] using
      h ⟨w.val, (Finset.mem_union.mp w.property).resolve_left hwΔ⟩
        (fun hm ↦ hw (Finset.mem_union_right Δ hm))

/-- Independence of \(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta))\) from
the complementary region \(\Gamma\) disjoint from \(\Delta\) with
\(\Lambda+\mathcal N\subseteq\Delta\cup\Gamma\) (SW lines 1137--1169). -/
theorem embeddedSupportAlgebraOn_eq_embeddedSupportAlgebra (hγ : N.PropagatesWithin γ 𝓝)
    (Λ Δ Γ : Finset V) (hΔΓ : Disjoint Δ Γ) (hΩ : Λ + 𝓝 ⊆ Δ ∪ Γ) :
    hγ.embeddedSupportAlgebraOn Λ Δ Γ hΔΓ hΩ = hγ.embeddedSupportAlgebra Λ Δ := by
  have hsub : (Λ + 𝓝) \ Δ ⊆ Γ := fun x hx ↦
    (Finset.mem_union.mp (hΩ (Finset.mem_sdiff.mp hx).1)).resolve_left (Finset.mem_sdiff.mp hx).2
  have hloc (B : LocalAlgebra (fun _ : V ↦ α) Λ) :
      hγ.localRestrictionTo hΩ B = localInclusion (Finset.union_subset_union_right hsub)
        (hγ.localRestrictionTo (subset_union_sdiff_target Λ Δ 𝓝) B) :=
    N.embed_injective (Δ ∪ Γ) <| by
      rw [N.embed_localInclusion, hγ.embed_localRestrictionTo, hγ.embed_localRestrictionTo]
  unfold embeddedSupportAlgebra embeddedSupportAlgebraOn; congr 1; apply le_antisymm
  · rw [Matrix.left_support_algebra_le_iff]; rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩ i j
    change Matrix.bipartiteSlice
      (bipartiteLocalAlgebraEquiv hΔΓ (hγ.localRestrictionTo hΩ B)) i j ∈ _
    rw [hloc B, bipartiteSlice_localInclusion_union_right Finset.disjoint_sdiff hΔΓ hsub]
    split_ifs
    · exact Matrix.bipartite_slice_mem_left_support_algebra
        ((hγ.localRestrictionTo (subset_union_sdiff_target Λ Δ 𝓝)).range.map
          (bipartiteLocalAlgebraEquiv Finset.disjoint_sdiff).toStarAlgHom)
        ⟨hγ.localRestrictionTo _ B, ⟨B, rfl⟩, rfl⟩ _ _
    · exact zero_mem _
  · rw [Matrix.left_support_algebra_le_iff]; rintro _ ⟨_, ⟨B, rfl⟩, rfl⟩ i₀ j₀
    let extCfg (c : ManyBody.RegionConfig (fun _ : V ↦ α) ((Λ + 𝓝) \ Δ)) :
        ManyBody.RegionConfig (fun _ : V ↦ α) Γ := fun k ↦
      if hk : k.val ∈ (Λ + 𝓝) \ Δ then c ⟨k.val, hk⟩ else Classical.choice ‹Nonempty α›
    have hext (c) : (fun k : ↥((Λ + 𝓝) \ Δ) ↦ extCfg c ⟨k.val, hsub k.property⟩) = c :=
      funext fun k ↦ by simp only [extCfg, dite_eq_left k.property]
    have hmem := Matrix.bipartite_slice_mem_left_support_algebra
      ((hγ.localRestrictionTo hΩ).range.map (bipartiteLocalAlgebraEquiv hΔΓ).toStarAlgHom)
      ⟨hγ.localRestrictionTo hΩ B, ⟨B, rfl⟩, rfl⟩ (extCfg i₀) (extCfg j₀)
    change Matrix.bipartiteSlice
      (bipartiteLocalAlgebraEquiv hΔΓ (hγ.localRestrictionTo hΩ B)) _ _ ∈ _ at hmem
    rwa [hloc B, bipartiteSlice_localInclusion_union_right Finset.disjoint_sdiff hΔΓ hsub,
      ite_eq_left (fun w hw ↦ by simp only [extCfg, dite_eq_right hw]), hext, hext] at hmem

/-- Every element of \(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta))\) lies in
\(\mathcal A(\Delta)\) (SW lines 1161--1169 and 1199--1206). -/
theorem embeddedSupportAlgebra_le_range_embed (hγ : N.PropagatesWithin γ 𝓝)
    (Λ Δ : Finset V) : hγ.embeddedSupportAlgebra Λ Δ ≤ (N.embed Δ).range := by
  rintro x ⟨M, _, rfl⟩; exact ⟨CStarMatrix.ofMatrixStarAlgEquiv M, rfl⟩

/-- General lattice translation covariance of embedded support algebras for an arbitrary
non-invertible, finite-propagation, translation-covariant star-algebra homomorphism \(\gamma\):
\(\tau_a(\operatorname{Spp}(\gamma(\mathcal A(\Lambda)),\mathcal A(\Delta)))=
\operatorname{Spp}(\gamma(\mathcal A(\Lambda+a)),\mathcal A(\Delta+a))\)
(SW lines 309--318 and 1218--1226). -/
theorem embeddedSupportAlgebra_map_translate (hγ : N.PropagatesWithin γ 𝓝)
    (hcov : N.TranslationCovariant γ) (a : V) (Λ Δ : Finset V) :
    (hγ.embeddedSupportAlgebra Λ Δ).map (N.translate a).toStarAlgHom =
      hγ.embeddedSupportAlgebra (translateRegion a Λ) (translateRegion a Δ) := by
  rw [embeddedSupportAlgebra, embeddedSupportAlgebraOn_eq_adjoin, StarAlgHom.map_adjoin,
    show ((N.translate a).toStarAlgHom : 𝒜 → 𝒜) = N.translate a from rfl,
    N.image_compressionGenerators hcov a, translateRegion_sdiff, translateRegion_add_finset,
    embeddedSupportAlgebra, embeddedSupportAlgebraOn_eq_adjoin]

end PropagatesWithin
end LocalObservableNet

/-! ### Cubic lattice geometry and Schumacher--Werner's covariance identity -/

/-- Cubic nearest-neighbour scheme \(\mathcal N=\{-1,0,1\}^s\) (SW `NN`, lines 920--925). -/
def cubicNeighborhood (s : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-1 : ℤ) 1

/-- The \(s\)-dimensional unit cube \(\Box=\{0,1\}^s\) (SW `cube`, lines 928--932). -/
def unitCube (s : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ ↦ ({0, 1} : Finset ℤ)

/-- Quadrant shift vectors \(Q=\{-1,+1\}^s\) (SW lines 933--935). -/
def quadrantVectors (s : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ ↦ ({-1, 1} : Finset ℤ)

/-- Positive quadrant vector \(\mathbf 1=(+1,\dots,+1)\in Q\) (SW lines 935--937). -/
def positiveQuadrant (s : ℕ) : Fin s → ℤ := fun _ ↦ 1

/-- The unit cube \(\Box\subset\mathbb Z^s\) has \(2^s\) cells (SW lines 928--932). -/
lemma card_unitCube (s : ℕ) : (unitCube s).card = 2 ^ s := by simp [unitCube]

/-- There are \(2^s\) quadrant vectors in \(Q=\{-1,+1\}^s\) (SW lines 933--935). -/
lemma card_quadrantVectors (s : ℕ) : (quadrantVectors s).card = 2 ^ s := by simp [quadrantVectors]

/-- The positive quadrant vector \(\mathbf 1\) belongs to \(Q\) (SW lines 935--937). -/
lemma positiveQuadrant_mem_quadrantVectors (s : ℕ) :
    positiveQuadrant s ∈ quadrantVectors s := by simp [positiveQuadrant, quadrantVectors]

/-- The \(2^s\) shifted cubes \(\Box+q\) (\(q\in Q\)) are pairwise disjoint (SW lines 938--940). -/
theorem pairwiseDisjoint_translateRegion_unitCube (s : ℕ) :
    (quadrantVectors s : Set (Fin s → ℤ)).PairwiseDisjoint
      (fun q ↦ translateRegion q (unitCube s)) := by
  intro q₁ hq₁ q₂ hq₂ hne
  change Disjoint (translateRegion q₁ (unitCube s)) (translateRegion q₂ (unitCube s))
  rw [Finset.disjoint_left]; intro x hx₁ hx₂; apply hne; funext i
  have h1 := (Fintype.mem_piFinset.mp ((mem_translateRegion q₁ (unitCube s) x).mp hx₁)) i
  have h2 := (Fintype.mem_piFinset.mp ((mem_translateRegion q₂ (unitCube s) x).mp hx₂)) i
  have hq₁i := (Fintype.mem_piFinset.mp hq₁) i; have hq₂i := (Fintype.mem_piFinset.mp hq₂) i
  simp only [Pi.sub_apply, Finset.mem_insert, Finset.mem_singleton] at h1 h2 hq₁i hq₂i; omega

/-- The union of \(\Box+q\) (\(q\in Q\)) equals \(\Box+\mathcal N\) (SW lines 938--940, 1199--1202).
-/
theorem biUnion_translateRegion_unitCube (s : ℕ) :
    (quadrantVectors s).biUnion (fun q ↦ translateRegion q (unitCube s)) =
      unitCube s + cubicNeighborhood s := by
  ext x; simp only [Finset.mem_biUnion, mem_translateRegion, Finset.mem_add]
  refine ⟨by rintro ⟨q, hq, hxq⟩
             refine ⟨x - q, hxq, q, Fintype.mem_piFinset.mpr fun i ↦ ?_, sub_add_cancel x q⟩
             have hqi := (Fintype.mem_piFinset.mp hq) i
             simp only [Finset.mem_insert, Finset.mem_singleton] at hqi; rw [Finset.mem_Icc]; omega,
    by rintro ⟨y, hy, n, hn, rfl⟩
       let q : Fin s → ℤ := fun i ↦ if y i + n i ≤ 0 then -1 else 1
       refine ⟨q, Fintype.mem_piFinset.mpr fun i ↦ by dsimp [q]; split_ifs <;> simp,
         Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
       have hyi := (Fintype.mem_piFinset.mp hy) i; have hni := (Fintype.mem_piFinset.mp hn) i
       simp only [Finset.mem_insert, Finset.mem_singleton] at hyi; rw [Finset.mem_Icc] at hni
       simp only [Pi.sub_apply, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton, q]
       split_ifs <;> omega⟩

/-- For \(q\in Q\), \((\Box+\mathcal N)\setminus(\Box+q)=\bigcup_{q'\in Q\setminus\{q\}}(\Box+q')\)
(SW lines 938--940 and 1199--1206). -/
lemma unitCube_add_cubicNeighborhood_sdiff_quadrant {s : ℕ} {q : Fin s → ℤ}
    (hq : q ∈ quadrantVectors s) :
    (unitCube s + cubicNeighborhood s) \ translateRegion q (unitCube s) =
      ((quadrantVectors s).erase q).biUnion (fun q' ↦ translateRegion q' (unitCube s)) := by
  rw [← biUnion_translateRegion_unitCube]; ext x
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase]
  exact ⟨by rintro ⟨⟨q', hq', hx'⟩, hnq⟩
            exact ⟨q', ⟨by rintro rfl; exact hnq hx', hq'⟩, hx'⟩,
    by rintro ⟨q', ⟨hne, hq'⟩, hx'⟩
       exact ⟨⟨q', hq', hx'⟩, fun hxq ↦ Finset.disjoint_left.mp
         (pairwiseDisjoint_translateRegion_unitCube s hq' hq hne) hx' hxq⟩⟩

namespace LocalObservableNet.PropagatesWithin
variable {s : ℕ} {α 𝒜 : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
  {N : LocalObservableNet (Fin s → ℤ) α 𝒜} {γ : 𝒜 →⋆ₐ[ℂ] 𝒜}

/-- Schumacher--Werner's quadrant support algebra
\(\mathcal B_q=\operatorname{Spp}(\gamma(\mathcal A(\Box)),\mathcal A(\Box+q))\)
(SW `defBBq`, lines 1199--1206). -/
noncomputable def quadrantSupportAlgebra
    (hγ : N.PropagatesWithin γ (cubicNeighborhood s)) (q : Fin s → ℤ) :
    StarSubalgebra ℂ 𝒜 :=
  hγ.embeddedSupportAlgebra (unitCube s) (translateRegion q (unitCube s))

/-- Schumacher--Werner's arbitrary-dimensional translated-support covariance identity for a
non-invertible QCA homomorphism \(\gamma\):
\(\operatorname{Spp}(\gamma(\mathcal A(\Box+q_1-q)),\mathcal A(\Box+q_1))=
\tau_{q_1-q}(\mathcal B_q)\) (SW lines 309--318, 920--941, 1199--1226). -/
theorem embeddedSupportAlgebra_unitCube_sub_eq_map_quadrantSupportAlgebra
    (hγ : N.PropagatesWithin γ (cubicNeighborhood s))
    (hcov : N.TranslationCovariant γ) (q q₁ : Fin s → ℤ) :
    hγ.embeddedSupportAlgebra
        (translateRegion (q₁ - q) (unitCube s)) (translateRegion q₁ (unitCube s)) =
      (hγ.quadrantSupportAlgebra q).map (N.translate (q₁ - q)).toStarAlgHom := by
  rw [quadrantSupportAlgebra, hγ.embeddedSupportAlgebra_map_translate hcov (q₁ - q),
    translateRegion_add, add_sub_cancel]

end LocalObservableNet.PropagatesWithin

/-- Schumacher--Werner's translated-support identity on \(\mathcal A(\mathbb Z^s)\) for an
arbitrary non-invertible QCA homomorphism \(\gamma\) (SW lines 309--318, 920--941, 1199--1226). -/
theorem quasiLocal_embeddedSupportAlgebra_unitCube_sub_eq_map_quadrantSupportAlgebra
    (s : ℕ) (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    {γ : QuasiLocalAlgebra (fun _ : Fin s → ℤ ↦ α) →⋆ₐ[ℂ]
      QuasiLocalAlgebra (fun _ : Fin s → ℤ ↦ α)}
    (hγ : (quasiLocalNet (Fin s → ℤ) α).PropagatesWithin γ (cubicNeighborhood s))
    (hcov : (quasiLocalNet (Fin s → ℤ) α).TranslationCovariant γ) (q q₁ : Fin s → ℤ) :
    hγ.embeddedSupportAlgebra
        (translateRegion (q₁ - q) (unitCube s)) (translateRegion q₁ (unitCube s)) =
      (hγ.quadrantSupportAlgebra q).map
        (quasiLocalTranslation (Fin s → ℤ) α (q₁ - q)).toStarAlgHom :=
  hγ.embeddedSupportAlgebra_unitCube_sub_eq_map_quadrantSupportAlgebra hcov q q₁

end SpinLattice

/-! ### Non-invertible one-dimensional `SpinChain` specialization -/

namespace SpinChain
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- `SpinChain.QuasiLocalAlgebra` as a translation-covariant net over \(\mathbb Z\)
(Cirac et al., arXiv:1703.09188, Appendix, lines 2285--2298). -/
noncomputable abbrev quasiLocalNet (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    SpinLattice.LocalObservableNet ℤ α (QuasiLocalAlgebra α) :=
  SpinLattice.quasiLocalNet ℤ α

/-- Finite propagation of a `SpinChain` automorphism yields homomorphism-level propagation. -/
lemma propagatesWithin_toNet {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    {𝓝 : Finset ℤ} (hω : PropagatesWithin ω 𝓝) :
    (quasiLocalNet α).PropagatesWithin ω.toStarAlgHom 𝓝 :=
  fun Λ A ↦ (propagatesWithin_iff_quasiLocalObservable.mp hω) Λ A

/-- Translation covariance of a `SpinChain` automorphism yields homomorphism-level covariance. -/
lemma translationCovariant_toNet {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hcov : TranslationCovariant ω) :
    (quasiLocalNet α).TranslationCovariant ω.toStarAlgHom :=
  (translationCovariant_iff ω).mp hcov

/-- Site-indexed embedded support-algebra family \((\widehat{\mathcal R}_y)_{y\in\mathbb Z}\) for
an arbitrary non-invertible unital star-algebra homomorphism \(\gamma\) propagating within
\(\{-1,0,1\}\) (SW lines 1199--1206; GNVW `RR2x`, lines 1251--1266). -/
noncomputable def homEmbeddedSupportAlgebra
    {γ : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hγ : (quasiLocalNet α).PropagatesWithin γ (Finset.Icc (-1) 1)) (y : ℤ) :
    StarSubalgebra ℂ (QuasiLocalAlgebra α) :=
  if y % 2 = 0 then hγ.embeddedSupportAlgebra (evenPair (y / 2)) (leftPair (y / 2))
  else hγ.embeddedSupportAlgebra (evenPair (y / 2)) (rightPair (y / 2))

private lemma homEmbeddedSupportAlgebra_even
    {γ : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hγ : (quasiLocalNet α).PropagatesWithin γ (Finset.Icc (-1) 1)) (x : ℤ) :
    homEmbeddedSupportAlgebra hγ (2 * x) =
      hγ.embeddedSupportAlgebra (evenPair x) (leftPair x) := by simp [homEmbeddedSupportAlgebra]
private lemma homEmbeddedSupportAlgebra_odd
    {γ : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hγ : (quasiLocalNet α).PropagatesWithin γ (Finset.Icc (-1) 1)) (x : ℤ) :
    homEmbeddedSupportAlgebra hγ (2 * x + 1) =
      hγ.embeddedSupportAlgebra (evenPair x) (rightPair x) := by
  simp [homEmbeddedSupportAlgebra, show (2 * x + 1) / 2 = x by omega]

/-- Two-site translation covariance \(\tau_2(\widehat{\mathcal R}_y)=\widehat{\mathcal R}_{y+2}\)
for an arbitrary non-invertible star-algebra homomorphism \(\gamma\) on the 1D quasi-local algebra
(SW lines 309--318, 1218--1226; GNVW `RR2x`, lines 1251--1266). -/
theorem homEmbeddedSupportAlgebra_map_quasiLocalTranslation_two
    {γ : QuasiLocalAlgebra α →⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hγ : (quasiLocalNet α).PropagatesWithin γ (Finset.Icc (-1) 1))
    (hcov : (quasiLocalNet α).TranslationCovariant γ) (y : ℤ) :
    (homEmbeddedSupportAlgebra hγ y).map (quasiLocalTranslation α 2).toStarAlgHom =
      homEmbeddedSupportAlgebra hγ (y + 2) := by
  rw [show quasiLocalTranslation α 2 = (quasiLocalNet α).translate 2 from rfl]
  obtain ⟨x, rfl | rfl⟩ := Int.even_or_odd' y
  · rw [homEmbeddedSupportAlgebra_even, show 2 * x + 2 = 2 * (x + 1) by ring,
      homEmbeddedSupportAlgebra_even, hγ.embeddedSupportAlgebra_map_translate hcov 2]
    exact congrArg₂ hγ.embeddedSupportAlgebra (translateRegion_evenPair x)
      (translateRegion_leftPair x)
  · rw [homEmbeddedSupportAlgebra_odd, show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring,
      homEmbeddedSupportAlgebra_odd, hγ.embeddedSupportAlgebra_map_translate hcov 2]
    exact congrArg₂ hγ.embeddedSupportAlgebra (translateRegion_evenPair x)
      (translateRegion_rightPair x)

private lemma adjoin_compression_eq_map_adjoin
    {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) {x : ℤ} {Θ Δ : Finset ℤ}
    (f : Matrix (Config α (leftPair x) × Config α (rightPair x))
      (Config α (leftPair x) × Config α (rightPair x)) ℂ →
      Config α Θ → Config α Θ → Matrix (Config α Δ) (Config α Δ) ℂ)
    (hf : ∀ (B : LocalAlgebra α (evenPair x)) (i j : Config α Θ),
      matrixToQuasiLocalObservable α Δ (f (bipartiteLocalAlgebraEquiv
        (disjoint_leftPair_rightPair x) (regionSumset_evenPair x ▸ hω.localRestriction
        (evenPair x) B)) i j) = ∑ k : Config α Θ,
        matrixToQuasiLocalObservable α Θ (Matrix.single k i (1 : ℂ)) *
          ω (quasiLocalObservable α (evenPair x) B) *
          matrixToQuasiLocalObservable α Θ (Matrix.single j k (1 : ℂ))) :
    StarAlgebra.adjoin ℂ
        ((quasiLocalNet α).compressionGenerators ω.toStarAlgHom (evenPair x) Θ) =
      (StarAlgebra.adjoin ℂ {m | ∃ X ∈ hω.evenPairLocalImage x, ∃ i j, f X i j = m}).map
        (matrixToQuasiLocalObservable α Δ) := by
  rw [StarAlgHom.map_adjoin]; congr 1; ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, PropagatesWithin.evenPairLocalImage,
    PropagatesWithin.bipartiteLocalRestrictionRange, StarSubalgebra.bipartiteReindex,
    StarSubalgebra.mem_map, SpinLattice.LocalObservableNet.compressionGenerators]
  exact ⟨by rintro ⟨B, i, j, rfl⟩
            exact ⟨_, ⟨_, ⟨_, (hω.mem_transport_localRestrictionRange_iff
              (regionSumset_evenPair x) _).mpr ⟨B, rfl⟩, rfl⟩, i, j, rfl⟩, hf B i j⟩,
    by rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, i, j, rfl⟩, rfl⟩
       obtain ⟨B, rfl⟩ :=
         (hω.mem_transport_localRestrictionRange_iff (regionSumset_evenPair x) A).mp hA
       exact ⟨B, i, j, hf B i j⟩⟩

/-- For a star-automorphism \(\omega\), `SpinChain.homEmbeddedSupportAlgebra` agrees identically
with `SpinChain.PropagatesWithin.embeddedSupportAlgebra`, recovering two-site covariance without
invertibility. -/
theorem homEmbeddedSupportAlgebra_eq_embeddedSupportAlgebra
    {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    homEmbeddedSupportAlgebra (propagatesWithin_toNet hω) y = hω.embeddedSupportAlgebra y := by
  let hγ := propagatesWithin_toNet hω
  obtain ⟨x, rfl | rfl⟩ := Int.even_or_odd' y
  · rw [homEmbeddedSupportAlgebra_even, hω.embeddedSupportAlgebra_even,
      ← hγ.embeddedSupportAlgebraOn_eq_embeddedSupportAlgebra (evenPair x) (leftPair x)
        (rightPair x) (disjoint_leftPair_rightPair x) (regionSumset_evenPair x).le,
      hγ.embeddedSupportAlgebraOn_eq_adjoin]
    exact adjoin_compression_eq_map_adjoin hω Matrix.bipartiteSlice fun B i j ↦ by
      rw [matrixToQuasiLocalObservable_bipartiteSlice_eq_sum (disjoint_leftPair_rightPair x),
        hω.quasiLocalObservable_transport_localRestriction (regionSumset_evenPair x)]
  · rw [homEmbeddedSupportAlgebra_odd, hω.embeddedSupportAlgebra_odd,
      ← hγ.embeddedSupportAlgebraOn_eq_embeddedSupportAlgebra (evenPair x) (rightPair x)
        (leftPair x) (disjoint_leftPair_rightPair x).symm
        (by rw [Finset.union_comm]; exact (regionSumset_evenPair x).le),
      hγ.embeddedSupportAlgebraOn_eq_adjoin]
    exact adjoin_compression_eq_map_adjoin hω Matrix.operatorBlock fun B i j ↦ by
      rw [matrixToQuasiLocalObservable_operatorBlock_eq_sum (disjoint_leftPair_rightPair x),
        hω.quasiLocalObservable_transport_localRestriction (regionSumset_evenPair x)]

namespace PropagatesWithin

variable {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}

/-- Two-site translation covariance of the unified site-indexed support-algebra family
\(\tau_2(\mathcal R_y)=\mathcal R_{y+2}\) for a star-automorphism \(\omega\), obtained directly
from the non-invertible homomorphism covariance theorem (SW lines 1199--1226; GNVW `RR2x`,
lines 1251--1266; Cirac et al., arXiv:1703.09188, lines 2292--2298). -/
theorem embeddedSupportAlgebra_map_quasiLocalTranslation_two
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (y : ℤ) :
    (embeddedSupportAlgebra hω y).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedSupportAlgebra hω (y + 2) := by
  rw [← homEmbeddedSupportAlgebra_eq_embeddedSupportAlgebra hω y,
    ← homEmbeddedSupportAlgebra_eq_embeddedSupportAlgebra hω (y + 2)]
  exact homEmbeddedSupportAlgebra_map_quasiLocalTranslation_two
    (propagatesWithin_toNet hω) (translationCovariant_toNet hcov) y

/-- Translation by two sites advances the even support algebra by one blocked cell:
\(\tau_2(\mathcal R_{2x})=\mathcal R_{2x+2}\) (SW lines 1199--1226; GNVW `RR2x`, lines 1251--1266).
-/
theorem embeddedEvenSupportAlgebra_map_quasiLocalTranslation_two
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedEvenSupportAlgebra hω x).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedEvenSupportAlgebra hω (x + 1) := by
  have h := embeddedSupportAlgebra_map_quasiLocalTranslation_two hω hcov (2 * x)
  rwa [embeddedSupportAlgebra_even, show 2 * x + 2 = 2 * (x + 1) by ring,
    embeddedSupportAlgebra_even] at h

/-- Translation by two sites advances the odd support algebra by one blocked cell:
\(\tau_2(\mathcal R_{2x+1})=\mathcal R_{2x+3}\) (SW lines 1199--1226; GNVW `RR2x`,
lines 1251--1266). -/
theorem embeddedOddSupportAlgebra_map_quasiLocalTranslation_two
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedOddSupportAlgebra hω x).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedOddSupportAlgebra hω (x + 1) := by
  have h := embeddedSupportAlgebra_map_quasiLocalTranslation_two hω hcov (2 * x + 1)
  rwa [embeddedSupportAlgebra_odd, show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring,
    embeddedSupportAlgebra_odd] at h

/-- Even parity specialization \(\tau_2(\mathcal R_{2x})=\mathcal R_{2x+2}\) of
`embeddedSupportAlgebra_map_quasiLocalTranslation_two` (GNVW `RR2x`, lines 1261--1266). -/
theorem embeddedSupportAlgebra_map_quasiLocalTranslation_two_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedSupportAlgebra hω (2 * x)).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedSupportAlgebra hω (2 * x + 2) :=
  embeddedSupportAlgebra_map_quasiLocalTranslation_two hω hcov (2 * x)

/-- Odd parity specialization \(\tau_2(\mathcal R_{2x+1})=\mathcal R_{2x+3}\) of
`embeddedSupportAlgebra_map_quasiLocalTranslation_two` (GNVW `RR2x`, lines 1261--1266). -/
theorem embeddedSupportAlgebra_map_quasiLocalTranslation_two_odd
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedSupportAlgebra hω (2 * x + 1)).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedSupportAlgebra hω (2 * x + 3) := by
  have h := embeddedSupportAlgebra_map_quasiLocalTranslation_two hω hcov (2 * x + 1)
  rwa [show 2 * x + 1 + 2 = 2 * x + 3 by ring] at h

end PropagatesWithin

end SpinChain
