/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Interaction.PhysicalGibbsEmbedding
public import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Topology.Path
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Symmetric gapped interaction paths on a common physical space

Schuch–Pérez-García–Cirac, arXiv:1010.3732, Sections II.C.1–2,
`sec:phases-definition-no-sym` and `sec:def-sym-phases`, define a path
by bounded local interactions, continuity, a uniform spectral gap, and
symmetry of every finite-chain Hamiltonian. These conditions do not refer
to virtual cocycles.

The definition here describes the path after the endpoint systems have
been blocked and embedded into a common physical space with a fixed
unitary representation. It does not perform those endpoint embeddings or
assert the classification theorem. Nearest-neighbor rings have at least
two sites; no convention for embedding two distinct sites into a one-site
ring is needed.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

open ManyBody

namespace MPSTensor

/-- A common-space gapped path between two nearest-neighbor interactions, with
no symmetry assumption. The gap is measured above the entire ground eigenspace
(`ManyBody.IsGapped`); it does not assume a unique ground state or zero ground
energy. The Hamiltonian on the ring of `N` sites is that of the
translation-invariant interaction of the two-site term
(`ManyBody.Interaction.translationInvariant`).
Source: arXiv:1010.3732, `sec:phases-definition-no-sym`, lines 407–427. -/
structure GappedInteractionPath {d : ℕ} (h₀ h₁ : MPOTensor.ChainOperator d 2) where
  /-- The two-site interaction along the path; source lines 413–420. -/
  interaction : ℝ → MPOTensor.ChainOperator d 2
  /-- The initial interaction is the prescribed endpoint; source line 421. -/
  interaction_zero : interaction 0 = h₀
  /-- The final interaction is the prescribed endpoint; source line 421. -/
  interaction_one : interaction 1 = h₁
  /-- Interactions are Hermitian Hamiltonians; source lines 407–420. -/
  hermitian : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (interaction γ).IsHermitian
  /-- The interaction strength is bounded in operator norm; source line 422. -/
  norm_le_one : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ‖interaction γ‖ ≤ 1
  /-- Continuity of the local interaction; source line 423. -/
  continuous : ContinuousOn interaction (Set.Icc (0 : ℝ) 1)
  /-- One positive lower gap bound works for every parameter and chain
  length: the Hamiltonian is gapped at an energy `E` with gap `δ`, so `E` is an
  eigenvalue, the least one, and all other eigenvalues are at least `E + δ`;
  source lines 424–426. -/
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
      IsGapped (Interaction.translationInvariant N (interaction γ)).hamiltonian E δ

namespace GappedInteractionPath

variable {d : ℕ} {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}

/-- Reversing the parameter of a gapped interaction path exchanges its endpoints
and preserves the same uniform gap. Source: arXiv:1010.3732,
`sec:phases-definition-no-sym`. -/
def reverse (P : GappedInteractionPath h₀ h₁) : GappedInteractionPath h₁ h₀ where
  interaction γ := P.interaction (1 - γ)
  interaction_zero := by simpa using P.interaction_one
  interaction_one := by simpa using P.interaction_zero
  hermitian γ hγ := P.hermitian _ (Set.Icc.one_sub_mem hγ)
  norm_le_one γ hγ := P.norm_le_one _ (Set.Icc.one_sub_mem hγ)
  continuous := P.continuous.comp
    (continuous_const.sub continuous_id).continuousOn
    (fun _ hγ => Set.Icc.one_sub_mem hγ)
  gap := by
    obtain ⟨δ, hδ, hgap⟩ := P.gap
    exact ⟨δ, hδ, fun γ hγ => hgap (1 - γ) (Set.Icc.one_sub_mem hγ)⟩

/-- Restriction of the interaction to the parameter interval, regarded as
a continuous path. Source: arXiv:1010.3732, lines 413–426. -/
noncomputable def toPath (P : GappedInteractionPath h₀ h₁) : Path h₀ h₁ :=
  Path.ofLine P.continuous P.interaction_zero P.interaction_one

/-- Concatenate two continuous interactions and extend constantly beyond
the parameter interval. Source: arXiv:1010.3732, lines 413–426. -/
noncomputable def concatenatedInteraction
    (P : GappedInteractionPath h₀ h₁) (Q : GappedInteractionPath h₁ h₂) :
    ℝ → MPOTensor.ChainOperator d 2 :=
  (P.toPath.trans Q.toPath).extend

/-- Each interaction in a concatenation occurs on one of the two original
paths. Source: arXiv:1010.3732, lines 413–426. -/
theorem concatenatedInteraction_mem
    (P : GappedInteractionPath h₀ h₁) (Q : GappedInteractionPath h₁ h₂) (γ : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, P.concatenatedInteraction Q γ = P.interaction t) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, P.concatenatedInteraction Q γ = Q.interaction t) := by
  have h : P.concatenatedInteraction Q γ ∈
      Set.range P.toPath ∪ Set.range Q.toPath := by
    rw [← Path.trans_range, ← Path.extend_range]
    exact Set.mem_range_self γ
  exact h.imp (fun ⟨t, ht⟩ => ⟨t, t.property, ht.symm⟩) (fun ⟨t, ht⟩ => ⟨t, t.property, ht.symm⟩)

/-- Concatenating gapped interaction paths preserves a uniform positive gap.
Source: arXiv:1010.3732, `sec:phases-definition-no-sym`. -/
noncomputable def trans
    (P : GappedInteractionPath h₀ h₁) (Q : GappedInteractionPath h₁ h₂) :
    GappedInteractionPath h₀ h₂ where
  interaction := P.concatenatedInteraction Q
  interaction_zero := Path.extend_zero _
  interaction_one := Path.extend_one _
  hermitian γ _ := (P.concatenatedInteraction_mem Q γ).elim
    (fun ⟨t, ht, h⟩ => h ▸ P.hermitian t ht) (fun ⟨t, ht, h⟩ => h ▸ Q.hermitian t ht)
  norm_le_one γ _ := (P.concatenatedInteraction_mem Q γ).elim
    (fun ⟨t, ht, h⟩ => h ▸ P.norm_le_one t ht) (fun ⟨t, ht, h⟩ => h ▸ Q.norm_le_one t ht)
  continuous := (P.toPath.trans Q.toPath).continuous_extend.continuousOn
  gap := by
    obtain ⟨δ₀, hδ₀, hgap₀⟩ := P.gap
    obtain ⟨δ₁, hδ₁, hgap₁⟩ := Q.gap
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun γ _ N hN => ?_⟩
    rcases P.concatenatedInteraction_mem Q γ with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · rw [h]
      obtain ⟨E, hE⟩ := hgap₀ t ht N hN
      exact ⟨E, hE.mono (min_le_left _ _)⟩
    · rw [h]
      obtain ⟨E, hE⟩ := hgap₁ t ht N hN
      exact ⟨E, hE.mono (min_le_right _ _)⟩

end GappedInteractionPath

/-- A common-space symmetric gapped path between two nearest-neighbor
interactions. This is the path required after blocking and embedding in
arXiv:1010.3732, `sec:def-sym-phases`, lines 439–453. The gap is measured
above the entire ground eigenspace (`ManyBody.IsGapped`); it does not assume
a unique ground state or zero ground energy. The Hamiltonian on the ring of
`N` sites is that of the translation-invariant interaction of the two-site
term (`ManyBody.Interaction.translationInvariant`), source lines 407–427. -/
structure SymmetricGappedInteractionPath {G : Type} [Group G] {d : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (h₀ h₁ : MPOTensor.ChainOperator d 2) extends GappedInteractionPath h₀ h₁ where
  /-- The full periodic Hamiltonian commutes with the on-site symmetry
  on every chain. This does not impose the stronger condition that each
  chosen local term separately commutes; source lines 439–453. -/
  symmetric : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ g : G,
    ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (Interaction.translationInvariant N (interaction γ)).hamiltonian
        (Matrix.piKronecker fun _ : Fin N => (U g : Matrix (Fin d) (Fin d) ℂ))

/-- Reversing the parameter of a symmetric gapped interaction path exchanges
its endpoints and preserves the same uniform gap. This is the symmetry of
the path condition in arXiv:1010.3732, `sec:def-sym-phases`. -/
def SymmetricGappedInteractionPath.reverse {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : SymmetricGappedInteractionPath U h₀ h₁) :
    SymmetricGappedInteractionPath U h₁ h₀ :=
  { P.toGappedInteractionPath.reverse with
    symmetric := fun _ hγ => P.symmetric _ (Set.Icc.one_sub_mem hγ) }

/-- A common-space MPO-symmetric gapped path between two nearest-neighbor
interactions, where every periodic ring Hamiltonian commutes with every
periodic MPO in the indexed symmetry family `O`. Unifies both group MPO
families (`O = F.tensor`) and general fusion MPO families (`ι = Fin r`).
Source: arXiv:2203.12563v3, Section 5, `defphase`, lines 1240–1259. -/
structure MPOSymmetricGappedPath {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    (O : ∀ a : ι, MPOTensor d (χ a))
    (h₀ h₁ : MPOTensor.ChainOperator d 2) extends GappedInteractionPath h₀ h₁ where
  /-- Every periodic Hamiltonian commutes with every periodic MPO in the symmetry family. -/
  symmetric : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ a : ι,
    ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (Interaction.translationInvariant N (interaction γ)).hamiltonian
        (MPOTensor.mpo (O a) N)

namespace MPOSymmetricGappedPath

variable {ι : Type*} {d : ℕ} {χ : ι → ℕ} {O : ∀ a : ι, MPOTensor d (χ a)}
  {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}

/-- Reversing an MPO-symmetric gapped path exchanges its endpoints and preserves
the uniform gap and MPO commutation. -/
def reverse (P : MPOSymmetricGappedPath O h₀ h₁) : MPOSymmetricGappedPath O h₁ h₀ :=
  { P.toGappedInteractionPath.reverse with
    symmetric := fun _ hγ => P.symmetric _ (Set.Icc.one_sub_mem hγ) }

/-- Concatenating two MPO-symmetric gapped paths preserves continuity, norm bound,
uniform gap, and periodic MPO symmetry. -/
noncomputable def trans (P : MPOSymmetricGappedPath O h₀ h₁)
    (Q : MPOSymmetricGappedPath O h₁ h₂) : MPOSymmetricGappedPath O h₀ h₂ :=
  { P.toGappedInteractionPath.trans Q.toGappedInteractionPath with
    symmetric := fun γ _ a N hN => by
      have : NeZero N := ⟨by omega⟩
      change Commute (Interaction.translationInvariant N
        (P.toGappedInteractionPath.concatenatedInteraction
          Q.toGappedInteractionPath γ)).hamiltonian (MPOTensor.mpo (O a) N)
      rcases P.toGappedInteractionPath.concatenatedInteraction_mem
        Q.toGappedInteractionPath γ with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
      · rw [h]; exact P.symmetric t ht a N hN
      · rw [h]; exact Q.symmetric t ht a N hN }

/-- Each interaction along a concatenated MPO-symmetric gapped path occurs on
one of the two original paths. -/
theorem trans_mem (P : MPOSymmetricGappedPath O h₀ h₁)
    (Q : MPOSymmetricGappedPath O h₁ h₂) (γ : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction γ = P.interaction t) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction γ = Q.interaction t) :=
  P.toGappedInteractionPath.concatenatedInteraction_mem Q.toGappedInteractionPath γ

/-- Pull back an MPO-symmetric gapped path along a reindexing of the symmetry family. -/
def reindex {κ : Type*} (f : κ → ι) (P : MPOSymmetricGappedPath O h₀ h₁) :
    MPOSymmetricGappedPath (fun b => O (f b)) h₀ h₁ :=
  { P.toGappedInteractionPath with
    symmetric := fun γ hγ b N hN => P.symmetric γ hγ (f b) N hN }

end MPOSymmetricGappedPath

section UniqueGroundLine

open scoped MatrixOrder ComplexOrder

/-- The periodic matrix product vector of `A` spans the unique least-energy eigenspace of the
translation-invariant nearest-neighbour Hamiltonian generated by `h` on every ring `N ≥ 2`. -/
abbrev IsUniqueGroundLine {d D : ℕ} (h : MPOTensor.ChainOperator d 2) (A : MPSTensor d D) :
    Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N), have : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
    (E : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian ∧
    (∀ z ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian, E ≤ z.re) ∧
    LinearMap.ker (Matrix.toEuclideanLin
      ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) =
      Submodule.span ℂ
        {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (MPTensor.mpv A)}

namespace IsUniqueGroundLine

/-- A tensor spanning the unique ground line of a nearest-neighbor Hamiltonian has nonzero
periodic matrix product vector at every ring length `N ≥ 2`. -/
theorem mpv_ne_zero {d D N : ℕ} (hN : 2 ≤ N)
    {h : MPOTensor.ChainOperator d 2} {A : MPSTensor d D} (hGL : IsUniqueGroundLine h A) :
    (MPTensor.mpv A : (Fin N → Fin d) → ℂ) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E, hEmem, _, hline⟩ := hGL N hN
  intro hzero
  obtain ⟨x, hxmem, hxne⟩ :=
    (Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr hEmem).exists_hasEigenvector
  have hxker : x ∈ LinearMap.ker (Matrix.toEuclideanLin
      ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
    exact Module.End.mem_eigenspace_iff.mp hxmem
  rw [hline, hzero, map_zero] at hxker
  exact hxne (by simpa using hxker)

/-- Two tensors spanning the unique ground line of the same nearest-neighbor Hamiltonian span
the same periodic matrix product ray at every ring length `N ≥ 2`. -/
theorem span_mpv_eq {d D₀ D₁ N : ℕ} (hN : 2 ≤ N)
    {h : MPOTensor.ChainOperator d 2} {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (h₀ : IsUniqueGroundLine h A₀) (h₁ : IsUniqueGroundLine h A₁) :
    Submodule.span ℂ {(MPTensor.mpv A₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(MPTensor.mpv A₁ : (Fin N → Fin d) → ℂ)} := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E₀, hE₀mem, hE₀min, hline₀⟩ := h₀ N hN
  obtain ⟨E₁, hE₁mem, hE₁min, hline₁⟩ := h₁ N hN
  have hEq : E₀ = E₁ := le_antisymm
    (by simpa only [Complex.ofReal_re] using hE₀min _ hE₁mem)
    (by simpa only [Complex.ofReal_re] using hE₁min _ hE₀mem)
  subst hEq
  have hmap := congrArg
    (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).toLinearMap)
    (hline₀.symm.trans hline₁)
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hmap

/-- A unique ground line spanned by `A` is spanned by any tensor `B` with the same periodic
matrix product ray at every ring length `N ≥ 2`. -/
theorem of_span_eq {d D₀ D₁ : ℕ} {h : MPOTensor.ChainOperator d 2}
    {A : MPSTensor d D₀} {B : MPSTensor d D₁} (hA : IsUniqueGroundLine h A)
    (hAB : ∀ N : ℕ, 2 ≤ N → Submodule.span ℂ {(MPTensor.mpv A : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(MPTensor.mpv B : (Fin N → Fin d) → ℂ)}) :
    IsUniqueGroundLine h B := fun N hN ↦ by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E, hEmem, hEmin, hline⟩ := hA N hN
  refine ⟨E, hEmem, hEmin, hline.trans ?_⟩
  have hmap := congrArg
    (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm.toLinearMap) (hAB N hN)
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] using hmap

/-- A positive-semidefinite nearest-neighbor interaction whose periodic kernel on every ring
`N ≥ 2` is one-dimensional and spanned by `mpv A` has `A` as its unique ground line. -/
theorem of_posSemidef {d D : ℕ} {h : MPOTensor.ChainOperator d 2}
    (hpos : h.PosSemidef) (A : MPSTensor d D)
    (hker : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (Interaction.translationInvariant N h).hamiltonian) =
        Submodule.span ℂ {(WithLp.toLp 2 (MPTensor.mpv (N := N) A))})
    (hfin : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (Interaction.translationInvariant N h).hamiltonian)) = 1) :
    IsUniqueGroundLine h A := by
  intro N hN
  have : NeZero N := ⟨by omega⟩
  have hHpos : (Interaction.translationInvariant N h).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun _ =>
      Matrix.LE.le.posSemidef (Interaction.translationInvariant_term_nonneg hpos.nonneg _)
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show LinearMap.ker
      (Matrix.toEuclideanLin (Interaction.translationInvariant N h).hamiltonian) ≠ ⊥ from
      fun hb => zero_ne_one (by have hf := hfin N hN; rwa [hb, finrank_bot] at hf))
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]; exact LinearMap.mem_ker.mp hvmem, hvne⟩
  refine ⟨0, h0mem, fun z hz => (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
      (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero]
  exact hker N hN

end IsUniqueGroundLine

end UniqueGroundLine

end MPSTensor
