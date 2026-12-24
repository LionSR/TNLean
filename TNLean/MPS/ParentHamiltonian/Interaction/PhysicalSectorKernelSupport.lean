/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Tensor.Overlap
public import QICLean.Analysis.Projection.MatrixStarProjection
import TNLean.MPS.ParentHamiltonian.Interaction.PeriodicInteractionSections
import QICLean.Algebra.Combinatorics.IndexInduction

/-!
# Physical sectors of a periodic projector kernel

If every vector in a local subspace has zero coefficients on words whose
first two physical letters have different sector labels, the periodic
Hamiltonian of its complementary projection has support only on words with
one sector label throughout. Positivity derives the actual local equations,
and cyclic induction propagates equality of neighbouring labels.

This is the physical-sector separation needed in the finite-prefix
investigation of SPWC10, arXiv:0909.5347, Theorem 5, lines 850--880.
No full all-volume model or source counterexample is asserted here.
-/

@[expose] public section

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {R M : ℕ} {κ : Type*}

omit [DecidableEq α] in
/-- A vector embedded from one physical alphabet has zero coefficients on
words with two different sector labels, when the alphabet lies in one sector.
The extension is Mathlib's extension by zero on the actual word embedding.
Source: physical-sector separation for SPWC10, Theorem 5, lines 850--880. -/
theorem embedded_physical_vector_apply_eq_zero_of_labels_ne
    {a : ℕ} (e : Fin a ↪ α) (label : α → κ) (c : κ)
    (he : ∀ i, label (e i) = c) (v : MPVSpace (Fin a) R) (ω : (Fin R → α))
    (i j : Fin R) (hij : label (ω i) ≠ label (ω j)) :
    (Function.Embedding.piCongrRight (fun _ : Fin R ↦ e)).euclideanExtendByZero v ω = 0 := by
  apply Function.Embedding.euclideanExtendByZero_apply_not_mem_range
  rintro ⟨σ, rfl⟩
  exact hij ((he (σ i)).trans (he (σ j)).symm)

omit [DecidableEq α] in
/-- A sum of local subspaces embedded from separate physical sectors has no
coefficient on a word with two different sector labels. This is derived from
the actual extension maps, not assumed as a support condition.
Source: physical-sector separation for SPWC10, Theorem 5, lines 850--880. -/
theorem coeff_eq_zero_of_mem_two_embedded_physical_sectors
    {a b : ℕ} (e : Fin a ↪ α) (f : Fin b ↪ α) (label : α → κ)
    (c₁ c₂ : κ) (he : ∀ i, label (e i) = c₁) (hf : ∀ i, label (f i) = c₂)
    (S : Submodule ℂ (MPVSpace (Fin a) R)) (T : Submodule ℂ (MPVSpace (Fin b) R))
    (v : MPVSpace α R)
    (hv : v ∈ S.map
        (Function.Embedding.piCongrRight (fun _ : Fin R ↦ e)).euclideanExtendByZero.toLinearMap ⊔
      T.map
        (Function.Embedding.piCongrRight (fun _ : Fin R ↦ f)).euclideanExtendByZero.toLinearMap)
    (ω : (Fin R → α)) (i j : Fin R) (hij : label (ω i) ≠ label (ω j)) : v ω = 0 := by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hy
  change (Function.Embedding.piCongrRight (fun _ : Fin R ↦ e)).euclideanExtendByZero x ω +
    (Function.Embedding.piCongrRight (fun _ : Fin R ↦ f)).euclideanExtendByZero y ω = 0
  rw [embedded_physical_vector_apply_eq_zero_of_labels_ne e label c₁ he x ω i j hij,
    embedded_physical_vector_apply_eq_zero_of_labels_ne f label c₂ hf y ω i j hij, zero_add]

/-! ### Translates of the complementary projection on the ring -/

section TranslationInvariant

open scoped ComplexOrder
open ManyBody.Interaction (translationInvariant)

/-- A nonzero coefficient in the kernel of the Hamiltonian of the translates on the ring of the
complementary projection has the same physical sector at every site. Only the local coefficient
support is assumed; all local annihilation and global support conclusions are derived from the
Hamiltonian equation. Source: physical-sector separation in the finite-prefix investigation of
SPWC10, Theorem 5, lines 850--880. -/
theorem physical_label_eq_of_translationInvariant_projector_coeff_ne_zero
    (S : Submodule ℂ (MPVSpace α R)) (label : α → κ)
    (hR : 2 ≤ R) (hRM : R ≤ M)
    (hS : ∀ v ∈ S, ∀ ω : (Fin R → α),
      label (ω ⟨0, by omega⟩) ≠ label (ω ⟨1, by omega⟩) → v ω = 0)
    (ψ : MPVSpace α M)
    (hzero : haveI : NeZero M := ⟨by omega⟩; Matrix.toEuclideanLin (translationInvariant M
      (Sᗮ.starProjectionMatrix)).hamiltonian ψ = 0)
    (σ : (Fin M → α)) (hσ : ψ σ ≠ 0) :
    ∀ i : Fin M, label (σ i) = label (σ ⟨0, by omega⟩) := by
  have : NeZero M := ⟨by omega⟩
  let _ : NeZero M := ⟨by omega⟩
  have hh : (Sᗮ.starProjectionMatrix).PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff, Submodule.toEuclideanLin_starProjectionMatrix]
    exact (Submodule.isSymmetricProjection_starProjection Sᗮ).isPositive
  have hsections := (toEuclideanLin_hamiltonian_translationInvariant_eq_zero_iff_sections
    hRM _ hh ψ).mp hzero
  have hadj (i : Fin M) : label (σ (i + 1)) = label (σ i) := by
    by_contra hne
    let v := LinearMap.withLpMap 2 (cyclicRestrictₗ R i σ) ψ
    have hlocal : Sᗮ.starProjection v = 0 := by
      have h := hsections i σ
      rwa [Submodule.toEuclideanLin_starProjectionMatrix] at h
    have hv : v ∈ S := by
      rw [Submodule.starProjection_orthogonal'] at hlocal
      have hsub : v - S.starProjection v = 0 := by
        simpa only [sub_apply, one_apply_eq_self] using hlocal
      have hfix : S.starProjection v = v := (sub_eq_zero.mp hsub).symm
      exact Submodule.starProjection_eq_self_iff.mp hfix
    have hsite : cyclicForwardSite i 1 = i + 1 := by
      apply Fin.ext
      have hone : (1 : Fin M).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      simp only [cyclicForwardSite, Fin.val_mk, Fin.val_add, hone]
    have hlabels : label ((extractWindow R i σ) ⟨0, by omega⟩) ≠
        label ((extractWindow R i σ) ⟨1, by omega⟩) := by
      have hfirst : (extractWindow R i σ) ⟨0, by omega⟩ = σ i := by
        change σ (cyclicForwardSite i 0) = σ i
        rw [cyclicForwardSite_zero]
      have hsecond : (extractWindow R i σ) ⟨1, by omega⟩ = σ (i + 1) := by
        change σ (cyclicForwardSite i 1) = σ (i + 1)
        rw [hsite]
      rw [hfirst, hsecond]
      exact Ne.symm hne
    have hentry := hS v hv (extractWindow R i σ) hlabels
    change ψ (replaceWindow R i σ (extractWindow R i σ)) = 0 at hentry
    rw [replaceWindow_extractWindow] at hentry
    exact hσ hentry
  intro i
  apply Fin.cyclic_induction (P := fun j ↦ label (σ j) = label (σ ⟨0, by omega⟩))
    (by rfl) (fun j hj ↦ (hadj j).trans hj) i

/-- Any word containing two different physical-sector labels has zero coefficient in the kernel
of the Hamiltonian of the translates on the ring of the complementary projection. Source:
physical-sector separation in the finite-prefix investigation of SPWC10, Theorem 5,
lines 850--880. -/
theorem coeff_eq_zero_of_translationInvariant_projector_of_physical_labels_ne
    (S : Submodule ℂ (MPVSpace α R)) (label : α → κ)
    (hR : 2 ≤ R) (hRM : R ≤ M)
    (hS : ∀ v ∈ S, ∀ ω : (Fin R → α),
      label (ω ⟨0, by omega⟩) ≠ label (ω ⟨1, by omega⟩) → v ω = 0)
    (ψ : MPVSpace α M)
    (hzero : haveI : NeZero M := ⟨by omega⟩; Matrix.toEuclideanLin (translationInvariant M
      (Sᗮ.starProjectionMatrix)).hamiltonian ψ = 0)
    (σ : (Fin M → α)) (i j : Fin M) (hij : label (σ i) ≠ label (σ j)) : ψ σ = 0 := by
  have : NeZero M := ⟨by omega⟩
  by_contra hσ
  have heq := physical_label_eq_of_translationInvariant_projector_coeff_ne_zero
    S label hR hRM hS ψ hzero σ hσ
  exact hij ((heq i).trans (heq j).symm)

/-- The Hamiltonian of the translates on the ring of the complementary projection of two
embedded sector subspaces has no mixed-sector coefficients in its kernel. Neither a local support
conclusion nor a global kernel decomposition is supplied. Source: physical-sector separation in
the finite-prefix investigation of SPWC10, Theorem 5, lines 850--880. -/
theorem coeff_eq_zero_of_two_sector_translationInvariant_projector
    {a b : ℕ} (e : Fin a ↪ α) (f : Fin b ↪ α) (label : α → κ)
    (c₁ c₂ : κ) (he : ∀ i, label (e i) = c₁) (hf : ∀ i, label (f i) = c₂)
    (S : Submodule ℂ (MPVSpace (Fin a) R)) (T : Submodule ℂ (MPVSpace (Fin b) R))
    (hR : 2 ≤ R) (hRM : R ≤ M) (ψ : MPVSpace α M)
    (hzero : haveI : NeZero M := ⟨by omega⟩;
      Matrix.toEuclideanLin (translationInvariant M (Matrix.toEuclideanLin.symm
      ((S.map
          (Function.Embedding.piCongrRight (fun _ : Fin R ↦ e)).euclideanExtendByZero.toLinearMap ⊔
        T.map
          (Function.Embedding.piCongrRight (fun _ : Fin R ↦ f)).euclideanExtendByZero.toLinearMap)ᗮ
        |>.starProjection.toLinearMap))).hamiltonian ψ = 0)
    (σ : (Fin M → α)) (i j : Fin M) (hij : label (σ i) ≠ label (σ j)) : ψ σ = 0 := by
  have : NeZero M := ⟨by omega⟩
  apply coeff_eq_zero_of_translationInvariant_projector_of_physical_labels_ne _ label hR hRM
    (fun v hv ω hω ↦ coeff_eq_zero_of_mem_two_embedded_physical_sectors
      e f label c₁ c₂ he hf S T v hv ω ⟨0, by omega⟩ ⟨1, by omega⟩ hω)
    ψ hzero σ i j hij

/-- Splitting the physical alphabet into its first \(a\) and last \(b\) letters, the
Hamiltonian of the translates on the ring of the complementary projection of any two embedded
local spaces has no mixed-alphabet ground coefficients. The inclusions are exactly those of
\(\mathrm{Fin}(a)\sqcup\mathrm{Fin}(b)\simeq\mathrm{Fin}(a+b)\). Source: physical-sector
assembly in the finite-prefix investigation of SPWC10, Theorem 5, lines 850--880. -/
theorem coeff_eq_zero_of_physical_sum_translationInvariant_projector
    {a b : ℕ} (S : Submodule ℂ (MPVSpace (Fin a) R)) (T : Submodule ℂ (MPVSpace (Fin b) R))
    (hR : 2 ≤ R) (hRM : R ≤ M) (ψ : MPVSpace (Fin (a + b)) M)
    (hzero : haveI : NeZero M := ⟨by omega⟩;
      Matrix.toEuclideanLin (translationInvariant M (Matrix.toEuclideanLin.symm
      ((S.map
          (Function.Embedding.piCongrRight
            (fun _ : Fin R ↦ Fin.castAddEmb b)).euclideanExtendByZero.toLinearMap ⊔
        T.map
          (Function.Embedding.piCongrRight
            (fun _ : Fin R ↦ Fin.natAddEmb a)).euclideanExtendByZero.toLinearMap)ᗮ
        |>.starProjection.toLinearMap))).hamiltonian ψ = 0)
    (σ : Cfg (a + b) M) (i j : Fin M) (hi : (σ i).val < a) (hj : a ≤ (σ j).val) :
    ψ σ = 0 := by
  have : NeZero M := ⟨by omega⟩
  let label : Fin (a + b) → Bool := fun k ↦ decide (k.val < a)
  have he (k : Fin a) : label (Fin.castAddEmb b k) = true := by
    change decide (k.val < a) = true
    simp
  have hf (k : Fin b) : label (Fin.natAddEmb a k) = false := by
    change decide (a + k.val < a) = false
    simp
  apply coeff_eq_zero_of_two_sector_translationInvariant_projector (Fin.castAddEmb b)
    (Fin.natAddEmb a) label true false he hf S T hR hRM ψ hzero σ i j
  change decide ((σ i).val < a) ≠ decide ((σ j).val < a)
  simp [hi, not_lt_of_ge hj]

end TranslationInvariant

end MPSTensor
