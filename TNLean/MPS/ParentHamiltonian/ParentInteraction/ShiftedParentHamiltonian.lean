/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import Mathlib.Analysis.InnerProductSpace.Positive
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CoefficientPairing
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Hamiltonians that are a shifted multiple of a parent Hamiltonian

A spin-chain Hamiltonian \(H\) often agrees with a parent Hamiltonian up to a
positive factor and an additive constant: \(H+c=s\,H_{\mathrm{parent}}\) with
\(s>0\). Positivity of the parent Hamiltonian then gives \(H\ge-c\), and the
eigenspace of \(H\) for \(-c\) is the kernel of the parent Hamiltonian.

## Main results
* `MPSTensor.isPositive_conj_of_add_eq_smul_parentHamiltonian` : \(H+c\ge0\)
* `MPSTensor.neg_le_of_hasEigenvalue_of_add_eq_smul_parentHamiltonian` : every
  eigenvalue \(\mu\) of \(H\) satisfies \(-c\le\mu\) in the complex order, so it is
  real and at least \(-c\) when \(c\) is real
* `MPSTensor.eigenspace_neg_eq_ker_of_add_eq_smul_parentHamiltonian` : the eigenspace
  of \(H\) for \(-c\) is the kernel of the parent Hamiltonian
* `MPSTensor.parentInteraction_eq_of_symm_idem_ker` : an \(\ell^2\)-symmetric
  idempotent endomorphism of the \(L\)-site coefficient space with kernel
  `groundSpace A L` equals `parentInteraction A L`
* `MPSTensor.parentInteraction_eq_of_isHermitian_involution` : the parent
  interaction is \(\tfrac12(1-K)\) when the ground space is the fixed space of the
  Hermitian involution \(K\)
* `MPSTensor.hamiltonian_translationInvariant_add_eq_smul_parentHamiltonian` : the
  identity \(H+N=s\,H_{\mathrm{parent}}\) from the corresponding identity of local terms
* `MPSTensor.groundSpace_neg_eq_of_add_eq_smul_parentHamiltonian` : the ground space of
  such an \(H\) is that of the parent Hamiltonian
* `MPSTensor.hasEigenvalue_of_eigenspace_finrank_ne_zero` : a scalar whose
  eigenspace has nonzero finite dimension is an eigenvalue
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace MPSTensor

/-- If the \(\mu\)-eigenspace of an endomorphism `T` has nonzero finite dimension,
then \(\mu\) is an eigenvalue of `T`. -/
theorem hasEigenvalue_of_eigenspace_finrank_ne_zero {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] {T : Module.End 𝕜 V} {μ : 𝕜}
    (h : Module.finrank 𝕜 (Module.End.eigenspace T μ) ≠ 0) :
    Module.End.HasEigenvalue T μ := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  rw [hbot, finrank_bot] at h
  exact h rfl

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] in
/-- An endomorphism of the \(L\)-site coefficient space that is symmetric for the
\(\ell^2\) pairing, idempotent, and has kernel equal to `groundSpace A L` is the
canonical parent interaction `parentInteraction A L`. -/
theorem parentInteraction_eq_of_symm_idem_ker {A : MPTensor α (Fin D)} {L : ℕ}
    {Q : NSiteSpace α L →ₗ[ℂ] NSiteSpace α L}
    (hsymm : ∀ f g, ∑ σ, conj (f σ) * Q g σ = ∑ σ, conj (Q f σ) * g σ)
    (hidem : ∀ v, Q (Q v) = Q v)
    (hker : ∀ v, v ∈ groundSpace A L ↔ Q v = 0) :
    Q = parentInteraction A L := by
  set e := WithLp.linearEquiv 2 ℂ (NSiteSpace α L)
  set G := (groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  have hkerG : ∀ u, u ∈ G ↔ Q (e u) = 0 := fun u => by
    rw [mem_map_groundSpace_iff, hker]
  have hperp : ∀ v, e.symm (Q v) ∈ Gᗮ := fun v => by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h := hsymm (e u) v
    rw [(hkerG u).1 hu] at h
    rw [← e.symm_apply_apply u, inner_withLpLinearEquiv_symm, h]
    simp
  have hin : ∀ v, e.symm v - e.symm (Q v) ∈ G := fun v => by
    rw [hkerG, ← map_sub, e.apply_symm_apply, map_sub, hidem v, sub_self]
  refine LinearMap.ext fun v => ?_
  change Q v = e (Gᗮ.starProjection (e.symm v))
  rw [Submodule.eq_starProjection_of_mem_orthogonal (hperp v)
    (Submodule.le_orthogonal_orthogonal G (hin v)), e.apply_symm_apply]

/-- If \(K\) is a Hermitian involution whose fixed vectors form the local ground space,
then the canonical parent interaction is \(\tfrac12(1-K)\). -/
theorem parentInteraction_eq_of_isHermitian_involution {A : MPTensor α (Fin D)} {L : ℕ}
    {K : NSiteSpace α L →ₗ[ℂ] NSiteSpace α L}
    (hK : (LinearMap.toMatrix' K).IsHermitian) (hsq : K ∘ₗ K = LinearMap.id)
    (hgs : groundSpace A L = Module.End.eigenspace K 1) :
    parentInteraction A L = (1 / 2 : ℂ) • (LinearMap.id - K) := by
  have hQ : (LinearMap.toMatrix' ((1 / 2 : ℂ) • (LinearMap.id - K))).IsHermitian := by
    rw [map_smul, map_sub, LinearMap.toMatrix'_id]
    exact (Matrix.isHermitian_one.sub hK).smul (by simp [IsSelfAdjoint])
  refine (parentInteraction_eq_of_symm_idem_ker (fun f g => ?_) (fun v => ?_)
    fun v => ?_).symm
  · have h : star f ⬝ᵥ (LinearMap.toMatrix' ((1 / 2 : ℂ) • (LinearMap.id - K)) *ᵥ g) =
        star (LinearMap.toMatrix' ((1 / 2 : ℂ) • (LinearMap.id - K)) *ᵥ f) ⬝ᵥ g := by
      rw [Matrix.star_mulVec, hQ.eq, Matrix.dotProduct_mulVec]
    rwa [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  · have hv : K (K v) = v := LinearMap.congr_fun hsq v
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      map_sub, hv]
    module
  · rw [hgs, Module.End.mem_eigenspace_iff, one_smul]
    simp [sub_eq_zero, eq_comm (a := K v)]

/-- If a local term satisfies \(h+1=s\,h_{\mathrm{parent}}\), then on a ring of
\(N\ge L\) sites the translation-invariant Hamiltonians satisfy
\(H+N=s\,H_{\mathrm{parent}}\). -/
theorem hamiltonian_translationInvariant_add_eq_smul_parentHamiltonian
    {A : MPTensor α (Fin D)} {L N : ℕ} [NeZero N] (hLN : L ≤ N)
    {h : Matrix (Fin L → α) (Fin L → α) ℂ} {s : ℂ}
    (hloc : h + 1 = s • LinearMap.toMatrix' (parentInteraction A L)) :
    (ManyBody.Interaction.translationInvariant N h).hamiltonian + (N : ℂ) • 1 =
      s • (parentRingInteraction A L N).hamiltonian := by
  have hsum : (ManyBody.Interaction.translationInvariant N (h + 1)).hamiltonian =
      (ManyBody.Interaction.translationInvariant N h).hamiltonian + (N : ℂ) • 1 := by
    simp only [ManyBody.LocalInteraction.hamiltonian,
      ManyBody.Interaction.translationInvariant_term_add,
      ManyBody.Interaction.translationInvariant_term_one hLN, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [← hsum, hloc, ManyBody.Interaction.hamiltonian_translationInvariant_smul]

/-- If \(H+c=s\,H_{\mathrm{parent}}\) with \(s\ne0\), then the ground space of \(H\) at
energy \(-c\) is the zero-energy ground space of the parent Hamiltonian. -/
theorem groundSpace_neg_eq_of_add_eq_smul_parentHamiltonian
    {A : MPTensor α (Fin D)} {L N : ℕ} [NeZero N] {H : Matrix (Fin N → α) (Fin N → α) ℂ}
    {c s : ℝ} (hs : s ≠ 0)
    (h : H + (c : ℂ) • 1 = (s : ℂ) • (parentRingInteraction A L N).hamiltonian) :
    ManyBody.groundSpace H (-c) =
      ManyBody.groundSpace (parentRingInteraction A L N).hamiltonian 0 := by
  rw [← ManyBody.groundSpace_sub_smul_one_self, Complex.ofReal_neg, neg_smul, sub_neg_eq_add, h]
  simpa using ManyBody.groundSpace_smul hs (parentRingInteraction A L N).hamiltonian 0

variable {A : MPTensor α (Fin D)} {L N : ℕ} [NeZero N]
  {H : NSiteSpace α N →ₗ[ℂ] NSiteSpace α N} {c s : ℂ}

/-- If \(H+c=s\,H_{\mathrm{parent}}\) with \(s\ge0\), then \(H+c\), transported to the
\(\ell^2\) space of coefficient vectors, is positive. -/
theorem isPositive_conj_of_add_eq_smul_parentHamiltonian
    (h : H + c • LinearMap.id =
      s • Matrix.toLin' (parentRingInteraction A L N).hamiltonian) (hs : 0 ≤ s) :
    ((WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap ∘ₗ (H + c • LinearMap.id) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).toLinearMap).IsPositive := by
  have h' : (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap ∘ₗ
      (H + c • LinearMap.id) ∘ₗ (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).toLinearMap =
      s • ((WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap ∘ₗ
        Matrix.toLin' (parentRingInteraction A L N).hamiltonian ∘ₗ
          (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).toLinearMap) := by
    rw [h]
    ext v
    simp
  have hH : (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap ∘ₗ
      Matrix.toLin' (parentRingInteraction A L N).hamiltonian ∘ₗ
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).toLinearMap =
      Matrix.toEuclideanLin (parentRingInteraction A L N).hamiltonian :=
    rfl
  rw [h', hH]
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentRingInteraction A L N)).smul_of_nonneg hs

/-- If \(H+c=s\,H_{\mathrm{parent}}\) with \(s\ge0\), then every eigenvalue \(\mu\) of
\(H\) satisfies \(-c\le\mu\) in the complex order. -/
theorem neg_le_of_hasEigenvalue_of_add_eq_smul_parentHamiltonian
    (h : H + c • LinearMap.id =
      s • Matrix.toLin' (parentRingInteraction A L N).hamiltonian) (hs : 0 ≤ s) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue H μ) : -c ≤ μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hshift : Module.End.HasEigenvalue (H + c • LinearMap.id) (μ + c) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.2 (by
      simp [Module.End.mem_eigenspace_iff.1 hv.1, add_smul]), hv.2⟩
  have := nonneg_of_hasEigenvalue_of_isPositive_conj
    (isPositive_conj_of_add_eq_smul_parentHamiltonian h hs) hshift
  rw [← sub_nonneg, sub_neg_eq_add]
  exact this

/-- If \(H+c=s\,H_{\mathrm{parent}}\) with \(s\ne0\), then the eigenspace of \(H\) for
\(-c\) is the kernel of the parent Hamiltonian. -/
theorem eigenspace_neg_eq_ker_of_add_eq_smul_parentHamiltonian
    (h : H + c • LinearMap.id =
      s • Matrix.toLin' (parentRingInteraction A L N).hamiltonian) (hs : s ≠ 0) :
    Module.End.eigenspace H (-c) =
      LinearMap.ker (Matrix.toLin' (parentRingInteraction A L N).hamiltonian) := by
  ext v
  have hv := LinearMap.congr_fun h v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, ← smul_eq_zero_iff_right hs, ← hv,
    neg_smul, ← sub_eq_zero, sub_neg_eq_add]

end MPSTensor
