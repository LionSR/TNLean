/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Swap.Chain
public import QICLean.ManyBody.Sites.Relabel
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Exchange Hamiltonians on identical sites

For a Hamiltonian acting by a sum of antisymmetric two-site projections
the scalar gap bound transfers to the entire spin Hilbert space. We use
the convention `(1 - swap) / 2` for each bond. Both the open and periodic
estimates identify the full ground space. The local dimension is arbitrary.
-/

@[expose] public section

noncomputable section

open Equiv Matrix ZMod
open scoped BigOperators InnerProductSpace ComplexOrder

namespace ManyBody.Swap

variable {V : Type*} [Fintype V] [DecidableEq V] (α : Type*) [Fintype α]

/-- The unitary representation permuting the sites of a spin system. -/
def spin (V : Type*) [Fintype V] [DecidableEq V] :
    Perm V →* EuclideanSpace ℂ (V → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V → α) where
  toFun π := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr π (Equiv.refl α))
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

variable {α}

theorem spin_apply (π : Perm V) (x : EuclideanSpace ℂ (V → α)) (σ : V → α) :
    spin α V π x σ = x (σ ∘ π) := rfl

/-- The spin action agrees with the standard site-permutation matrix. -/
theorem toEuclideanLin_sitePermOp [DecidableEq α] (π : Perm V) (x : EuclideanSpace ℂ (V → α)) :
    toEuclideanLin (sitePermOp π) x = spin α V π x := by
  change WithLp.toLp 2 (sitePermOp π *ᵥ x.ofLp) = _
  rw [sitePermOp_mulVec]
  rfl

/-- The permutation-invariant spin space is nonzero, even for an empty
set of sites. -/
theorem fixedSpace_spin_ne_bot [Nonempty α] (S : Finset V) :
    fixedSpace (spin α V) S ≠ ⊥ := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let u := WithLp.toLp 2 (fun _ : V → α ↦ (1 : ℂ))
  intro h
  have hu : u ∈ fixedSpace (spin α V) S := fun _ _ _ _ ↦ rfl
  rw [h, Submodule.mem_bot] at hu
  exact one_ne_zero (congrArg (fun x : EuclideanSpace ℂ (V → α) ↦ x (fun _ ↦ a)) hu)

variable [Nonempty α] [DecidableEq α] {δ : ℝ}

/-- Transfer from the swap operator to the usual spectral gap and
zero-energy space for a positive spin Hamiltonian. -/
theorem isGapped_of_half_laplacian {G : List (Edge V)} {H : Matrix (V → α) (V → α) ℂ}
    (hH : H.PosSemidef) (hδ : 0 < δ)
    (he : ∀ x, (2 : ℂ) • toEuclideanLin H x = laplacian (spin α V) G x)
    (h : ∀ x ∈ (fixedSpace (spin α V) Finset.univ)ᗮ,
      2 * δ * ‖x‖ ^ 2 ≤ (⟪x, laplacian (spin α V) G x⟫_ℂ).re) :
    IsGapped H 0 δ ∧ groundSpace H 0 = fixedSpace (spin α V) Finset.univ := by
  have hs : SupportedOn G Finset.univ := fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hu : fixedSpace (spin α V) Finset.univ ≤ groundSpace H 0 := by
    rw [groundSpace_zero]
    intro x hx
    have hz := LinearMap.mem_ker.mp (fixedSpace_le_ker (spin α V) hs hx)
    rw [← he] at hz
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  refine (isGapped_zero_and_groundSpace_eq_iff_re_inner hH hu hδ).mpr
    ⟨fixedSpace_spin_ne_bot _, fun x hx ↦ ?_⟩
  have he' := h x hx
  rw [← he, inner_smul_right, mul_assoc, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul] at he'
  exact le_of_mul_le_mul_left he' zero_lt_two

variable {n : ℕ} {H : Matrix (Fin (n + 1) → α) (Fin (n + 1) → α) ℂ}

/-- Finite periodic spin chain with a projection onto the antisymmetric
subspace on each neighboring pair. The estimate is independent of the spin
alphabet and the kernel is exactly the symmetric space. -/
theorem isGapped_ring (hn : 2 ≤ n + 1) (hH : H.PosSemidef)
    (he : ∀ x σ, toEuclideanLin H x σ =
      (∑ i : Fin (n + 1), (x σ - x (σ ∘ swap i (i + 1)))) / 2) :
    IsGapped H 0 (cycleFourierGap (n + 1)) ∧
    groundSpace H 0 = fixedSpace (spin α (Fin (n + 1))) Finset.univ := by
  refine isGapped_of_half_laplacian hH (cycleFourierGap_pos hn) ?_
    (fun _ hx ↦ ring_re_inner_ge _ hn hx)
  intro x
  rw [laplacian_ring_apply]
  apply PiLp.ext
  intro σ
  simp only [PiLp.smul_apply, smul_eq_mul, he, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.sub_apply, spin_apply]
  ring

/-- The corresponding open-chain estimate, with the Neumann constant. -/
theorem isGapped_path (hH : H.PosSemidef)
    (he : ∀ x σ, toEuclideanLin H x σ =
      (∑ i : Fin n, (x σ - x (σ ∘ swap i.castSucc i.succ))) / 2) :
    IsGapped H 0 (cycleFourierGap (n + 1 + (n + 1))) ∧
    groundSpace H 0 = fixedSpace (spin α (Fin (n + 1))) Finset.univ := by
  refine isGapped_of_half_laplacian hH (cycleFourierGap_pos (by omega)) ?_
    (fun _ hx ↦ path_re_inner_ge _ hx)
  intro x
  rw [laplacian_chain_apply]
  apply PiLp.ext
  intro σ
  simp only [PiLp.smul_apply, smul_eq_mul, he, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.sub_apply, spin_apply, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
    zero_add, one_smul]
  ring

end ManyBody.Swap
