/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSHamiltonian
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Hopping
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Quadratic
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates

/-!
# Quadratic form of the one-species PVBS parent

For an open chain each canonical projector is the square of a normalized
linear combination of two Jordan--Wigner annihilators. The entire spin
Hamiltonian is the second quantization of a bidiagonal Gram matrix.

This is a project derivation from the local terms of Bachmann and
Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8).
-/

@[expose] public section

noncomputable section

open Matrix ManyBody.Fermion

namespace MPSTensor

/-- The `(N - 1) × N` bidiagonal factor matrix `B_q` with entries
`(B_q)_{i, j} = (1 + ‖q‖²)^{-1/2} (δ_{j, i+1} - q δ_{j, i})`, whose product `B_qᴴ * B_q` is the
one-particle restriction of the canonical open-chain PVBS parent Hamiltonian. -/
noncomputable def pvbsOpenOneParticleFactor (q : ℂ) (N : ℕ) : Matrix (Fin (N - 1)) (Fin N) ℂ :=
  Matrix.of fun i j =>
    ((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹ *
      ((if j.val = i.val + 1 then (1 : ℂ) else 0) - if j.val = i.val then q else 0)

/-- Explicit occupation/hopping action of a single nearest-neighbour bond term of the canonical
open-chain PVBS parent Hamiltonian at an arbitrary complex parameter `q : ℂ`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(7). -/
theorem toEuclideanLin_parentChainInteraction_term_pvbs_apply (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin (N + 1 - 2)) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin ((parentChainInteraction (pvbsTensor q) 2 N).term i) v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ ⟨i.val, by omega⟩).val + (σ ⟨i.val + 1, by omega⟩).val) * v σ -
        (if σ ⟨i.val, by omega⟩ = σ ⟨i.val + 1, by omega⟩ then 0
          else (if σ ⟨i.val, by omega⟩ = 0 then q else star q) *
            v (σ ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  let : NeZero N := ⟨by omega⟩
  rw [ManyBody.Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
    toEuclideanLin_parentRingInteraction_term_pvbs_apply q hN,
    show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
      Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]

section Bond

variable {V : Type*} [Fintype V]

/-- A normalized oriented difference of two site amplitudes. -/
def pvbsBondRow [DecidableEq V] (q : ℂ) (a b : V) (j : V) : ℂ :=
  ((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹ *
    ((if j = b then (1 : ℂ) else 0) - if j = a then q else 0)

/-- Spin representation of the nearest-neighbour PVBS projector. -/
def pvbsSpinBond [DecidableEq V] (q : ℂ) (a b : V) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (1 + (‖q‖ : ℂ) ^ 2)⁻¹ •
    (((‖q‖ : ℂ) ^ 2) • ((spinLower a)ᴴ * spinLower a) + (spinLower b)ᴴ * spinLower b -
      (q • ((spinLower b)ᴴ * spinLower a) + star q • ((spinLower a)ᴴ * spinLower b)))

/-- The spin bond acts by the normalized occupation and hopping formula. -/
theorem pvbsSpinBond_mulVec [DecidableEq V] (q : ℂ) {a b : V} (hab : a ≠ b)
    (x : (V → Fin 2) → ℂ) (σ : V → Fin 2) :
    (pvbsSpinBond q a b *ᵥ x) σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ a).val + (σ b).val) * x σ -
        (if σ a = σ b then 0 else (if σ a = 0 then q else star q) *
          x (σ ∘ Equiv.swap a b))) / (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pvbsSpinBond, smul_mulVec, add_mulVec, sub_mulVec, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, spinNumber_mulVec, spinHop_mulVec hab, spinHop_mulVec hab.symm,
    Equiv.swap_comm b a, Complex.ofReal_pow, div_eq_inv_mul]
  generalize σ a = s
  generalize σ b = t
  fin_cases s <;> fin_cases t <;> simp [add_mul]

variable [LinearOrder V]

/-- Factorization of an oriented bond into annihilation and creation.
The two number terms have no Jordan--Wigner string. -/
theorem pvbsBondRow_square (q : ℂ) (a b : V) :
    (destroy (pvbsBondRow q a b))ᴴ * destroy (pvbsBondRow q a b) =
      (1 + (‖q‖ : ℂ) ^ 2)⁻¹ •
        (((‖q‖ : ℂ) ^ 2) • ((spinLower a)ᴴ * spinLower a) + (spinLower b)ᴴ * spinLower b -
          (q • ((annihilation b)ᴴ * annihilation a) +
            star q • ((annihilation a)ᴴ * annihilation b))) := by
  let s := ((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹
  have hs : star s * s = (1 + (‖q‖ : ℂ) ^ 2)⁻¹ := by
    unfold s
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have h : destroy (pvbsBondRow q a b) = s • (annihilation b - q • annihilation a) := by
    simp [destroy, pvbsBondRow, mul_smul, ← Finset.smul_sum, sub_smul,
      Finset.sum_sub_distrib, ite_smul, s]
  rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
  congr 1
  rw [conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_star_eq_norm_sq, number_eq_spinNumber, number_eq_spinNumber]
  abel

/-- On consecutive sites a spin projector is exactly the fermionic square. -/
theorem pvbsBondRow_square_of_covBy (q : ℂ) {a b : V} (hab : a ⋖ b) :
    (destroy (pvbsBondRow q a b))ᴴ * destroy (pvbsBondRow q a b) =
      pvbsSpinBond q a b := by
  have h := congrArg Matrix.conjTranspose (hopping_eq_spinHop hab)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
  rw [pvbsBondRow_square, h, hopping_eq_spinHop hab, pvbsSpinBond]

end Bond

/-- Each row of the bidiagonal factor is the difference along one edge. -/
theorem pvbsOpenOneParticleFactor_row (q : ℂ) {n : ℕ} (i : Fin n) :
    (pvbsOpenOneParticleFactor q (n + 1)).row i = pvbsBondRow q i.castSucc i.succ := by
  funext j
  simp [pvbsOpenOneParticleFactor, pvbsBondRow, Fin.ext_iff]

/-- **Full open-chain quadratic representation.** This identity holds on
all particle sectors, including the vacuum and the completely filled state. -/
theorem hamiltonian_parentChainInteraction_pvbs_eq_quadratic (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian =
      quadratic ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N) := by
  obtain _ | n := N
  · omega
  rw [ManyBody.LocalInteraction.hamiltonian, quadratic_gram]
  refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
  have hab : i.castSucc ⋖ i.succ := Fin.covBy_iff.mpr ⟨by simp, by intro j; simp⟩
  rw [pvbsOpenOneParticleFactor_row, pvbsBondRow_square_of_covBy q hab]
  apply Matrix.mulVec_injective
  funext x σ
  rw [pvbsSpinBond_mulVec q hab.ne]
  exact toEuclideanLin_parentChainInteraction_term_pvbs_apply q hN i (WithLp.toLp 2 x) σ

end MPSTensor
