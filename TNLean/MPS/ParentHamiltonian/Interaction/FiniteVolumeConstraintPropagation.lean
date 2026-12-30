/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
import TNLean.MPS.ParentHamiltonian.Interaction.PeriodicInteractionSections
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.ParentHamiltonian.Interaction.ArbitraryInteractionBlockDegeneracy
import QICLean.ManyBody.Hamiltonian.FrustrationFree

/-!
# A finite-ring constraint determines the local MPS kernel

Complementary word spanning turns a zero-energy equation on one nonempty
ring into annihilation of the entire active boundary space. The same local
interaction therefore annihilates the periodic vector on every other ring
at least as long as the interaction range. No complementary span on the
new ring is required.

Source: SPWC10, arXiv:0909.5347, Theorem 5 proof, lines 869–880 of
`Papers/0909.5347/main.tex`; PGVWC07, Theorem 11, `2blocks.1`, proof
lines 1418–1422 of `Papers/quant-ph_0608197/MPSarchive.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D r N L : ℕ} {dim : Fin r → ℕ}

/-- A periodic Hamiltonian equation for a positive local term annihilates
each boundary that can be isolated in the complementary word span. -/
theorem boundary_eq_zero_of_mem_span_wordTuple
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ)
    (hc : ∀ j, c j ≠ 0)
    (h : Matrix (Fin L → α) (Fin L → α) ℂ) (hh : h.PosSemidef)
    [NeZero N] (hLN : L ≤ N)
    (hzero : Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
      (∑ j, c j • mpvState (A j) N) = 0)
    (j : Fin r) (X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : Pi.single j X ∈ Submodule.span ℂ (Set.range (wordTuple A (N - L)))) :
      Matrix.toEuclideanLin h ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm
        (groundSpaceMap (A j) L X)) = 0 := by
  have hpos (i : Fin N) :
      ((ManyBody.Interaction.translationInvariant N h).term i).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (ManyBody.Interaction.translationInvariant_term_nonneg
      (Matrix.nonneg_iff_posSemidef.mpr hh) i)
  rw [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] at hzero
  have hterm : Matrix.toEuclideanLin
      ((ManyBody.Interaction.translationInvariant N h).term ⟨0, NeZero.pos N⟩)
        (∑ j, c j • mpvState (A j) N) = 0 := by
    rw [Matrix.toLpLin_apply, WithLp.toLp_eq_zero]
    exact (ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff hpos).mp hzero ⟨0, NeZero.pos N⟩
  exact (smul_eq_zero.mp (weighted_boundary_eq_zero_of_mem_span_wordTuple A c h hLN _
    hterm j X hX)).resolve_left (hc j)

/-- One periodic Hamiltonian equation for the translates on the ring of a positive semidefinite
local matrix implies annihilation of every boundary vector of every block, once its
complementary word tuples span. Source: SPWC10, Theorem 5 proof, lines 869–880; PGVWC07,
Theorem 11 proof, lines 1418–1422. -/
theorem boundary_eq_zero_of_toEuclideanLin_hamiltonian_translationInvariant_eq_zero
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ)
    (hc : ∀ j, c j ≠ 0)
    (h : Matrix (Fin L → α) (Fin L → α) ℂ) (hh : h.PosSemidef)
    [NeZero N] (hLN : L ≤ N) (hSpan : WordTupleSpanTop A (N - L))
    (hzero : Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
      (∑ j, c j • mpvState (A j) N) = 0) :
    ∀ j (X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ),
      Matrix.toEuclideanLin h ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm
        (groundSpaceMap (A j) L X)) = 0 := by
  exact fun j X ↦ boundary_eq_zero_of_mem_span_wordTuple A c hc h hh hLN hzero j X
    (hSpan.ge Submodule.mem_top)

/-- The finite-ring hypothesis puts each entire local MPS space in the kernel of the arbitrary
positive semidefinite local matrix. Source: SPWC10, Theorem 5 proof, lines 869–880. -/
theorem map_groundSpace_le_ker_of_toEuclideanLin_hamiltonian_translationInvariant_eq_zero
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ)
    (hc : ∀ j, c j ≠ 0)
    (h : Matrix (Fin L → α) (Fin L → α) ℂ) (hh : h.PosSemidef)
    [NeZero N] (hLN : L ≤ N) (hSpan : WordTupleSpanTop A (N - L))
    (hzero : Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
      (∑ j, c j • mpvState (A j) N) = 0) :
    ∀ j, ((groundSpace (A j) L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) ≤ LinearMap.ker (Matrix.toEuclideanLin h) := by
  have hboundaries :=
    boundary_eq_zero_of_toEuclideanLin_hamiltonian_translationInvariant_eq_zero
      A c hc h hh hLN hSpan hzero
  intro j ψ hψ
  obtain ⟨X, hX⟩ := (mem_map_groundSpace_iff (A j) L ψ).mp hψ
  have heq : (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm
      (groundSpaceMap (A j) L X) = ψ := by
    rw [hX, LinearEquiv.symm_apply_apply]
  rw [LinearMap.mem_ker, ← heq]
  exact hboundaries j X

/-- Every state satisfying the local MPS constraints is killed by every translate
of an operator annihilating that local space. No positivity is needed in this direction. -/
theorem toEuclideanLin_translationInvariant_term_eq_zero_of_mem_chainGroundSpace
    (A : MPTensor α (Fin D)) (h : Matrix (Fin L → α) (Fin L → α) ℂ)
    (hker : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin h))
    {M : ℕ} [NeZero M] (hLM : L ≤ M) {ψ : NSiteSpace α M} (hψ : ψ ∈ chainGroundSpace A L M)
    (i : Fin M) :
    Matrix.toEuclideanLin ((ManyBody.Interaction.translationInvariant M h).term i)
      (WithLp.toLp 2 ψ) = 0 := by
  rw [chainGroundSpace, ite_eq_left hLM] at hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  rw [toEuclideanLin_translationInvariant_term_eq_zero_iff_sections hLM]
  exact fun τ ↦ hker ⟨_, hψ i τ, rfl⟩

/-- The entire periodic parent ground space is contained in the kernel of any
interaction whose local kernel contains the local MPS space. -/
theorem toEuclideanLin_hamiltonian_translationInvariant_eq_zero_of_mem_chainGroundSpace
    (A : MPTensor α (Fin D)) (h : Matrix (Fin L → α) (Fin L → α) ℂ)
    (hker : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin h))
    {M : ℕ} [NeZero M] (hLM : L ≤ M) {ψ : NSiteSpace α M} (hψ : ψ ∈ chainGroundSpace A L M) :
    Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant M h).hamiltonian
      (WithLp.toLp 2 ψ) = 0 := by
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦
    toEuclideanLin_translationInvariant_term_eq_zero_of_mem_chainGroundSpace A h hker hLM hψ i

/-- If a local matrix annihilates the active MPS space, each of its translates on the ring
annihilates the actual periodic vector at every permitted volume. Source: SPWC10, Theorem 5
proof, lines 877–880. -/
theorem toEuclideanLin_translationInvariant_term_mpvState_eq_zero_of_map_groundSpace_le_ker
    (A : MPTensor α (Fin D)) (h : Matrix (Fin L → α) (Fin L → α) ℂ)
    (hker : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin h))
    {M : ℕ} [NeZero M] (hLM : L ≤ M) (i : Fin M) :
    Matrix.toEuclideanLin ((ManyBody.Interaction.translationInvariant M h).term i)
      (mpvState A M) = 0 := by
  exact toEuclideanLin_translationInvariant_term_eq_zero_of_mem_chainGroundSpace
    A h hker hLM (mpv_mem_chainGroundSpace A L M hLM) i

/-- The local-kernel inclusion implies zero energy of the Hamiltonian of the translates on every
larger ring. Source: SPWC10, Theorem 5 proof, lines 877–880. -/
theorem toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_of_map_groundSpace_le_ker
    (A : MPTensor α (Fin D)) (h : Matrix (Fin L → α) (Fin L → α) ℂ)
    (hker : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin h))
    {M : ℕ} [NeZero M] (hLM : L ≤ M) :
    Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant M h).hamiltonian
      (mpvState A M) = 0 := by
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ =>
    toEuclideanLin_translationInvariant_term_mpvState_eq_zero_of_map_groundSpace_le_ker
      A h hker hLM i

/-- A complementary span identifies the whole open-chain local space
inside the kernel from one positive finite-ring equation. -/
theorem map_groundSpace_le_ker_of_isNBlkInjective
    (A : MPTensor α (Fin D)) (h : Matrix (Fin L → α) (Fin L → α) ℂ) (hh : h.PosSemidef)
    [NeZero N] (hLN : L ≤ N) (hInj : Kraus.IsNBlkInjective A (N - L))
    (hzero : Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
      (mpvState A N) = 0) :
    ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin h) := by
  let blocks : Fin 1 → MPTensor α (Fin D) := fun _ => A
  have hSpan : WordTupleSpanTop blocks (N - L) :=
    wordTupleSpanTop_const_of_isNBlkInjective hInj
  have hsum : (∑ j : Fin 1, (1 : ℂ) • mpvState (blocks j) N) = mpvState A N := by
    simp only [Fin.sum_univ_one, one_smul, blocks]
  have hker := map_groundSpace_le_ker_of_toEuclideanLin_hamiltonian_translationInvariant_eq_zero
    blocks (fun _ => 1) (fun _ => one_ne_zero) h hh hLN hSpan (by rwa [hsum])
  exact hker 0

/-- A single finite-ring equation for the translates of a positive semidefinite local matrix and
complementary block injectivity imply zero energy for the same actual tensor on every ring of
permitted length. This is the finite-to-all-volumes implication in SPWC10, Theorem 5 proof,
lines 869–880, without an assumed local-kernel inclusion. -/
theorem toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_all_volumes
    (A : MPTensor α (Fin D)) (h : Matrix (Fin L → α) (Fin L → α) ℂ) (hh : h.PosSemidef)
    [NeZero N] (hLN : L ≤ N) (hInj : Kraus.IsNBlkInjective A (N - L))
    (hzero : Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
      (mpvState A N) = 0) :
    ∀ M [NeZero M], L ≤ M → Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant M h).hamiltonian (mpvState A M) = 0 := by
  have hker := map_groundSpace_le_ker_of_isNBlkInjective A h hh hLN hInj hzero
  intro M _ hLM
  exact toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_of_map_groundSpace_le_ker
    A h hker hLM

end MPSTensor
