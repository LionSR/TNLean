/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Interaction.FiniteVolumeConstraintPropagation
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.QuadraticSeparation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCutRank
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic

/-!
# Local constraints and periodic ground-state degeneracy at finite size

Suppose a nonzero weighted sum of inequivalent periodic blocks of total bond
dimension at most `D` is killed by a sum of translates of a positive local term.
For each block whose period divides the ring length, every boundary can be
represented by a matrix of the opposite cyclic degree. On a complement of at
least `D(D-1)+1` sites these matrices can be isolated, so the local term kills the
entire local MPS space of every contributing block. Both estimates also
hold with the period-sensitive sum of individual thresholds and connectors.

On every compatible ring of at least `D(D-1)+1` sites containing the interaction,
one obtains linearly independent zero-energy states, one for each sector of
each block. Thus uniqueness already at the original length forces a single
period-one block. This is a project extension of the local propagation argument
in SPWC10, arXiv:0909.5347, lines 858--880, and PGVWC07, arXiv:quant-ph/0608197,
Theorem 11, lines 1407--1422.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D L N r : ℕ} {dim period : Fin r → ℕ}

/-- A positive interaction killing a weighted periodic sum kills the local
ground space of each contributing block. The complement is long enough for
the cyclic spans, with no condition on its residue class. -/
theorem map_groundSpace_le_ker_of_periodic_sum [DecidableEq α] [NeZero N]
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ)
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hdvd : ∀ j, period j ∣ N)
    (hsep : BlocksNotGaugePhaseEquiv A) (hc : ∀ j, c j ≠ 0)
    (h : Matrix (Fin L → α) (Fin L → α) ℂ) (hh : h.PosSemidef)
    (hN : L + periodicTupleSpanBound dim period ≤ N)
    (hzero : Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian
      (∑ j, c j • mpvState (A j) N) = 0) :
    ∀ j, ((groundSpace (A j) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin h) := by
  have hLN : L ≤ N := by omega
  have hS : periodicTupleSpanBound dim period ≤ N - L := by omega
  intro j ψ hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  obtain ⟨X, hX, rfl⟩ := exists_boundary_mem_span_wordTuple_of_isPeriodic
    A hper hsep hS j (by rw [Nat.add_sub_of_le hLN]; exact hdvd j) φ hφ
  exact boundary_eq_zero_of_mem_span_wordTuple A c hc h hh hLN hzero j X hX

/-- Closing a periodic chain in a specified cyclic sector satisfies all the
parent constraints. Moving the cut by `i` sites moves the sector by `i`. -/
theorem PeriodicCyclicSpanData.groundSpaceMap_proj_mem_chainGroundSpace
    {m q : ℕ} [NeZero m] {A : MPTensor α (Fin D)}
    (C : PeriodicCyclicSpanData A m q) (u : ZMod m) (hLN : L ≤ N) :
    groundSpaceMap A N (C.Q u) ∈ chainGroundSpace A L N := by
  rw [chainGroundSpace, ite_eq_left hLN]
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  intro i σ
  exact groundSpaceMap_window_mem_groundSpace_of_intertwining A (C.Q u) (C.Q (u + i.val))
    L N hLN i σ fun w hw ↦ by
      simpa [hw] using evalWord_mem_cyclicMatrixSubspace A C.Q C.shift w u

/-- Distinct sector vectors of inequivalent periodic tensors are linearly
independent at every compatible length from the quadratic threshold onwards. -/
theorem linearIndependent_periodic_sector_vectors [∀ j, NeZero (period j)]
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hdvd : ∀ j, period j ∣ N)
    (hsep : BlocksNotGaugePhaseEquiv A)
    {length : Fin r → ℕ} (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (length j))
    (hN : periodicTupleSpanBound dim period ≤ N) :
    LinearIndependent ℂ (fun a : Σ j, ZMod (period j) ↦
      WithLp.toLp 2 (groundSpaceMap (A a.1) N ((C a.1).Q a.2))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rintro ⟨j, u⟩
  let φ : ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₗ[ℂ] ℂ :=
    ∑ a : Σ k, ZMod (period k), c a • (Matrix.traceLinearMap (Fin (dim a.1)) ℂ ℂ ∘ₗ
      LinearMap.mulRight ℂ ((C a.1).Q a.2) ∘ₗ LinearMap.proj a.1)
  have hφ : Submodule.span ℂ (Set.range (wordTuple A N)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    have h := congrArg (fun ψ : MPVSpace α N ↦ ψ σ) hc
    simpa [φ, wordTuple, groundSpaceMap_apply, LinearMap.mem_ker, WithLp.ofLp_sum] using h
  have hmem : Pi.single j ((C j).Q u) ∈ Submodule.span ℂ (Set.range (wordTuple A N)) := by
    apply single_mem_span_wordTuple_of_isPeriodic A hper hsep hN j
    have hw : Kraus.wordSpan (A j) N = cyclicMatrixSubspace (C j).Q N :=
      ((C j).sharpen (Nat.pos_of_ne_zero (hper j).bondDim_ne_zero)).wordSpan_eq _
        ((cyclicWordSpanBound_le_tuple j).trans hN)
    rw [hw]
    intro v
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdvd j), add_zero]
    by_cases huv : u = v
    · rw [huv]
    · rw [(C j).ortho _ _ (Ne.symm huv), (C j).ortho _ _ huv]
  have ht : φ (Pi.single j ((C j).Q u)) = 0 := hφ hmem
  simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.mulRight_apply, Matrix.traceLinearMap_apply,
    smul_eq_mul] at ht
  rw [Finset.sum_eq_single (Sigma.mk j u)] at ht
  · have htr : ((C j).Q u).trace ≠ 0 := by
      intro hz
      apply (C j).ne_zero u
      apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
      rwa [((C j).proj u).1.eq, ((C j).proj u).2]
    rw [Pi.single_eq_same, ((C j).proj u).2] at ht
    exact (mul_eq_zero.mp ht).resolve_right htr
  · rintro ⟨k, v⟩ _ hne
    by_cases hkj : k = j
    · subst k
      have huv : u ≠ v := fun h ↦ hne (by rw [h])
      simp [((C j).ortho _ _ huv)]
    · simp [Pi.single_eq_of_ne hkj]
  · simp

/-- Each cyclic sector supplies an independent ground vector of the same
local interaction on every sufficiently long compatible ring. The interaction
need only annihilate the local MPS spaces. -/
theorem sum_period_le_finrank_ker_of_local_inclusions [DecidableEq α] [NeZero N]
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hdvd : ∀ j, period j ∣ N)
    (hsep : BlocksNotGaugePhaseEquiv A)
    (h : Matrix (Fin L → α) (Fin L → α) ℂ)
    (hker : ∀ j, ((groundSpace (A j) L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      LinearMap.ker (Matrix.toEuclideanLin h))
    (hLN : L ≤ N) (hN : periodicTupleSpanBound dim period ≤ N) :
    ∑ j, period j ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant N h).hamiltonian)) := by
  classical
  have : ∀ j, NeZero (period j) := fun j ↦ ⟨(hper j).period_pos.ne'⟩
  let C := fun j ↦ Classical.choice (hper j).exists_cyclicSpanData.2
  let V := fun a : Σ j, ZMod (period j) ↦
    WithLp.toLp 2 (groundSpaceMap (A a.1) N ((C a.1).Q a.2))
  have hli : LinearIndependent ℂ V :=
    linearIndependent_periodic_sector_vectors A hper hdvd hsep C hN
  have hle : Submodule.span ℂ (Set.range V) ≤ LinearMap.ker (Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant N h).hamiltonian) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨j, u⟩, rfl⟩
    exact toEuclideanLin_hamiltonian_translationInvariant_eq_zero_of_mem_chainGroundSpace
      (A j) h (hker j) hLN ((C j).groundSpaceMap_proj_mem_chainGroundSpace u hLN)
  have hrank := Submodule.finrank_mono hle
  simpa only [finrank_span_eq_card hli, Fintype.card_sigma, ZMod.card] using hrank

end MPSTensor
