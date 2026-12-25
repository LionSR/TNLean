/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Deformation.BlockIsometricDeformationSymmetry
import TNLean.MPS.ParentHamiltonian.Interaction.ArbitraryInteractionBlockDegeneracy
import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Matrix product states do not break a connected symmetry

A symmetry of a matrix product state with several normal blocks permutes the blocks. If the
symmetry group is connected and acts continuously, the permutation is trivial: the lines spanned
by the block vectors are finitely many, and a continuous family of vectors on these lines stays on
one of them.

## Main results

* `eq_of_continuous_of_mem_lines`: a continuous nonzero vector which takes values in finitely many
  independent lines stays on one line.
* `MPSTensor.exists_unitary_rotatePhysical_of_continuous`: every block is invariant under a
  connected symmetry group.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 2292–2300.
-/

public section

open MPTensor
open scoped Matrix

/-- A continuous vector on a connected space whose values are nonzero multiples of finitely many
linearly independent vectors is always a multiple of the same one. -/
theorem eq_of_continuous_of_mem_lines {X E ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite ι] {v : ι → E}
    (hv : LinearIndependent ℂ v) {F : X → E} (hF : Continuous F) (f : X → ι)
    (h : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ F x = c • v (f x)) (x y : X) : f x = f y := by
  have hmem (x : X) (j : ι) : F x ∈ Submodule.span ℂ {v j} ↔ f x = j := by
    obtain ⟨c, hc, hx⟩ := h x
    rw [hx, Submodule.smul_mem_iff _ hc]
    refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ Submodule.mem_span_singleton_self _⟩
    by_contra hne
    exact hv.notMem_span_image (s := {j}) (by simpa using hne) (by simpa using hj)
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hcont : Continuous f := continuous_iff_isClosed.mpr fun s _ ↦ by
    have : f ⁻¹' s = ⋃ j ∈ s, F ⁻¹' (Submodule.span ℂ {v j} : Set E) := by
      ext x
      simp [hmem]
    rw [this]
    exact s.toFinite.isClosed_biUnion fun j _ ↦
      (Submodule.isClosed_of_finiteDimensional _).preimage hF
  exact hcont.isConst_of_preconnectedSpace x y

namespace MPSTensor

variable {d r : ℕ} {dim : Fin r → ℕ}

/-- **Matrix product states do not break a connected symmetry.** Let the state of several normal
blocks be invariant up to a phase under a continuous unitary representation of a connected group.
Then the group does not permute the blocks: each one is invariant, with a unitary action on its
virtual space. Source: arXiv:1010.3732, lines 2292–2300, in the standard form of lines 325–352. -/
theorem exists_unitary_rotatePhysical_of_continuous {G : Type*} [Monoid G] [TopologicalSpace G]
    [PreconnectedSpace G] [∀ k, NeZero (dim k)] (A : (k : Fin r) → MPSTensor d (dim k))
    (hA : WordTupleSpanTop A 1) (hTP : ∀ k, ∑ i, (A k i)ᴴ * A k i = 1)
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (hcont : Continuous U)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSymm : IsOnSiteSymmetricUpToPhase (toTensorFromBlocks (fun _ : Fin r => (1 : ℂ)) A) U)
    (g : G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ V : ∀ k, Matrix (Fin (dim k)) (Fin (dim k)) ℂ,
      (∀ k, V k ∈ Matrix.unitaryGroup (Fin (dim k)) ℂ) ∧
      ∀ k i, rotatePhysical (U g) (A k) i = c • (V k * A k i * (V k)ᴴ) := by
  choose c hc σ hdim V hV h using
    exists_perm_unitary_rotatePhysical_of_isOnSiteSymmetricUpToPhase A hA hTP U hU hSymm
  -- The rotated block `σ g k` has the vector of the block `k`, up to a scalar.
  have hvec (g : G) (k : Fin r) :
      mpvState (rotatePhysical (U g) (A (σ g k))) 1 = c g • mpvState (A k) 1 := by
    ext s
    have h' := congrArg Matrix.trace (h g k (s 0))
    rw [Matrix.trace_smul, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp (hV g k), Matrix.one_mul] at h'
    have hre : (Matrix.reindex (finCongr (hdim g k)) (finCongr (hdim g k))
        (rotatePhysical (U g) (A (σ g k)) (s 0))).trace =
          (rotatePhysical (U g) (A (σ g k)) (s 0)).trace :=
      Matrix.trace_submatrix_equiv _ _
    simpa [mpvState_apply, coeff_eq, List.ofFn_succ] using hre.symm.trans h'
  have hc0 (g : G) : c g ≠ 0 := fun h0 ↦ by simpa [h0] using hc g
  have hli := linearIndependent_mpvState_of_wordTupleSpanTop A hA
  have hσ (k : Fin r) : (σ g).symm k = (σ 1).symm k := by
    refine eq_of_continuous_of_mem_lines hli
      (F := fun g ↦ mpvState (rotatePhysical (U g) (A k)) 1) ?_ (fun g ↦ (σ g).symm k)
      (fun g ↦ ⟨c g, hc0 g, by
        have h' := hvec g ((σ g).symm k)
        rwa [Equiv.apply_symm_apply] at h'⟩) g 1
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
    simp only [mpv_rotatePhysical]
    fun_prop
  have hσ1 (k : Fin r) : σ 1 k = k := by
    have h1 := hvec 1 k
    have hrot : rotatePhysical (U 1) (A (σ 1 k)) = A (σ 1 k) := by
      funext i
      simp [rotatePhysical, Matrix.one_apply]
    rw [hrot] at h1
    by_contra hne
    exact hli.notMem_span_image (s := {k}) (x := σ 1 k) (by simpa using hne)
      (by simpa [h1] using Submodule.smul_mem _ (c 1) (Submodule.mem_span_singleton_self _))
  have hσg (k : Fin r) : σ g k = k := by
    have h1 := hσ (σ g k)
    rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply, hσ1] at h1
    exact h1.symm
  refine ⟨c g, hc g, V g, hV g, fun k i ↦ ?_⟩
  rw [← h g k i]
  have hcast (j : Fin r) (hj : j = k) (hd : dim j = dim k) : rotatePhysical (U g) (A k) i =
      Matrix.reindex (finCongr hd) (finCongr hd) (rotatePhysical (U g) (A j) i) := by
    subst hj
    rfl
  exact hcast _ (hσg k) _

end MPSTensor
