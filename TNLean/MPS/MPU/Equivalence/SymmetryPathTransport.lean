/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Equivalence.Equivalence
import TNLean.MPS.MPU.CanonicalForm.PhysicalAncillaLeftMul
import TNLean.MPS.Tensor.Physical.Blocking

/-!
# Physical left actions on symmetry-preserving MPU paths

An involutive one-site unitary acts continuously on local tensors. If this
action carries one operator symmetry to another, it also carries continuous
paths satisfying the first symmetry to paths satisfying the second.

The strict-equivalence definition compares two tensors after unused bond
directions are adjoined up to a common bond dimension, a resolved local
convention recorded in `docs/paper-gaps/mpu_equivalence_fixed_bond.tex`. The
symmetry correspondence transported here is therefore assumed at every bond
dimension, and the endpoints may have different bond dimensions.

**Scope restriction (no identity ancillas):** The equivalence comparisons
`strictlyEquivalentUnderSymmetry_iff_ketLeftMul` and
`exists_strictlyEquivalentUnderSymmetry_blockOp_iff_ketLeftMul` compare
strict equivalence, before and after common positive blocking, without
adjoining identity ancillas. The source definition of equivalence under a
symmetry also permits identity ancillas (arXiv:1703.09188, Definition
`def:equivalent-symmetry`, lines 1356--1366), and transporting the symmetry
action to the enlarged physical dimension is not determined by the source.
See `docs/paper-gaps/mpu_symmetry_ancilla_transport.tex`.

Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085.
-/

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] {D Da Db : ℕ}

/-- A fixed one-site left action is continuous on local MPO tensors.

Source: arXiv:1703.09188, proof of Lemma `lemma:sym-trafo-swap`, lines 2076--2084. -/
theorem continuous_ketLeftMul (Q : Matrix α α ℂ) :
    Continuous (fun W : MPTensor (α × α) (Fin D) => ketLeftMul W Q) := by
  unfold ketLeftMul
  fun_prop

private theorem ketLeftMul_comp (W : MPTensor (α × α) (Fin D))
    (P Q : Matrix α α ℂ) :
    ketLeftMul (ketLeftMul W P) Q = ketLeftMul W (Q * P) := by
  ext ⟨i, j⟩ a b
  simp only [ketLeftMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- An involutive one-site left action is an involution on local tensors.

Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem ketLeftMul_involutive [DecidableEq α] (Q : Matrix α α ℂ) (hQ : Q * Q = 1) :
    Function.Involutive (fun W : MPTensor (α × α) (Fin D) => ketLeftMul W Q) := by
  intro W
  change ketLeftMul (ketLeftMul W Q) Q = W
  rw [ketLeftMul_comp, hQ]
  ext ⟨i, j⟩ a b
  simp [ketLeftMul, Matrix.one_apply, Matrix.sum_apply,
    apply_ite (fun M : Matrix (Fin D) (Fin D) ℂ ↦ M a b)]

private theorem joinedIn_ketLeftMul [DecidableEq α]
    (S T : FiniteChainOperatorSymmetry α)
    (Q : Matrix α α ℂ) (hQ : Q ∈ Matrix.unitaryGroup α ℂ)
    (hST : ∀ W : MPTensor (α × α) (Fin D),
      IsInvariantUnderSymmetry S W → IsInvariantUnderSymmetry T (ketLeftMul W Q))
    {U V : MPTensor (α × α) (Fin D)}
    (h : JoinedIn {W : MPTensor (α × α) (Fin D) | IsMPU W ∧ IsInvariantUnderSymmetry S W} U V) :
    JoinedIn {W : MPTensor (α × α) (Fin D) | IsMPU W ∧ IsInvariantUnderSymmetry T W}
      (ketLeftMul U Q) (ketLeftMul V Q) := by
  refine (h.map (continuous_ketLeftMul Q).continuousOn).mono ?_
  rintro _ ⟨W, hW, rfl⟩
  exact ⟨hW.1.ketLeftMul hQ, hST W hW.2⟩

/-- An involutive unitary left action identifies the two symmetry-preserving
path relations whenever it identifies their invariant tensors.

Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem joinedIn_isMPU_isInvariantUnderSymmetry_iff_ketLeftMul [DecidableEq α]
    (S T : FiniteChainOperatorSymmetry α)
    (Q : Matrix α α ℂ) (hQ : Q ∈ Matrix.unitaryGroup α ℂ)
    (hQQ : Q * Q = 1)
    (hST : ∀ {E : ℕ} (W : MPTensor (α × α) (Fin E)),
      IsInvariantUnderSymmetry S W ↔ IsInvariantUnderSymmetry T (ketLeftMul W Q))
    (U V : MPTensor (α × α) (Fin D)) :
    JoinedIn {W : MPTensor (α × α) (Fin D) | IsMPU W ∧ IsInvariantUnderSymmetry S W} U V ↔
      JoinedIn {W : MPTensor (α × α) (Fin D) | IsMPU W ∧ IsInvariantUnderSymmetry T W}
        (ketLeftMul U Q) (ketLeftMul V Q) := by
  constructor
  · exact joinedIn_ketLeftMul S T Q hQ (fun W => (hST W).mp)
  · intro h
    have hTS : ∀ W : MPTensor (α × α) (Fin D),
        IsInvariantUnderSymmetry T W → IsInvariantUnderSymmetry S (ketLeftMul W Q) := by
      intro W hW
      apply (hST (ketLeftMul W Q)).mpr
      simpa only [ketLeftMul_involutive Q hQQ W] using hW
    simpa only [ketLeftMul_involutive Q hQQ U, ketLeftMul_involutive Q hQQ V] using
      joinedIn_ketLeftMul T S Q hQ hTS h

/-- The one-site ket action commutes with adjoining unused bond directions:
both sides left-multiply every physical slice by `Q` inside the same bond
block. -/
private theorem ketLeftMul_padBond (U : MPTensor (α × α) (Fin D))
    (Q : Matrix α α ℂ) (D' : ℕ) (h : D ≤ D') :
    ketLeftMul (padBond U D' h) Q = padBond (ketLeftMul U Q) D' h := by
  funext i j
  simp only [ketLeftMul, padBond]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- An involutive one-site unitary identifies strict symmetry-preserving
equivalence for two symmetries whose invariant tensors it identifies at every
bond dimension. Canonical form is preserved at both endpoints; intermediate
tensors need only generate MPUs and satisfy the corresponding symmetry.

Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085. -/
theorem strictlyEquivalentUnderSymmetry_iff_ketLeftMul [DecidableEq α]
    (S T : FiniteChainOperatorSymmetry α)
    (Q : Matrix α α ℂ) (hQ : Q ∈ Matrix.unitaryGroup α ℂ)
    (hQQ : Q * Q = 1)
    (hST : ∀ {E : ℕ} (W : MPTensor (α × α) (Fin E)),
      IsInvariantUnderSymmetry S W ↔ IsInvariantUnderSymmetry T (ketLeftMul W Q))
    (U : MPTensor (α × α) (Fin Da)) (V : MPTensor (α × α) (Fin Db)) :
    StrictlyEquivalentUnderSymmetry S U V (Equiv.refl α) ↔
      StrictlyEquivalentUnderSymmetry T (ketLeftMul U Q) (ketLeftMul V Q) (Equiv.refl α) := by
  unfold StrictlyEquivalentUnderSymmetry
  constructor
  · rintro ⟨hU, hV, D', ha, hb, hpath⟩
    refine ⟨isMPUCanonicalForm_ketLeftMul U hU Q hQ,
      isMPUCanonicalForm_ketLeftMul V hV Q hQ, D', ha, hb, ?_⟩
    change JoinedIn _ (padBond (ketLeftMul U Q) D' ha) (padBond (ketLeftMul V Q) D' hb)
    rw [← ketLeftMul_padBond, ← ketLeftMul_padBond]
    exact (joinedIn_isMPU_isInvariantUnderSymmetry_iff_ketLeftMul S T Q hQ hQQ hST
      (padBond U D' ha) (padBond V D' hb)).mp hpath
  · rintro ⟨hU', hV', D', ha, hb, hpath⟩
    change JoinedIn _ (padBond (ketLeftMul U Q) D' ha) (padBond (ketLeftMul V Q) D' hb) at hpath
    rw [← ketLeftMul_padBond, ← ketLeftMul_padBond] at hpath
    refine ⟨?_, ?_, D', ha, hb, ?_⟩
    · simpa only [ketLeftMul_involutive Q hQQ U] using
        isMPUCanonicalForm_ketLeftMul (ketLeftMul U Q) hU' Q hQ
    · simpa only [ketLeftMul_involutive Q hQQ V] using
        isMPUCanonicalForm_ketLeftMul (ketLeftMul V Q) hV' Q hQ
    · exact (joinedIn_isMPU_isInvariantUnderSymmetry_iff_ketLeftMul S T Q hQ hQQ hST
        (padBond U D' ha) (padBond V D' hb)).mpr hpath

/-- The one-site involution also identifies strict symmetry-preserving
equivalence after some common positive blocking length. The symmetry
correspondence is required on all tensors in each blocked physical space.
No ancilla action is asserted.

Source: arXiv:1703.09188, Lemma `lemma:sym-trafo-swap`, lines 2065--2085,
and Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem exists_strictlyEquivalentUnderSymmetry_blockOp_iff_ketLeftMul [DecidableEq α]
    (S T : FiniteChainOperatorSymmetry α)
    (Q : Matrix α α ℂ) (hQ : Q ∈ Matrix.unitaryGroup α ℂ)
    (hQQ : Q * Q = 1)
    (hST : ∀ k : ℕ, 0 < k → ∀ {E : ℕ} (W : MPTensor ((Fin k → α) × (Fin k → α)) (Fin E)),
      IsInvariantUnderSymmetry (S.block k) W ↔
        IsInvariantUnderSymmetry (T.block k) (ketLeftMul W (MPSTensor.blockKron k Q)))
    (U : MPTensor (α × α) (Fin Da)) (V : MPTensor (α × α) (Fin Db)) :
    (∃ k > 0, StrictlyEquivalentUnderSymmetry (S.block k)
      (U.blockOp k) (V.blockOp k) (Equiv.refl _)) ↔
      (∃ k > 0, StrictlyEquivalentUnderSymmetry (T.block k)
        ((ketLeftMul U Q).blockOp k) ((ketLeftMul V Q).blockOp k) (Equiv.refl _)) := by
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have hQk : MPSTensor.blockKron k Q ∈ Matrix.unitaryGroup (Fin k → α) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact MPSTensor.blockKron_mul_conjTranspose k Q
      (by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ)
  have hQQk : MPSTensor.blockKron k Q * MPSTensor.blockKron k Q = 1 := by
    rw [← MPSTensor.blockKron_mul, hQQ, MPSTensor.blockKron_one]
  simpa only [blockOp_ketLeftMul] using
    strictlyEquivalentUnderSymmetry_iff_ketLeftMul (S.block k) (T.block k)
      (MPSTensor.blockKron k Q) hQk hQQk (hST k hk) (U.blockOp k) (V.blockOp k)

end MPOTensor
