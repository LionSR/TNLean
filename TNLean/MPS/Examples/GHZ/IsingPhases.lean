/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.GHZ.GHZIsingHamiltonian
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.DegenerateGappedPhase
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.ShiftedParentHamiltonian
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# The two Ising chains are in different phases

The Ising chains `H_z = -∑ Z_i Z_{i+1}` and `H_x = -∑ X_i X_{i+1}` are related by a rotation and
have two ground states each. If the symmetry `X ⊗ ⋯ ⊗ X` is imposed, they are in different phases.
The symmetry exchanges the two ground states `|0⋯0⟩` and `|1⋯1⟩` of `H_z`. It multiplies the ground
states `|+⋯+⟩` and `|-⋯-⟩` of `H_x` by `1` and `(-1)^N`, hence by one scalar if `N` is even. The
symmetry acts on the ground spaces at the two ends of a symmetric gapped path by equivalent
representations.

## Main results

* `MPSTensor.parentInteraction_isingZBlocks`, `MPSTensor.parentInteraction_isingXBlocks`: the parent
  interactions are `(1 - Z ⊗ Z) / 2` and `(1 - X ⊗ X) / 2`.
* `MPSTensor.not_isSameDegenerateGappedPhase_ising`: the phases are different.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1207–1212. The signs of the interactions
  are chosen here so that the Hamiltonians are frustration free on all rings.
-/

@[expose] public section

open Matrix MPTensor

namespace MPSTensor

/-- The two ground states `|0⋯0⟩` and `|1⋯1⟩` of `-∑ Z_i Z_{i+1}`, with bond dimension one. -/
def isingZBlocks (x : Fin 2) : MPSTensor 2 1 := fun i ↦ if i = x then 1 else 0

/-- The two ground states `|+⋯+⟩` and `|-⋯-⟩` of `-∑ X_i X_{i+1}`, up to a factor, with bond
dimension one. -/
def isingXBlocks (x : Fin 2) : MPSTensor 2 1 := fun i ↦ ((-1 : ℂ) ^ (x.val * i.val)) • 1

/-- The operator `X ⊗ X` on two sites. -/
noncomputable def isingXX : NSiteSpace (Fin 2) 2 →ₗ[ℂ] NSiteSpace (Fin 2) 2 :=
  siteOperator !![0, 1; 1, 0] 0 ∘ₗ siteOperator !![0, 1; 1, 0] 1

private theorem isingXX_apply (v : NSiteSpace (Fin 2) 2) (a b : Fin 2) :
    isingXX v ![a, b] = v ![1 - a, 1 - b] := by
  have h (c d : Fin 2) : Function.update (Function.update ![a, b] 0 c) 1 d = ![c, d] := by
    ext k; fin_cases k <;> simp
  fin_cases a <;> fin_cases b <;> simp_all [isingXX, siteOperator_apply, Fin.sum_univ_two]

private theorem mem_groundSpace_blocks_iff {A : Fin 2 → MPSTensor 2 1}
    {v : NSiteSpace (Fin 2) 2} :
    v ∈ groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1) A) 2 ↔
      ∃ c : Fin 2 → ℂ, ∀ a b, v ![a, b] = ∑ x, c x * (A x a 0 0 * A x b 0 0) := by
  have key (x : Fin 2) (X : Matrix (Fin 1) (Fin 1) ℂ) (a b : Fin 2) :
      groundSpaceMap (A x) 2 X ![a, b] = X 0 0 * (A x a 0 0 * A x b 0 0) := by
    simp [groundSpaceMap, Kraus.evalWord, List.ofFn_succ, Matrix.trace, Matrix.mul_apply]
    ring
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨fun x ↦ Matrix.finSigmaDiagonalBlock X x 0 0, fun a b ↦ ?_⟩
    rw [BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock,
      Finset.sum_apply]
    simp only [one_pow, one_smul, key]
  · rintro ⟨c, hc⟩
    have hv : v = ∑ x, groundSpaceMap (A x) 2 (Matrix.of fun _ _ ↦ c x) := by
      funext σ
      rw [Matrix.eq_vecCons_fin_two σ, hc, Finset.sum_apply]
      simp only [key, Matrix.of_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun x _ ↦
      groundSpace_block_le_toTensorFromBlocks (fun _ ↦ 1) A one_ne_zero 2 ⟨_, rfl⟩

/-- The parent interaction of the first pair of ground states is `(1 - Z ⊗ Z) / 2`. -/
theorem parentInteraction_isingZBlocks :
    parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) isingZBlocks) 2 =
      (1 / 2 : ℂ) • (LinearMap.id - isingZZ) := by
  refine parentInteraction_eq_of_isHermitian_involution isingZZ_toMatrix'_isHermitian
    isingZZ_comp_self ?_
  ext v
  rw [mem_groundSpace_blocks_iff, Module.End.mem_eigenspace_iff, one_smul]
  constructor
  · rintro ⟨c, hc⟩
    funext σ
    rw [isingZZ_apply, Matrix.eq_vecCons_fin_two σ, hc]
    generalize σ 0 = a
    generalize σ 1 = b
    fin_cases a <;> fin_cases b <;> simp [isingZBlocks]
  · intro h
    refine ⟨fun x ↦ v ![x, x], fun a b ↦ ?_⟩
    have := congrFun h ![a, b]
    rw [isingZZ_apply] at this
    fin_cases a <;> fin_cases b <;> simp_all [isingZBlocks, neg_eq_self]

/-- The parent interaction of the second pair of ground states is `(1 - X ⊗ X) / 2`. -/
theorem parentInteraction_isingXBlocks :
    parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) isingXBlocks) 2 =
      (1 / 2 : ℂ) • (LinearMap.id - isingXX) := by
  have h2 : isingXX ∘ₗ isingXX = LinearMap.id := by
    refine LinearMap.ext fun v ↦ funext fun σ ↦ ?_
    rw [Matrix.eq_vecCons_fin_two σ, LinearMap.comp_apply, isingXX_apply, isingXX_apply]
    simp
  refine parentInteraction_eq_of_isHermitian_involution ?_ h2 ?_
  · ext σ τ
    rw [conjTranspose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
      Matrix.eq_vecCons_fin_two σ, Matrix.eq_vecCons_fin_two τ, isingXX_apply, isingXX_apply]
    generalize σ 0 = a, σ 1 = b, τ 0 = c, τ 1 = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
  · ext v
    rw [mem_groundSpace_blocks_iff, Module.End.mem_eigenspace_iff, one_smul]
    constructor
    · rintro ⟨c, hc⟩
      funext σ
      rw [Matrix.eq_vecCons_fin_two σ, isingXX_apply, hc, hc]
      generalize σ 0 = a
      generalize σ 1 = b
      fin_cases a <;> fin_cases b <;> simp [isingXBlocks]
    · intro h
      refine ⟨![(v ![0, 0] + v ![0, 1]) / 2, (v ![0, 0] - v ![0, 1]) / 2], fun a b ↦ ?_⟩
      have h0 := congrFun h ![0, 0]
      have h1 := congrFun h ![0, 1]
      rw [isingXX_apply] at h0 h1
      simp only [sub_zero, sub_self] at h0 h1
      fin_cases a <;> fin_cases b <;> simp [isingXBlocks, h0, h1] <;> ring

/-- **The two Ising chains are in different phases** if a group is imposed that contains an element
which acts by `X` on every site. Source: arXiv:1010.3732, lines 1207–1212. -/
theorem not_isSameDegenerateGappedPhase_ising {G : Type} [Group G]
    (U : G →* unitaryGroup (Fin 2) ℂ) {g : G} (hg : (U g).val = !![0, 1; 1, 0]) :
    ¬ IsSameDegenerateGappedPhase isingXBlocks isingZBlocks U U := by
  intro h
  obtain ⟨k, hk, h⟩ := h.exists_scalar_action two_pos two_pos (fun _ ↦ one_pos) (fun _ ↦ one_pos) g
  rw [hg] at h
  obtain ⟨c, hc⟩ := h ⟨1, fun x ↦ by
    have hx : rotatePhysical !![0, 1; 1, 0] (isingXBlocks x) =
        fun i ↦ ((-1 : ℂ) ^ x.val) • isingXBlocks x i := by
      funext i
      fin_cases x <;> fin_cases i <;> simp [rotatePhysical, isingXBlocks]
    rw [hx]
    funext σ
    rw [mpv_smul, ← pow_mul, show x.val * (2 * k) = 2 * (x.val * k) by ring, pow_mul]
    simp⟩
  have hx : rotatePhysical !![0, 1; 1, 0] (isingZBlocks 0) = isingZBlocks 1 := by
    funext i
    fin_cases i <;> simp [rotatePhysical, isingZBlocks]
  have h0 := congrFun (hc 0) fun _ ↦ 1
  have h1 (x : Fin 2) : mpv (isingZBlocks x) (fun _ : Fin (2 * k) ↦ (1 : Fin 2)) =
      if x = 1 then 1 else 0 := by
    have hw (n : ℕ) : Kraus.evalWord (isingZBlocks x) (List.replicate n 1) =
        (if (1 : Fin 2) = x then 1 else 0) ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, Kraus.evalWord_cons, ih, pow_succ']; rfl
    rw [mpv, coeff, List.ofFn_const, hw]
    fin_cases x <;> simp [hk.ne']
  rw [hx, Pi.smul_apply, h1, h1] at h0
  simp at h0

end MPSTensor
