/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Spin.SpinOne
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.DegenerateGappedPhase
public import TNLean.MPS.Symmetry.QuasiLocalFlow.ProductStatePreparation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian

/-!
# The four phases which break the half turns of a spin-one chain

The half turns `R_x, R_y, R_z` of a spin one generate a group `ℤ₂ × ℤ₂` up to signs. It has four
proper subgroups, and all projective representations of these are trivial. So there are four phases
with symmetry breaking.

* For an axis `a` the product states of the two eigenvectors of `S_a` with eigenvalues `±1` are the
  ground states of a chain on which `R_a` acts by a sign and the other half turns exchange the two
  states.
* On pairs of sites the product states of the four vectors `|±1⟩ ⊗ |±x⟩` are the ground states of a
  chain on which no half turn fixes a ground state.

The parent interaction of a family of product states of orthonormal vectors `v x` is
`1 - ∑ₓ |v x, v x⟩⟨v x, v x|`. No two of the four families are in the same phase if the half turns
are imposed.

## Main results

* `MPSTensor.toMatrix'_parentInteraction_productTensor`: the parent interaction.
* `MPSTensor.not_isSameDegenerateGappedPhase_productTensor`: families of product states are in
  different phases if a group element acts by a scalar on one family and moves a member of the
  other.
* `MPSTensor.not_isSameDegenerateGappedPhase_halfTurnGHZ`,
  `MPSTensor.not_isSameDegenerateGappedPhase_halfTurnGHZ_four`: the four phases are different.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 2133–2240.
-/

@[expose] public noncomputable section

open Matrix MPTensor ManyBody QuantumCircuit

open scoped Kronecker ComplexOrder

namespace MPSTensor

/-! ### Families of product states -/

section ProductStates

variable {d s : ℕ}

private theorem rotatePhysical_productTensor (M : Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) :
    rotatePhysical M (productTensor v) = productTensor (WithLp.toLp 2 (M *ᵥ v.ofLp)) := by
  funext i
  simp only [rotatePhysical_apply, productTensor, smul_smul, ← Finset.sum_smul]
  rfl

/-- On a ring of positive length, product states of two vectors are proportional only if the
vectors are. -/
private theorem exists_eq_smul_of_productVector_eq_smul {n : ℕ} {u w : Fin d → ℂ} (hw : w ≠ 0)
    {c : ℂ} (h : (productVector fun _ : Fin (n + 1) ↦ u) = c • productVector fun _ ↦ w) :
    ∃ c' : ℂ, u = c' • w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
  have key (i : Fin d) : u i * u j ^ n = c * (w i * w j ^ n) := by
    have := congrFun h (Fin.cons i fun _ ↦ j)
    simpa [productVector, Fin.prod_univ_succ] using this
  by_cases huj : u j = 0
  · have hc : c = 0 := by
      have := key j
      rw [huj, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right
        (mul_ne_zero hj (pow_ne_zero _ hj))
    refine ⟨0, funext fun i ↦ ?_⟩
    have := congrFun h fun _ ↦ i
    rw [hc, zero_smul] at this
    simpa [productVector] using this
  · refine ⟨c * w j ^ n / u j ^ n, funext fun i ↦ ?_⟩
    have := key i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ huj), this]
    ring

/-- **Two families of product states are in different phases** if a group element multiplies every
vector of the first family by one scalar and maps some vector of the second family to an orthogonal
one. -/
theorem not_isSameDegenerateGappedPhase_productTensor {G : Type} [Group G] {d' s' : ℕ}
    (hs : 0 < s) (hs' : 0 < s') {v : Fin s → EuclideanSpace ℂ (Fin d)}
    {w : Fin s' → EuclideanSpace ℂ (Fin d')} {U : G →* unitaryGroup (Fin d) ℂ}
    {U' : G →* unitaryGroup (Fin d') ℂ} (g : G) {c : ℂ}
    (hv : ∀ x, (U g).val *ᵥ (v x).ofLp = c • (v x).ofLp) (y : Fin s') (hw : w y ≠ 0)
    (hy : star (w y).ofLp ⬝ᵥ ((U' g).val *ᵥ (w y).ofLp) = 0) :
    ¬ IsSameDegenerateGappedPhase (fun x ↦ productTensor (v x)) (fun x ↦ productTensor (w x))
      U U' := by
  intro h
  obtain ⟨k, hk, h⟩ := h.exists_scalar_action hs hs' (fun _ ↦ one_pos) (fun _ ↦ one_pos) g
  obtain ⟨a, ha⟩ := h ⟨c ^ (2 * k), fun x ↦ by
    rw [rotatePhysical_productTensor, hv, mpv_productTensor, mpv_productTensor]
    funext σ
    simp [productVector, Finset.prod_mul_distrib]⟩
  have hw' : (w y).ofLp ≠ 0 := fun e ↦ hw (WithLp.ofLp_injective 2 e)
  obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 1 := ⟨2 * k - 1, by omega⟩
  have hay := ha y
  rw [rotatePhysical_productTensor, mpv_productTensor, mpv_productTensor] at hay
  rw [hn] at hay
  obtain ⟨b, hb⟩ := exists_eq_smul_of_productVector_eq_smul hw' hay
  replace hb : (U' g).val *ᵥ (w y).ofLp = b • (w y).ofLp := hb
  rw [hb, dotProduct_smul, smul_eq_zero, dotProduct_star_self_eq_zero] at hy
  have hb0 := hy.resolve_right hw'
  rw [hb0, zero_smul] at hb
  refine hw' ?_
  calc (w y).ofLp = ((U' g).valᴴ * (U' g).val) *ᵥ (w y).ofLp := by
        rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 (U' g).property, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hb, mulVec_zero]

/-- **The parent interaction of product states.** For orthonormal vectors `v x` the parent
interaction of the states `v x ⊗ ⋯ ⊗ v x` is `1 - ∑ₓ |v x, v x⟩⟨v x, v x|`.
Source: arXiv:1010.3732, the Hamiltonians `H_GHZ` at lines 2184–2188 and 2234–2238, up to the
constant `1`. -/
theorem toMatrix'_parentInteraction_productTensor {v : Fin s → EuclideanSpace ℂ (Fin d)}
    (hv : Orthonormal ℂ v) :
    LinearMap.toMatrix'
        (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) fun x ↦ productTensor (v x)) 2) =
      1 - ∑ x, vecMulVec (productVector fun _ : Fin 2 ↦ (v x).ofLp)
        (star (productVector fun _ : Fin 2 ↦ (v x).ofLp)) := by
  classical
  let w (x : Fin s) : (Fin 2 → Fin d) → ℂ := productVector fun _ : Fin 2 ↦ (v x).ofLp
  let P : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ := ∑ x, vecMulVec (w x) (star (w x))
  have hw (x y : Fin s) : star (w x) ⬝ᵥ w y = if x = y then 1 else 0 := by
    have h := (orthonormal_iff_ite.1 hv) x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simp only [w, star_productVector_dotProduct]
    simp only [Finset.prod_const, h]
    split_ifs <;> simp
  have hP (u : (Fin 2 → Fin d) → ℂ) : P *ᵥ u = ∑ x, (star (w x) ⬝ᵥ u) • w x := by
    simp [P, sum_mulVec, vecMulVec_mulVec]
  have hPP : P * P = P := by
    refine ext_iff_mulVec.2 fun u ↦ ?_
    rw [← mulVec_mulVec, hP u, mulVec_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mulVec_smul, hP]
    simp [hw]
  have hPs : star P = P := by
    simp [P, star_eq_conjTranspose, conjTranspose_vecMulVec]
  refine (eq_toMatrix'_parentInteraction_of_mulVec_eq_zero_iff _
    (P := 1 - P) ⟨?_, ?_⟩ fun u ↦ ?_).symm
  · change (1 - P) * (1 - P) = 1 - P
    simp [mul_sub, sub_mul, hPP]
  · change star (1 - P) = 1 - P
    rw [star_sub, star_one, hPs]
  · have key (x : Fin s) (X : Matrix (Fin 1) (Fin 1) ℂ) :
        groundSpaceMap (productTensor (v x)) 2 X = X 0 0 • w x := by
      funext σ
      simp [groundSpaceMap, Kraus.evalWord, List.ofFn_succ, Matrix.trace, w, productVector,
        productTensor]
      ring
    rw [sub_mulVec, one_mulVec, sub_eq_zero, hP]
    constructor
    · intro h
      rw [h]
      refine Submodule.sum_mem _ fun x _ ↦ ?_
      exact groundSpace_block_le_toTensorFromBlocks (fun _ ↦ 1) (fun x ↦ productTensor (v x))
        (j := x) one_ne_zero 2 ⟨Matrix.of fun _ _ ↦ star (w x) ⬝ᵥ u, key x _⟩
    · rintro ⟨X, rfl⟩
      rw [BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock]
      simp only [one_pow, one_smul, key, dotProduct_sum, dotProduct_smul, hw]
      simp

end ProductStates

/-! ### The half turns of a spin one -/

/-- The normalized eigenvectors of the spin-one operator `S_a`, with eigenvalue `1` for `x = 0` and
`-1` for `x = 1`. -/
def spinOneEigenvector (a : Fin 3) (x : Fin 2) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (![![(-1) ^ x.val * Complex.invSqrtTwo, 1 / 2, 1 / 2],
    ![(-1) ^ x.val * Complex.I * Complex.invSqrtTwo, 1 / 2, -1 / 2],
    ![0, if x = 0 then 1 else 0, if x = 0 then 0 else 1]] a)

/-- The vectors are eigenvectors of the spin operators. -/
theorem spinOneOperator_mulVec_spinOneEigenvector (a : Fin 3) (x : Fin 2) :
    spinOneOperator a *ᵥ (spinOneEigenvector a x).ofLp =
      ((-1) ^ x.val : ℂ) • (spinOneEigenvector a x).ofLp := by
  have h := Complex.invSqrtTwo_mul_self
  funext i
  fin_cases a <;> fin_cases x <;> fin_cases i <;>
    simp [spinOneOperator, spinOneEigenvector, mulVec, dotProduct, Fin.sum_univ_three] <;>
    grind [Complex.I_mul_I]

/-- The two eigenvectors are orthonormal. -/
theorem orthonormal_spinOneEigenvector (a : Fin 3) : Orthonormal ℂ (spinOneEigenvector a) := by
  have h : Complex.invSqrt 2 * Complex.invSqrt 2 = 2⁻¹ := Complex.invSqrtTwo_mul_self
  have h2 : starRingEnd ℂ 2 = 2 := map_ofNat _ 2
  rw [orthonormal_iff_ite]
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases a <;> fin_cases x <;> fin_cases y <;>
    simp [spinOneEigenvector, dotProduct, Fin.sum_univ_three, h2] <;>
    grind [Complex.I_mul_I]

/-- The half turn about an axis changes the sign of both eigenvectors of that axis. -/
theorem exp_spinOneOperator_mulVec_self (a : Fin 3) (x : Fin 2) :
    NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a) *ᵥ
      (spinOneEigenvector a x).ofLp = (-1 : ℂ) • (spinOneEigenvector a x).ofLp := by
  rw [exp_spinOneOperator_eq, sub_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
    spinOneOperator_mulVec_spinOneEigenvector, mulVec_smul,
    spinOneOperator_mulVec_spinOneEigenvector, smul_smul, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_smul]
  module

/-- The half turn about another axis maps an eigenvector to an orthogonal one. -/
theorem star_dotProduct_exp_spinOneOperator_mulVec {a b : Fin 3} (hab : a ≠ b) (x : Fin 2) :
    star (spinOneEigenvector a x).ofLp ⬝ᵥ
      (NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator b) *ᵥ
        (spinOneEigenvector a x).ofLp) = 0 := by
  have h : Complex.invSqrt 2 * Complex.invSqrt 2 = 2⁻¹ := Complex.invSqrtTwo_mul_self
  have h2 : starRingEnd ℂ 2 = 2 := map_ofNat _ 2
  fin_cases b <;> fin_cases a <;> fin_cases x <;> first
    | exact absurd rfl hab
    | (simp [exp_spinOneOperator_zero, exp_spinOneOperator_one, exp_spinOneOperator_two,
        spinOneEigenvector, dotProduct, mulVec, Fin.sum_univ_three, h2]; done)
    | (simp [exp_spinOneOperator_zero, exp_spinOneOperator_one, exp_spinOneOperator_two,
        spinOneEigenvector, dotProduct, mulVec, Fin.sum_univ_three, h2]
       grind [Complex.I_mul_I])

/-- The two ground states of the chain which breaks the half turns about the axes other than `a`. -/
def halfTurnGHZ (a : Fin 3) (x : Fin 2) : MPSTensor 3 1 := productTensor (spinOneEigenvector a x)

/-- The product of two vectors on a pair of sites. -/
private def pairVector (u w : Fin 3 → ℂ) : Fin (3 * 3) → ℂ :=
  fun i ↦ u (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2

private theorem star_pairVector_dotProduct (u u' w w' : Fin 3 → ℂ) :
    star (pairVector u w) ⬝ᵥ pairVector u' w' = (star u ⬝ᵥ u') * (star w ⬝ᵥ w') := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, dotProduct, dotProduct,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pairVector, Pi.star_apply, Equiv.symm_apply_apply, star_mul']
  ring

private theorem reindex_kronecker_mulVec_pairVector (M : Matrix (Fin 3) (Fin 3) ℂ)
    (u w : Fin 3 → ℂ) :
    reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ M) *ᵥ pairVector u w =
      pairVector (M *ᵥ u) (M *ᵥ w) := by
  funext i
  rw [mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [pairVector, mulVec, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [reindex_apply, submatrix_apply, kroneckerMap_apply, Equiv.symm_apply_apply]
  ring

/-- The vectors `|±1⟩ ⊗ |±x⟩` on two sites, where `|±x⟩` are the eigenvectors of `S_x`. -/
def halfTurnPairVector (p : Fin 4) : EuclideanSpace ℂ (Fin (3 * 3)) :=
  let q : Fin 2 × Fin 2 := finProdFinEquiv.symm p
  WithLp.toLp 2 fun i ↦ spinOneEigenvector 2 q.1 (finProdFinEquiv.symm i).1 *
    spinOneEigenvector 0 q.2 (finProdFinEquiv.symm i).2

/-- The four vectors are orthonormal. -/
theorem orthonormal_halfTurnPairVector : Orthonormal ℂ halfTurnPairVector := by
  rw [orthonormal_iff_ite]
  intro p q
  have h (a : Fin 3) (x y : Fin 2) : star (spinOneEigenvector a x).ofLp ⬝ᵥ
      (spinOneEigenvector a y).ofLp = if x = y then 1 else 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.1 (orthonormal_spinOneEigenvector a) x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  refine (star_pairVector_dotProduct _ _ _ _).trans ?_
  rw [h, h, ite_zero_mul_ite_zero, one_mul]
  refine if_congr ?_ rfl rfl
  rw [← Prod.ext_iff, (finProdFinEquiv (m := 2) (n := 2)).symm.injective.eq_iff]

/-- The four ground states of the chain which breaks all half turns. One site stands for two sites
of the spin-one chain. -/
def halfTurnGHZFour (p : Fin 4) : MPSTensor (3 * 3) 1 := productTensor (halfTurnPairVector p)

/-! ### The phases are different -/

variable {G : Type} [Group G] {U : G →* unitaryGroup (Fin 3) ℂ}

/-- **The three phases with two ground states are different** if the half turn about the axis of
the first chain is imposed. Source: arXiv:1010.3732, lines 2189–2193. -/
theorem not_isSameDegenerateGappedPhase_halfTurnGHZ {a b : Fin 3} (hab : a ≠ b) {g : G}
    (hg : (U g).val = NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a)) :
    ¬ IsSameDegenerateGappedPhase (halfTurnGHZ a) (halfTurnGHZ b) U U :=
  not_isSameDegenerateGappedPhase_productTensor two_pos two_pos g (c := -1)
    (fun x ↦ by rw [hg, exp_spinOneOperator_mulVec_self]) 0
    ((orthonormal_spinOneEigenvector b).ne_zero 0)
    (by rw [hg, star_dotProduct_exp_spinOneOperator_mulVec hab.symm])

/-- **The phase with four ground states differs from those with two ground states** if a half turn
about the axis of the latter is imposed; on the chain of pairs of sites it acts on both sites.
Source: arXiv:1010.3732, lines 2199–2240. -/
theorem not_isSameDegenerateGappedPhase_halfTurnGHZ_four {a : Fin 3}
    {U₂ : G →* unitaryGroup (Fin (3 * 3)) ℂ}
    (hU₂ : ∀ g, (U₂ g).val =
      reindex finProdFinEquiv finProdFinEquiv ((U g).val ⊗ₖ (U g).val)) {g : G}
    (hg : (U g).val = NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • spinOneOperator a)) :
    ¬ IsSameDegenerateGappedPhase (halfTurnGHZ a) halfTurnGHZFour U U₂ :=
  not_isSameDegenerateGappedPhase_productTensor two_pos four_pos g (c := -1)
    (fun x ↦ by rw [hg, exp_spinOneOperator_mulVec_self]) 0
    (orthonormal_halfTurnPairVector.ne_zero 0) (by
      rw [hU₂, hg]
      refine (congrArg _ (reindex_kronecker_mulVec_pairVector _ _ _)).trans
        ((star_pairVector_dotProduct _ _ _ _).trans ?_)
      by_cases ha : a = 2
      · rw [star_dotProduct_exp_spinOneOperator_mulVec (a := 0) (by rw [ha]; decide), mul_zero]
      · rw [star_dotProduct_exp_spinOneOperator_mulVec (Ne.symm ha), zero_mul])

end MPSTensor
