/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.BoundaryClosedness
import TNLean.MPS.Operator.Boundary.WeakHopfRepresentation
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Isometric physical lifting of weak-Hopf representations

By `MixedWeakHopfRealizationObstruction`, extending an active-space operator tensor by zero
onto unused physical summands via an isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ`
(`Jᴴ * J = 1`) obstructs any **unital** weak-Hopf representation (`φ(1) = 1`) whenever
`J * Jᴴ ≠ 1`, because faithfulness of the dual representation forces every diagonal letter
to be nonzero.

Using `NonunitalWeakHopfRepresentation` (defined in
`TNLean.MPS.Operator.Boundary.WeakHopfRepresentation`, extended by the unital structure
`WeakHopfRepresentation`), this module constructs **general isometric physical lifting**
(`WeakHopfRepresentation.isometricLift`): any unital `WeakHopfRepresentation` on `Fin d_act`
lifts along any isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ` (`Jᴴ * J = 1`) to a
`NonunitalWeakHopfRepresentation` on `Fin d_enl` with:

* `phys 1 = J * Jᴴ` (exact projection onto the active physical subspace),
* `tensor = changePhysicalBasis J W.tensor` verbatim,
* `rep n x = singleKrausMap (piKronecker fun _ ↦ J) (W.rep n x)` at every length `n`,
* `averageMatrix n (singleKrausMap J_n P_act) = singleKrausMap J_n (W.averageMatrix n P_act)`,
* exact recovery of the ambient canonical parent `1 - E_nonunital(P_enl) = 1 - P_enl`
  whenever `P_enl = J_n * P_act * J_nᴴ` and the active average fixes `P_act`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5, lines 1236--1320 and
  1584--1692; Appendix B, lines 2463--2466.
* Molnár et al., arXiv:2204.05940v1, Section 4, Proposition 5.4, and Section 6.
* `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.
-/

open scoped Matrix TensorProduct BigOperators
open WithConv
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPOTensor

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
variable {d_act d_enl D : ℕ}

/-! ### General isometric physical lifting -/

namespace WeakHopfRepresentation

variable [StarRing H] [StarModule ℂ H]

/-- The physical conjugation linear map `x ↦ J * W.phys x * Jᴴ` for a matrix `J`. -/
private def conjPhysLinearMap (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) :
    H →ₗ[ℂ] Matrix (Fin d_enl) (Fin d_enl) ℂ where
  toFun x := J * W.phys x * Jᴴ
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- **General isometric physical lifting of a weak-Hopf representation.**
Any unital `WeakHopfRepresentation` on an active physical space `Fin d_act` lifts along
any physical isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ` (`Jᴴ * J = 1`) to a
`NonunitalWeakHopfRepresentation` on the enlarged physical space `Fin d_enl`, relaxing
unitality to `φ_enl(1) = J * Jᴴ` while preserving multiplicativity, star compatibility,
faithfulness of the bond representation, and the normalized integral identity.
Source: `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
def isometricLift (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) :
    NonunitalWeakHopfRepresentation H d_enl D where
  phys := conjPhysLinearMap W J
  phys_mul x y := by
    change J * W.phys (x * y) * Jᴴ = (J * W.phys x * Jᴴ) * (J * W.phys y * Jᴴ)
    rw [W.phys_mul]
    calc J * (W.phys x * W.phys y) * Jᴴ
        = J * W.phys x * (1 * W.phys y) * Jᴴ := by simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = J * W.phys x * ((Jᴴ * J) * W.phys y) * Jᴴ := by rw [hJ]
      _ = (J * W.phys x * Jᴴ) * (J * W.phys y * Jᴴ) := by simp only [Matrix.mul_assoc]
  phys_star x := by
    change J * W.phys (star x) * Jᴴ = (J * W.phys x * Jᴴ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      W.phys_star, Matrix.mul_assoc]
  virt := W.virt
  virt_injective := W.virt_injective
  comul_mul := W.comul_mul
  comul_star := W.comul_star
  pullThrough := W.pullThrough
  integral := W.integral
  mul'_map_comul_integral := W.mul'_map_comul_integral

/-- The lifted representation maps `1 ∈ H` to the active-subspace orthogonal projection
`J * Jᴴ`. -/
@[simp] theorem isometricLift_phys_one (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) :
    (W.isometricLift J hJ).phys 1 = J * Jᴴ := by
  change J * W.phys 1 * Jᴴ = J * Jᴴ
  rw [W.phys_one, Matrix.mul_one]

/-- The operator tensor of `W.isometricLift J hJ` equals `changePhysicalBasis J W.tensor`
verbatim. -/
theorem isometricLift_tensor (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) :
    (W.isometricLift J hJ).tensor = changePhysicalBasis J W.tensor := by
  funext ⟨i, j⟩
  have hcoeff : dualCoefficient (W.isometricLift J hJ).phys i j =
      ∑ p : Fin d_act, ∑ q : Fin d_act,
        (J i p * star (J j q)) • dualCoefficient W.phys p q := by
    apply WithConv.ofConv_injective
    ext x
    simp only [WithConv.ofConv_sum, WithConv.ofConv_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change (J * W.phys x * Jᴴ) i j =
      ∑ p : Fin d_act, ∑ q : Fin d_act, J i p * star (J j q) * W.phys x p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  change W.virt (dualCoefficient (W.isometricLift J hJ).phys i j) =
    changePhysicalBasis J W.tensor (i, j)
  rw [hcoeff, map_sum]
  ext α β
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    changePhysicalBasis, physicalSlice, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  change J i p * star (J j q) * W.tensor (p, q) α β =
    J i p * W.tensor (p, q) α β * star (J j q)
  ring

/-- On `n` sites, the lifted represented coproduct is the sitewise `J^{\otimes n}`-conjugation
of the active represented coproduct. -/
theorem isometricLift_rep (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) (n : ℕ) (x : H) :
    (W.isometricLift J hJ).rep n x =
      singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (W.rep n x) := by
  obtain ⟨X, hX⟩ := exists_trace_mul_eq_ofConv_apply W.virt W.virt_injective x
  have hL := mpoWithBoundary_ofDualRepresentation_eq_weakHopfRep
    (W.isometricLift J hJ).phys W.virt hX n
  have hR := mpoWithBoundary_ofDualRepresentation_eq_weakHopfRep W.phys W.virt hX n
  change weakHopfRep (W.isometricLift J hJ).phys n x =
    singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (weakHopfRep W.phys n x)
  rw [← hL, ← hR]
  change mpoWithBoundary (W.isometricLift J hJ).tensor X n =
    singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (mpoWithBoundary W.tensor X n)
  rw [W.isometricLift_tensor J hJ, mpoWithBoundary_eq_physCloseN, mpoWithBoundary_eq_physCloseN,
    singleKrausMap_piKronecker_physCloseN]

private theorem piKronecker_isIsometry (J : Matrix (Fin d_enl) (Fin d_act) ℂ)
    (hJ : Jᴴ * J = 1) (n : ℕ) :
    (Matrix.piKronecker fun _ : Fin n ↦ J)ᴴ * (Matrix.piKronecker fun _ : Fin n ↦ J) = 1 := by
  rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp [hJ, Matrix.piKronecker_one]

/-- On `n` sites, the lifted nonunital average of a `J^{\otimes n}`-conjugated operator equals
the `J^{\otimes n}`-conjugation of the active average. -/
theorem isometricLift_averageMatrix_singleKrausMap (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    (n : ℕ) (P : Matrix (Fin n → Fin d_act) (Fin n → Fin d_act) ℂ) :
    (W.isometricLift J hJ).averageMatrix n
        (singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P) =
      singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (W.averageMatrix n P) := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  let Jn := Matrix.piKronecker fun _ : Fin n ↦ J
  have hJn : Jnᴴ * Jn = 1 := piKronecker_isIsometry J hJ n
  rw [(W.isometricLift J hJ).averageMatrix_eq_sum 𝓡, W.averageMatrix_eq_sum 𝓡]
  simp only [singleKrausMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [W.isometricLift_rep J hJ n, W.isometricLift_rep J hJ n]
  simp only [singleKrausMap_apply]
  change (Jn * W.rep n (𝓡.left i) * Jnᴴ) * (Jn * P * Jnᴴ) *
        (Jn * W.rep n (W.pullThrough (𝓡.right i)) * Jnᴴ) =
      Jn * (W.rep n (𝓡.left i) * P * W.rep n (W.pullThrough (𝓡.right i))) * Jnᴴ
  calc (Jn * W.rep n (𝓡.left i) * Jnᴴ) * (Jn * P * Jnᴴ) *
          (Jn * W.rep n (W.pullThrough (𝓡.right i)) * Jnᴴ)
      = Jn * W.rep n (𝓡.left i) * (Jnᴴ * Jn) * P * (Jnᴴ * Jn) *
          W.rep n (W.pullThrough (𝓡.right i)) * Jnᴴ := by simp only [Matrix.mul_assoc]
    _ = Jn * (W.rep n (𝓡.left i) * P * W.rep n (W.pullThrough (𝓡.right i))) * Jnᴴ := by
        rw [hJn]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **Exact ambient parent recovery under isometric lifting.**
For any `n > 0` and active support operator `P_act` lifted to `P_enl = J_n P_act J_nᴴ`,
the completed nonunital average of `h_enl = 1 - P_enl` equals `1 - E_enl(P_enl) =
1 - J_n E_act(P_act) J_nᴴ`. In particular, whenever `E_act(P_act) = P_act`, it recovers
`h_enl = 1 - P_enl` verbatim on the enlarged physical space. -/
theorem isometricLift_completedParentMatrix_eq (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    {n : ℕ} (hn : 0 < n) (P_act : Matrix (Fin n → Fin d_act) (Fin n → Fin d_act) ℂ) :
    (W.isometricLift J hJ).completedParentMatrix n
        (1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P_act) =
      1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J)
        (W.averageMatrix n P_act) := by
  rw [(W.isometricLift J hJ).completedParentMatrix_one_sub hn,
    W.isometricLift_averageMatrix_singleKrausMap J hJ n P_act]

/-- When the active average fixes `P_act`, the completed nonunital average recovers
`h_enl = 1 - J_n P_act J_nᴴ` verbatim. -/
theorem isometricLift_completedParentMatrix_eq_self (W : WeakHopfRepresentation H d_act D)
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    {n : ℕ} (hn : 0 < n) {P_act : Matrix (Fin n → Fin d_act) (Fin n → Fin d_act) ℂ}
    (hfix : W.averageMatrix n P_act = P_act) :
    (W.isometricLift J hJ).completedParentMatrix n
        (1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P_act) =
      1 - singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) P_act := by
  rw [W.isometricLift_completedParentMatrix_eq J hJ hn P_act, hfix]

end WeakHopfRepresentation

end MPOTensor
