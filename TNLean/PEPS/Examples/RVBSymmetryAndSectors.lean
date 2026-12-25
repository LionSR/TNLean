/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.RVB
public import TNLean.PEPS.Graph.Region.OnSiteOperator
public import TNLean.PEPS.Injectivity.Closure.TorusGClosure
import TNLean.PEPS.Examples.Multigraph.SquareSpinModels
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# RVB PEPS symmetries, odd-area vanishing, and topological flux sectors

**Source.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A,
"The RVB state" (`Papers/2011.12127/TN-Review-main.tex` lines 2440–2448), and Schuch,
Poilblanc, Cirac, Pérez-García 2012 (arXiv:1203.4816).

**Formalized here.** For the `D = 3` nearest-neighbour RVB PEPS tensor
$A = P(\mathbb{1} \otimes \mathbb{1} \otimes Y_3 \otimes Y_3)$ (`TNLean.PEPS.rvbSiteTensor`):

* **Local and global $SU(2)$ invariance.** With $V(U) = U \oplus 1 \in M_3(\mathbb{C})$,
  $U A_{\mathrm{mat}} = A_{\mathrm{mat}}(V(U)^{\otimes 2} \otimes V(\bar U)^{\otimes 2})$ for
  $U \in SU(2)$, giving global $U^{\otimes |V|}$-invariance of every seam-twisted state
  ($w, h \ge 1$) and of `rvbPEPS` ($w, h \ge 3$).
* **Virtual $\mathbb{Z}_2$ parity and odd-area vanishing.** $Z_{\mathrm{virt}} =
  \operatorname{diag}(-1, -1, 1)$ satisfies $A_{\mathrm{mat}} Z_{\mathrm{virt}}^{\otimes 4} =
  -A_{\mathrm{mat}}$, so all four flux sectors ($w, h \ge 1$) and `rvbPEPS` ($w, h \ge 2$)
  vanish whenever $wh$ is odd.
* **Non-injectivity.** Every $+1$-eigenvector of $Z_{\mathrm{virt}}^{\otimes 4}$ lies in
  $\ker \mathcal{P}(A)$, so `siteMap rvbSiteTensor` is not injective and `rvbPEPS` is neither
  vertex-injective nor injective.
* **Four topological $\mathbb{Z}_2$ flux sectors and non-vanishing.** Twisting a vertical seam
  by $Z_{\mathrm{virt}}^a$ and a horizontal seam by $Z_{\mathrm{virt}}^b$ defines
  `rvbFluxSector a b` ($(a, b) \in \mathbb{Z}_2^2$), with dimer expansion, seam-shift signs
  $(-1)^{ah}$ and $(-1)^{bw}$, and non-vanishing for $w, h \ge 3$ iff $2 \mid wh$.

**Local fix (singlet on the vacuum):** inherits `Y ⊕ 1` from `TNLean/PEPS/Examples/RVB.lean`
(`docs/paper-gaps/rmp_peps_rvb_bond_vacuum.tex`).

**Scope restriction (torus size):** `onSiteOperator_mulVec_stateCoeff_rvbPEPS`,
`stateCoeff_rvbPEPS_ne_zero_of_even_mul`, and `stateCoeff_rvbPEPS_ne_zero_iff` assume
$w, h \ge 3$ (`docs/paper-gaps/rmp_peps_examples_small_torus.tex`); the flux-sector
invariance, seam-deformation, dimer-expansion, and odd-area vanishing results hold for all
$w, h \ge 1$.
-/

@[expose] public section

open scoped BigOperators Kronecker
open Matrix

namespace TNLean
namespace PEPS

/-! ### Virtual `SU(2)` representation and local covariance -/

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Virtual action $V(U) = U \oplus 1$ on $\mathbb{C}^3 = \mathbb{C}^2 \oplus \mathbb{C}$. -/
def rvbVirtualAction (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![U 0 0, U 0 1, 0; U 1 0, U 1 1, 0; 0, 0, 1]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448.
The RVB site tensor as a $2 \times 81$ matrix from `(top, right, down, left)` to spin-1/2. -/
def rvbSiteMatrix : Matrix (Fin 2) (Fin 3 × Fin 3 × Fin 3 × Fin 3) ℂ :=
  Matrix.of fun s c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 s

private def rvbProjectorMatrix : Matrix (Fin 2) (Fin 3 × Fin 3 × Fin 3 × Fin 3) ℂ :=
  Matrix.of fun s c => (rvbProjector s c.1 c.2.1 c.2.2.1 c.2.2.2 : ℂ)

private def rvbLegMatrix :
    Matrix (Fin 3 × Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3 × Fin 3) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (rvbSingletY.map Int.cast ⊗ₖ rvbSingletY.map Int.cast))

private theorem rvbSiteMatrix_eq_mul : rvbSiteMatrix = rvbProjectorMatrix * rvbLegMatrix := by
  ext s ⟨u, r, d, l⟩; symm
  simp only [rvbSiteMatrix, rvbProjectorMatrix, rvbLegMatrix, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.map_apply,
    rvbSiteTensor, rvbSiteTensorInt, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_eq_single u (fun _ _ hu => by simp [hu]) (by simp),
    Finset.sum_eq_single r (fun _ _ hr => by simp [hr]) (by simp)]; simp [mul_assoc]

private theorem rvbVirtualAction_one : rvbVirtualAction 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rvbVirtualAction]
private theorem rvbVirtualAction_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    rvbVirtualAction U * rvbVirtualAction V = rvbVirtualAction (U * V) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rvbVirtualAction, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
private theorem rvbVirtualAction_transpose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (rvbVirtualAction U)ᵀ = rvbVirtualAction Uᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rvbVirtualAction]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Moving $V(U) = U \oplus 1$ through $Y_3 = Y \oplus 1$:
$V(U) Y_3 = Y_3 V((\operatorname{adj} U)^T)$ for every $2 \times 2$ matrix `U`. -/
theorem rvbVirtualAction_mul_rvbSingletY (U : Matrix (Fin 2) (Fin 2) ℂ) :
    rvbVirtualAction U * rvbSingletY.map Int.cast =
      rvbSingletY.map Int.cast * rvbVirtualAction (adjugate U)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rvbVirtualAction, rvbSingletY, Matrix.mul_apply, Fin.sum_univ_three, adjugate_fin_two]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
For $U \in SU(2)$, $V(U) Y_3 = Y_3 V(\bar U)$. -/
theorem rvbVirtualAction_mul_rvbSingletY_su2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rvbVirtualAction U * rvbSingletY.map Int.cast =
      rvbSingletY.map Int.cast * rvbVirtualAction (U.map star) := by
  rw [rvbVirtualAction_mul_rvbSingletY, adjugate_eq_star_of_mem_specialUnitaryGroup hU,
    star_eq_conjTranspose, conjTranspose, transpose_map, transpose_transpose]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
$SU(2)$ invariance of the extended bond singlet $\ket{01} - \ket{10} + \ket{22}$:
$V(U) Y_3 V(U)^T = Y_3$ for every $U \in SU(2)$. -/
theorem rvbVirtualAction_mul_rvbSingletY_mul_transpose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    rvbVirtualAction U * rvbSingletY.map Int.cast * (rvbVirtualAction U)ᵀ =
      rvbSingletY.map Int.cast := by
  have h1 : U.map star * Uᵀ = 1 := by
    have hu : U * Uᴴ = 1 := by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
    simpa [conjTranspose, Matrix.transpose_map] using congrArg Matrix.transpose hu
  rw [rvbVirtualAction_mul_rvbSingletY_su2 hU, Matrix.mul_assoc, rvbVirtualAction_transpose,
    rvbVirtualAction_mul, h1, rvbVirtualAction_one, mul_one]

private theorem rvbProjector_eq_four_terms (s : Fin 2) (u r d l : Fin 3) :
    rvbProjector s u r d l =
      (if u = s.castSucc ∧ r = 2 ∧ d = 2 ∧ l = 2 then 1 else 0) +
      (if r = s.castSucc ∧ u = 2 ∧ d = 2 ∧ l = 2 then 1 else 0) +
      (if d = s.castSucc ∧ u = 2 ∧ r = 2 ∧ l = 2 then 1 else 0) +
      (if l = s.castSucc ∧ u = 2 ∧ r = 2 ∧ d = 2 then 1 else 0) := by
  revert s u r d l; decide +kernel

private theorem rvbProjectorMatrix_covariant (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U * rvbProjectorMatrix = rvbProjectorMatrix *
      (rvbVirtualAction U ⊗ₖ (rvbVirtualAction U ⊗ₖ
        (rvbVirtualAction U ⊗ₖ rvbVirtualAction U))) := by
  have htwo (x : Fin 3) : rvbVirtualAction U 2 x = if x = 2 then 1 else 0 := by fin_cases x <;> rfl
  have hite : ∀ (p : Prop) [Decidable p] (f : Fin 3 → ℂ),
      (∑ x : Fin 3, if p then f x else 0) = if p then ∑ x, f x else 0 :=
    fun _ _ _ => by split_ifs <;> simp
  have hterm (s' : Fin 2) (a b c e : Fin 3) :
      (∑ s : Fin 2, U s' s * if a = s.castSucc ∧ b = 2 ∧ c = 2 ∧ e = 2 then (1 : ℂ) else 0) =
        rvbVirtualAction U s'.castSucc a * (if b = 2 then 1 else 0) *
          (if c = 2 then 1 else 0) * (if e = 2 then 1 else 0) := by
    by_cases h : b = 2 ∧ c = 2 ∧ e = 2
    · simp only [h.1, h.2.1, h.2.2, and_true, ↓reduceIte, mul_one]
      fin_cases s' <;> fin_cases a <;> simp [Fin.sum_univ_two, rvbVirtualAction]
    · simp only [show ∀ s : Fin 2, ¬(a = s.castSucc ∧ b = 2 ∧ c = 2 ∧ e = 2) from
        fun _ hs => h hs.2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      simp only [not_and_or] at h
      rcases h with h | h | h <;> simp only [h, ↓reduceIte, mul_zero, zero_mul]
  ext s' ⟨u, r, d, l⟩
  simp only [Matrix.mul_apply, rvbProjectorMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  have hrhs (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
      (∑ u', ∑ r', ∑ d', ∑ l', (rvbProjector s' u' r' d' l' : ℂ) * f u' r' d' l') =
        f s'.castSucc 2 2 2 + f 2 s'.castSucc 2 2 + f 2 2 s'.castSucc 2 + f 2 2 2 s'.castSucc := by
    simp only [rvbProjector_eq_four_terms, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ite_and, hite,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrhs]; simp only [htwo, rvbProjector_eq_four_terms, Int.cast_add, Int.cast_ite, Int.cast_one,
    Int.cast_zero, mul_add, Finset.sum_add_distrib]
  rw [hterm s' u r d l, hterm s' r u d l, hterm s' d u r l, hterm s' l u r d]; ring

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Local covariance under $U \in M_2(\mathbb{C})$:
$U A_{\mathrm{mat}} = A_{\mathrm{mat}}(V(U)^{\otimes 2} \otimes
V((\operatorname{adj} U)^T)^{\otimes 2})$. -/
theorem rvbSiteMatrix_covariant (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U * rvbSiteMatrix = rvbSiteMatrix * (rvbVirtualAction U ⊗ₖ (rvbVirtualAction U ⊗ₖ
      (rvbVirtualAction (adjugate U)ᵀ ⊗ₖ rvbVirtualAction (adjugate U)ᵀ))) := by
  rw [rvbSiteMatrix_eq_mul, ← Matrix.mul_assoc, rvbProjectorMatrix_covariant,
    Matrix.mul_assoc, Matrix.mul_assoc]
  refine congrArg (_ * ·) ?_
  simp only [rvbLegMatrix, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    rvbVirtualAction_mul_rvbSingletY]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Local $SU(2)$ covariance: $U A_{\mathrm{mat}} = A_{\mathrm{mat}}
(V(U) \otimes V(U) \otimes V(\bar U) \otimes V(\bar U))$ for every $U \in SU(2)$. -/
theorem rvbSiteMatrix_su2_covariant {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U * rvbSiteMatrix = rvbSiteMatrix * (rvbVirtualAction U ⊗ₖ (rvbVirtualAction U ⊗ₖ
      (rvbVirtualAction (U.map star) ⊗ₖ rvbVirtualAction (U.map star)))) := by
  rw [rvbSiteMatrix_covariant, adjugate_eq_star_of_mem_specialUnitaryGroup hU,
    star_eq_conjTranspose, conjTranspose, transpose_map, transpose_transpose]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Coordinate form of local $SU(2)$ covariance of `rvbSiteTensor`. -/
theorem rvbSiteTensor_su2_covariant {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (s' : Fin 2) (u r d l : Fin 3) :
    ∑ s : Fin 2, U s' s * rvbSiteTensor u r d l s =
      ∑ u' : Fin 3, ∑ r' : Fin 3, ∑ d' : Fin 3, ∑ l' : Fin 3, rvbSiteTensor u' r' d' l' s' *
        (rvbVirtualAction U u' u * rvbVirtualAction U r' r *
          rvbVirtualAction (U.map star) d' d * rvbVirtualAction (U.map star) l' l) := by
  have h := congrFun (congrFun (rvbSiteMatrix_su2_covariant hU) s') (u, r, d, l)
  simp only [Matrix.mul_apply, rvbSiteMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply] at h
  rw [h]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Virtual `ℤ₂` parity gauge symmetry and non-injectivity -/

/-- Source: arXiv:1203.4816.
Virtual $\mathbb{Z}_2$ parity eigenvalue: `-1` on spin states `0, 1` and `+1` on vacuum `2`. -/
def rvbParitySign (a : Fin 3) : ℂ := if a = 2 then 1 else -1

/-- Source: arXiv:1203.4816.
Virtual $\mathbb{Z}_2$ parity operator $Z_{\mathrm{virt}} = \operatorname{diag}(-1, -1, 1)$
on $\mathbb{C}^3 = \mathbb{C}^2 \oplus \mathbb{C}$. -/
def rvbParityMatrix : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal rvbParitySign

/-- Source: arXiv:1203.4816.
$Z_{\mathrm{virt}}$ is an involution: $Z_{\mathrm{virt}}^2 = \mathbb{1}$. -/
theorem rvbParityMatrix_mul_self : rvbParityMatrix * rvbParityMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rvbParityMatrix, rvbParitySign, Matrix.mul_apply, Fin.sum_univ_three]

/-- $Z_{\mathrm{virt}}$ commutes with $V(U) = U \oplus 1$ for every $U \in M_2(\mathbb{C})$. -/
theorem rvbParityMatrix_comm_rvbVirtualAction (U : Matrix (Fin 2) (Fin 2) ℂ) :
    rvbParityMatrix * rvbVirtualAction U = rvbVirtualAction U * rvbParityMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rvbParityMatrix, rvbParitySign, rvbVirtualAction, Matrix.mul_apply, Fin.sum_univ_three]

/-- Source: arXiv:1203.4816.
The $\mathbb{Z}_2$ virtual bond representation sending `0 ↦ 1` and `1 ↦ Z_virt`. -/
def rvbParityBondRep : Multiplicative (ZMod 2) →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun g := Matrix.diagonal fun a : Fin 3 =>
    if a = 2 then 1 else (-1 : ℂ) ^ (Multiplicative.toAdd g).val
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext a; by_cases ha : a = 2
    · simp [ha]
    · simp only [ha, ↓reduceIte, toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The power $Z_{\mathrm{virt}}^a$ for $a \in \mathbb{Z}_2$: `1` when `a = 0` and
`rvbParityMatrix` when `a = 1`. -/
def rvbParityPow (a : ZMod 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  rvbParityBondRep (Multiplicative.ofAdd a)

private theorem rvbParityPow_zero : rvbParityPow 0 = 1 := rvbParityBondRep.map_one
private theorem rvbParityPow_one : rvbParityPow 1 = rvbParityMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rvbParityPow, rvbParityBondRep, rvbParityMatrix,
    rvbParitySign, ZMod.val_one_eq_one_mod]
private theorem rvbParityPow_mul_self (a : ZMod 2) : rvbParityPow a * rvbParityPow a = 1 := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;>
    simp [rvbParityPow_zero, rvbParityPow_one, rvbParityMatrix_mul_self]
private theorem rvbParityPow_comm_rvbVirtualAction (a : ZMod 2) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    rvbParityPow a * rvbVirtualAction U = rvbVirtualAction U * rvbParityPow a := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;>
    simp [rvbParityPow_zero, rvbParityPow_one, rvbParityMatrix_comm_rvbVirtualAction]

/-- Source: arXiv:1203.4816.
Odd local $\mathbb{Z}_2$ parity of `rvbSiteTensor`: every nonzero configuration has one spin leg
and three vacuum legs, so the product of parity signs is `-1`. -/
theorem rvbSiteTensor_parity (u r d l : Fin 3) (s : Fin 2) :
    rvbParitySign u * rvbParitySign r * rvbParitySign d * rvbParitySign l *
        rvbSiteTensor u r d l s =
      -rvbSiteTensor u r d l s := by
  by_cases h : rvbSiteTensorInt s u r d l = 0
  · simp [rvbSiteTensor, h]
  · have hc := (rvbSiteTensorInt_ne_zero s u r d l h).1
    have hsign : rvbParitySign u * rvbParitySign r * rvbParitySign d * rvbParitySign l = -1 := by
      have hint : ∀ u r d l : Fin 3,
          [decide (u ≠ 2), decide (r ≠ 2), decide (d ≠ 2), decide (l ≠ 2)].count true = 1 →
            (if u = 2 then 1 else -1 : ℤ) * (if r = 2 then 1 else -1) *
              (if d = 2 then 1 else -1) * (if l = 2 then 1 else -1) = -1 := by decide +kernel
      have h' := congrArg (Int.cast : ℤ → ℂ) (hint u r d l hc)
      simpa only [rvbParitySign, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_neg] using h'
    rw [hsign, neg_one_mul]

private theorem torusDress_rvbParityPow (a : ZMod 2) (s : Fin 2) :
    torusDress (rvbParityPow a) (rvbParityPow a)
        (fun c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 s) =
      ((-1 : ℂ) ^ a.val) • fun c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 s := by
  have hdiag (w : Fin 3 → ℂ) (u r d l : Fin 3) :
      torusDress (Matrix.diagonal w) (Matrix.diagonal w)
          (fun c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 s) (u, r, d, l) =
        rvbSiteTensor u r d l s * (w u * w r * w d * w l) := by
    simp only [torusDress, Matrix.vecMul, dotProduct, torusLegKernel_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (u, r, d, l) (fun ⟨u', r', d', l'⟩ _ hne => by
      have h : ¬(u' = u ∧ r = r' ∧ d = d' ∧ l' = l) := fun ⟨hu, hr, hd, hl⟩ => hne (by
        rw [hu, hr, hd, hl])
      simp only [not_and_or] at h
      rcases h with h | h | h | h <;> simp [h]) (by simp)]; simp [mul_assoc]
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl
  · ext ⟨u, r, d, l⟩; rw [rvbParityPow_zero, ← Matrix.diagonal_one, hdiag]; simp
  · ext ⟨u, r, d, l⟩; rw [rvbParityPow_one, rvbParityMatrix, hdiag]
    have hp := rvbSiteTensor_parity u r d l s
    simp only [ZMod.val_one_eq_one_mod, Nat.one_mod, pow_one, Pi.smul_apply, smul_eq_mul,
      neg_one_mul]; linear_combination hp

/-- Source: arXiv:1203.4816.
Matrix form of odd virtual $\mathbb{Z}_2$ parity:
$A_{\mathrm{mat}} Z_{\mathrm{virt}}^{\otimes 4} = -A_{\mathrm{mat}}$. -/
theorem rvbSiteMatrix_mul_parity :
    rvbSiteMatrix * (rvbParityMatrix ⊗ₖ (rvbParityMatrix ⊗ₖ
      (rvbParityMatrix ⊗ₖ rvbParityMatrix))) = -rvbSiteMatrix := by
  ext s c; have hd := congrFun (torusDress_rvbParityPow 1 s) c
  simpa only [Matrix.mul_apply, rvbSiteMatrix, Matrix.of_apply, Matrix.neg_apply,
    rvbParityPow_one, torusDress, Matrix.vecMul, dotProduct, torusLegKernel,
    rvbParityMatrix, Matrix.diagonal_transpose, ZMod.val_one_eq_one_mod, Nat.one_mod, pow_one,
    Pi.smul_apply, smul_eq_mul, neg_one_mul] using hd

/-- Source: arXiv:1203.4816.
Operator form of odd $\mathbb{Z}_2$ parity:
$\mathcal{P}(A) \circ Z_{\mathrm{virt}}^{\otimes 4} = -\mathcal{P}(A)$. -/
theorem siteMap_rvbSiteTensor_comp_parity :
    siteMap rvbSiteTensor ∘ₗ
        torusLegRep rvbParityBondRep (Multiplicative.ofAdd (1 : ZMod 2)) =
      -siteMap rvbSiteTensor := by
  have hM : torusLegMatrix rvbParityBondRep (Multiplicative.ofAdd (1 : ZMod 2)) =
      rvbParityMatrix ⊗ₖ (rvbParityMatrix ⊗ₖ (rvbParityMatrix ⊗ₖ rvbParityMatrix)) := by
    simp only [torusLegMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
      show (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 from rfl, torusLegKernel]
    change rvbParityPow 1 ⊗ₖ ((rvbParityPow 1)ᵀ ⊗ₖ ((rvbParityPow 1)ᵀ ⊗ₖ rvbParityPow 1)) = _
    rw [rvbParityPow_one, rvbParityMatrix, Matrix.diagonal_transpose]
  change rvbSiteMatrix.mulVecLin ∘ₗ
      (torusLegMatrix rvbParityBondRep (Multiplicative.ofAdd (1 : ZMod 2))).mulVecLin =
    -rvbSiteMatrix.mulVecLin
  rw [← Matrix.mulVecLin_mul, hM, rvbSiteMatrix_mul_parity]
  exact LinearMap.ext fun x => Matrix.neg_mulVec x rvbSiteMatrix

/-- Source: arXiv:1203.4816.
Every $+1$-eigenvector of $Z_{\mathrm{virt}}^{\otimes 4}$ lies in $\ker \mathcal{P}(A)$. -/
theorem siteMap_rvbSiteTensor_eq_zero_of_parity_fixed {x : (Fin 3 × Fin 3 × Fin 3 × Fin 3) → ℂ}
    (hx : torusLegRep rvbParityBondRep (Multiplicative.ofAdd (1 : ZMod 2)) x = x) :
    siteMap rvbSiteTensor x = 0 := by
  have h := LinearMap.congr_fun siteMap_rvbSiteTensor_comp_parity x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, hx] at h
  funext s
  have hs : siteMap rvbSiteTensor x s = -siteMap rvbSiteTensor x s := congrFun h s
  exact (mul_eq_zero.mp (by linear_combination hs : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)

/-- Source: arXiv:2011.12127, Appendix A; arXiv:1203.4816.
The RVB site map $\mathcal{P}(A) : (\mathbb{C}^3)^{\otimes 4} \to \mathbb{C}^2$ is not
injective (the all-vacuum vector `(2, 2, 2, 2)` lies in its kernel; $3^4 = 81 > 2$). -/
theorem not_injective_siteMap_rvbSiteTensor : ¬Function.Injective (siteMap rvbSiteTensor) := by
  intro hinj
  have h0 : siteMap rvbSiteTensor (Pi.single (2, 2, 2, 2) 1) = 0 := by
    funext s
    simp only [siteMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, rvbSiteTensor, Pi.zero_apply]
    exact Int.cast_eq_zero.mpr (by revert s; decide +kernel)
  have hxe := hinj (h0.trans (map_zero _).symm)
  exact one_ne_zero (show (1 : ℂ) = 0 by simpa using congrFun hxe (2, 2, 2, 2))

/-- Source: arXiv:2011.12127, Appendix A; arXiv:1203.4816.
The RVB torus PEPS is not vertex-injective on any torus with `width, height ≥ 2`. -/
theorem not_isVertexInjective_rvbPEPS {width height : ℕ} [NeZero width] [NeZero height]
    [Fact (1 < width)] [Fact (1 < height)] : ¬IsVertexInjective (rvbPEPS width height) := by
  intro hinj
  apply (hinj (0, 0)).ne_zero (fun _ => (2 : Fin 3))
  funext s; change (rvbSiteTensorInt s 2 2 2 2 : ℂ) = 0
  have hz : rvbSiteTensorInt s 2 2 2 2 = 0 := by revert s; decide +kernel
  simp [hz]

/-- Source: arXiv:2011.12127, Appendix A; arXiv:1203.4816.
The RVB torus PEPS is not injective on any torus with `width, height ≥ 2`. -/
theorem not_isInjective_rvbPEPS {width height : ℕ} [NeZero width] [NeZero height]
    [Fact (1 < width)] [Fact (1 < height)] : ¬(rvbPEPS width height).IsInjective :=
  fun h => not_isVertexInjective_rvbPEPS h.isVertexInjective

/-! ### Four topological `ℤ₂` flux sectors, global `SU(2)` invariance, and odd-area vanishing -/

section Sectors

variable {width height : ℕ} [NeZero width] [NeZero height]

private theorem rvbBondNetwork_parity_gauge
    (Oh Ov : TorusVertex width height → Matrix (Fin 3) (Fin 3) ℂ)
    (g : TorusVertex width height → ZMod 2) (σ : TorusVertex width height → Fin 2) :
    torusBondNetwork (fun v c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v))
        (fun v => rvbParityPow (g (v.1 + 1, v.2)) * Oh v * rvbParityPow (g v))
        (fun v => rvbParityPow (g v) * Ov v * rvbParityPow (g (v.1, v.2 + 1))) =
      (∏ v, (-1 : ℂ) ^ (g v).val) *
        torusBondNetwork (fun v c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v)) Oh Ov := by
  rw [torusBondNetwork_gauge _ Oh Ov (fun v => rvbParityPow (g v)) (fun v => rvbParityPow (g v))]
  simp_rw [torusDress_rvbParityPow]
  unfold torusBondNetwork; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]; ring

/-- Source: arXiv:1203.4816; arXiv:1001.3807, Definition 5.6.
RVB torus state with $Z_{\mathrm{virt}}^a$ exiting column `x₀` and $Z_{\mathrm{virt}}^b$ above
row `y₀`. -/
def rvbSeamState (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    (σ : TorusVertex width height → Fin 2) : ℂ :=
  torusBondNetwork (fun v c => rvbSiteTensor c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v))
    (fun v => if v.1 = x₀ then rvbParityPow a else 1)
    (fun v => if v.2 = y₀ then rvbParityPow b else 1)

/-- Source: arXiv:1203.4816; arXiv:1001.3807, Definition 5.6.
The four topological $\mathbb{Z}_2$ flux sectors $\ket{\Psi_{\mathrm{RVB}}^{(a,b)}}$
($(a, b) \in \mathbb{Z}_2^2$) with seams at `v.1 = -1` and `v.2 = -1`. -/
def rvbFluxSector (a b : ZMod 2) (σ : TorusVertex width height → Fin 2) : ℂ :=
  rvbSeamState (-1) (-1) a b σ

/-- Bridge: `rvbFluxSector a b` equals the torus `G`-closure under `rvbParityBondRep`. -/
theorem rvbFluxSector_eq_torusGClosure (a b : ZMod 2) :
    rvbFluxSector (width := width) (height := height) a b =
      torusGClosure rvbParityBondRep rvbSiteTensor
        (Multiplicative.ofAdd b) (Multiplicative.ofAdd a) := by
  have h {n : ℕ} (z : ZMod n) : z = -1 ↔ z + 1 = 0 :=
    ⟨fun h => by simp [h], eq_neg_of_add_eq_zero_left⟩
  funext σ; unfold rvbFluxSector rvbSeamState torusGClosure
  congr 1 <;> funext v <;> simp [torusHorizontalClosure, torusVerticalClosure, rvbParityPow, h]

/-- Bridge: for `width, height ≥ 3`, sector `(0, 0)` equals `stateCoeff (rvbPEPS width height)`. -/
theorem rvbFluxSector_zero_zero_eq_stateCoeff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)] :
    rvbFluxSector (width := width) (height := height) 0 0 =
      stateCoeff (rvbPEPS width height) := by
  funext σ; rw [rvbPEPS, stateCoeff_torusSiteTensor_eq_torusBondNetwork]
  simp [rvbFluxSector, rvbSeamState, rvbParityPow_zero]; rfl

private theorem rvbProjector_dress (U : Matrix (Fin 2) (Fin 2) ℂ) (s' : Fin 2)
    (c : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    (∑ s : Fin 2, U s' s * (rvbProjector s c.1 c.2.1 c.2.2.1 c.2.2.2 : ℂ)) =
      torusDress (rvbVirtualAction U) (rvbVirtualAction U)ᵀ
        (fun c' => (rvbProjector s' c'.1 c'.2.1 c'.2.2.1 c'.2.2.2 : ℂ)) c := by
  have h := congrFun (congrFun (rvbProjectorMatrix_covariant U) s') c
  simpa only [Matrix.mul_apply, rvbProjectorMatrix, Matrix.of_apply, torusDress, Matrix.vecMul,
    dotProduct, torusLegKernel, Matrix.transpose_transpose] using h

private theorem rvbSeamMat_eq_diagonal (p : Prop) [Decidable p] (g : ZMod 2) :
    (if p then rvbParityPow g else (1 : Matrix (Fin 3) (Fin 3) ℂ)) = Matrix.diagonal fun i =>
      if p then (if i = 2 then 1 else (-1 : ℂ) ^ g.val) else 1 := by
  split_ifs; · rfl
  simp [Matrix.diagonal_one]

private theorem rvbParityPow_conj_ite (p : Prop) [Decidable p] (a b : ZMod 2) :
    rvbParityPow a * (if p then rvbParityPow b else 1) * rvbParityPow a =
      if p then rvbParityPow b else 1 := by
  rcases Hypercube.zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases Hypercube.zmod_two_eq_zero_or_one b with rfl | rfl <;>
    split_ifs <;> simp [rvbParityPow_zero, rvbParityPow_one, rvbParityMatrix_mul_self]

private theorem rvbSeamState_eq_projector_network (x₀ : ZMod width) (y₀ : ZMod height)
    (a b : ZMod 2) (σ : TorusVertex width height → Fin 2) :
    rvbSeamState x₀ y₀ a b σ =
      torusBondNetwork (fun v c => (rvbProjector (σ v) c.1 c.2.1 c.2.2.1 c.2.2.2 : ℂ))
        (fun v => rvbSingletY.map Int.cast * (if v.1 = x₀ then rvbParityPow a else 1))
        (fun v => (if v.2 = y₀ then rvbParityPow b else 1) * (rvbSingletY.map Int.cast)ᵀ) := by
  rw [rvbSeamState]; simp_rw [rvbSeamMat_eq_diagonal]
  rw [torusBondNetwork_diagonal, ← Fintype.sum_prod_type']
  have hsite (hb vb : TorusVertex width height → Fin 3) :
      (∏ v, rvbSiteTensor (vb v) (hb v) (vb (v.1, v.2 - 1)) (hb (v.1 - 1, v.2)) (σ v)) =
        ∑ dl : TorusVertex width height → Fin 3 × Fin 3, ∏ v,
          ((rvbProjector (σ v) (vb v) (hb v) (dl v).1 (dl v).2 : ℂ) *
            ((rvbSingletY (dl v).1 (vb (v.1, v.2 - 1)) : ℂ) *
              (rvbSingletY (dl v).2 (hb (v.1 - 1, v.2)) : ℂ))) := by
    rw [← Fintype.prod_sum (fun v (p : Fin 3 × Fin 3) =>
      (rvbProjector (σ v) (vb v) (hb v) p.1 p.2 : ℂ) *
        ((rvbSingletY p.1 (vb (v.1, v.2 - 1)) : ℂ) * (rvbSingletY p.2 (hb (v.1 - 1, v.2)) : ℂ)))]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [rvbSiteTensor, rvbSiteTensorInt, Int.cast_sum, Int.cast_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hsite, Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  let φ : ((TorusVertex width height → Fin 3) × (TorusVertex width height → Fin 3)) ×
      (TorusVertex width height → Fin 3 × Fin 3) ≃
      (TorusVertex width height → Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    ⟨fun p v => (p.1.1 v, (p.2 (v.1 + 1, v.2)).2, (p.2 (v.1, v.2 + 1)).1, p.1.2 v),
      fun β => ((fun v => (β v).1, fun v => (β v).2.2.2),
        fun v => ((β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1)),
      fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext rfl rfl) (funext fun _ => by simp),
      fun _ => funext fun _ => by simp⟩
  unfold torusBondNetwork; refine Fintype.sum_equiv φ _ _ fun ⟨⟨hb, vb⟩, dl⟩ => ?_
  simp only [φ, Equiv.coe_fn_mk, sub_add_cancel, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.map_apply, Finset.prod_mul_distrib,
    prod_torus_sub_fst fun u u' => (rvbSingletY (dl u).2 (hb u') : ℂ),
    prod_torus_sub_snd fun u u' => (rvbSingletY (dl u).1 (vb u') : ℂ)]; ring

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Global $SU(2)$ invariance of every seam-twisted RVB torus state for all $w, h \ge 1$. -/
theorem onSiteOperator_mulVec_rvbSeamState (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    onSiteOperator U *ᵥ rvbSeamState x₀ y₀ a b = rvbSeamState x₀ y₀ a b := by
  let Oh : TorusVertex width height → Matrix (Fin 3) (Fin 3) ℂ :=
    fun v => rvbSingletY.map Int.cast * (if v.1 = x₀ then rvbParityPow a else 1)
  let Ov : TorusVertex width height → Matrix (Fin 3) (Fin 3) ℂ :=
    fun v => (if v.2 = y₀ then rvbParityPow b else 1) * (rvbSingletY.map Int.cast)ᵀ
  have hVYVt := rvbVirtualAction_mul_rvbSingletY_mul_transpose hU
  have hVYtVt : rvbVirtualAction U * (rvbSingletY.map Int.cast)ᵀ * (rvbVirtualAction U)ᵀ =
      (rvbSingletY.map Int.cast)ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hVYVt
  have hOh : (fun v => rvbVirtualAction U * Oh v * (rvbVirtualAction U)ᵀ) = Oh := funext fun v => by
    dsimp only [Oh]; split_ifs
    · rw [← Matrix.mul_assoc (rvbVirtualAction U), Matrix.mul_assoc (_ * _),
        rvbVirtualAction_transpose, rvbParityPow_comm_rvbVirtualAction,
        ← rvbVirtualAction_transpose, ← Matrix.mul_assoc, hVYVt]
    · rw [mul_one, hVYVt]
  have hOv : (fun v => rvbVirtualAction U * Ov v * (rvbVirtualAction U)ᵀ) = Ov := funext fun v => by
    dsimp only [Ov]; split_ifs
    · rw [← Matrix.mul_assoc, ← rvbParityPow_comm_rvbVirtualAction, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc (rvbVirtualAction U), hVYtVt]
    · rw [one_mul, hVYtVt]
  funext σ'
  have hlhs : (onSiteOperator U *ᵥ rvbSeamState x₀ y₀ a b) σ' =
      torusBondNetwork (fun v => torusDress (rvbVirtualAction U) (rvbVirtualAction U)ᵀ
          (fun c' => (rvbProjector (σ' v) c'.1 c'.2.1 c'.2.2.1 c'.2.2.2 : ℂ))) Oh Ov := by
    simp only [Matrix.mulVec, dotProduct, onSiteOperator_apply, rvbSeamState_eq_projector_network,
      torusBondNetwork, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
    trans (∏ v, Oh v (β v).2.1 (β v).1 * Ov v (β v).2.2.2 (β v).2.2.1) *
        ∑ σ : TorusVertex width height → Fin 2, ∏ v, U (σ' v) (σ v) *
          (rvbProjector (σ v) (β v).2.2.2 (β v).1 (β (v.1, v.2 - 1)).2.2.1
            (β (v.1 - 1, v.2)).2.1 : ℂ)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [← mul_left_comm, ← Finset.prod_mul_distrib]
    · congr 1
      rw [← Fintype.prod_sum (fun v s => U (σ' v) s * (rvbProjector s (β v).2.2.2 (β v).1
        (β (v.1, v.2 - 1)).2.2.1 (β (v.1 - 1, v.2)).2.1 : ℂ))]
      exact Finset.prod_congr rfl fun v _ => rvbProjector_dress U (σ' v)
        ((β v).2.2.2, (β v).1, (β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1)
  rw [hlhs, ← torusBondNetwork_gauge _ Oh Ov (fun _ => rvbVirtualAction U)
    (fun _ => (rvbVirtualAction U)ᵀ), hOh, hOv, rvbSeamState_eq_projector_network]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
All four topological $\mathbb{Z}_2$ flux sectors $\ket{\Psi_{\mathrm{RVB}}^{(a,b)}}$ are
globally $SU(2)$-invariant for all positive `width` and `height`. -/
theorem onSiteOperator_mulVec_rvbFluxSector (a b : ZMod 2)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    onSiteOperator U *ᵥ rvbFluxSector (width := width) (height := height) a b =
      rvbFluxSector a b :=
  onSiteOperator_mulVec_rvbSeamState (-1) (-1) a b hU

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Global $SU(2)$ invariance of `rvbPEPS` for $w, h \ge 3$ (see the module's scope restriction). -/
theorem onSiteOperator_mulVec_stateCoeff_rvbPEPS
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    onSiteOperator U *ᵥ stateCoeff (rvbPEPS width height) =
      stateCoeff (rvbPEPS width height) := by
  rw [← rvbFluxSector_zero_zero_eq_stateCoeff]; exact onSiteOperator_mulVec_rvbFluxSector 0 0 hU

/-- Source: arXiv:1203.4816.
Applying $Z_{\mathrm{virt}}$ at every site multiplies any seam-twisted RVB state by $(-1)^{wh}$. -/
theorem rvbSeamState_eq_neg_one_pow_mul (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    (σ : TorusVertex width height → Fin 2) :
    rvbSeamState x₀ y₀ a b σ = (-1 : ℂ) ^ (width * height) * rvbSeamState x₀ y₀ a b σ := by
  have hg := rvbBondNetwork_parity_gauge
    (fun v : TorusVertex width height => if v.1 = x₀ then rvbParityPow a else 1)
    (fun v : TorusVertex width height => if v.2 = y₀ then rvbParityPow b else 1) (fun _ => 1) σ
  simp_rw [rvbParityPow_conj_ite] at hg
  simpa [rvbSeamState, ZMod.val_one_eq_one_mod, Finset.prod_const, Fintype.card_prod,
    ZMod.card] using hg

/-- Source: arXiv:1203.4816.
Odd-area vanishing: every seam-twisted RVB state vanishes identically when `width * height`
is odd. -/
theorem rvbSeamState_eq_zero_of_odd_mul (hodd : Odd (width * height))
    (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2) : rvbSeamState x₀ y₀ a b = 0 := by
  funext σ; have h := rvbSeamState_eq_neg_one_pow_mul x₀ y₀ a b σ
  rw [Odd.neg_one_pow hodd, neg_one_mul] at h
  exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)

/-- Source: arXiv:1203.4816.
Odd-area vanishing for all four topological $\mathbb{Z}_2$ flux sectors. -/
theorem rvbFluxSector_eq_zero_of_odd_mul (hodd : Odd (width * height)) (a b : ZMod 2) :
    rvbFluxSector (width := width) (height := height) a b = 0 :=
  rvbSeamState_eq_zero_of_odd_mul hodd (-1) (-1) a b

/-- Source: arXiv:1203.4816.
Odd-area vanishing for `rvbPEPS` on every torus with `width, height ≥ 2` and odd area. -/
theorem stateCoeff_rvbPEPS_eq_zero_of_odd_mul
    [Fact (1 < width)] [Fact (1 < height)] (hodd : Odd (width * height)) :
    stateCoeff (rvbPEPS width height) = 0 := by
  have hw1 : 1 < width := Fact.out; have hh1 : 1 < height := Fact.out
  have hw2 : Fact (2 < width) := ⟨by obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hodd).1; omega⟩
  have hh2 : Fact (2 < height) := ⟨by obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hodd).2; omega⟩
  rw [← rvbFluxSector_zero_zero_eq_stateCoeff]; exact rvbFluxSector_eq_zero_of_odd_mul hodd 0 0

/-! ### Dimer-covering expansion, coordinate-swap symmetry, and seam deformation -/

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Dimer-covering expansion of a seam-twisted RVB torus state for all $w, h \ge 1$: each dimer
crossing column `x₀` contributes $(-1)^a$ and each dimer crossing row `y₀` contributes
$(-1)^b$. -/
theorem rvbSeamState_eq_sum_dimer (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    (σ : TorusVertex width height → Fin 2) :
    rvbSeamState x₀ y₀ a b σ =
      ∑ c : {c : (TorusVertex width height → Bool) × (TorusVertex width height → Bool) //
          IsTorusDimerCovering c.1 c.2},
        ∏ v, ((if c.val.1 v then (if v.1 = x₀ then (-1 : ℂ) ^ a.val else 1) *
            (rvbSingletY (σ (v.1 + 1, v.2)).castSucc (σ v).castSucc : ℂ) else 1) *
          (if c.val.2 v then (if v.2 = y₀ then (-1 : ℂ) ^ b.val else 1) *
            (rvbSingletY (σ (v.1, v.2 + 1)).castSucc (σ v).castSucc : ℂ) else 1)) := by
  let sign : TorusLabelledBond width height → ℤ := fun e =>
    if e.2 then (if e.1.2 = y₀ then (-1) ^ b.val else 1)
    else (if e.1.1 = x₀ then (-1) ^ a.val else 1)
  have hsignMat : ∀ (p : Prop) [Decidable p] (g : ZMod 2),
      rvbBondSignMatrix (if p then (-1 : ℤ) ^ g.val else 1) =
        if p then rvbParityPow g else 1 := fun p _ g => by
    split_ifs <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [rvbBondSignMatrix, rvbParityPow, rvbParityBondRep])
  have heq : rvbSeamState x₀ y₀ a b σ = labelledTorusOrientedRVBCoeff sign σ := by
    rw [labelledTorusOrientedRVBCoeff, labelledTorusBondStateCoeff_eq_torusBondNetwork]
    unfold rvbSeamState; congr 1 <;> funext v <;> simp [sign, hsignMat]
  rw [heq, labelledTorusOrientedRVBCoeff_eq_sum_dimer]
  let eCov : {c : TorusLabelledBond width height → Bool // IsLabelledTorusDimerCovering c} ≃
      {c : (TorusVertex width height → Bool) × (TorusVertex width height → Bool) //
        IsTorusDimerCovering c.1 c.2} :=
    ⟨fun c => ⟨(fun v => c.val (v, false), fun v => c.val (v, true)), c.property⟩,
      fun c => ⟨fun e => if e.2 then c.val.2 e.1 else c.val.1 e.1, c.property⟩,
      fun _ => Subtype.ext (funext fun ⟨_, b⟩ => by cases b <;> rfl),
      fun _ => Subtype.ext (Prod.ext rfl rfl)⟩
  refine Fintype.sum_equiv eCov _ _ fun c => ?_
  rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  simp only [sign, rvbLabelledBondSinglet, torusLabelledBondTail, torusLabelledBondHead,
    Bool.false_eq_true, ↓reduceIte, eCov, Equiv.coe_fn_mk]; push_cast; rfl

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Dimer-covering expansion of the four topological $\mathbb{Z}_2$ flux sectors
$\ket{\Psi_{\mathrm{RVB}}^{(a,b)}}$. -/
theorem rvbFluxSector_eq_sum_dimer (a b : ZMod 2) (σ : TorusVertex width height → Fin 2) :
    rvbFluxSector a b σ =
      ∑ c : {c : (TorusVertex width height → Bool) × (TorusVertex width height → Bool) //
          IsTorusDimerCovering c.1 c.2},
        ∏ v, ((if c.val.1 v then (if v.1 = -1 then (-1 : ℂ) ^ a.val else 1) *
            (rvbSingletY (σ (v.1 + 1, v.2)).castSucc (σ v).castSucc : ℂ) else 1) *
          (if c.val.2 v then (if v.2 = -1 then (-1 : ℂ) ^ b.val else 1) *
            (rvbSingletY (σ (v.1, v.2 + 1)).castSucc (σ v).castSucc : ℂ) else 1)) :=
  rvbSeamState_eq_sum_dimer (-1) (-1) a b σ

/-- Diagonal reflection symmetry $(x, y) \leftrightarrow (y, x)$ exchanging the vertical and
horizontal seams and their $\mathbb{Z}_2$ twists `(a, b)`. -/
theorem rvbSeamState_swap (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    (σ : TorusVertex width height → Fin 2) :
    rvbSeamState x₀ y₀ a b σ =
      rvbSeamState y₀ x₀ b a (fun v : TorusVertex height width => σ v.swap) := by
  rw [rvbSeamState_eq_sum_dimer, rvbSeamState_eq_sum_dimer]
  have hcount : ∀ p q r s : Bool, [p, q, r, s].count true = [q, p, s, r].count true := by
    decide +kernel
  let eCov : {c : (TorusVertex width height → Bool) × (TorusVertex width height → Bool) //
        IsTorusDimerCovering c.1 c.2} ≃
      {c : (TorusVertex height width → Bool) × (TorusVertex height width → Bool) //
        IsTorusDimerCovering c.1 c.2} :=
    ⟨fun c => ⟨(fun v => c.val.2 v.swap, fun v => c.val.1 v.swap), fun ⟨y, x⟩ =>
        (hcount _ _ _ _).trans (c.property (x, y))⟩,
      fun c => ⟨(fun v => c.val.2 v.swap, fun v => c.val.1 v.swap), fun ⟨x, y⟩ =>
        (hcount _ _ _ _).trans (c.property (y, x))⟩,
      fun _ => Subtype.ext (Prod.ext rfl rfl), fun _ => Subtype.ext (Prod.ext rfl rfl)⟩
  refine Fintype.sum_equiv eCov _ _ fun c =>
    Fintype.prod_equiv (Equiv.prodComm (ZMod width) (ZMod height)) _ _ fun ⟨_, _⟩ => by
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, eCov, Equiv.coe_fn_mk]; exact mul_comm _ _

/-- Source: arXiv:1203.4816; arXiv:1001.3807, lines 1622–1647.
Shifting the vertical $\mathbb{Z}_2$ seam right by one column multiplies by $(-1)^{a h}$. -/
theorem rvbSeamState_shift_fst (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    (σ : TorusVertex width height → Fin 2) :
    rvbSeamState (x₀ + 1) y₀ a b σ = (-1 : ℂ) ^ (a.val * height) * rvbSeamState x₀ y₀ a b σ := by
  let g : TorusVertex width height → ZMod 2 := fun v => if v.1 = x₀ + 1 then a else 0
  have hg := rvbBondNetwork_parity_gauge
    (fun v : TorusVertex width height => if v.1 = x₀ + 1 then rvbParityPow a else 1)
    (fun v : TorusVertex width height => if v.2 = y₀ then rvbParityPow b else 1) g σ
  have hp (v : TorusVertex width height) :
      rvbParityPow (g v) = if v.1 = x₀ + 1 then rvbParityPow a else 1 := by
    dsimp only [g]; split_ifs <;> simp [rvbParityPow_zero]
  have hOh : (fun v : TorusVertex width height =>
      rvbParityPow (g (v.1 + 1, v.2)) * (if v.1 = x₀ + 1 then rvbParityPow a else 1) *
        rvbParityPow (g v)) = fun v => if v.1 = x₀ then rvbParityPow a else 1 := funext fun v => by
    simp only [hp, mul_assoc, show (if v.1 = x₀ + 1 then rvbParityPow a else 1) *
      (if v.1 = x₀ + 1 then rvbParityPow a else 1) = 1 by
        split_ifs <;> simp [rvbParityPow_mul_self], mul_one, add_left_inj]
  have hOv : (fun v : TorusVertex width height =>
      rvbParityPow (g v) * (if v.2 = y₀ then rvbParityPow b else 1) *
        rvbParityPow (g (v.1, v.2 + 1))) = fun v => if v.2 = y₀ then rvbParityPow b else 1 :=
    funext fun v => by
      simp only [hp]; by_cases hv : v.1 = x₀ + 1
      · simp only [hv, ↓reduceIte]; exact rvbParityPow_conj_ite _ a b
      · simp [hv]
  have hprod : (∏ v : TorusVertex width height, (-1 : ℂ) ^ (g v).val) =
      (-1 : ℂ) ^ (a.val * height) := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    simp_rw [g, show ∀ x : ZMod width, (-1 : ℂ) ^ (if x = x₀ + 1 then a else 0).val =
      if x = x₀ + 1 then (-1 : ℂ) ^ a.val else 1 from fun x => by split_ifs <;> simp]
    simp [Finset.prod_const, ZMod.card, pow_mul]
  rw [hOh, hOv, hprod] at hg; change rvbSeamState x₀ y₀ a b σ = _ at hg
  rw [hg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]; rfl

/-- Source: arXiv:1203.4816; arXiv:1001.3807, lines 1622–1647.
Shifting the horizontal $\mathbb{Z}_2$ seam upward by one row multiplies by $(-1)^{b w}$. -/
theorem rvbSeamState_shift_snd (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2)
    (σ : TorusVertex width height → Fin 2) :
    rvbSeamState x₀ (y₀ + 1) a b σ = (-1 : ℂ) ^ (b.val * width) * rvbSeamState x₀ y₀ a b σ := by
  rw [rvbSeamState_swap, rvbSeamState_shift_fst, ← rvbSeamState_swap]

/-- Shifting the vertical $\mathbb{Z}_2$ seam right by `k` columns multiplies by $(-1)^{a h k}$. -/
theorem rvbSeamState_shift_fst_nat (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2) (k : ℕ) :
    rvbSeamState (x₀ + (k : ZMod width)) y₀ a b =
      ((-1 : ℂ) ^ (a.val * height * k)) • rvbSeamState x₀ y₀ a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext σ
    rw [show x₀ + ((k + 1 : ℕ) : ZMod width) = (x₀ + (k : ZMod width)) + 1 by push_cast; ring,
      rvbSeamState_shift_fst, congrFun ih σ]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add]; congr 2; ring

/-- Shifting the horizontal $\mathbb{Z}_2$ seam upward by `k` rows multiplies by $(-1)^{b w k}$. -/
theorem rvbSeamState_shift_snd_nat (x₀ : ZMod width) (y₀ : ZMod height) (a b : ZMod 2) (k : ℕ) :
    rvbSeamState x₀ (y₀ + (k : ZMod height)) a b =
      ((-1 : ℂ) ^ (b.val * width * k)) • rvbSeamState x₀ y₀ a b := by
  funext σ
  rw [rvbSeamState_swap, congrFun (rvbSeamState_shift_fst_nat y₀ x₀ b a k) _]
  simp only [Pi.smul_apply, smul_eq_mul, ← rvbSeamState_swap]

/-! ### Non-vanishing on every even-area torus -/

/-- One-dimensional spin pattern `(1, 0, 0, 1, 0, 1, …)` on `ZMod n`: alternating except for the
flipped pair `(0, 1)`, so on any even cycle of length `n ≥ 4` the edge `(1, 2)` carries equal
spins `0, 0` while every even edge `(2k, 2k + 1)` carries opposite spins. -/
def rvbWitness1D {n : ℕ} (x : ZMod n) : Fin 2 :=
  if x.val < 2 then (if x.val % 2 = 0 then 1 else 0) else (if x.val % 2 = 0 then 0 else 1)

/-- Row-independent witness `rvbWitness1D v.1`: unique horizontal covering on even `width ≥ 4`. -/
def rvbHorizWitness (v : TorusVertex width height) : Fin 2 := rvbWitness1D v.1

/-- Column-independent witness `rvbWitness1D v.2`: unique vertical covering on even `height ≥ 4`. -/
def rvbVertWitness (v : TorusVertex width height) : Fin 2 := rvbWitness1D v.2

private theorem rvbSingletY_diag (s : Fin 2) :
    (rvbSingletY s.castSucc s.castSucc : ℂ) = 0 := by fin_cases s <;> simp [rvbSingletY]

private theorem zmod_mod_two_add_one {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    ((x + 1).val % 2 == 0) = !(x.val % 2 == 0) := by
  have hlt := ZMod.val_lt x; obtain ⟨m, hm⟩ := hn
  have hc : x + 1 = ((x.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
  by_cases h : x.val + 1 < n
  · rw [hc, ZMod.val_natCast_of_lt h]
    rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h0 <;> simp [Nat.add_mod, h0]
  · rw [hc, show x.val + 1 = n by omega, ZMod.natCast_self, ZMod.val_zero]
    simp [show x.val % 2 = 1 by omega]

private theorem zmod_mod_two_sub_one {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    ((x - 1).val % 2 == 0) = !(x.val % 2 == 0) := by
  have h := zmod_mod_two_add_one hn (x - 1); rw [sub_add_cancel] at h
  cases hx : (x - 1).val % 2 == 0 <;> simp_all

private theorem rvbWitness1D_step {n : ℕ} [NeZero n] [Fact (2 < n)] (hn : Even n)
    {x : ZMod n} (hx : x.val % 2 = 0) :
    (rvbSingletY (rvbWitness1D (x + 1)).castSucc (rvbWitness1D x).castSucc : ℂ) =
      if x = 0 then -1 else 1 := by
  have hlt := ZMod.val_lt x; obtain ⟨m, hm⟩ := hn
  have hc : (x + 1).val = x.val + 1 := by
    rw [show x + 1 = ((x.val + 1 : ℕ) : ZMod n) by push_cast; rw [ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by omega)]
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by have := Fact.out (p := 2 < n); omega)
    simp [rvbWitness1D, h1, rvbSingletY]
  · have hne0 : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).mp h)
    simp [rvbWitness1D, hx0, show ¬x.val < 2 by omega, show ¬(x + 1).val < 2 by rw [hc]; omega,
      hx, show (x + 1).val % 2 ≠ 0 by omega, rvbSingletY]

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
For even `width ≥ 4` and positive `height`, every flux sector at `rvbHorizWitness` equals
$(-1)^{\mathrm{height}} \neq 0$. -/
theorem rvbFluxSector_rvbHorizWitness [Fact (2 < width)] (hw : Even width) (a b : ZMod 2) :
    rvbFluxSector a b (rvbHorizWitness (width := width) (height := height)) =
      (-1 : ℂ) ^ height := by
  rw [rvbFluxSector_eq_sum_dimer]
  let c₀ : {c : (TorusVertex width height → Bool) × (TorusVertex width height → Bool) //
      IsTorusDimerCovering c.1 c.2} :=
    ⟨(fun v => v.1.val % 2 == 0, fun _ => false), fun v => by
      dsimp only; rw [zmod_mod_two_sub_one hw v.1]; cases v.1.val % 2 == 0 <;> decide⟩
  rw [Finset.sum_eq_single c₀]
  · trans (∏ v : TorusVertex width height, if v.1 = 0 then (-1 : ℂ) else 1)
    · refine Finset.prod_congr rfl fun ⟨x, y⟩ _ => ?_
      simp only [c₀, Bool.false_eq_true, ↓reduceIte, mul_one, beq_iff_eq]
      by_cases hx : x.val % 2 = 0
      · have hne : x ≠ -1 := fun h => by
          have h0 := zmod_mod_two_sub_one hw (0 : ZMod width); rw [h] at hx; simp [hx] at h0
        simp only [hx, hne, ↓reduceIte, one_mul]; exact rvbWitness1D_step hw hx
      · simp [hx, show x ≠ 0 from fun h => hx (by simp [h])]
    · rw [Fintype.prod_prod_type, Finset.prod_comm]; simp [Finset.prod_const, ZMod.card]
  · intro c _ hc; by_contra hnz
    have hvert (v : TorusVertex width height) : c.val.2 v = false := by
      by_contra htrue; apply hnz; refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [Bool.eq_true_of_not_eq_false htrue, rvbHorizWitness, rvbSingletY_diag]
    have h1val : (1 : ZMod width).val = 1 :=
      ZMod.val_one'' (by have := Fact.out (p := 2 < width); omega)
    have h12 : rvbWitness1D ((1 : ZMod width) + 1) = rvbWitness1D (1 : ZMod width) := by
      have h2 : ((1 : ZMod width) + 1).val = 2 := by
        rw [show (1 : ZMod width) + 1 = ((2 : ℕ) : ZMod width) from by norm_num,
          ZMod.val_natCast_of_lt Fact.out]
      simp [rvbWitness1D, h1val, h2]
    have hone (y : ZMod height) : c.val.1 (1, y) = false := by
      by_contra htrue; apply hnz; refine Finset.prod_eq_zero (Finset.mem_univ (1, y)) ?_
      simp [Bool.eq_true_of_not_eq_false htrue, rvbHorizWitness, h12, rvbSingletY_diag]
    have halt (x : ZMod width) (y : ZMod height) : c.val.1 (x + 1, y) = !c.val.1 (x, y) := by
      have hcount := c.property (x + 1, y); simp only [hvert, add_sub_cancel_right] at hcount
      generalize c.val.1 (x + 1, y) = p at hcount ⊢
      generalize c.val.1 (x, y) = q at hcount ⊢
      revert p q; decide
    apply hc; refine Subtype.ext (Prod.ext (funext fun ⟨x, y⟩ => ?_) (funext hvert))
    let f : ZMod width → Bool := fun z => c.val.1 (z, y) == (z.val % 2 == 0)
    have hf (z : ZMod width) : f (z + 1) = f z := by
      simp only [f, halt, zmod_mod_two_add_one hw]
      cases c.val.1 (z, y) <;> cases z.val % 2 == 0 <;> rfl
    have hconst : ∀ k : ℕ, f (1 + (k : ZMod width)) = f 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hf, ih]
    have hfx : f x = true := by
      have h := hconst (x - 1).val; simp only [ZMod.natCast_zmod_val, add_sub_cancel] at h
      exact h.trans (by simp [f, hone y, h1val])
    exact beq_iff_eq.mp hfx
  · simp

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
For positive `width` and even `height ≥ 4`, every flux sector at `rvbVertWitness` equals
$(-1)^{\mathrm{width}} \neq 0$. -/
theorem rvbFluxSector_rvbVertWitness [Fact (2 < height)] (hh : Even height) (a b : ZMod 2) :
    rvbFluxSector a b (rvbVertWitness (width := width) (height := height)) =
      (-1 : ℂ) ^ width := by
  unfold rvbFluxSector; rw [rvbSeamState_swap]; exact rvbFluxSector_rvbHorizWitness hh b a

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Non-vanishing of all four topological $\mathbb{Z}_2$ flux sectors on every even-area torus
with `width, height ≥ 3`. -/
theorem rvbFluxSector_ne_zero_of_even_mul [Fact (2 < width)] [Fact (2 < height)]
    (heven : Even (width * height)) (a b : ZMod 2) :
    rvbFluxSector (width := width) (height := height) a b ≠ 0 := fun h0 => by
  rcases Nat.even_mul.mp heven with hw | hh
  · have h := congrFun h0 (rvbHorizWitness (width := width) (height := height))
    rw [rvbFluxSector_rvbHorizWitness hw] at h; exact pow_ne_zero height (by norm_num) h
  · have h := congrFun h0 (rvbVertWitness (width := width) (height := height))
    rw [rvbFluxSector_rvbVertWitness hh] at h; exact pow_ne_zero width (by norm_num) h

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
On every torus with `width, height ≥ 3`, a flux sector is nonzero iff `width * height` is even. -/
theorem rvbFluxSector_ne_zero_iff [Fact (2 < width)] [Fact (2 < height)] (a b : ZMod 2) :
    rvbFluxSector (width := width) (height := height) a b ≠ 0 ↔ Even (width * height) :=
  ⟨fun hne => by_contra fun h =>
      hne (rvbFluxSector_eq_zero_of_odd_mul (Nat.not_even_iff_odd.mp h) a b),
    fun heven => rvbFluxSector_ne_zero_of_even_mul heven a b⟩

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
Non-vanishing of `rvbPEPS` on every even-area torus with `width, height ≥ 3`. -/
theorem stateCoeff_rvbPEPS_ne_zero_of_even_mul
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    (heven : Even (width * height)) : stateCoeff (rvbPEPS width height) ≠ 0 := by
  rw [← rvbFluxSector_zero_zero_eq_stateCoeff]; exact rvbFluxSector_ne_zero_of_even_mul heven 0 0

/-- Source: arXiv:2011.12127, Appendix A, lines 2440–2448; arXiv:1203.4816.
On every torus with `width, height ≥ 3`, `stateCoeff (rvbPEPS width height) ≠ 0` iff
`width * height` is even. -/
theorem stateCoeff_rvbPEPS_ne_zero_iff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)] :
    stateCoeff (rvbPEPS width height) ≠ 0 ↔ Even (width * height) := by
  rw [← rvbFluxSector_zero_zero_eq_stateCoeff]; exact rvbFluxSector_ne_zero_iff 0 0

end Sectors

end PEPS
end TNLean
