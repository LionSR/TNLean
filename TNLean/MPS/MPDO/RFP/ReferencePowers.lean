/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReferenceBonds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Powers and support inverses of commuting bonds

Taking a positive integral power or inverting the nonzero spectrum at
each bond preserves the commuting product representation. Thus the
virtual dimension required for a periodic representation stays bounded
independently of the exponent.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 5 and 6.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor.CommutingBond

variable {N d : ℕ} (B : CommutingBond d)

/-- Power taken before placing the interaction on any ring. -/
noncomputable def power (q : ℕ) : CommutingBond d where
  bond := B.bond ^ q
  bond_pos := B.bond_pos.pow q
  bond_comm hN i j := by
    rw [placeAlong_pow, placeAlong_pow]
    have hc : Commute (B.bondAt hN i) (B.bondAt hN j) := B.bondAt_comm hN i j
    exact (hc.pow_pow q q).eq

private theorem list_prod_pow {l : List (ChainOperator d N)}
    (hc : l.Pairwise fun A C ↦ A * C = C * A) (q : ℕ) :
    (l.map (· ^ q)).prod = l.prod ^ q := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.pairwise_cons] at hc
    rw [List.map_cons, List.prod_cons, List.prod_cons, ih hc.2,
      (Commute.list_prod_right l A hc.1).mul_pow]

/-- Every power of the whole product can be taken bond by bond. -/
theorem power_product (q : ℕ) (hN : 2 ≤ N) :
    (B.power q).product hN = B.product hN ^ q := by
  rw [product, product, ← list_prod_pow (B.list_comm hN), List.map_ofFn]
  simp only [bondAt, power, placeAlong_pow, Function.comp_def]

/-- Invert the positive spectrum and keep zero on the kernel. -/
noncomputable def supportInverse : CommutingBond d where
  bond := cfc (fun x : ℝ ↦ x⁻¹) B.bond
  bond_pos := nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦
    inv_nonneg.mpr (spectrum_nonneg_of_nonneg B.bond_pos.nonneg hx))
  bond_comm hN i j := by
    rw [B.cfc_bondAt, B.cfc_bondAt]
    have hc : Commute (B.bondAt hN i) (B.bondAt hN j) := B.bondAt_comm hN i j
    exact ((hc.cfc_real _).symm.cfc_real _).symm.eq

private theorem inv_mul_sq {A : ChainOperator d N} (ha : A.PosSemidef) :
    cfc (fun x : ℝ ↦ x⁻¹) A * (A * A) = A := by
  have hf := A.finite_real_spectrum
  have hid := cfc_id' ℝ A (isHermitian_iff_isSelfAdjoint.mp ha.isHermitian)
  calc
    _ = cfc (fun x : ℝ ↦ x⁻¹) A *
        (cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x) A) := by rw [hid]
    _ = cfc (fun x : ℝ ↦ x) A := by
      rw [← cfc_mul _ _ A (hf.continuousOn _) (hf.continuousOn _),
        ← cfc_mul _ _ A (hf.continuousOn _) (hf.continuousOn _)]
      refine cfc_congr fun x _ ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    _ = A := hid

private theorem list_inv_mul_sq {l : List (ChainOperator d N)}
    (hp : ∀ A ∈ l, A.PosSemidef) (hc : l.Pairwise fun A C ↦ A * C = C * A) :
    (l.map (cfc (fun x : ℝ ↦ x⁻¹))).prod * (l.prod * l.prod) = l.prod := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.pairwise_cons] at hc
    have ht := ih (fun X hX ↦ hp X (List.mem_cons_of_mem _ hX)) hc.2
    have hsq : A * l.prod * (A * l.prod) = A * A * (l.prod * l.prod) := by
      simpa only [sq] using (Commute.list_prod_right l A hc.1).mul_pow 2
    have hd : Commute (A * A) (l.map (cfc (fun x : ℝ ↦ x⁻¹))).prod := by
      refine Commute.list_prod_right _ _ fun C hC ↦ ?_
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hC
      have ha : Commute A X := hc.1 X hX
      exact ((ha.mul_left ha).symm.cfc_real _).symm
    rw [List.map_cons, List.prod_cons, List.prod_cons, hsq, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (A * A), hd.symm.eq, Matrix.mul_assoc (A * A), ht,
      ← Matrix.mul_assoc, inv_mul_sq (hp A List.mem_cons_self)]

/-- Applying the bondwise support inverse undoes the product on every
invariant subspace on which that product is positive definite. -/
theorem supportInverse_product_mul (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix (Fin N → Fin d) ι ℂ}
    {G : Matrix ι ι ℂ} (hg : G.PosDef) (hv : B.product hN * V = V * G) :
    B.supportInverse.product hN * V = V * G⁻¹ := by
  have he : B.supportInverse.product hN * (B.product hN * B.product hN) = B.product hN := by
    have ht := list_inv_mul_sq (B.list_pos hN) (B.list_comm hN)
    rw [List.map_ofFn] at ht
    simpa only [product, bondAt, supportInverse, B.cfc_bondAt, Function.comp_def] using! ht
  have h := congrArg (fun Z ↦ Z * V) he
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hv, ← Matrix.mul_assoc (B.product hN), hv,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
  have hu := Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  have hc {X Y : Matrix (Fin N → Fin d) ι ℂ} (heq : X * G = Y * G) : X = Y := by
    simpa only [Matrix.mul_assoc, hu, Matrix.mul_one] using congrArg (fun Z ↦ Z * G⁻¹) heq
  have heq := congrArg (fun Z ↦ Z * G⁻¹) (hc h)
  rwa [Matrix.mul_assoc _ G, hu, Matrix.mul_one] at heq

end MPOTensor.CommutingBond
