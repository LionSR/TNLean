/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.Merging.ExactUniformMerging
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Model.Unitary
public import QICLean.Circuit.Gate.TwoLevel
public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# A physical qudit circuit for success attenuation

The binary attenuation rotation is placed on physical levels zero and one of
a qudit of dimension `d ≥ 2`, and acts as the identity on the other levels.
Its initialized first column is exactly
`t |0⟩ + sqrt (1 - t²) |1⟩`. The physical matrix is unitary whenever `t² ≤ 1`.
Placed at any site of an open chain it is a one-site unitary, so it is a
product of gates on neighbouring pairs of every cost, including cost zero,
with its phase retained.

For the prescribed merger attenuation, feasibility is derived from the exact
amplification budget. No rotation, unitary, circuit, or additional angle
witness is assumed. Source: the fixed-size attenuation primitive in Section 5
of `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`. This module proves the
physical primitive, separately from the complete recursive circuit theorem.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Matrix

namespace MPUCircuit

/-- The binary attenuation rotation on physical levels zero and one, extended
by the identity on the remaining qudit levels. -/
noncomputable def attenuationQuditRotation {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  twoLevel (Fin.castLE hd 0) (Fin.castLE hd 1) (Matrix.attenuationRotation t)

/-- The physical attenuation rotation is unitary on all qudit inputs. -/
theorem attenuationQuditRotation_mem_unitary {d : ℕ} (hd : 2 ≤ d)
    (t : ℝ) (ht : t ^ 2 ≤ 1) :
    attenuationQuditRotation hd t ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := by
  exact twoLevel_mem_unitary
    (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Fin.castLE_injective hd h))
    (Matrix.attenuationRotation_mem_unitaryGroup t ht)

/-- The initialized flag has exactly the two required real amplitudes. -/
theorem attenuationQuditRotation_mulVec_zero {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    attenuationQuditRotation hd t *ᵥ (Pi.single (Fin.castLE hd 0) (1 : ℂ)) =
      (t : ℂ) • Pi.single (Fin.castLE hd 0) (1 : ℂ) +
      (Real.sqrt (1 - t ^ 2) : ℂ) • Pi.single (Fin.castLE hd 1) (1 : ℂ) := by
  ext a
  rw [attenuationQuditRotation, twoLevel_mulVec_apply
    (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Fin.castLE_injective hd h))]
  simp [Matrix.attenuationRotation, Pi.single_apply, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

/-- The physically placed rotation is a one-site unitary, hence a product of
neighbouring-pair gates of every cost `K`.
Source: Section 5 of `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`. -/
theorem isGateProduct_placeAt_attenuationQuditRotation {d n : ℕ}
    (hd : 2 ≤ d) (k : Fin n) (t : ℝ) (ht : t ^ 2 ≤ 1) (K : ℕ) :
    IsGateProduct (Geometry.graph (SimpleGraph.pathGraph n)) K
      (ManyBody.placeAt (X := fun _ ↦ Fin d) k (attenuationQuditRotation hd t)) := by
  rw [← ManyBody.place_siteEquiv_eq_placeAt]
  exact IsGateProduct.place_singleton k
    (submatrix_equiv_mem_unitary.mpr (attenuationQuditRotation_mem_unitary hd t ht)) K

/-- The prescribed merger attenuation has a derived physical circuit, with no
additional angle or unitary hypothesis.
Source: Section 5 of `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`. -/
theorem isGateProduct_placeAt_mergingAttenuation {d n : ℕ}
    (hd : 2 ≤ d) (k : Fin n) (r : ℕ) (hr : 0 < r) (K : ℕ) :
    IsGateProduct (Geometry.graph (SimpleGraph.pathGraph n)) K
      (ManyBody.placeAt (X := fun _ ↦ Fin d) k
        (attenuationQuditRotation hd (mergingAttenuation r))) := by
  refine isGateProduct_placeAt_attenuationQuditRotation hd k _ ?_ K
  have ht := mergingAttenuation_pos_le_one r hr
  nlinarith [ht.1, ht.2]

end MPUCircuit
