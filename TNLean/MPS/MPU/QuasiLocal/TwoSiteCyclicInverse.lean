/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.LocalAlgebra.RegionSumset
public import QICLean.ManyBody.Sites.GraphBall
public import TNLean.MPS.MPU.QuasiLocal.FiniteChainConjugation
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
import TNLean.MPS.MPU.QuasiLocal.CyclicConjugation
import TNLean.QCA.LocalAlgebra.IntervalSupport
import QICLean.ManyBody.Sites.Lattice.Ring
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant

/-!
# Boundary-free inverse support on the actual finite periodic chain

Forward singleton propagation through the seam reflects through the actual
finite MPU automorphism. Finite outside commutants recover inverse support
in the same ring neighbourhood of the target. The conclusion has no chain
boundary collars, no assumed inverse family, and no inverse standard form.
The supplied positive-block standard form is the only standard-form datum.

Source: arXiv:1703.09188, StandardForm/SF and eq:appendix-1,
lines 603–622 and 2300–2306.

**Scope restriction (supplied standard form):** These results consume actual MPU unitarity, a
positive block length and supplied two-site standard-form data, and their neighbourhoods are
measured in that block length. A general matrix product unitary is treated in
`SpinChain.exists_isQCA_of_isMPU`; see
`docs/paper-gaps/mpu_qca_complete_block_heisenberg_scope.tex`.
-/

@[expose] public section

open Fin.CommRing

namespace SpinChain

open SpinSystem

/-- The ring neighbourhood of an integer-labelled finite target, obtained
by numbering its actual ambient periodic chain. Source context:
arXiv:1703.09188, eq:appendix-1, lines 2300–2306. -/
noncomputable def finiteRingNeighbourhood (a : ℤ) (N : ℕ) [NeZero N]
    (J : Finset ℤ) (R : ℕ) : Finset ℤ := by
  classical
  exact (ManyBody.graphNeighborhood (SimpleGraph.cycleGraph N)
    (Finset.univ.filter fun (i : Fin N) ↦ (finiteChainSiteEquiv a N i).val ∈ J) R).image
      (fun i => (finiteChainSiteEquiv a N i).val)

/-- The numbered ring neighbourhood remains in its finite ambient chain.
Source context: arXiv:1703.09188, eq:appendix-1, lines 2300–2306. -/
theorem finiteRingNeighbourhood_subset (a : ℤ) (N : ℕ) [NeZero N]
    (J : Finset ℤ) (R : ℕ) : finiteRingNeighbourhood a N J R ⊆ finiteChainRegion a N := by
  classical
  rintro _ hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (finiteChainSiteEquiv a N i).property

/-- A buffered target has no wraparound in its fixed-radius ring
neighbourhood. Source context: arXiv:1703.09188, eq:appendix-1,
lines 2300–2306. -/
theorem finiteRingNeighbourhood_subset_regionSumset
    {a : ℤ} {N : ℕ} [NeZero N] (J : Finset ℤ) (R : ℕ)
    (hbuffer : ∀ x ∈ J, a + R ≤ x ∧ x + R < a + N) :
    finiteRingNeighbourhood a N J R ⊆
      regionSumset J (Finset.Icc (-(R : ℤ)) R) := by
  classical
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, hj, m, hm, hij⟩ := ManyBody.mem_graphNeighborhood_cycleGraph.mp hi
  have hbounds := hbuffer (finiteChainSiteEquiv a N j).val (Finset.mem_filter.mp hj).2
  simp only [finiteChainSiteEquiv_val] at hbounds
  have hm' := abs_le.mp hm
  let z : ℤ := j.val + m
  have hz₀ : 0 ≤ z := by dsimp [z]; omega
  have hzN : z < N := by dsimp [z]; omega
  have hcast : (z.toNat : Fin N) = (z : Fin N) := by
    have h := congrArg (fun t : ℤ => (t : Fin N)) (Int.toNat_of_nonneg hz₀)
    simpa only [Int.cast_natCast] using h
  have hiCast : i = (z.toNat : Fin N) := by
    calc
      i = j + (m : Fin N) := hij
      _ = (z : Fin N) := by simp only [z, Int.cast_add, Int.cast_natCast, Fin.cast_val_eq_self]
      _ = (z.toNat : Fin N) := hcast.symm
  have hiVal : (i.val : ℤ) = z := by
    have hzlt : z.toNat < N := by omega
    rw [hiCast, Fin.val_natCast, Nat.mod_eq_of_lt hzlt]
    exact Int.toNat_of_nonneg hz₀
  apply (mem_regionSumset _ J _).mpr
  refine ⟨(finiteChainSiteEquiv a N j).val, (Finset.mem_filter.mp hj).2, m, ?_, ?_⟩
  · simpa only [Finset.mem_Icc] using hm'
  · simp only [finiteChainSiteEquiv_val, hiVal]
    dsimp [z]
    omega

/-- Every actual inverse finite conjugate has the same uniform ring-radius
support bound as the forward singleton action. No inverse standard form,
inverse support, or inverse compatibility is a hypothesis. The ambient
ring has at least the supplied standard-form window length.
Source: arXiv:1703.09188, StandardForm/SF and eq:appendix-1,
lines 603–622 and 2300–2306. -/
theorem finiteChainConjugation_symm_mem_range_ringNeighbourhood
    {d D ℓ r N : ℕ} [NeZero N] {U : MPOTensor d D} (hU : MPOTensor.IsMPU U)
    (k : ℕ) (hk : 0 < k) (hN : 3 * (2 * k) ≤ N) (a : ℤ)
    {u : Matrix (Fin ℓ × Fin r) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ}
    {v : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) (Fin r × Fin ℓ) ℂ}
    (S : MPOTensor.TwoSiteStandardFormData ((U.blockOp k).blockOp 2) u v)
    {J : Finset ℤ} (hJ : J ⊆ finiteChainRegion a N) (B : LocalAlgebra (Fin d) J) :
    (finiteChainConjugation hU (by omega : 1 < N) a).symm (localInclusion hJ B) ∈
      Set.range (localInclusion (X := fun _ : ℤ ↦ Fin d)
        (finiteRingNeighbourhood_subset a N J (4 * k))) := by
  classical
  have hd : d ≠ 0 := by
    obtain ⟨f⟩ := S.phys_nonempty
    exact (Fin.pos (f ⟨0, hk⟩)).ne'
  let : NeZero d := ⟨hd⟩
  let E := finiteChainSiteEquiv a N
  let T : Finset (Fin N) := Finset.univ.filter fun i ↦ (E i).val ∈ J
  apply inverse_mem_range_localInclusion_of_forward_commute
    (finiteRingNeighbourhood_subset a N J (4 * k))
    (finiteChainConjugation hU (by omega : 1 < N) a) (localInclusion hJ B)
  intro x hx C
  have hxΓ := (Finset.mem_sdiff.mp hx).1
  let ix := E.symm ⟨x, hxΓ⟩
  have hsingle : ({x} : Finset ℤ) ⊆ finiteChainRegion a N :=
    Finset.singleton_subset_iff.mpr hxΓ
  have hC : intervalCoordinates (Fin d) a N (localInclusion hsingle C) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin d) ({ix} : Finset (Fin N)) := by
    apply ManyBody.supportedOperators_mono ?_
      (intervalCoordinates_localInclusion_mem_supportedOperators hsingle C)
    intro j hj
    apply Finset.mem_singleton.mpr
    apply E.injective
    apply Subtype.ext
    simpa only [ix,
        Equiv.apply_symm_apply] using Finset.mem_singleton.mp (Finset.mem_filter.mp hj).2
  have hF := MPOTensor.mpo_conjugation_mem_supportedOperators_singleton hU k hk hN S ix hC
  have hB := intervalCoordinates_localInclusion_mem_supportedOperators hJ B
  have hDisjoint :
      Disjoint T (ManyBody.graphNeighborhood (SimpleGraph.cycleGraph N) {ix} (4 * k)) := by
    rw [Finset.disjoint_left]
    intro j hj hnear
    obtain ⟨y, hy, m, hm, hjy⟩ := ManyBody.mem_graphNeighborhood_cycleGraph.mp hnear
    obtain rfl := Finset.mem_singleton.mp hy
    have hix : ix ∈ ManyBody.graphNeighborhood (SimpleGraph.cycleGraph N) T (4 * k) := by
      refine ManyBody.mem_graphNeighborhood_cycleGraph.mpr ⟨j, hj, -m, ?_, ?_⟩
      · simpa only [abs_neg] using hm
      · rw [hjy]
        push_cast
        ring
    apply (Finset.mem_sdiff.mp hx).2
    apply Finset.mem_image.mpr
    refine ⟨ix, hix, ?_⟩
    simp only [ix, E, Equiv.apply_symm_apply]
  have hCommute := ManyBody.commute_of_mem_supportedOperators_of_disjoint hB hF hDisjoint
  rw [commute_iff_eq]
  apply EquivLike.injective (intervalCoordinates (Fin d) a N)
  simpa only [map_mul, intervalCoordinates_finiteChainConjugation] using hCommute.eq

end SpinChain
