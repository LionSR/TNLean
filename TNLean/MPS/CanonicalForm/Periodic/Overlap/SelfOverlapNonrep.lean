/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.MixedMap.Basic
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.Algebra.TracePowers
import TNLean.MPS.CanonicalForm.Periodic.Blocking.Spectrum
import TNLean.MPS.CanonicalForm.Periodic.PeripheralMultiplicity
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Kraus.Transfer
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Self-overlap and non-repetition for a periodic block

Both statements follow from the multiplicities of the peripheral eigenvalues of the transfer map
and hold for every irreducible block of spectral radius one, without a normalization.

## Main results

* `MPSTensor.IsSpectrallyPeriodic.tendsto_mpvOverlap_self`: the squared norm of the matrix product
  vector tends to the period along its multiples.
* `MPSTensor.IsSpectrallyPeriodic.blocksNotGaugePhaseEquiv_of_sameMPV_block`: the irreducible blocks
  of the blocked tensor are pairwise not repeated, for every blocking length.

## References

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, lines 404--423, 444, 594 and Appendix A.
-/

public section

open MPTensor Filter
open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ}

open scoped Matrix.Norms.Operator in
/-- The eigenvalues of the transfer map have modulus at most its spectral radius. -/
private theorem IsSpectrallyPeriodic.norm_le_one {D m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) {z : ℂ} (hz : Module.End.HasEigenvalue (Kraus.mapLM A) z) :
    ‖z‖ ≤ 1 := by
  have hmem : z ∈ spectrum ℂ (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
      (Kraus.mapLM A)) := by
    rw [AlgEquiv.spectrum_eq]
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hz
  have h : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ
      (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ) (Kraus.mapLM A)) := by
    rw [spectralRadius]
    exact le_iSup₂ (α := ENNReal) (f := fun k _ ↦ ‖k‖ₑ) z
      (spectrum_subset_quasispectrum ℂ _ hmem)
  rw [hA.spectral_radius_one] at h
  exact_mod_cast h

private theorem IsSpectrallyPeriodic.norm_le_one_block {D m p : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) (hp : 0 < p) {z : ℂ}
    (hz : Module.End.HasEigenvalue (Kraus.mapLM (Kraus.block A p)) z) : ‖z‖ ≤ 1 := by
  rw [Kraus.transferMap_block, Module.End.hasEigenvalue_iff_mem_spectrum,
    spectrum.map_pow_of_pos (𝕜 := ℂ) (a := Kraus.mapLM A) hp] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg w)
    (hA.norm_le_one (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hw))

/-- **Self-overlap of a periodic block.** Along the multiples of its period `m`, the squared norm of
the matrix product vector of an irreducible block of spectral radius one tends to `m`.

The squared norm at length `N` is the trace of the `N`-th power of the transfer map, hence the sum
of the `N`-th powers of its eigenvalues. At `N = m * k` each of the `m` peripheral eigenvalues
contributes `1`, and the other eigenvalues have modulus less than one.

Source: arXiv:1708.00029, Proposition `equal-or-orthogonal-generalized`, line 594, and the first
display of Appendix A. -/
theorem IsSpectrallyPeriodic.tendsto_mpvOverlap_self {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) :
    Tendsto (fun k ↦ mpvOverlap A A (m * k)) atTop (nhds (m : ℂ)) := by
  classical
  let f : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) := Kraus.mapLM A
  have hmem (z : ℂ) : z ∈ f.charpoly.roots ↔ f.HasEigenvalue z := by
    rw [Polynomial.mem_roots f.charpoly_monic.ne_zero, Module.End.hasEigenvalue_iff_isRoot_charpoly]
  have hroots {z : ℂ} (hz : f.HasEigenvalue z) (h1 : ‖z‖ = 1) : z ^ m = 1 := by
    have : z ∈ peripheralEigenvalues (Kraus.mapLM A) := ⟨hz, h1⟩
    rwa [hA.peripheral_eq] at this
  have hterm : ∀ z ∈ f.charpoly.roots.toFinset,
      Tendsto (fun k ↦ (f.charpoly.roots.count z : ℂ) * z ^ (m * k)) atTop
        (nhds (if z ^ m = 1 then 1 else 0)) := by
    intro z hz
    have hz' := (hmem z).mp (Multiset.mem_toFinset.mp hz)
    split_ifs with h
    · have hc : f.charpoly.roots.count z = 1 := by
        rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
        exact hA.finrank_maxGenEigenspace_eq_one h
      simp [hc, pow_mul, h]
    · have hlt : ‖z ^ m‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg z)
          (lt_of_le_of_ne (hA.norm_le_one hz') fun h1 ↦ h (hroots hz' h1))
          hA.period_pos.ne'
      simpa [pow_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul
        (f.charpoly.roots.count z : ℂ)
  have hsum := tendsto_finsetSum _ hterm
  have hcard : (∑ z ∈ f.charpoly.roots.toFinset, if z ^ m = 1 then (1 : ℂ) else 0) = m := by
    have hset : f.charpoly.roots.toFinset.filter (· ^ m = 1) = Polynomial.nthRootsFinset m 1 := by
      ext z
      rw [Finset.mem_filter, Multiset.mem_toFinset, hmem,
        Polynomial.mem_nthRootsFinset hA.period_pos, and_iff_right_iff_imp]
      intro hz
      have : z ∈ peripheralEigenvalues (Kraus.mapLM A) := by rw [hA.peripheral_eq]; exact hz
      exact this.1
    rw [Finset.sum_boole, hset,
      (Complex.isPrimitiveRoot_exp m hA.period_pos.ne').card_nthRootsFinset]
  rw [hcard] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [← trace_mixedMapLM_pow_eq_mpvOverlap, Kraus.mixedMapLM_self]
  refine Eq.symm ((Module.End.trace_pow_eq_sum_roots_charpoly f _).trans ?_)
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]

/-- For `V(A) = ∑ᵤ V(Cᵤ)` and `V(B) = ∑ᵥ V(Dᵥ)`, the multiplicity of a nonzero number as an
eigenvalue of the mixed transfer map of `A` and `B` is the sum of its multiplicities for the mixed
transfer maps of all pairs `(Cᵤ, Dᵥ)`. -/
theorem finrank_maxGenEigenspace_mixedMapLM_eq_sum {D₁ D₂ r s : ℕ} {dimC : Fin r → ℕ}
    {dimD : Fin s → ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {C : (u : Fin r) → MPTensor α (Fin (dimC u))} {D : (v : Fin s) → MPTensor α (Fin (dimD v))}
    (hA : SameMPV A (toTensorFromBlocks (μ := fun _ ↦ 1) C))
    (hB : SameMPV B (toTensorFromBlocks (μ := fun _ ↦ 1) D)) {z : ℂ} (hz : z ≠ 0) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mixedMapLM A B) z) =
      ∑ x : Fin r × Fin s,
        Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mixedMapLM (C x.1) (D x.2)) z) := by
  refine Module.End.finrank_maxGenEigenspace_eq_sum_of_trace_pow_eq _
    (fun x : Fin r × Fin s ↦ Kraus.mixedMapLM (C x.1) (D x.2)) (fun k _ ↦ ?_) hz
  simp only [trace_mixedMapLM_rect_pow_eq_mpvOverlap, Fintype.sum_prod_type]
  exact mpvOverlap_eq_sum_of_sameMPV_toTensorFromBlocks_one A B C D hA hB k

/-- If `B i = ζ X A i X⁻¹` and `Y` is a fixed point of the transfer map of `A`, then `Y Xᴴ` is an
eigenvector of the mixed transfer map with eigenvalue `star ζ`. -/
private theorem hasEigenvalue_mixedMapLM_of_gaugePhase {D : ℕ} {A B : MPTensor α (Fin D)}
    (X : GL (Fin D) ℂ) {ζ : ℂ} (hX : ∀ i, B i = ζ • (X.val * A i * X⁻¹.val))
    (h : Module.End.HasEigenvalue (Kraus.mapLM A) 1) :
    Module.End.HasEigenvalue (Kraus.mixedMapLM A B) (star ζ) := by
  obtain ⟨Y, hY, hY0⟩ := h.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, one_smul] at hY
  have hinv : X.valᴴ * X⁻¹.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, X.inv_mul, Matrix.conjTranspose_one]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Y * X.valᴴ)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ hY0 ?_⟩
  · have hterm (i : α) : A i * (Y * X.valᴴ) * (B i)ᴴ = star ζ • (A i * Y * (A i)ᴴ * X.valᴴ) := by
      rw [hX, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.mul_smul]
      congr 1
      calc _ = A i * Y * (X.valᴴ * X⁻¹.valᴴ) * (A i)ᴴ * X.valᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hinv, Matrix.mul_one]
    rw [Kraus.mixedMapLM_apply]
    simp only [hterm]
    rw [← Finset.smul_sum, ← Finset.sum_mul, ← Kraus.transferMap_apply, hY]
  · calc Y = Y * X.valᴴ * X⁻¹.valᴴ := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]

/-- If two tensors whose transfer maps have the eigenvalue one are related by a similarity and a
scalar, then their mixed transfer map has a nonzero eigenvalue `ζ`, and the one for the exchanged
pair has the eigenvalue `ζ⁻¹`. -/
theorem exists_hasEigenvalue_mixedMapLM_of_gaugePhaseEquiv {D₁ D₂ : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (hdim : D₁ = D₂)
    (h : GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (hA : Module.End.HasEigenvalue (Kraus.mapLM A) 1)
    (hB : Module.End.HasEigenvalue (Kraus.mapLM B) 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ Module.End.HasEigenvalue (Kraus.mixedMapLM A B) ζ ∧
      Module.End.HasEigenvalue (Kraus.mixedMapLM B A) ζ⁻¹ := by
  subst hdim
  obtain ⟨X, ζ, hζ, hX⟩ := h
  refine ⟨star ζ, star_ne_zero.mpr hζ, hasEigenvalue_mixedMapLM_of_gaugePhase X hX hA, ?_⟩
  rw [← star_inv₀]
  exact hasEigenvalue_mixedMapLM_of_gaugePhase X⁻¹
    (fun i ↦ by simp [hX i, Matrix.mul_assoc, hζ]) hB

/-- **The blocks of a blocked periodic block are not repeated.** Let `A` be an irreducible block of
spectral radius one and period `m`, let `p > 0` and `r = gcd m p`. If the matrix product vectors of
the blocked tensor are those of a direct sum of `r` irreducible blocks of spectral radius one and
period `m / r`, then no two of these blocks are related by a similarity and a scalar.

At an `m / r`-th root of unity the `p`-th power of the transfer map has multiplicity `r`. The `r`
blocks already contribute one each, so the mixed transfer map of two different blocks has no such
eigenvalue. A similarity with scalar `ζ` would give it the eigenvalue `star ζ`, and its inverse the
eigenvalue `star ζ⁻¹` for the exchanged pair; since no eigenvalue exceeds one in modulus, `|ζ| = 1`,
and `star ζ` is an `m / r`-th root of unity.

Source: arXiv:1708.00029, Lemma `bdcf`, lines 409--421, for multiples `p` of `m`, and line 444 for
arbitrary `p`. The source argues with the fixed points of the transfer map; see
`docs/paper-gaps/dccsp17_periodic_overlap_route_alignment.tex`. -/
theorem IsSpectrallyPeriodic.blocksNotGaugePhaseEquiv_of_sameMPV_block {D m p r : ℕ}
    {A : MPTensor α (Fin D)} (hA : IsSpectrallyPeriodic m A) (hp : 0 < p) (hr : r = m.gcd p)
    {dim : Fin r → ℕ} {B : (k : Fin r) → MPTensor (Fin p → α) (Fin (dim k))}
    (hB : ∀ k, IsSpectrallyPeriodic (m / r) (B k))
    (h : SameMPV (Kraus.block A p) (toTensorFromBlocks (μ := fun _ ↦ 1) B)) :
    BlocksNotGaugePhaseEquiv B := by
  classical
  intro u v huv hdim hGPE
  let n (z : ℂ) (x : Fin r × Fin r) : ℕ :=
    Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mixedMapLM (B x.1) (B x.2)) z)
  have hpos {x : Fin r × Fin r} {z : ℂ}
      (hz : Module.End.HasEigenvalue (Kraus.mixedMapLM (B x.1) (B x.2)) z) : 0 < n z x := by
    simp only [n, LinearMap.finrank_maxGenEigenspace_eq, Polynomial.rootMultiplicity_pos
      (LinearMap.charpoly_monic _).ne_zero]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hz
  -- an eigenvalue of a mixed transfer map is one of the blocked transfer map
  have hblock {x : Fin r × Fin r} {z : ℂ} (hz0 : z ≠ 0)
      (hz : Module.End.HasEigenvalue (Kraus.mixedMapLM (B x.1) (B x.2)) z) :
      Module.End.HasEigenvalue (Kraus.mapLM (Kraus.block A p)) z := by
    have hle : 0 < Module.finrank ℂ
        (Module.End.maxGenEigenspace (Kraus.mapLM (Kraus.block A p)) z) := by
      rw [← Kraus.mixedMapLM_self, finrank_maxGenEigenspace_mixedMapLM_eq_sum h h hz0]
      exact (hpos hz).trans_le
        (Finset.single_le_sum (f := n z) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x))
    rw [LinearMap.finrank_maxGenEigenspace_eq, Polynomial.rootMultiplicity_pos
      (LinearMap.charpoly_monic _).ne_zero] at hle
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hle
  have hone (k) : Module.End.HasEigenvalue (Kraus.mapLM (B k)) 1 :=
    ((hB k).peripheral_eq.ge (one_pow _ : (1 : ℂ) ^ (m / r) = 1)).1
  obtain ⟨ζ, hζ, h1, h2⟩ :=
    exists_hasEigenvalue_mixedMapLM_of_gaugePhaseEquiv hdim hGPE (hone u) (hone v)
  have hζ1 : ‖ζ‖ = 1 := by
    have a1 := hA.norm_le_one_block hp (hblock (x := (u, v)) hζ h1)
    have a2 := hA.norm_le_one_block hp (hblock (x := (v, u)) (inv_ne_zero hζ) h2)
    rw [norm_inv] at a2
    exact le_antisymm a1 ((inv_le_one₀ (norm_pos_iff.mpr hζ)).mp a2)
  have hroot : ζ ∈ peripheralEigenvalues (Kraus.mapLM (Kraus.block A p)) :=
    ⟨hblock (x := (u, v)) hζ h1, hζ1⟩
  rw [peripheralEigenvalues_block A hp, hA.peripheral_eq,
    Complex.image_pow_setOf_pow_eq_one hA.period_pos] at hroot
  -- the diagonal pairs exhaust the multiplicity at `ζ`
  have hsum := finrank_maxGenEigenspace_mixedMapLM_eq_sum h h hζ
  rw [Kraus.mixedMapLM_self, Kraus.transferMap_block, hA.finrank_maxGenEigenspace_pow hp hroot,
    ← hr] at hsum
  have hdiag (k : Fin r) : n ζ (k, k) = 1 := by
    have h := (hB k).finrank_maxGenEigenspace_eq_one (z := ζ) (by rw [hr]; exact hroot)
    rwa [← Kraus.mixedMapLM_self] at h
  let e : Fin r ↪ Fin r × Fin r := ⟨fun k ↦ (k, k), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hlt : ∑ k, n ζ (k, k) < ∑ x, n ζ x :=
    (Finset.sum_map Finset.univ e (n ζ)).symm.trans_lt <|
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ (u, v))
        (fun hx ↦ by
          obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hx
          exact huv ((congrArg Prod.fst hk).symm.trans (congrArg Prod.snd hk)))
        (hpos h1) fun _ _ _ ↦ Nat.zero_le _
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hlt
  exact hlt.ne hsum

end MPSTensor
