/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Regular.RegionEntanglementBound
public import QICLean.ManyBody.Thermal.MutualInformation
import QICLean.Entropy.StrongSubadditivity.MutualInformationDataProcessing
import QICLean.Entropy.VonNeumann.Bipartite
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import QICLean.ManyBody.Entropy.RegionEntropy

/-!
# The area law for mixed projected entangled pair states

A mixed PEPS is obtained from a pure one by tracing out an ancilla at every site. The mutual
information between a region and its complement is at most twice the sum of the logarithms of the
bond dimensions which cross the cut, on every finite graph.

## Main results

* `ManyBody.stateMutualInformation_ancillaryTrace_le`: tracing out one ancilla at every site does
  not increase the mutual information between a region and its complement.
* `TNLean.PEPS.stateMutualInformation_mixedDensity_le_boundary`: the area law.

## References

* M. M. Wolf, F. Verstraete, M. B. Hastings, J. I. Cirac, *Area laws in quantum systems: mutual
  information and correlations*, arXiv:0704.3906, eq. `PEPSarea`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open ManyBody.GlobalMarkov

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X K : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (K v)] [∀ v, DecidableEq (K v)]

/-- The partial trace over an ancilla `K v` at every site `v`. -/
noncomputable def ancillaryTrace
    (Φ : Matrix (Config fun v ↦ X v × K v) (Config fun v ↦ X v × K v) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  let pair (p : Config X × Config K) : Config fun v ↦ X v × K v := fun v ↦ (p.1 v, p.2 v)
  Matrix.partialTraceRight (Φ.submatrix pair pair)

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (K v)] in
theorem ancillaryTrace_posSemidef [∀ v, Finite (X v)]
    {Φ : Matrix (Config fun v ↦ X v × K v) (Config fun v ↦ X v × K v) ℂ} (hΦ : Φ.PosSemidef) :
    (ancillaryTrace Φ).PosSemidef :=
  (hΦ.submatrix _).partialTraceRight

/-- The mutual information between a region and its complement in the coordinates of the cut. -/
private theorem stateMutualInformation_compl {ρ : Matrix (Config X) (Config X) ℂ}
    (hρ : ρ.IsHermitian) (R : Finset V) {m n : ℕ} (e : Fin m ≃ RegionConfig X R)
    (f : Fin n ≃ ComplConfig X R) :
    stateMutualInformation ρ hρ R Rᶜ =
      mutualInformation (ρ.submatrix ((cutEquiv X R).symm ∘ e.prodCongr f)
        ((cutEquiv X R).symm ∘ e.prodCongr f)) (hρ.submatrix _) := by
  have hc := hρ.submatrix (cutEquiv X R).symm
  have h := Entropy.mutualInformation_submatrix_prod_equiv e f _ hc
  rw [vonNeumannEntropy_submatrix_equiv (cutEquiv X R).symm ρ hρ] at h
  refine Eq.trans ?_ h.symm
  have hu : regionEntropyOf ρ hρ (R ∪ Rᶜ) = vonNeumannEntropy ρ hρ := by
    rw [Finset.union_compl, regionEntropyOf_univ]
  have hR : regionEntropyOf ρ hρ Rᶜ =
      vonNeumannEntropy _ (Matrix.partialTraceLeft_isHermitian hc) :=
    (vonNeumannEntropy_congr ((regionMatrix_compl_eq_partialTraceLeft X ρ R).trans
      (Matrix.reindex_apply _ _ _)) _ ((Matrix.partialTraceLeft_isHermitian hc).submatrix _)).trans
        (vonNeumannEntropy_submatrix_equiv _ _ _)
  rw [stateMutualInformation, hu, hR]
  rfl

/-- **Tracing out one ancilla at every site does not increase the mutual information** between a
region and its complement. This is the step from pure to mixed PEPS in arXiv:0704.3906,
eq. `PEPSarea`. -/
theorem stateMutualInformation_ancillaryTrace_le
    {Φ : Matrix (Config fun v ↦ X v × K v) (Config fun v ↦ X v × K v) ℂ} (hΦ : Φ.PosSemidef)
    (h1 : Φ.trace = 1) (R : Finset V) :
    stateMutualInformation (ancillaryTrace Φ) (ancillaryTrace_posSemidef hΦ).isHermitian R Rᶜ ≤
      stateMutualInformation Φ hΦ.isHermitian R Rᶜ := by
  classical
  let split (P : V → Prop) : (∀ v : {v // P v}, X v × K v) ≃
      (∀ v : {v // P v}, X v) × (∀ v : {v // P v}, K v) :=
    ⟨fun g ↦ (fun v ↦ (g v).1, fun v ↦ (g v).2), fun p v ↦ (p.1 v, p.2 v),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let a := (Fintype.equivFin (RegionConfig X R)).symm
  let b := (Fintype.equivFin (ComplConfig X R)).symm
  let a' := (Fintype.equivFin (RegionConfig (fun v ↦ X v × K v) R)).symm
  let b' := (Fintype.equivFin (ComplConfig (fun v ↦ X v × K v) R)).symm
  let S := Matrix.partialTraceRightLM ∘ₗ Matrix.equivReindexMap
    ((a'.trans (split (· ∈ R))).trans (a.symm.prodCongr (Equiv.refl _)))
  let T := Matrix.partialTraceRightLM ∘ₗ Matrix.equivReindexMap
    ((b'.trans (split (· ∉ R))).trans (b.symm.prodCongr (Equiv.refl _)))
  have hS : IsChannel S := isChannel_comp (Matrix.equivReindexMap_isChannel _)
    Matrix.partialTraceRightLM_isChannel
  have hT : IsChannel T := isChannel_comp (Matrix.equivReindexMap_isChannel _)
    Matrix.partialTraceRightLM_isChannel
  rw [stateMutualInformation_compl _ R a b, stateMutualInformation_compl _ R a' b']
  have hpos := hΦ.submatrix ((cutEquiv _ R).symm ∘ a'.prodCongr b')
  have htr : (Φ.submatrix ((cutEquiv _ R).symm ∘ a'.prodCongr b')
      ((cutEquiv _ R).symm ∘ a'.prodCongr b')).trace = 1 :=
    (Matrix.trace_submatrix_equiv ((a'.prodCongr b').trans (cutEquiv _ R).symm) Φ).trans h1
  refine le_of_eq_of_le ?_ (hS.mutualInformation_tensorMapBoth_le hT _ hpos htr)
  congr 1
  ext ⟨i, x⟩ ⟨j, y⟩
  have hpair (p : RegionConfig X R) (q : ComplConfig X R) (u : RegionConfig K R)
      (w : ComplConfig K R) :
      (fun v ↦ ((cutEquiv X R).symm (p, q) v, (cutEquiv K R).symm (u, w) v)) =
        (cutEquiv (fun v ↦ X v × K v) R).symm (fun v ↦ (p v, u v), fun v ↦ (q v, w v)) := by
    funext v
    by_cases hv : v ∈ R <;> simp [Equiv.piEquivPiSubtypeProd, hv]
  calc
    _ = ∑ p : RegionConfig K R × ComplConfig K R,
        Φ (fun v ↦ ((cutEquiv X R).symm (a i, b x) v, (cutEquiv K R).symm p v))
          (fun v ↦ ((cutEquiv X R).symm (a j, b y) v, (cutEquiv K R).symm p v)) :=
      ((cutEquiv K R).symm.sum_comp fun κ : Config K ↦
        Φ (fun v ↦ ((cutEquiv X R).symm (a i, b x) v, κ v))
          (fun v ↦ ((cutEquiv X R).symm (a j, b y) v, κ v))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp only [hpair]
      change _ = ∑ w : ComplConfig K R, ∑ u : RegionConfig K R, Φ
        ((cutEquiv _ R).symm (a' (a'.symm fun v ↦ (a i v, u v)), b' (b'.symm fun v ↦ (b x v, w v))))
        ((cutEquiv _ R).symm (a' (a'.symm fun v ↦ (a j v, u v)), b' (b'.symm fun v ↦ (b y v, w v))))
      simp only [Equiv.apply_symm_apply]

end ManyBody

namespace TNLean.PEPS

open ManyBody

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d k : ℕ}

/-- The pure state of a PEPS whose site index is a physical index together with an ancilla,
normalized to trace one. -/
noncomputable def purifiedDensity (A : Tensor Γ (d * k)) :
    Matrix (Config fun _ : V ↦ Fin d × Fin k) (Config fun _ : V ↦ Fin d × Fin k) ℂ :=
  let ψ : (Config fun _ : V ↦ Fin d × Fin k) → ℂ := fun σ ↦ stateCoeff A (finProdFinEquiv ∘ σ)
  (Matrix.vecMulVec ψ (star ψ)).trace⁻¹ • Matrix.vecMulVec ψ (star ψ)

/-- The normalized state of a mixed PEPS: the site tensors are completely positive maps from the
virtual to the physical space, whose Kraus index is the ancilla that is traced out.
Source: arXiv:0704.3906, the paragraph of eq. `PEPSarea`. -/
noncomputable def mixedDensity (A : Tensor Γ (d * k)) :
    Matrix (Config fun _ : V ↦ Fin d) (Config fun _ : V ↦ Fin d) ℂ :=
  ancillaryTrace (X := fun _ ↦ Fin d) (K := fun _ ↦ Fin k) (purifiedDensity A)

theorem purifiedDensity_posSemidef (A : Tensor Γ (d * k)) : (purifiedDensity A).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star
    (fun σ : Config fun _ : V ↦ Fin d × Fin k ↦ stateCoeff A (finProdFinEquiv ∘ σ))
  exact h.smul (inv_nonneg.mpr h.trace_nonneg)

theorem mixedDensity_posSemidef (A : Tensor Γ (d * k)) : (mixedDensity A).PosSemidef :=
  ancillaryTrace_posSemidef (purifiedDensity_posSemidef A)

/-- **The area law for mixed PEPS.** On a finite graph, the mutual information between a region
and its complement in the normalized state of a nonzero mixed PEPS is at most twice the sum of the
logarithms of the bond dimensions on the boundary. Source: arXiv:0704.3906, eq. `PEPSarea`, where
all bonds have dimension `D` and the bound is `2 |∂A| log D`. -/
theorem stateMutualInformation_mixedDensity_le_boundary (A : Tensor Γ (d * k)) (R : Finset V)
    (hA : stateCoeff A ≠ 0) :
    stateMutualInformation (mixedDensity A) (mixedDensity_posSemidef A).isHermitian R Rᶜ ≤
      2 * ∑ e : {e : Edge Γ // IsRegionBoundaryEdge R e}, Real.log (A.bondDim e.val : ℝ) := by
  let ψ : (Config fun _ : V ↦ Fin d × Fin k) → ℂ := fun σ ↦ stateCoeff A (finProdFinEquiv ∘ σ)
  let s : (V → Fin d × Fin k) ≃ (V → Fin (d * k)) := Equiv.piCongrRight fun _ ↦ finProdFinEquiv
  have hψ : ψ ≠ 0 := fun h ↦ hA <| funext fun σ ↦ by
    have h' : stateCoeff A (s (s.symm σ)) = 0 := congrFun h (s.symm σ)
    rwa [s.apply_symm_apply] at h'
  let φ : EuclideanSpace ℂ (Config fun _ : V ↦ Fin d × Fin k) :=
    (‖WithLp.toLp 2 ψ‖ : ℂ)⁻¹ • WithLp.toLp 2 ψ
  have hφ : ‖φ‖ = 1 := by
    exact norm_smul_inv_norm (𝕜 := ℂ) (x := WithLp.toLp 2 ψ) (by simpa using hψ)
  have hnorm (χ : EuclideanSpace ℂ (Config fun _ : V ↦ Fin d × Fin k)) :
      (Matrix.vecMulVec χ.ofLp (star χ.ofLp)).trace = ((‖χ‖ ^ 2 : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.vecMulVec_apply, EuclideanSpace.norm_sq_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hP : purifiedDensity A = Matrix.vecMulVec φ.ofLp (star φ.ofLp) := by
    have h := hnorm (WithLp.toLp 2 ψ)
    dsimp only at h
    change (Matrix.vecMulVec ψ (star ψ)).trace⁻¹ • Matrix.vecMulVec ψ (star ψ) = _
    rw [h]
    ext σ τ
    simp [φ, Matrix.vecMulVec_apply]
    ring
  have hpos := purifiedDensity_posSemidef A
  have htr : (purifiedDensity A).trace = 1 := by rw [hP, hnorm, hφ]; simp
  refine (stateMutualInformation_ancillaryTrace_le hpos htr R).trans ?_
  have hS (T : Finset V) : regionEntropyOf (purifiedDensity A) hpos.isHermitian T =
      regionEntropy φ T := vonNeumannEntropy_congr (by rw [hP]; rfl) _ _
  obtain ⟨hρ, -, hle⟩ := entropy_normalizedRegionReducedDensity_le_boundary A R hA
  have hR : regionEntropy φ R = vonNeumannEntropy _ hρ := by
    let f : RegionConfig (fun _ : V ↦ Fin d × Fin k) R ≃ RegionPhysicalConfig (d := d * k) R :=
      Equiv.piCongrRight fun _ ↦ finProdFinEquiv
    let g : ComplConfig (fun _ : V ↦ Fin d × Fin k) R ≃
        RegionPhysicalConfig (d := d * k) (Finset.univ \ R) :=
      ((Equiv.piCongrRight fun _ ↦ finProdFinEquiv).trans (complementEquiv (fun _ ↦ _) R)).trans
        (configurationCongr (fun _ ↦ _) (Finset.compl_eq_univ_sdiff R))
    have hf (x : RegionConfig (fun _ : V ↦ Fin d × Fin k) R) (c) :
        s ((cutEquiv _ R).symm (x, c)) = (regionConfigEquiv (d := d * k) R).symm (f x, g c) := by
      funext v
      by_cases hv : v ∈ R <;>
        simp [s, f, g, regionConfigEquiv, assembleRegionσ, Equiv.piEquivPiSubtypeProd,
          complementEquiv, configurationCongr_apply, hv]
    have ht : (regionReducedDensity A R).trace = (Matrix.vecMulVec ψ (star ψ)).trace := by
      rw [regionReducedDensity, Matrix.trace_partialTraceRight]
      exact ((s.trans (regionConfigEquiv (d := d * k) R)).sum_comp _).symm.trans
        (Finset.sum_congr rfl fun σ _ ↦ by simp [Matrix.vecMulVec_apply, ψ, s]; rfl)
    have hm : regionState φ R = (normalizedRegionReducedDensity A R).submatrix f f := by
      ext x y
      change regionMatrix (Matrix.vecMulVec φ.ofLp (star φ.ofLp)) R x y = _
      rw [← hP, regionMatrix_apply, Matrix.submatrix_apply, normalizedRegionReducedDensity, ht,
        Matrix.smul_apply, regionReducedDensity, Matrix.partialTraceRight_apply, ← g.sum_comp,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Matrix.vecMulVec_apply, Function.comp_apply, Pi.star_apply, ← hf]
      rfl
    exact (vonNeumannEntropy_congr hm _ (hρ.submatrix f)).trans
      (vonNeumannEntropy_submatrix_equiv f _ hρ)
  rw [stateMutualInformation, hS, hS, hS, Finset.union_compl, regionEntropy_univ _ φ hφ,
    regionEntropy_compl, hR]
  linarith

end TNLean.PEPS
