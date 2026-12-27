/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Schmidt
public import TNLean.MPS.AreaLaw.FilteredWires.Path
public import QICLean.ManyBody.Sites.CutMatrix

/-!
# Lifting a Schmidt label to an arbitrary cut of a wire

The labels below exist on every physical wire, without a bond-dimension
hypothesis. We include all eigenvectors of the prefix marginal, retaining
multiplicities and zero eigenvalues.
-/

@[expose] public section

noncomputable section

open Finset Matrix ManyBody ContinuousLinearMap InnerProductSpace
open scoped Matrix Kronecker InnerProductSpace ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires.Schmidt

variable {L q : ℕ} {D : Finset (Fin L)}

/-- Local configurations and configurations on their complement. -/
abbrev In (q : ℕ) (D : Finset (Fin L)) := RegionConfig (fun _ ↦ Fin q) D

abbrev Out (q : ℕ) (D : Finset (Fin L)) := ComplConfig (fun _ ↦ Fin q) D

local notation "op" => (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q))

/-- The suffix action in the full basis. -/
def right (D : Finset (Fin L)) (K : Matrix (Out q D) (Out q D) ℂ) :=
  ((1 : Matrix (In q D) (In q D) ℂ) ⊗ₖ K).submatrix (cutEquiv (fun _ ↦ Fin q) D)
    (cutEquiv (fun _ ↦ Fin q) D)

theorem right_star {K : Matrix (Out q D) (Out q D) ℂ} (h : IsStarProjection K) :
    IsStarProjection (right D K) := by
  constructor
  · rw [IsIdempotentElem, right, submatrix_mul_equiv, ← mul_kronecker_mul,
      Matrix.one_mul, h.isIdempotentElem.eq]
  · have he : Kᴴ = K := h.isSelfAdjoint.star_eq
    change (right D K)ᴴ = _
    rw [right, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, he]

theorem right_mem (K : Matrix (Out q D) (Out q D) ℂ) :
    right D K ∈ supportedOperators (fun _ ↦ Fin q) Dᶜ := by
  let e := cutEquiv (fun _ ↦ Fin q) D
  have he (σ τ : Fin L → Fin q) :
      right D K σ τ = if (e σ).1 = (e τ).1 then K (e σ).2 (e τ).2 else 0 := by
    simp [right, kroneckerMap_apply, Matrix.one_apply, e]
  constructor
  · rintro σ τ ⟨i, hi, hne⟩
    rw [he, ite_eq_right (fun h ↦ hne (cutEquiv_fst_eq_iff.mp h i (by simpa using hi)))]
  · intro σ τ σ' τ' hσ hτ h h'
    have h₁ : (e σ).1 = (e τ).1 := cutEquiv_fst_eq_iff.mpr fun i hi ↦ h i (by simp [hi])
    have h₂ : (e σ').1 = (e τ').1 := cutEquiv_fst_eq_iff.mpr fun i hi ↦ h' i (by simp [hi])
    have h₃ : (e σ).2 = (e σ').2 := cutEquiv_snd_eq_iff.mpr fun i hi ↦ hσ i (mem_compl.mpr hi)
    have h₄ : (e τ).2 = (e τ').2 := cutEquiv_snd_eq_iff.mpr fun i hi ↦ hτ i (mem_compl.mpr hi)
    rw [he, he, ite_eq_left h₁, ite_eq_left h₂, h₃, h₄]

theorem cut_right (K : Matrix (Out q D) (Out q D) ℂ) (v : (Fin L → Fin q) → ℂ) :
    cutMatrix D (right D K *ᵥ v) = cutMatrix D v * Kᵀ := by
  have h : reindex (cutEquiv (fun _ ↦ Fin q) D) (cutEquiv (fun _ ↦ Fin q) D) (right D K) =
      (1 : Matrix (In q D) (In q D) ℂ) ⊗ₖ K := by
    ext x y
    simp [right]
  rw [cutMatrix_mulVec_of_cutOperator_eq_kronecker h, Matrix.one_mul]

theorem op_mem {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (h : X ∈ supportedOperators (fun _ ↦ Fin q) D) : op X ∈ sites q D := by
  change (op).symm (op X) ∈ supportedOperators (fun _ ↦ Fin q) D
  rwa [StarAlgEquiv.symm_apply_apply]

variable (Ω : WireSpace L q) (D : Finset (Fin L))

/-- One basis vector on the prefix. -/
def basis := (regionState_isHermitian (X := fun _ ↦ Fin q) D Ω).eigenvectorBasis

/-- Prefix eigenvalues in the same order as the basis. -/
def prob := (regionState_isHermitian (X := fun _ ↦ Fin q) D Ω).eigenvalues

private theorem eq_proj (i : In q D) :
    regionState Ω D * proj (basis Ω D i) = (prob Ω D i : ℂ) • proj (basis Ω D i) :=
  proj_eigen _ _

theorem mirror_hyp (i : In q D) :
    cutMatrix D Ω.ofLp * (cutMatrix D Ω.ofLp)ᴴ * proj (basis Ω D i) =
      (prob Ω D i : ℂ) • proj (basis Ω D i) := by
  simpa only [regionState_eq_cutMatrix_mul_conjTranspose] using eq_proj Ω D i

/-- Both projectors, with the prefix projector named first. -/
def label (i : In q D) : Pin Ω where
  near := op (place D (proj (basis Ω D i)))
  far := op (right D (mirror (cutMatrix D Ω.ofLp) (proj (basis Ω D i)) (prob Ω D i)))
  near_proj := ((proj_star _ ((basis Ω D).orthonormal.norm_eq_one i)).map
    (placeHom (X := fun _ ↦ Fin q) D)).map op
  far_proj := (right_star (mirror_star (proj_star _ ((basis Ω D).orthonormal.norm_eq_one i))
    (mirror_hyp Ω D i))).map op
  commute := sites_commute (op_mem (place_mem_supportedOperators _))
    (op_mem (right_mem _)) disjoint_compl_right
  agree := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM]
    apply cutMatrix_injective (D := D)
    rw [cutMatrix_place_mulVec, cut_right, mirror_eq
      (proj_star _ ((basis Ω D).orthonormal.norm_eq_one i)) (mirror_hyp Ω D i)]

theorem label_prob (i : In q D) : (label Ω D i).prob = prob Ω D i := by
  apply Complex.ofReal_injective
  let p := label Ω D i
  have he : (↑(p.prob) : ℂ) = ⟪Ω, p.near Ω⟫_ℂ := by
    have hs := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (p.near Ω)
    rw [p.near_proj.inner_apply_left, p.near_proj.apply_apply_self] at hs
    rw [Pin.prob, ← p.agree]
    exact_mod_cast hs.symm
  rw [he]
  change ⟪Ω, Matrix.toEuclideanLin (place D (proj (basis Ω D i))) Ω⟫_ℂ = _
  rw [inner_place, eq_proj, trace_smul, proj_trace _ ((basis Ω D).orthonormal.norm_eq_one i),
    smul_eq_mul, mul_one]

theorem sum_label : ∑ i, (label Ω D i).near Ω = Ω := by
  change ∑ i, op (place D (proj (basis Ω D i))) Ω = Ω
  rw [← sum_apply, ← map_sum, ← place_sum, sum_proj, place_one, map_one]
  rfl

theorem label_at (b : ℕ) (i : In q (interval L 0 b)) :
    (label Ω (interval L 0 b) i).At b := by
  have he : interval L b L = (interval L 0 b)ᶜ := by
    ext j
    simp [mem_interval]
  refine ⟨op_mem (place_mem_supportedOperators _), ?_⟩
  rw [post, he]
  exact op_mem (right_mem _)

theorem label_spectrum (b : ℕ) (hb : b ≤ L) : CutSpectrum (label Ω (interval L 0 b)) := by
  refine ⟨b, hb, (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.toEmbedding, ?_⟩
  intro i
  exact label_prob Ω _ i

end TNLean.MPS.AreaLaw.FilteredWires.Schmidt

end
