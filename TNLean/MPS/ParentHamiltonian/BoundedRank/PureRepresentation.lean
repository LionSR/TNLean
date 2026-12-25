/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The cyclic representation of an invariant state, and irreducibility for pure states

A state of a unital \(C^*\)-algebra is a vector state of a representation with a cyclic vector, and
an automorphism that preserves the state is implemented by a unitary fixing the vector. If the
state is pure, the representation is irreducible: an operator that vanishes on the orbit of one
nonzero vector is zero.

These are the standard properties of the Gelfand--Naimark--Segal representation. They are used in
the proof of Matsui's theorem, as quoted in arXiv:2011.12127, lines 2146--2153.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap UniformSpace

namespace TNLean.MPS.ParentHamiltonian

universe u

variable {𝔄 : Type u} [CStarAlgebra 𝔄]

/-- An automorphism preserving a positive functional acts isometrically for its scalar product. -/
private noncomputable def preGNSMap [PartialOrder 𝔄] [StarOrderedRing 𝔄] (f : 𝔄 →ₚ[ℂ] ℂ)
    (σ : 𝔄 ≃⋆ₐ[ℂ] 𝔄) (hσ : ∀ X, f (σ X) = f X) : f.PreGNS →ₗᵢ[ℂ] f.PreGNS where
  toLinearMap := f.toPreGNS.toLinearMap ∘ₗ σ.toAlgEquiv.toLinearMap ∘ₗ f.ofPreGNS.toLinearMap
  norm_map' x := by
    have : f (star (σ (f.ofPreGNS x)) * σ (f.ofPreGNS x)) =
        f (star (f.ofPreGNS x) * f.ofPreGNS x) := by rw [← map_star, ← map_mul, hσ]
    exact congrArg (fun z : ℂ ↦ √z.re) this

/-- **Gelfand--Naimark--Segal representation of an invariant functional.** A continuous linear
functional that is nonnegative on adjoint squares and invariant under an automorphism \(\tau\)
is a vector functional of a representation with cyclic vector \(\Omega\), on which \(\tau\) is
implemented by a unitary operator fixing \(\Omega\). -/
theorem exists_cyclic_representation (ω : 𝔄 →L[ℂ] ℂ) (hω : ∀ X, 0 ≤ ω (star X * X))
    (τ : 𝔄 ≃⋆ₐ[ℂ] 𝔄) (hτ : ∀ X, ω (τ X) = ω X) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : 𝔄 →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (U : H →L[ℂ] H),
      (∀ X, ⟪Ω, π X Ω⟫_ℂ = ω X) ∧ DenseRange (fun X ↦ π X Ω) ∧
        star U * U = 1 ∧ U * star U = 1 ∧ (∀ X, U * π X * star U = π (τ X)) ∧ U Ω = Ω := by
  let : PartialOrder 𝔄 := CStarAlgebra.spectralOrder 𝔄
  have : StarOrderedRing 𝔄 := CStarAlgebra.spectralOrderedRing 𝔄
  let f : 𝔄 →ₚ[ℂ] ℂ :=
    { toLinearMap := ω.toLinearMap
      monotone' := (monotone_iff_map_nonneg ω.toLinearMap).mpr fun x hx ↦ by
        obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
        exact hω y }
  have hf (X) : f X = ω X := rfl
  have hτ' (X) : ω (τ.symm X) = ω X := by rw [← hτ, StarAlgEquiv.apply_symm_apply]
  let U : f.GNS →L[ℂ] f.GNS := (preGNSMap f τ hτ).toContinuousLinearMap.completion
  let V : f.GNS →L[ℂ] f.GNS := (preGNSMap f τ.symm hτ').toContinuousLinearMap.completion
  let c (X : 𝔄) : f.GNS := (f.toPreGNS X : f.GNS)
  have hc : DenseRange c :=
    (Completion.denseRange_coe (α := f.PreGNS)).comp f.toPreGNS.surjective.denseRange
      (Completion.continuous_coe _)
  have hUc (X) : U (c X) = c (τ X) := by
    exact completion_apply_coe (preGNSMap f τ hτ).toContinuousLinearMap (f.toPreGNS X)
  have hVc (X) : V (c X) = c (τ.symm X) := by
    exact completion_apply_coe (preGNSMap f τ.symm hτ').toContinuousLinearMap (f.toPreGNS X)
  have hπ (X Y) : f.gnsStarAlgHom X (c Y) = c (X * Y) := f.gnsNonUnitalStarAlgHom_apply_coe
  have hin (X Y) : ⟪c X, c Y⟫_ℂ = ω (star X * Y) := by
    rw [Completion.inner_coe]; rfl
  have hstar : star U = V := by
    rw [star_eq_adjoint]
    refine ((eq_adjoint_iff V U).mpr fun x y ↦ ?_).symm
    refine hc.induction_on₂ (p := fun x y ↦ ⟪V x, y⟫_ℂ = ⟪x, U y⟫_ℂ) ?_ ?_ x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro X Y
      rw [hUc, hVc, hin, hin, ← hτ (star (τ.symm X) * Y), map_mul, map_star,
        StarAlgEquiv.apply_symm_apply]
  have hext {A B : f.GNS →L[ℂ] f.GNS} (h : ∀ X, A (c X) = B (c X)) : A = B :=
    DFunLike.coe_injective (hc.equalizer A.continuous B.continuous (funext h))
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, f.gnsStarAlgHom, c 1, U,
    fun X ↦ ?_, ?_, ?_, ?_, fun X ↦ ?_, ?_⟩
  · rw [hπ, hin, star_one, one_mul, mul_one]
  · simpa only [hπ, mul_one] using hc
  · rw [hstar]; exact hext fun X ↦ by
      change V (U (c X)) = c X
      rw [hUc, hVc, StarAlgEquiv.symm_apply_apply]
  · rw [hstar]; exact hext fun X ↦ by
      change U (V (c X)) = c X
      rw [hVc, hUc, StarAlgEquiv.apply_symm_apply]
  · rw [hstar]; exact hext fun Y ↦ by
      change U (f.gnsStarAlgHom X (V (c Y))) = f.gnsStarAlgHom (τ X) (c Y)
      rw [hVc, hπ, hUc, hπ, map_mul, StarAlgEquiv.apply_symm_apply]
  · rw [hUc, map_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A pure state has an irreducible cyclic representation.** An operator that vanishes on the
orbit of a nonzero vector is zero. -/
theorem eq_zero_of_forall_orbit_eq_zero_of_mem_extremePoints {ω : 𝔄 →L[ℂ] ℂ}
    (hω : ω ∈ ({φ | ‖φ‖ = 1 ∧ φ 1 = 1 ∧ ∀ X, 0 ≤ φ (star X * X)} :
      Set (𝔄 →L[ℂ] ℂ)).extremePoints ℝ)
    (π : 𝔄 →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (hΩ : ∀ X, ⟪Ω, π X Ω⟫_ℂ = ω X)
    (hcyc : DenseRange fun X ↦ π X Ω) {v : H} (hv : v ≠ 0) (x : H →L[ℂ] H)
    (hx : ∀ X, x (π X v) = 0) : x = 0 := by
  have hΩ1 : ‖Ω‖ = 1 := by
    have h := hΩ 1
    rw [map_one, hω.1.2.1, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖Ω‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
    nlinarith [norm_nonneg Ω, sq_nonneg (‖Ω‖ - 1)]
  -- a projection commuting with the representation is `0` or `1`
  have key (p : H →L[ℂ] H) (hp : IsStarProjection p) (hcomm : ∀ X, p * π X = π X * p) :
      p = 0 ∨ p = 1 := by
    have hpa (u w : H) : ⟪p u, w⟫_ℂ = ⟪u, p w⟫_ℂ := by
      have := adjoint_inner_left p w u
      rwa [← star_eq_adjoint, hp.isSelfAdjoint.star_eq] at this
    have hpp (u : H) : p (p u) = p u := congrArg (fun t : H →L[ℂ] H ↦ t u) hp.isIdempotentElem.eq
    have hc (X u) : p (π X u) = π X (p u) := congrArg (fun t : H →L[ℂ] H ↦ t u) (hcomm X)
    have hzero (q : H →L[ℂ] H) (hq : ∀ X u, q (π X u) = π X (q u)) (h : q Ω = 0) : q = 0 :=
      DFunLike.coe_injective (hcyc.equalizer q.continuous (0 : H →L[ℂ] H).continuous
        (funext fun X ↦ by simp [hq, h]))
    set t : ℝ := ‖p Ω‖ ^ 2 with ht
    have hsum : ‖Ω - p Ω‖ ^ 2 = 1 - t := by
      have : ‖Ω‖ ^ 2 = ‖p Ω‖ ^ 2 + ‖Ω - p Ω‖ ^ 2 := by
        have h0 : ⟪p Ω, Ω - p Ω⟫_ℂ = 0 := by rw [inner_sub_right, hpa, hpa, hpp, sub_self]
        have := norm_add_sq (𝕜 := ℂ) (p Ω) (Ω - p Ω)
        rw [h0, add_sub_cancel] at this
        simpa using this
      rw [hΩ1] at this; linarith
    by_cases h0 : p Ω = 0
    · exact Or.inl (hzero p hc h0)
    by_cases h1 : Ω - p Ω = 0
    · have h2 := hzero (1 - p) (fun X u ↦ by simp [hc]) (by simpa using h1)
      exact Or.inr (sub_eq_zero.mp h2).symm
    exfalso
    have ht0 : 0 < t := by positivity
    have ht1 : 0 < 1 - t := by rw [← hsum]; have := norm_pos_iff.mpr h1; positivity
    -- the normalized vector states of the two components
    have hstate (w : H) (hw : w ≠ 0) : ∃ φ ∈ ({φ | ‖φ‖ = 1 ∧ φ 1 = 1 ∧ ∀ X, 0 ≤ φ (star X * X)} :
        Set (𝔄 →L[ℂ] ℂ)), ∀ X, (‖w‖ ^ 2 : ℂ) * φ X = ⟪w, π X w⟫_ℂ := by
      have hw' : (‖w‖ ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      let φ₀ : 𝔄 →ₗ[ℂ] ℂ :=
        { toFun := fun X ↦ (‖w‖ ^ 2 : ℂ)⁻¹ * ⟪w, π X w⟫_ℂ
          map_add' := fun X Y ↦ by simp [inner_add_right, mul_add]
          map_smul' := fun r X ↦ by simp [inner_smul_right]; ring }
      have hb (X) : ‖φ₀ X‖ ≤ 1 * ‖X‖ := by
        have h2 : ‖⟪w, π X w⟫_ℂ‖ ≤ ‖X‖ * ‖w‖ ^ 2 := calc
          _ ≤ ‖w‖ * ‖π X w‖ := norm_inner_le_norm _ _
          _ ≤ ‖w‖ * (‖X‖ * ‖w‖) := by
            gcongr
            exact (le_opNorm _ _).trans (by gcongr; exact NonUnitalStarAlgHom.norm_apply_le π X)
          _ = _ := by ring
        have h3 : 0 < ‖w‖ ^ 2 := by positivity
        change ‖(‖w‖ ^ 2 : ℂ)⁻¹ * ⟪w, π X w⟫_ℂ‖ ≤ _
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, norm_norm, inv_mul_le_iff₀ h3]
        linarith
      let φ := φ₀.mkContinuous 1 hb
      have hφ (X) : φ X = (‖w‖ ^ 2 : ℂ)⁻¹ * ⟪w, π X w⟫_ℂ := rfl
      have hφ1 : φ 1 = 1 := by
        rw [hφ, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
        exact inv_mul_cancel₀ hw'
      have : Nontrivial 𝔄 := ⟨1, 0, fun h ↦ by
        rw [h, map_zero] at hφ1; exact zero_ne_one hφ1⟩
      refine ⟨φ, ⟨le_antisymm (φ₀.mkContinuous_norm_le zero_le_one hb) ?_, hφ1, fun X ↦ ?_⟩,
        fun X ↦ by rw [hφ, mul_inv_cancel_left₀ hw']⟩
      · have := φ.le_opNorm 1
        rwa [hφ1, norm_one, norm_one, mul_one] at this
      · rw [hφ, map_mul, map_star, star_eq_adjoint]
        change 0 ≤ _ * ⟪w, adjoint (π X) (π X w)⟫_ℂ
        rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        have : (0 : ℝ) ≤ (‖w‖ ^ 2)⁻¹ * ‖π X w‖ ^ 2 := by positivity
        simpa using Complex.zero_le_real.mpr this
    obtain ⟨φ, hφ, hφX⟩ := hstate (p Ω) h0
    obtain ⟨ψ, hψ, hψX⟩ := hstate (Ω - p Ω) h1
    have hseg : ω ∈ openSegment ℝ φ ψ := by
      refine ⟨t, 1 - t, ht0, ht1, by ring, ContinuousLinearMap.ext fun X ↦ ?_⟩
      have h2 : ω X = ⟪p Ω, π X (p Ω)⟫_ℂ + ⟪Ω - p Ω, π X (Ω - p Ω)⟫_ℂ := by
        rw [← hΩ, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hc, hpa, hpa, hpp]
        ring
      rw [h2, ← hφX, ← hψX, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hsum]
      simp [ht]
    have hφω : φ = ω := hω.2 hφ hψ hseg
    have hpΩ : p Ω = (t : ℂ) • Ω := by
      refine hcyc.eq_of_inner_right (𝕜 := ℂ) fun X ↦ ?_
      have hmove (w : H) : ⟪π X Ω, w⟫_ℂ = ⟪Ω, π (star X) w⟫_ℂ := by
        rw [map_star, star_eq_adjoint, adjoint_inner_right]
      have h2 := hφX (star X)
      rw [hφω, hpa, hc, hpp] at h2
      rw [hmove, hmove, map_smul, inner_smul_right, hΩ, ← h2, ht, Complex.ofReal_pow]
    have h3 := hpp Ω
    rw [hpΩ, map_smul, hpΩ, smul_smul] at h3
    have hΩ0 : Ω ≠ 0 := by rw [← norm_ne_zero_iff, hΩ1]; exact one_ne_zero
    have h4 : (t : ℂ) * t = t := smul_left_injective ℂ hΩ0 h3
    have h5 : t * t = t := by exact_mod_cast h4
    nlinarith
  -- the orthogonal complement of the orbit is invariant
  let M : Submodule ℂ H := (Submodule.span ℂ (Set.range fun X ↦ π X v))ᗮ
  have hM {w : H} : w ∈ M ↔ ∀ X, ⟪π X v, w⟫_ℂ = 0 := by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h X ↦ h _ (Submodule.subset_span ⟨X, rfl⟩), fun h u hu ↦ ?_⟩
    induction hu using Submodule.span_induction with
    | mem _ h' => obtain ⟨X, rfl⟩ := h'; exact h X
    | zero => exact inner_zero_left _
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul r _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hadj (X) (u w : H) : ⟪u, π X w⟫_ℂ = ⟪π (star X) u, w⟫_ℂ := by
    rw [map_star, star_eq_adjoint, adjoint_inner_left]
  have hinv (X) {w} (hw : w ∈ M) : π X w ∈ M := hM.mpr fun Y ↦ by
    rw [hadj]
    have := hM.mp hw (star X * Y)
    rwa [map_mul] at this
  have hinv' (X) {w} (hw : w ∈ Mᗮ) : π X w ∈ Mᗮ := by
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro u hu
    rw [hadj]
    exact hw _ (hinv _ hu)
  have : CompleteSpace M := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hcomm (X) : M.starProjection * π X = π X * M.starProjection := by
    ext u
    change M.starProjection (π X u) = π X (M.starProjection u)
    refine (M.eq_starProjection_of_mem_orthogonal (hinv X (M.starProjection_apply_mem u)) ?_)
    rw [← map_sub]
    exact hinv' X (M.sub_starProjection_mem_orthogonal u)
  rcases key _ isStarProjection_starProjection hcomm with h | h
  · have hx' : adjoint x = 0 := ContinuousLinearMap.ext fun u ↦ by
      have hu : adjoint x u ∈ M := hM.mpr fun X ↦ by
        rw [adjoint_inner_right, hx, inner_zero_left]
      rw [← M.starProjection_eq_self_iff.mpr hu, h]; rfl
    rw [← adjoint_adjoint x, hx', map_zero]
  · have hvM : v ∈ M := M.starProjection_eq_self_iff.mp (by rw [h]; rfl)
    have := hM.mp hvM 1
    rw [map_one, one_apply_eq_self, inner_self_eq_zero] at this
    exact absurd this hv

end TNLean.MPS.ParentHamiltonian
