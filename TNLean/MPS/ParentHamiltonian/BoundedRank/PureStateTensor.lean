/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
public import TNLean.MPS.ParentHamiltonian.BoundedRank.HalfChainLetters
import Mathlib.Analysis.CStarAlgebra.Hom
import QICLean.Channel.Positive.PositiveConditionalExpectation
import TNLean.MPS.ParentHamiltonian.BoundedRank.PureRepresentation

/-!
# Pure translation-invariant states with local densities of bounded rank

A pure translation-invariant state of the infinite chain whose density matrices on \(n\) sites have
rank at most \(C\) for infinitely many \(n\) is the state of a matrix product tensor in
left-canonical form with a stationary density.

The proof represents the state by a cyclic vector \(\Omega\). The support projections of the
density matrices of the sites \([-n, 0)\) decrease to a projection \(p\) with \(p\Omega=\Omega\).
Since the ranks are bounded, the compression to \(p\) of the local observables of the left half
chain is a finite-dimensional algebra, and purity makes it a full matrix algebra \(M_k\). The
translation by one site compares it with a copy of \(M_k\otimes M_d\), of which it is a corner, and
this gives the letters.

Context: Matsui's theorem as quoted in arXiv:2011.12127, lines 2146--2153.
-/

@[expose] public section

open MPSTensor MPTensor SpinChain Filter Topology
open SpinSystem (quasiLocalTranslation)
open scoped Matrix BigOperators ComplexOrder InnerProductSpace

namespace TNLean.MPS.ParentHamiltonian

variable {d : ℕ} [NeZero d]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma exists_eq_star_mul_self_of_posSemidef {n : Type*} [Fintype n]
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : ∃ Y : Matrix n n ℂ, X = star Y * Y := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg

/-- A state is given on the sites \([-n, 0)\) by a density matrix. -/
lemma exists_density_leftObservable {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hω : ω ∈ quasiLocalStateSpace (Fin d)) (n : ℕ) :
    ∃ σ : Matrix (Cfg d n) (Cfg d n) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      ∀ X, ω (leftObservable d n X) = (σ * X).trace := by
  refine Matrix.exists_density_of_positive_functional
    { toFun := fun X ↦ ω (leftObservable d n X)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] } (fun X hX ↦ ?_) ?_
  · obtain ⟨Y, rfl⟩ := exists_eq_star_mul_self_of_posSemidef hX
    change 0 ≤ ω (leftObservable d n (star Y * Y))
    rw [map_mul, map_star]
    exact hω.2.2 _
  · change ω (leftObservable d n 1) = 1
    rw [map_one, hω.2.1]

/-- The two-sided compression by a projection of rank at most \(C\) factors through a space of
dimension at most \(C^2\). -/
lemma finrank_range_le_of_compression {n M : Type*} [Fintype n] [AddCommGroup M] [Module ℂ M]
    (P : Matrix n n ℂ) (g : Matrix n n ℂ →ₗ[ℂ] M)
    (hg : ∀ X, g (P * X * P) = g X) :
    Module.finrank ℂ (LinearMap.range g) ≤ P.rank ^ 2 := by
  classical
  let W := LinearMap.range P.mulVecLin
  let L : Module.End ℂ W →ₗ[ℂ] M :=
    { toFun := fun Y ↦ g (LinearMap.toMatrix' (W.subtype ∘ₗ Y ∘ₗ P.mulVecLin.rangeRestrict))
      map_add' := fun _ _ ↦ by
        rw [LinearMap.add_comp, LinearMap.comp_add, map_add, map_add]
      map_smul' := fun _ _ ↦ by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, map_smul, RingHom.id_apply] }
  have hle : LinearMap.range g ≤ LinearMap.range L := by
    rintro _ ⟨X, rfl⟩
    refine ⟨P.mulVecLin.rangeRestrict ∘ₗ X.mulVecLin ∘ₗ W.subtype, ?_⟩
    rw [← hg X]
    change g (LinearMap.toMatrix' _) = _
    congr 1
    rw [← Matrix.toMatrix'_mulVecLin (P * X * P)]
    congr 1
    refine LinearMap.ext fun v ↦ ?_
    change P *ᵥ (X *ᵥ (P *ᵥ v)) = (P * X * P) *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  calc _ ≤ Module.finrank ℂ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (Module.End ℂ W) := LinearMap.finrank_range_le L
    _ = P.rank ^ 2 := by rw [Module.finrank_linearMap, sq, ← Matrix.cRank_toNat_eq_rank,
        Matrix.cRank_toNat_eq_finrank,
        ← Matrix.range_mulVecLin]

/-- An increasing sequence of finite-dimensional spaces whose dimensions are bounded infinitely
often is contained in one of them. -/
lemma exists_forall_le_of_frequently_finrank_le {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : ℕ → Submodule ℂ M) [∀ n, FiniteDimensional ℂ (S n)] (hS : Monotone S) {K : ℕ}
    (hK : ∃ᶠ n in atTop, Module.finrank ℂ (S n) ≤ K) : ∃ n₀, ∀ n, S n ≤ S n₀ := by
  have hb (n) : Module.finrank ℂ (S n) ≤ K := by
    obtain ⟨m, hm, h⟩ := frequently_atTop.mp hK n
    exact (Submodule.finrank_mono (hS hm)).trans h
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (S n) ≤ Module.finrank ℂ (S n₀) := by
    have hfin : (Set.range fun n ↦ Module.finrank ℂ (S n)).Finite :=
      (Set.finite_Iic K).subset (by rintro _ ⟨n, rfl⟩; exact hb n)
    obtain ⟨_, ⟨n₀, rfl⟩, h⟩ := hfin.exists_maximal (Set.range_nonempty _)
    exact ⟨n₀, fun n ↦ (le_total _ _).elim id fun h' ↦ h ⟨n, rfl⟩ h'⟩
  refine ⟨n₀, fun n ↦ ?_⟩
  have h := Submodule.eq_of_le_of_finrank_le (hS (le_max_right n n₀)) (hn₀ _)
  rw [h]
  exact hS (le_max_left n n₀)

/-- **A pure translation-invariant state with local densities of bounded rank is generated by a
left-canonical tensor.** Let \(\omega\) be a pure state of the infinite chain, invariant under
translations, whose density matrix on \(n\) sites has rank at most \(C\) for infinitely many
\(n\). Then \(\omega\) is the state of a tensor \(A\) with \(\sum_s A_s^\dagger A_s=1\) and a
density matrix \(\rho\) with \(\sum_s A_s\rho A_s^\dagger=\rho\). -/
theorem exists_leftCanonical_generators_of_isPure {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hω : IsPureQuasiLocalState (Fin d) ω)
    (hinv : ∀ (b : ℤ) (X : QuasiLocalAlgebra (Fin d)),
      ω (quasiLocalTranslation ℤ (Fin d) b X) = ω X) {C : ℕ}
    (hrank : ∃ᶠ n in atTop, ∃ σ : Matrix (Cfg d n) (Cfg d n) ℂ, σ.rank ≤ C ∧
      ∀ X, ω (quasiLocalIntervalObservable (Fin d) 0 n X) = (σ * X).trace) :
    ∃ (D : ℕ) (_ : 0 < D) (A : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ)
      (hTP : ∑ s, (A s)ᴴ * A s = 1) (hρ : ρ.PosSemidef) (hTr : ρ.trace = 1)
      (hFix : Kraus.mapLM A ρ = ρ),
      quasiLocalExpectation A hTP hρ hFix (by rw [hTr]; exact one_ne_zero) = ω := by
  classical
  obtain ⟨H, _, _, _, π, Ω, U, hΩ, hcyc, hU, hU', hUπ, hUΩ⟩ :=
    exists_cyclic_representation ω hω.1.2.2 (quasiLocalTranslation ℤ (Fin d) (-1)) (hinv (-1))
  have hUΩ' : star U Ω = Ω := by
    conv_lhs => rw [← hUΩ]
    exact congrArg (fun t : H →L[ℂ] H ↦ t Ω) hU
  have hπ : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun X ↦ by
    simpa using NonUnitalStarAlgHom.norm_apply_le π X
  have hω1 : ω 1 = 1 := hω.1.2.1
  have hΩ0 : Ω ≠ 0 := fun h ↦ by
    have := hΩ 1
    rw [hω1, h, inner_zero_left] at this
    exact zero_ne_one this
  -- the supports of the local densities
  choose σ hσ htr hrep using fun n ↦ exists_density_leftObservable hω.1 n
  let P (n : ℕ) : Matrix (Cfg d n) (Cfg d n) ℂ := (hσ n).supportProj
  have hP (n) : IsStarProjection (P n) :=
    ⟨(hσ n).supportProj_idem, (hσ n).supportProj_isHermitian⟩
  have hωP (n) : ω (leftObservable d n (P n)) = 1 := by
    rw [hrep, (hσ n).mul_supportProj_self, htr]
  have hmin (n) (f : Matrix (Cfg d n) (Cfg d n) ℂ) (hf : IsStarProjection f)
      (h : ω (leftObservable d n f) = 1) : f * P n = P n :=
    mul_supportProj_eq_of_trace_eq_one (hσ n) (htr n) hf (by rw [← hrep, h])
  let e (n : ℕ) : H →L[ℂ] H := π (leftObservable d n (P n))
  have he (n) : IsStarProjection (e n) := ((hP n).map (leftObservable d n)).map π
  have heΩ (n) : e n Ω = Ω := by
    have hin : ⟪Ω, e n Ω⟫_ℂ = 1 := by rw [hΩ, hωP]
    have hself : ⟪e n Ω, e n Ω⟫_ℂ = 1 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (he n).isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
        (he n).isIdempotentElem.eq, hin]
    have hin' : ⟪e n Ω, Ω⟫_ℂ = 1 := by rw [← inner_conj_symm, hin, map_one]
    have hone : ⟪Ω, Ω⟫_ℂ = 1 := by
      have := hΩ 1
      rwa [map_one, one_apply_eq_self, hω1] at this
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right, hself, hin, hin', hone]
    ring
  have hanti (m n) (hmn : m ≤ n) : e m * e n = e n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hf : IsStarProjection (appendObservable (1 : Matrix (Cfg d k) (Cfg d k) ℂ) (P m)) :=
      isStarProjection_appendObservable (.one _) (hP m)
    have := hmin (k + m) _ hf (by rw [leftObservable_one_appendObservable, hωP])
    change π _ * π _ = π _
    rw [← leftObservable_one_appendObservable k m, ← map_mul, ← map_mul, this]
  have hshift (n) : U * e n * star U * e (n + 1) = e (n + 1) := by
    have hf : IsStarProjection (appendObservable (P n) (1 : Matrix (Cfg d 1) (Cfg d 1) ℂ)) :=
      isStarProjection_appendObservable (hP n) (.one _)
    have := hmin (n + 1) _ hf (by rw [← translation_leftObservable, hinv, hωP])
    change U * π _ * star U * π _ = π _
    rw [hUπ, translation_leftObservable, ← map_mul, ← map_mul, this]
  -- their limit
  obtain ⟨p, hp, hlim⟩ := exists_limit_projection e he hanti
  have hpΩ : p Ω = Ω := tendsto_nhds_unique (hlim Ω) (by simp only [heΩ]; exact tendsto_const_nhds)
  have hp0 : p ≠ 0 := fun h ↦ hΩ0 (by rw [← hpΩ, h]; rfl)
  have hep (n) : e n * p = p := by
    ext v
    refine tendsto_nhds_unique (((e n).continuous.tendsto _).comp (hlim v)) ?_
    refine (hlim v).congr' ((eventually_ge_atTop n).mono fun m hm ↦ ?_)
    exact (congrArg (fun t : H →L[ℂ] H ↦ t v) (hanti n m hm)).symm
  have hps : star p = p := hp.isSelfAdjoint
  have hpe (n) : p * e n = p := by
    have := congrArg star (hep n)
    rwa [star_mul, hps, (he n).isSelfAdjoint.star_eq] at this
  have hle : U * p * star U * p = p := by
    ext v
    have h1 : Tendsto (fun n ↦ U (e n (star U (p v)))) atTop (𝓝 (U (p (star U (p v))))) :=
      (U.continuous.tendsto _).comp (hlim _)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
    have h2 : U * e n * star U * p = p := by
      rw [← hep (n + 1), ← mul_assoc, hshift]
    exact (congrArg (fun t : H →L[ℂ] H ↦ t v) h2).symm
  have hpc : p ∈ weakClosure (halfChainAlgebra π).toSubalgebra :=
    mem_weakClosure_of_tendsto (fun n ↦ leftObservable_mem_halfChainAlgebra π n (P n)) hlim
  -- the compression is finite-dimensional
  let g (n : ℕ) : Matrix (Cfg d n) (Cfg d n) ℂ →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun X ↦ p * π (leftObservable d n X) * p
      map_add' := fun _ _ ↦ by simp only [map_add, mul_add, add_mul]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hgP (n X) : g n (P n * X * P n) = g n X := by
    change p * π (leftObservable d n (P n * X * P n)) * p = p * π (leftObservable d n X) * p
    rw [map_mul, map_mul, map_mul, map_mul]
    calc p * (e n * π (leftObservable d n X) * e n) * p
        = (p * e n) * π (leftObservable d n X) * (e n * p) := by simp only [mul_assoc]
      _ = _ := by rw [hpe, hep]
  obtain ⟨n₀, hn₀⟩ := exists_forall_le_of_frequently_finrank_le (fun n ↦ LinearMap.range (g n))
    (fun m n hmn ↦ by
      rintro _ ⟨X, rfl⟩
      obtain ⟨Y, hY⟩ := exists_leftObservable_eq_of_le hmn X
      exact ⟨Y, by change p * π _ * p = p * π _ * p; rw [hY]⟩) (K := C ^ 2)
    (hrank.mono fun n ⟨σ', hσ', hrep'⟩ ↦ by
      have hσσ' : σ n = σ' := by
        refine Matrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_
        rw [← hrep, ← hrep', ← hinv (-(n : ℤ)) (quasiLocalIntervalObservable _ _ _ _),
          quasiLocalTranslation_quasiLocalIntervalObservable_eq, zero_add, leftObservable]
      refine (finrank_range_le_of_compression (P n) (g n) (hgP n)).trans ?_
      gcongr
      rw [show (P n).rank = (σ n).rank from (hσ n).supportProj_rank, hσσ']
      exact hσ')
  -- irreducibility
  let 𝓐 : Set (H →L[ℂ] H) :=
    {a | ∃ m Z, a = π (quasiLocalIntervalObservable (Fin d) 0 m Z)}
  obtain ⟨k, hk, j, hj, hj1, hcomp, hsurj⟩ := exists_matrix_corner_of_irreducible
    (halfChainAlgebra π) 𝓐 (by
      rintro _ ⟨m, Z, rfl⟩ _ ⟨n, X, rfl⟩
      rw [← map_mul, ← map_mul]
      congr 1
      have := intervalObservable_mul_comm (-(n : ℤ)) X Z
      rwa [neg_add_cancel] at this) (fun v hv x hx ↦ by
      refine eq_zero_of_forall_orbit_eq_zero_of_mem_extremePoints hω π Ω hΩ hcyc hv x ?_
      refine quasiLocal_induction ?_ fun m n Z ↦ ?_
      · exact isClosed_eq (x.continuous.comp (hπ.clm_apply continuous_const))
          continuous_const
      · let f : Matrix (Cfg d (m + n)) (Cfg d (m + n)) ℂ →ₗ[ℂ] H :=
          { toFun := fun Z ↦ x (π (quasiLocalIntervalObservable (Fin d) (-(m : ℤ)) (m + n) Z) v)
            map_add' := fun _ _ ↦ by simp only [map_add, add_apply]
            map_smul' := fun _ _ ↦ by
              simp only [map_smul, smul_apply, RingHom.id_apply] }
        refine (Submodule.mem_bot ℂ).mp (mem_of_forall_appendObservable_mem f ⊥ (fun X Y ↦ ?_) Z)
        refine (Submodule.mem_bot ℂ).mpr ?_
        change x (π (quasiLocalIntervalObservable (Fin d) (-(m : ℤ)) (m + n)
          (appendObservable X Y)) v) = 0
        rw [intervalObservable_appendObservable, ← intervalObservable_mul_comm, neg_add_cancel,
          map_mul]
        exact hx _ ⟨n, Y, rfl⟩ _ ⟨m, X, rfl⟩) hp hp0 hpc (LinearMap.range (g n₀)) (by
      rintro _ ⟨n, X, rfl⟩
      exact hn₀ n ⟨X, rfl⟩)
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨A, hA1, hA⟩ := exists_letters_of_halfChain hU hUπ hU' hpc j hj hj1 hcomp hsurj hle
  have hcomm (X) : lastSite π X * (U * p * star U) = U * p * star U * lastSite π X :=
    lastSite_commute_conj_of_mem_weakClosure hU hUπ hU' hpc X
  have hle' : p * (U * p * star U) = p := by
    have := congrArg star hle
    rwa [star_mul, star_mul, star_mul, star_star, hps, ← mul_assoc U] at this
  have hword := compression_single_eq_words hU hUπ hp.isIdempotentElem j hj1 hle hle' hcomm hA
  -- the state on the matrix algebra
  let φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ⟪Ω, j x Ω⟫_ℂ
      map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right] }
  obtain ⟨ρ, hρ, hTr, hφ⟩ := Matrix.exists_density_of_positive_functional φ (fun X hX ↦ by
      obtain ⟨Y, rfl⟩ := exists_eq_star_mul_self_of_posSemidef hX
      change 0 ≤ ⟪Ω, j (star Y * Y) Ω⟫_ℂ
      rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right]
      rw [inner_self_eq_norm_sq_to_K]
      simp) (by
      change ⟪Ω, j 1 Ω⟫_ℂ = 1
      rw [hj1, hpΩ, ← hω1, ← hΩ 1, map_one]; rfl)
  have hinner (y : H →L[ℂ] H) : ⟪Ω, (p * y * p) Ω⟫_ℂ = ⟪Ω, y Ω⟫_ℂ := by
    change ⟪Ω, p (y (p Ω))⟫_ℂ = _
    rw [hpΩ, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hps,
      hpΩ]
  have hFix : Kraus.mapLM A ρ = ρ := by
    refine Matrix.ext_iff_trace_mul_right.mpr fun x ↦ ?_
    have h1 : (Kraus.mapLM A ρ * x).trace = (ρ * ∑ s, (A s)ᴴ * x * A s).trace := by
      rw [Kraus.mapLM_apply, Kraus.map, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
        Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.mul_assoc (A s), Matrix.mul_assoc (A s), Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h2 : j (∑ s, (A s)ᴴ * x * A s) = p * (U * j x * star U) * p := by
      rw [map_sum]
      simp only [← hA]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, Matrix.sum_single_one,
        map_one, one_mul]
    rw [h1, ← hφ, ← hφ]
    change ⟪Ω, j _ Ω⟫_ℂ = ⟪Ω, j x Ω⟫_ℂ
    rw [h2, hinner]
    change ⟪Ω, U (j x (star U Ω))⟫_ℂ = _
    rw [hUΩ', ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hUΩ']
  refine ⟨k, hk, A, ρ, hA1, hρ, hTr, hFix, ContinuousLinearMap.ext fun X ↦ ?_⟩
  refine quasiLocal_induction (p := fun X ↦ quasiLocalExpectation A hA1 hρ hFix _ X = ω X)
    (isClosed_eq (ContinuousLinearMap.continuous _) ω.continuous) (fun m n Z ↦ ?_) X
  have hZ : ω (quasiLocalIntervalObservable (Fin d) (-(m : ℤ)) (m + n) Z) =
      ω (leftObservable d (m + n) Z) := by
    rw [← hinv (-(n : ℤ)), quasiLocalTranslation_quasiLocalIntervalObservable_eq, leftObservable]
    congr 3
    push_cast; ring
  rw [quasiLocalExpectation_quasiLocalIntervalObservable, hZ]
  have hsingle (σ τ : Cfg d (m + n)) : ω (leftObservable d (m + n) (Matrix.single σ τ 1)) =
      (ρ * ((Kraus.evalWord A (List.ofFn σ))ᴴ * Kraus.evalWord A (List.ofFn τ))).trace := by
    rw [← hφ, ← hΩ, ← hinner, hword]; rfl
  conv_rhs => rw [Matrix.matrix_eq_sum_single Z]
  rw [observableInsertionExpectation, hTr, div_one, physicalObservableTransfer_apply,
    Finset.sum_comm, Matrix.trace_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.trace_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← mul_one (Z σ τ), ← smul_eq_mul, ← Matrix.smul_single, map_smul, map_smul, hsingle,
    smul_eq_mul, mul_one, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc]

end TNLean.MPS.ParentHamiltonian
