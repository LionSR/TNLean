/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import QICLean.Algebra.StarSubalgebra.FiniteCStarStructure

/-!
# Finite-dimensional compressions of operator algebras

Let \(\mathcal B\) be a unital star algebra of bounded operators on a Hilbert space and let \(p\)
be a projection in its weak operator closure. If the space \(p\mathcal Bp\) is finite-dimensional,
it is an algebra with unit \(p\), since it is closed and contains the weak limits \(pbpb'p\). If,
in addition, the products of \(\mathcal B\) with a commuting family of operators act irreducibly,
then \(p\mathcal Bp\) is a full matrix algebra.

This is the first half of the proof that a pure translation-invariant state with local densities of
bounded rank is a matrix product state. Context: Matsui's theorem as quoted in arXiv:2011.12127,
lines 2146--2153.
-/

@[expose] public section

open scoped ComplexOrder
open ContinuousLinearMap Filter Topology

namespace TNLean.MPS.ParentHamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closure of an algebra of bounded operators in the weak operator topology. -/
noncomputable def weakClosure (𝓑 : Subalgebra ℂ (H →L[ℂ] H)) : Subalgebra ℂ (H →L[ℂ] H) :=
  (𝓑.map (ContinuousLinearMapWOT.algEquiv ℂ).symm.toAlgHom).topologicalClosure.map
    (ContinuousLinearMapWOT.algEquiv ℂ).toAlgHom

omit [CompleteSpace H] in
lemma mem_weakClosure_iff {𝓑 : Subalgebra ℂ (H →L[ℂ] H)} {y : H →L[ℂ] H} :
    y ∈ weakClosure 𝓑 ↔ ContinuousLinearMapWOT.ofCLM y ∈
      closure (ContinuousLinearMapWOT.ofCLM '' (𝓑 : Set (H →L[ℂ] H))) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨ContinuousLinearMapWOT.ofCLM y, h, rfl⟩

omit [CompleteSpace H] in
lemma le_weakClosure (𝓑 : Subalgebra ℂ (H →L[ℂ] H)) : 𝓑 ≤ weakClosure 𝓑 := fun _ hy ↦
  mem_weakClosure_iff.mpr (subset_closure ⟨_, hy, rfl⟩)

omit [CompleteSpace H] in
/-- Strong limits lie in the weak closure. -/
lemma mem_weakClosure_of_tendsto {𝓑 : Subalgebra ℂ (H →L[ℂ] H)} {b : ℕ → H →L[ℂ] H}
    {y : H →L[ℂ] H} (hb : ∀ n, b n ∈ 𝓑) (h : ∀ v, Tendsto (fun n ↦ b n v) atTop (𝓝 (y v))) :
    y ∈ weakClosure 𝓑 := by
  refine mem_weakClosure_iff.mpr (mem_closure_of_tendsto (b := atTop)
    (f := fun n ↦ ContinuousLinearMapWOT.ofCLM (b n)) ?_
      (Eventually.of_forall fun n ↦ ⟨_, hb n, rfl⟩))
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
  exact fun v f ↦ (f.continuous.tendsto _).comp (h v)

omit [CompleteSpace H] in
/-- A linear map on operators which is weakly continuous and maps \(\mathcal B\) into a weakly
closed set maps the weak closure of \(\mathcal B\) into that set. Here the map is
\(y\mapsto pyq\). -/
lemma sandwich_mem_of_mem_weakClosure {𝓑 : Subalgebra ℂ (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (hy : y ∈ weakClosure 𝓑) (p q : H →L[ℂ] H) {S : Set (H →WOT[ℂ] H)} (hS : IsClosed S)
    (h : ∀ b ∈ 𝓑, ContinuousLinearMapWOT.ofCLM (p * b * q) ∈ S) :
    ContinuousLinearMapWOT.ofCLM (p * y * q) ∈ S := by
  have hc : Continuous fun z : H →WOT[ℂ] H ↦
      ContinuousLinearMapWOT.ofCLM p * z * ContinuousLinearMapWOT.ofCLM q :=
    (continuous_mul_const _).comp (continuous_const_mul _)
  refine closure_minimal ?_ (hS.preimage hc) (mem_weakClosure_iff.mp hy)
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

omit [CompleteSpace H] in
/-- A conjugation that preserves \(\mathcal B\) preserves its weak closure. -/
lemma sandwich_mem_weakClosure {𝓑 : Subalgebra ℂ (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (hy : y ∈ weakClosure 𝓑) (p q : H →L[ℂ] H) (h : ∀ b ∈ 𝓑, p * b * q ∈ 𝓑) :
    p * y * q ∈ weakClosure 𝓑 :=
  mem_weakClosure_iff.mpr <| sandwich_mem_of_mem_weakClosure hy p q isClosed_closure
    fun b hb ↦ subset_closure ⟨_, h b hb, rfl⟩

omit [CompleteSpace H] in
/-- If the operators \(pbq\), \(b\in\mathcal B\), lie in a finite-dimensional space, so do the
operators \(pyq\) for \(y\) in the weak closure of \(\mathcal B\). -/
lemma sandwich_mem_of_finiteDimensional {𝓑 : Subalgebra ℂ (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (hy : y ∈ weakClosure 𝓑) (p q : H →L[ℂ] H) (S : Submodule ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ S] (h : ∀ b ∈ 𝓑, p * b * q ∈ S) : p * y * q ∈ S := by
  let S' : Submodule ℂ (H →WOT[ℂ] H) :=
    S.map (ContinuousLinearMapWOT.algEquiv ℂ).symm.toLinearMap
  have : FiniteDimensional ℂ S' := inferInstanceAs (FiniteDimensional ℂ (S.map _))
  obtain ⟨z, hz, hzy⟩ := sandwich_mem_of_mem_weakClosure hy p q
    (Submodule.isClosed_of_finiteDimensional S') fun b hb ↦ ⟨_, h b hb, rfl⟩
  rwa [← ContinuousLinearMapWOT.ofCLM_injective hzy]

omit [CompleteSpace H] in
/-- An operator commuting with \(\mathcal B\) commutes with its weak closure. -/
lemma commute_of_mem_weakClosure {𝓑 : Subalgebra ℂ (H →L[ℂ] H)} {y a : H →L[ℂ] H}
    (hy : y ∈ weakClosure 𝓑) (h : ∀ b ∈ 𝓑, a * b = b * a) : a * y = y * a := by
  have hS : IsClosed {z : H →WOT[ℂ] H | ContinuousLinearMapWOT.ofCLM a * z =
      z * ContinuousLinearMapWOT.ofCLM a} :=
    isClosed_eq (continuous_const_mul _) (continuous_mul_const _)
  have := sandwich_mem_of_mem_weakClosure hy 1 1 hS fun b hb ↦ by
    simpa using congrArg ContinuousLinearMapWOT.ofCLM (h b hb)
  simpa using congrArg ContinuousLinearMapWOT.toCLM this

/-- A decreasing sequence of projections converges strongly to a projection. -/
lemma exists_limit_projection (p : ℕ → H →L[ℂ] H) (hp : ∀ n, IsStarProjection (p n))
    (hanti : ∀ m n, m ≤ n → p m * p n = p n) :
    ∃ q : H →L[ℂ] H, IsStarProjection q ∧ ∀ v, Tendsto (fun n ↦ p n v) atTop (𝓝 (q v)) := by
  choose U hU hpU using fun n ↦ isStarProjection_iff_eq_starProjection.mp (hp n).one_sub
  have hmem (n v) : v ∈ U n ↔ p n v = 0 := by
    rw [← Submodule.starProjection_eq_self_iff, ← hpU]
    simp
  have hmono : Monotone U := fun m n hmn v hv ↦ by
    rw [hmem] at hv ⊢
    have h1 : p n * p m = p n := by
      have := congrArg star (hanti m n hmn)
      rwa [star_mul, (hp m).isSelfAdjoint.star_eq, (hp n).isSelfAdjoint.star_eq] at this
    rw [← h1]
    change p n (p m v) = 0
    rw [hv, map_zero]
  have : CompleteSpace ((⨆ n, U n).topologicalClosure) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨1 - (⨆ n, U n).topologicalClosure.starProjection,
    isStarProjection_starProjection.one_sub, fun v ↦ ?_⟩
  have h := (tendsto_const_nhds (x := v)).sub
    (Submodule.starProjection_tendsto_closure_iSup U hmono v)
  refine h.congr fun n ↦ ?_
  rw [← hpU]; simp

/-- **A finite-dimensional compression of a factor is a full matrix algebra.** Let \(p\) be a
nonzero projection in the weak closure of the star algebra \(\mathcal B\), let \(p\mathcal Bp\)
be finite-dimensional, and let the products \(ab\), with \(b\in\mathcal B\) and \(a\) in a
family \(\mathcal A\) commuting with \(\mathcal B\), act irreducibly: only the zero operator
vanishes on all \(abv\), for any \(v\ne0\). Then \(p\mathcal Bp\) is the image of a matrix
algebra under an injective star homomorphism sending \(1\) to \(p\). -/
theorem exists_matrix_corner_of_irreducible (𝓑 : StarSubalgebra ℂ (H →L[ℂ] H))
    (𝓐 : Set (H →L[ℂ] H)) (hcomm : ∀ a ∈ 𝓐, ∀ b ∈ 𝓑, a * b = b * a)
    (hirr : ∀ v : H, v ≠ 0 → ∀ x : H →L[ℂ] H, (∀ a ∈ 𝓐, ∀ b ∈ 𝓑, x (a (b v)) = 0) → x = 0)
    {p : H →L[ℂ] H} (hp : IsStarProjection p) (hp0 : p ≠ 0)
    (hpc : p ∈ weakClosure 𝓑.toSubalgebra) (S : Submodule ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ S] (hS : ∀ b ∈ 𝓑, p * b * p ∈ S) :
    ∃ k : ℕ, 0 < k ∧ ∃ j : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      Function.Injective j ∧ j 1 = p ∧ (∀ b ∈ 𝓑, ∃ x, p * b * p = j x) ∧
        ∀ x, ∃ b ∈ 𝓑, p * b * p = j x := by
  classical
  have hpp : p * p = p := hp.isIdempotentElem
  -- the space `p𝓑p`, and the compressions of the weak closure
  let S₀ : Submodule ℂ (H →L[ℂ] H) := (𝓑.toSubalgebra.toSubmodule).map
    ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ p))
  have hS₀ {y} : y ∈ S₀ ↔ ∃ b ∈ 𝓑, p * b * p = y := by
    simp only [S₀, Submodule.mem_map, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_assoc]
    rfl
  have : FiniteDimensional ℂ S₀ := Submodule.finiteDimensional_of_le (S₂ := S) fun y hy ↦ by
    obtain ⟨b, hb, rfl⟩ := hS₀.mp hy; exact hS b hb
  have hcl {y} (hy : y ∈ weakClosure 𝓑.toSubalgebra) : ∃ b ∈ 𝓑, p * b * p = p * y * p :=
    hS₀.mp (sandwich_mem_of_finiteDimensional hy p p S₀ fun b hb ↦ hS₀.mpr ⟨b, hb, rfl⟩)
  have hBcl {b} (hb : b ∈ 𝓑) : b ∈ weakClosure 𝓑.toSubalgebra := le_weakClosure _ hb
  -- pass to operators on the range of `p`
  obtain ⟨K, hK, hpK⟩ : ∃ (K : Submodule ℂ H) (_ : K.HasOrthogonalProjection),
      p = K.starProjection := isStarProjection_iff_eq_starProjection.mp hp
  let E : K →L[ℂ] H := K.subtypeL
  let E' : H →L[ℂ] K := K.orthogonalProjectionOnto
  have hEE' : E ∘L E' = p := hpK.symm
  have hE'E : E' ∘L E = 1 := by ext v; simp [E, E']
  have hpE : p ∘L E = E := by rw [← hEE', ContinuousLinearMap.comp_assoc, hE'E]; rfl
  have hE'p : E' ∘L p = E' := by rw [← hEE', ← ContinuousLinearMap.comp_assoc, hE'E]; rfl
  have : CompleteSpace K := by
    rw [← K.orthogonal_orthogonal]
    exact Kᗮ.isClosed_orthogonal.completeSpace_coe
  have hadj : adjoint E = E' := K.adjoint_subtypeL
  let c : (H →L[ℂ] H) → (K →L[ℂ] K) := fun y ↦ E' ∘L y ∘L E
  have hc (y) : c (p * y * p) = c y := by
    change E' ∘L ((p ∘L y) ∘L p) ∘L E = _
    simp only [ContinuousLinearMap.comp_assoc, hpE]
    rw [← ContinuousLinearMap.comp_assoc E' p, hE'p]
  have hcE (y) : E ∘L c y ∘L E' = p * y * p := by
    change _ = (p ∘L y) ∘L p
    simp only [c, ← hEE', ContinuousLinearMap.comp_assoc]
  have hcstar (y) : c (star y) = star (c y) := by
    simp only [c, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, hadj]
    rw [← hadj, ContinuousLinearMap.adjoint_adjoint, hadj, ContinuousLinearMap.comp_assoc]
  have hcmul (y z) : c y * c z = c (y * p * z) := by
    change (E' ∘L y ∘L E) ∘L (E' ∘L z ∘L E) = E' ∘L ((y ∘L p) ∘L z) ∘L E
    simp only [← hEE', ContinuousLinearMap.comp_assoc]
  let T : StarSubalgebra ℂ (K →L[ℂ] K) :=
    { carrier := {t | ∃ b ∈ 𝓑, c b = t}
      mul_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
        obtain ⟨b'', h, h'⟩ := hcl (mul_mem (mul_mem (hBcl hb) hpc) (hBcl hb'))
        exact ⟨b'', h, by rw [hcmul, ← hc, h', hc]⟩
      add_mem' := by
        rintro _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨b + b', add_mem hb hb', by simp [c]⟩
      algebraMap_mem' := fun r ↦ ⟨algebraMap ℂ _ r, algebraMap_mem 𝓑 r, by
        ext v; simp [c, E, E', Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨star b, star_mem hb, hcstar b⟩ }
  have hT {y} (hy : y ∈ weakClosure 𝓑.toSubalgebra) : c y ∈ T := by
    obtain ⟨b, hb, h⟩ := hcl hy
    exact ⟨b, hb, by rw [← hc, h, hc]⟩
  have hTcl (t : K →L[ℂ] K) (ht : t ∈ T) : E ∘L t ∘L E' ∈ weakClosure 𝓑.toSubalgebra := by
    obtain ⟨b, hb, rfl⟩ := ht
    rw [hcE]
    exact mul_mem (mul_mem hpc (hBcl hb)) hpc
  have hEinj {t t' : K →L[ℂ] K} (h : E ∘L t ∘L E' = E ∘L t' ∘L E') : t = t' := by
    have := congrArg c h
    have hx (t : K →L[ℂ] K) : c (E ∘L t ∘L E') = t := by
      change E' ∘L (E ∘L t ∘L E') ∘L E = t
      simp only [ContinuousLinearMap.comp_assoc, hE'E]
      rw [← ContinuousLinearMap.comp_assoc, hE'E]; rfl
    rwa [hx, hx] at this
  -- the instances needed for the structure theorem
  have hfin : FiniteDimensional ℂ T := by
    let g : S₀ →ₗ[ℂ] (K →L[ℂ] K) :=
      { toFun := fun y ↦ c y
        map_add' := fun _ _ ↦ by simp [c]
        map_smul' := fun _ _ ↦ by simp [c] }
    have : T.toSubalgebra.toSubmodule ≤ LinearMap.range g := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨_, hS₀.mpr ⟨b, hb, rfl⟩⟩, hc b⟩
    exact Submodule.finiteDimensional_of_le this
  have hKnt : Nontrivial T := by
    refine ⟨0, 1, fun h ↦ hp0 ?_⟩
    have h' : (0 : K →L[ℂ] K) = 1 := congrArg Subtype.val h
    rw [← hEE', show E ∘L E' = E ∘L (1 : K →L[ℂ] K) ∘L E' from rfl, ← h']
    ext; simp
  have hprop : IsProperStar T := ⟨fun {x} h ↦ by
    have h' : star (x : K →L[ℂ] K) * x = 0 := congrArg Subtype.val h
    have h0 : (x : K →L[ℂ] K) = 0 := by
      refine ContinuousLinearMap.ext fun u ↦ inner_self_eq_zero (𝕜 := ℂ).mp ?_
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      have h1 := congrArg (fun t : K →L[ℂ] K ↦ inner ℂ u (t u)) h'
      simpa using h1
    exact Subtype.ext h0⟩
  have hcen : Algebra.IsCentral ℂ T := by
    refine ⟨fun z hz ↦ ?_⟩
    rw [Subalgebra.mem_center_iff] at hz
    obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (LinearMap.mulLeft ℂ z)
    obtain ⟨s, hs⟩ := hr.exists_hasEigenvector
    refine Algebra.mem_bot.mpr ⟨r, ?_⟩
    have hzs : (z - algebraMap ℂ T r) * s = 0 := by
      have := hs.apply_eq_smul
      rw [LinearMap.mulLeft_apply] at this
      rw [sub_mul, this, Algebra.smul_def, sub_self]
    set w : T := z - algebraMap ℂ T r with hw
    have hwz (t : T) : w * t = t * w := by
      rw [hw, sub_mul, mul_sub, hz t, Algebra.commutes]
    obtain ⟨u, hu⟩ : ∃ u : K, (s : K →L[ℂ] K) u ≠ 0 := by
      by_contra! h
      exact hs.2 (Subtype.ext (ContinuousLinearMap.ext h))
    have hzero : E ∘L (w : K →L[ℂ] K) ∘L E' = 0 := by
      refine hirr (E ((s : K →L[ℂ] K) u)) (fun h ↦ hu (Subtype.ext h)) _ fun a ha b hb ↦ ?_
      have hc1 := commute_of_mem_weakClosure (hTcl _ w.property) (hcomm a ha)
      have h1 := congrArg (fun t : H →L[ℂ] H ↦ t (b (E ((s : K →L[ℂ] K) u)))) hc1
      refine Eq.trans h1.symm ?_
      have h2 : (⟨c b, b, hb, rfl⟩ : T) * w * s = 0 := by rw [mul_assoc, hzs, mul_zero]
      rw [← hwz] at h2
      have h3 := congrArg (fun t : T ↦ (t : K →L[ℂ] K) u) h2
      change (w : K →L[ℂ] K) (E' (b (E ((s : K →L[ℂ] K) u)))) = 0 at h3
      change a (E ((w : K →L[ℂ] K) (E' (b (E ((s : K →L[ℂ] K) u)))))) = 0
      rw [h3, map_zero, map_zero]
    have hw0 : w = 0 := Subtype.ext (hEinj (hzero.trans (by ext; simp)))
    exact (sub_eq_zero.mp hw0).symm
  obtain ⟨k, hk, ⟨θ⟩⟩ := StarAlgebra.exists_starAlgEquiv_matrix_of_isCentral T
  let j : Matrix (Fin k) (Fin k) ℂ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ E ∘L (θ.symm x : K →L[ℂ] K) ∘L E'
      map_smul' := fun r x ↦ by simp [map_smul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add]
      map_mul' := fun x y ↦ by
        rw [map_mul]
        change E ∘L ((θ.symm x : K →L[ℂ] K) ∘L (θ.symm y : K →L[ℂ] K)) ∘L E' =
          (E ∘L (θ.symm x : K →L[ℂ] K) ∘L E') ∘L (E ∘L (θ.symm y : K →L[ℂ] K) ∘L E')
        simp only [ContinuousLinearMap.comp_assoc]
        rw [← ContinuousLinearMap.comp_assoc E' E, hE'E]; rfl
      map_star' := fun x ↦ by
        rw [map_star]
        simp only [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_comp, hadj]
        rw [← hadj, ContinuousLinearMap.adjoint_adjoint, hadj, ContinuousLinearMap.comp_assoc] }
  have hj (t : T) : j (θ t) = E ∘L (t : K →L[ℂ] K) ∘L E' := by
    change E ∘L (θ.symm (θ t) : K →L[ℂ] K) ∘L E' = _
    rw [StarAlgEquiv.symm_apply_apply]
  refine ⟨k, hk, j, fun x y h ↦ ?_, ?_, fun b hb ↦ ⟨θ ⟨c b, b, hb, rfl⟩, ?_⟩, fun x ↦ ?_⟩
  · exact θ.symm.injective (Subtype.ext (hEinj h))
  · rw [← map_one θ, hj]; exact hEE'
  · rw [hj, hcE]
  · obtain ⟨b, hb, h⟩ := (θ.symm x).property
    exact ⟨b, hb, by rw [← hcE, h]; rfl⟩

end TNLean.MPS.ParentHamiltonian
