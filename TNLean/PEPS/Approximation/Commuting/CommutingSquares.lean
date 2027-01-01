/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.GroundSelection
public import QICLean.ManyBody.Sites.RegionState

/-!
# Exact local stabilization for commuting ground states on square tori

Assume only a fixed finite-range Hermitian matrix with commuting translates and a
unique ground line on each sufficiently large *square* torus. No gap, local
minimization assumption, choice of phase, or convergence hypothesis is used.

Choose the smallest energy density realized on these squares. Its single local
spectral projector has a nonempty joint space on one square and rank at most one
on all of them. The cylinder argument propagates this to every large rectangle.
Returning to squares identifies the joint projection with the actual ground
state, and proves exact equality of the labelled marginals.
-/

@[expose] public section

open Matrix ManyBody Finset Module
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.CommutingTorus

variable {r B n m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}

/-- Fixed local interaction. All hypotheses involving a volume concern squares
only. The cutoff can always be enlarged to accommodate two interaction ranges. -/
structure UniqueSquares (B : ℕ) (H : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ) :
    Prop where
  large : 2 * r ≤ B
  hermitian : H.IsHermitian
  commutes : ∀ (n : ℕ) [NeZero n] (hn : B ≤ n) (x y : TorusVertex n n),
    Commute (translates (show r ≤ n by omega) (show r ≤ n by omega) H x)
      (translates (show r ≤ n by omega) (show r ≤ n by omega) H y)
  unique : ∀ (n : ℕ) [NeZero n] (hn : B ≤ n),
    finrank ℂ (groundSpace
      (torusInteraction (show r ≤ n by omega) (show r ≤ n by omega) H).hamiltonian
      (minEigenvalue (hermitian_torus (show r ≤ n by omega) (show r ≤ n by omega)
        hermitian))) = 1

theorem UniqueSquares.fits (h : UniqueSquares B H) (hn : B ≤ n) : r ≤ n := by
  have := h.large
  omega

/-- The set of large-square ground energies per site has a minimum attained at
a finite size. -/
theorem UniqueSquares.minimum (h : UniqueSquares B H) :
    ∃ a : ℝ, (∃ (N : ℕ) (_ : NeZero N) (hN : B ≤ N),
      a = groundDensity (h.fits hN) (h.fits hN) h.hermitian) ∧
    ∀ (n : ℕ) [NeZero n] (hn : B ≤ n),
      a ≤ groundDensity (h.fits hn) (h.fits hn) h.hermitian := by
  let S : Set ℝ := {a | ∃ (n : ℕ) (_ : NeZero n) (hn : B ≤ n),
    a = groundDensity (h.fits hn) (h.fits hn) h.hermitian}
  have hf : S.Finite := by
    apply (finite_real_spectrum (A := H)).subset
    rintro a ⟨n, hn0, hn, rfl⟩
    exact groundDensity_mem_spectrum h.hermitian (h.commutes n hn) (h.unique n hn)
  have hs : hf.toFinset.Nonempty := by
    let hb := h.fits (Nat.le_succ B)
    refine ⟨groundDensity hb hb h.hermitian, hf.mem_toFinset.mpr ?_⟩
    exact ⟨B + 1, inferInstance, Nat.le_succ B, rfl⟩
  exact ⟨hf.toFinset.min' hs, hf.mem_toFinset.mp (min'_mem _ hs),
    fun n hn0 hn ↦ min'_le _ _ (hf.mem_toFinset.mpr ⟨n, hn0, hn, rfl⟩)⟩

/-- One and the same local spectral test works on all large tori. It may be a
higher eigenvalue of the local matrix when the original model is frustrated. -/
theorem UniqueSquares.select_level (h : UniqueSquares B H) :
    ∃ a : ℝ, SimpleTori B (levelProjection a H) ∧
      ∀ (n : ℕ) [NeZero n] (hn : B ≤ n),
        groundDensity (h.fits hn) (h.fits hn) h.hermitian = a := by
  obtain ⟨a, ⟨N, hN0, hN, ha⟩, hmin⟩ := h.minimum
  have hs : SimpleTori B (levelProjection a H) := by
    apply simpleTori_of_squares h.large (levelProjection_isStar a H) hN
      (compatible_levels h.hermitian (h.commutes N hN) a).comm
    · rw [ha]
      exact joint_groundDensity_ne_zero h.hermitian (h.commutes N hN) (h.unique N hN)
    · exact fun i _ hi ↦ rank_le_one_of_level_le h.hermitian (h.commutes i hi)
        (h.unique i hi) (hmin i hi)
  refine ⟨a, hs, fun n _ hn ↦ le_antisymm ?_ (hmin n hn)⟩
  apply groundDensity_le_level h.hermitian (h.commutes n hn)
  intro hz
  have hr := hs.rank n n hn hn
  rw [hz, rank_zero] at hr
  exact Nat.zero_ne_one hr

private theorem rank_one_eq_outer {I : Type*} [Fintype I]
    {R : Matrix I I ℂ} (hr : R.rank = 1) (hh : Rᴴ = R)
    {u : EuclideanSpace ℂ I} (hu : ‖u‖ = 1) (hf : R *ᵥ u.ofLp = u.ofLp) :
    R = vecMulVec u.ofLp (star u.ofLp) := by
  have hl : star u.ofLp ᵥ* R = star u.ofLp := by rw [← hh, ← star_mulVec, hf]
  have ht : trace (vecMulVec u.ofLp (star u.ofLp)) = 1 := by
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hu]
    simp
  have he := sandwich_of_rank_one hr (vecMulVec u.ofLp (star u.ofLp))
  rw [mul_vecMulVec, hf, vecMulVec_mul, hl, ht, one_smul] at he
  exact he.symm

variable [NeZero n] [NeZero m]

/-- At the selected energy the joint projector is the density of *any* unit
ground vector. -/
theorem UniqueSquares.ground_projection (h : UniqueSquares B H) (hn : B ≤ n)
    {a : ℝ} (hs : SimpleTori B (levelProjection a H))
    (ha : groundDensity (h.fits hn) (h.fits hn) h.hermitian = a)
    {u : EuclideanSpace ℂ (TorusVertex n n → α)} (hu : ‖u‖ = 1)
    (hg : u ∈ groundSpace (torusInteraction (h.fits hn) (h.fits hn) H).hamiltonian
      (minEigenvalue (hermitian_torus (h.fits hn) (h.fits hn) h.hermitian))) :
    joint (translates (h.fits hn) (h.fits hn) (levelProjection a H)) =
      vecMulVec u.ofLp (star u.ofLp) := by
  have hne : u.ofLp ≠ 0 := fun he ↦ by
    have hz : u = 0 := WithLp.ofLp_injective 2 he
    simp [hz] at hu
  have he := common_level_of_unique (h.commutes n hn) (mem_groundSpace_iff_mulVec.mp hg)
    hne (h.unique n hn)
  have hc := hs.compatible n n hn hn
  apply rank_one_eq_outer (hs.rank n n hn hn) hc.isStarProjection.isSelfAdjoint hu
  apply joint_mulVec_of_forall
  apply hc.mem_range.mp
  rw [joint_level_iff h.hermitian (h.commutes n hn), ← ha]
  exact he

/-- **Exact full-sequence stabilization.** For any fixed test pattern inside a
`d × d` square, all sufficiently large ground vectors have exactly the same
marginal in test coordinates. The two anchors and sides are arbitrary. -/
theorem UniqueSquares.stable_ground_marginal (h : UniqueSquares B H)
    {W : Type*} [Fintype W] {d : ℕ} (p : W ↪ Fin d × Fin d)
    (hn : B ≤ n) (hm : B ≤ m) (hd : d + 2 * r ≤ n) (hd' : d + 2 * r ≤ m)
    (x : TorusVertex n n) (y : TorusVertex m m)
    {u : EuclideanSpace ℂ (TorusVertex n n → α)}
    {v : EuclideanSpace ℂ (TorusVertex m m → α)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hgu : u ∈ groundSpace (torusInteraction (h.fits hn) (h.fits hn) H).hamiltonian
      (minEigenvalue (hermitian_torus (h.fits hn) (h.fits hn) h.hermitian)))
    (hgv : v ∈ groundSpace (torusInteraction (h.fits hm) (h.fits hm) H).hamiltonian
      (minEigenvalue (hermitian_torus (h.fits hm) (h.fits hm) h.hermitian))) :
    reducedAlong (p.trans (window (show d ≤ n by omega) (show d ≤ n by omega) x))
        (vecMulVec u.ofLp (star u.ofLp)) =
      reducedAlong (p.trans (window (show d ≤ m by omega) (show d ≤ m by omega) y))
        (vecMulVec v.ofLp (star v.ofLp)) := by
  obtain ⟨a, hs, he⟩ := h.select_level
  rw [← h.ground_projection hn hs (he n hn) hu hgu,
    ← h.ground_projection hm hs (he m hm) hv hgv]
  exact hs.stable_marginal hn hn hm hm hd hd hd' hd' p x y

end TNLean.PEPS.CommutingTorus
