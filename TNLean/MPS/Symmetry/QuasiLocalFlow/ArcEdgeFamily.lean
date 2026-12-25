/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeOperators
public import QICLean.ManyBody.Sites.GraphBall
public import TNLean.MPS.Symmetry.QuasiLocalFlow.ApproximateEdgeFamily
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Symmetry.QuasiLocalFlow.RingClustering

/-!
# The edge operators of a symmetric normal tensor form an edge family

The operators that insert the virtual matrices of a symmetric normal tensor at the two ends of an
arc are edge operators, in the sense of `IsApproxEdgeFamily`, for the normalized
periodic states along every sequence of rings and arcs. Their factor system is that of the virtual
projective representation.

## Main definitions

* `MPSTensor.ballAlgebra`: the operators on the ring supported on a ball, acting on the Hilbert
  space of the ring.

## Main results

* `MPSTensor.norm_eq_one_of_rotatePhysical_eq_smul`: the character of an on-site unitary symmetry
  of a normal tensor has modulus one.
* `MPSTensor.isClusteringFamily_normalizedMPVState`: the periodic states cluster between the
  balls about the ends of the arcs when the distance of the balls tends to infinity.
* `MPSTensor.exists_isApproxEdgeFamily`: the edge family of the tensor.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F.2.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody Filter

namespace MPSTensor

variable {d D N : ℕ}

/-! ### Operators on the Hilbert space of the ring -/

/-- The operators on the ring of `N` sites supported on the ball of radius `r` about `a`, as an
algebra of operators on the Hilbert space of the ring. -/
noncomputable def ballAlgebra (d : ℕ) (a : Fin N) (r : ℕ) :
    StarSubalgebra ℂ (MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N) :=
  (supportedOperators (fun _ : Fin N ↦ Fin d) (graphBall (SimpleGraph.cycleGraph N) a r)).map
    (toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ)).toStarAlgHom

theorem mem_ballAlgebra {a : Fin N} {r : ℕ} {T : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N} :
    T ∈ ballAlgebra d a r ↔ ∃ P ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) a r),
        toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) P = T :=
  Iff.rfl

theorem toEuclideanCLM_mem_ballAlgebra {a : Fin N} {r : ℕ}
    {P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hP : P ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) a r)) :
    toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) P ∈ ballAlgebra d a r :=
  ⟨P, hP, rfl⟩

theorem norm_toEuclideanCLM (P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    ‖toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) P‖ = ‖P‖ :=
  (Matrix.cstar_norm_def P).symm

theorem toEuclideanCLM_mem_unitary {P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hP : P ∈ unitaryGroup (Fin N → Fin d) ℂ) :
    toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) P ∈ unitary _ :=
  Unitary.map_mem (toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ)) hP

/-- If conjugation by the matrix `W` carries the operators supported on one ball close to operators
supported on another ball, it does so for the operators on the Hilbert space of the ring. -/
theorem exists_mem_ballAlgebra_norm_conj_sub_le {W : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    {a b : Fin N} {r r' : ℕ} {ε : ℝ}
    (h : ∀ O ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) a r), ∃ O' ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) b r'), ‖W * O * Wᴴ - O'‖ ≤ ε * ‖O‖)
    {X : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N} (hX : X ∈ ballAlgebra d a r) :
    ∃ X' ∈ ballAlgebra d b r', ‖toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) W * X *
      star (toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) W) - X'‖ ≤ ε * ‖X‖ := by
  obtain ⟨P, hP, rfl⟩ := mem_ballAlgebra.mp hX
  obtain ⟨O, hO, hPO⟩ := h P hP
  refine ⟨_, toEuclideanCLM_mem_ballAlgebra hO, ?_⟩
  rw [← map_star, ← map_mul, ← map_mul, ← map_sub, norm_toEuclideanCLM, norm_toEuclideanCLM]
  exact hPO

/-- An operator on the normalized periodic state is the rescaled operator on the periodic
state. -/
theorem toEuclideanCLM_normalizedMPVState (A : MPSTensor d D)
    (P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) P (normalizedMPVState A N) =
      (‖mpvState A N‖ : ℂ)⁻¹ • WithLp.toLp 2 (P *ᵥ mpv A) := by
  rw [normalizedMPVState, map_smul]
  rfl

theorem toEuclideanCLM_normalizedMPVState_eq_smul {A : MPSTensor d D}
    {P Q : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} {c : ℂ}
    (h : P *ᵥ mpv A = c • (Q *ᵥ mpv A)) :
    toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) P (normalizedMPVState A N) =
      c • toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) Q (normalizedMPVState A N) := by
  rw [toEuclideanCLM_normalizedMPVState, toEuclideanCLM_normalizedMPVState, h, smul_comm c]
  rfl

/-- An operator placed on a window of consecutive sites at distance at most `r` from the site `a` is
supported on the ball of radius `r` about `a`. -/
theorem placeAlong_chainWindow_mem_supportedOperators_graphBall {a : Fin N} {r c S : ℕ}
    (h : c + S ≤ N) (hl : a.val ≤ c + r) (hr : c + S ≤ a.val + r + 1)
    (M : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ) :
    placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow c h) M ∈
      supportedOperators (fun _ : Fin N ↦ Fin d) (graphBall (SimpleGraph.cycleGraph N) a r) := by
  open Fin.CommRing in
  refine supportedOperators_mono (X := fun _ : Fin N ↦ Fin d) (fun v hv ↦ ?_)
    (placeAlong_mem_supportedOperators (X := fun _ : Fin N ↦ Fin d) _ M)
  have : NeZero N := ⟨fun h0 ↦ by have := a.isLt; omega⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hv
  have hk := val_chainWindow c h k
  refine mem_graphBall_cycleGraph.mpr ⟨((chainWindow c h k).val : ℤ) - a.val,
    abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Fin.cast_val_eq_self, Fin.cast_val_eq_self]
  ring

/-- Operators supported on balls about the two ends of an arc commute when the balls are
disjoint. -/
theorem commute_of_mem_ballAlgebra {a b : Fin N} {r : ℕ} (hab : a.val + 1 + 2 * r ≤ b.val)
    (hba : b.val + 1 + 2 * r ≤ a.val + N) {S T : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N}
    (hS : S ∈ ballAlgebra d a r) (hT : T ∈ ballAlgebra d b r) : Commute S T := by
  obtain ⟨P, hP, rfl⟩ := hS
  obtain ⟨Q, hQ, rfl⟩ := hT
  refine (commute_of_mem_supportedOperators_of_disjoint hP hQ ?_).map
    (toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ)).toStarAlgHom
  have : NeZero N := ⟨fun h0 ↦ by have := a.isLt; omega⟩
  have h : IsGraphSeparated (SimpleGraph.cycleGraph N) {a} {b} (2 * r) :=
    isGraphSeparated_cycleGraph_of_val_bounds (a := a.val) (w := 1) (b := b.val) (w' := 1)
      (by simp) (by simp) (by omega) (by omega)
  simpa only [graphNeighborhood_singleton] using h.disjoint_graphNeighborhood

/-! ### Products of a one-site operator over a region -/

theorem regionOp_mul (u v : Matrix (Fin d) (Fin d) ℂ) (I : Finset (Fin N)) :
    regionOp (u * v) I = regionOp u I * regionOp v I := by
  rw [regionOp, regionOp, regionOp, piKronecker_mul]
  congr 1
  funext x
  by_cases hx : x ∈ I <;> simp [hx]

/-- Conjugation by the product of a one-site unitary over a region preserves supports. -/
theorem regionOp_conj_mem_supportedOperators {u : Matrix (Fin d) (Fin d) ℂ}
    (hu : u ∈ unitaryGroup (Fin d) ℂ) (I S : Finset (Fin N))
    {P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hP : P ∈ supportedOperators (fun _ : Fin N ↦ Fin d) S) :
    regionOp u I * P * (regionOp u I)ᴴ ∈ supportedOperators (fun _ : Fin N ↦ Fin d) S :=
  piKronecker_mul_mul_conjTranspose_mem_supportedOperators (X := fun _ : Fin N ↦ Fin d)
    (fun v _ ↦ by
      by_cases hv : v ∈ I
      · simp only [hv, ite_true]
        exact (Unitary.mem_iff.mp hu).2
      · simp [hv]) hP

/-- An operator supported in a region or in its complement that commutes with the product of a
one-site unitary over the whole ring commutes with the product over the region. -/
theorem commute_regionOp_of_commute {u : Matrix (Fin d) (Fin d) ℂ}
    (hu : u ∈ unitaryGroup (Fin d) ℂ) {I : Finset (Fin N)}
    {P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hP : P ∈ supportedOperators (fun _ : Fin N ↦ Fin d) I)
    (h : Commute P (piKronecker fun _ : Fin N ↦ u)) : Commute P (regionOp u I) := by
  have hc : regionOp u Iᶜ * star (regionOp u Iᶜ) = 1 :=
    (Unitary.mem_iff.mp (regionOp_mem_unitaryGroup hu _)).2
  have e : regionOp u I = piKronecker (fun _ : Fin N ↦ u) * star (regionOp u Iᶜ) := by
    rw [← regionOp_mul_regionOp_compl u I, mul_assoc, hc, mul_one]
  rw [e]
  exact h.mul_right (commute_of_mem_supportedOperators_of_disjoint hP
    (star_mem (regionOp_mem_supportedOperators u Iᶜ)) disjoint_compl_right)

/-! ### The character has modulus one -/

/-- If a one-site unitary acts on a normal tensor as `χ V A V⁻¹`, then `|χ| = 1`. -/
theorem norm_eq_one_of_rotatePhysical_eq_smul [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) {u : Matrix (Fin d) (Fin d) ℂ} (huu : u ∈ unitaryGroup (Fin d) ℂ)
    {χ : ℂ} {V : GL (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((V : Matrix (Fin D) (Fin D) ℂ) * A i * invMat V)) :
    ‖χ‖ = 1 := by
  obtain ⟨S, hS, hA⟩ := hA
  obtain ⟨n, hn⟩ : ∃ n, n = S + 1 := ⟨_, rfl⟩
  have h0 : mpvState A n ≠ 0 := mpvState_ne_zero_of_isNBlkInjective hA hS hn.ge
  have h1 : (piKronecker fun _ : Fin n ↦ u) *ᵥ mpv A = χ ^ n • mpv A := by
    rw [← siteMpv_const, piKronecker_mulVec_siteMpv]
    simp only [hu]
    rw [siteMpv_smul (fun _ ↦ χ) fun _ i ↦ (V : Matrix (Fin D) (Fin D) ℂ) * A i * invMat V,
      siteMpv_gauge (fun _ ↦ V) rfl (fun _ ↦ A), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h2 : toEuclideanCLM (n := Fin n → Fin d) (𝕜 := ℂ) (piKronecker fun _ : Fin n ↦ u)
      (mpvState A n) = χ ^ n • mpvState A n :=
    congrArg (WithLp.toLp 2) h1
  have h3 := ContinuousLinearMap.norm_map_of_mem_unitary
    (toEuclideanCLM_mem_unitary (piKronecker_mem_unitaryGroup fun _ : Fin n ↦ huu))
    (mpvState A n)
  rw [h2, norm_smul, norm_pow] at h3
  have h4 := mul_right_cancel₀ (norm_ne_zero_iff.mpr h0) (h3.trans (one_mul _).symm)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h4

/-! ### Clustering and edge operators along a sequence of rings -/

section Sequence

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a b : ∀ n, Fin (N n)} {r ℓ : ι → ℕ}

/-- The normalized periodic states of a normal tensor cluster between the balls of radius
`r n` about the sites `a n` and `b n` when the distance of the balls tends to infinity. The states
are nonzero on rings of more than `S` sites, where `S` is a length at which the tensor is
block-injective. -/
theorem isClusteringFamily_normalizedMPVState [NeZero D] {A : MPSTensor d D} {S : ℕ} (hS : 0 < S)
    (hA : Kraus.IsNBlkInjective A S) (hN : ∀ n, S < N n) (hℓ : Tendsto ℓ l atTop)
    (hℓ1 : ∀ n, 1 ≤ ℓ n)
    (hab : ∀ n, (a n).val + 1 + 2 * r n + ℓ n ≤ (b n).val)
    (hba : ∀ n, (b n).val + 1 + 2 * r n + ℓ n ≤ (a n).val + N n) :
    IsClusteringFamily l (fun n ↦ normalizedMPVState A (N n))
      (fun n ↦ ballAlgebra d (a n) (r n)) (fun n ↦ ballAlgebra d (b n) (r n)) := by
  obtain ⟨C, q, hC, hq0, hq1, h⟩ := exists_norm_mpvExpectation_mul_sub_mul_le_graphBall ⟨S, hS, hA⟩
  refine ⟨fun n ↦ norm_normalizedMPVState (mpvState_ne_zero_of_isNBlkInjective hA hS (hN n)),
    fun n S hS T hT ↦ commute_of_mem_ballAlgebra (by have := hab n; omega)
      (by have := hba n; omega) hS hT,
    fun n ↦ C * q ^ ℓ n, ?_, fun n ↦ by positivity, ?_⟩
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp hℓ).const_mul C
  · rintro n _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    have : NeZero (N n) := ⟨fun h0 ↦ by have := (a n).isLt; omega⟩
    have := h (a n) (b n) (r n) (ℓ n) (hℓ1 n) (hab n) (hba n) P hP Q hQ
    rw [← norm_toEuclideanCLM P, ← norm_toEuclideanCLM Q] at this
    refine le_trans (le_of_eq ?_) this
    rw [mpvExpectation, mpvExpectation, mpvExpectation]
    simp only [← map_mul]
    rfl

variable {G : Type*} [Group G]

/-- **The edge family of a symmetric normal tensor.** Let the tensor rotated by `u g` be
`χ g V_g A V_g⁻¹` with `V_h V_g = ω g h V_{g h}`. Along every sequence of rings and arcs
`[a n, b n]` the products of `u g` over the arcs act on the normalized periodic states by edge
operators on the first and on the last `S` sites of the arcs, with factor system `ω`. Here `S` is a
length at which the tensor is block-injective, the arcs have at least `2 S` sites, and the balls
about their ends contain these sites. -/
theorem exists_isApproxEdgeFamily [NeZero D] {A : MPSTensor d D} {S : ℕ} (hS : 0 < S)
    (hA : Kraus.IsNBlkInjective A S)
    {u : G →* Matrix (Fin d) (Fin d) ℂ} (huu : ∀ g, u g ∈ unitaryGroup (Fin d) ℂ)
    {χ : G →* ℂ} {V : G → GL (Fin D) ℂ} {ω : G → G → ℂ}
    (hu : ∀ g, rotatePhysical (u g) A = fun i ↦
      χ g • ((V g : Matrix (Fin D) (Fin D) ℂ) * A i * invMat (V g)))
    (hV : ∀ g h, (V h : Matrix (Fin D) (Fin D) ℂ) * (V g : Matrix (Fin D) (Fin D) ℂ) =
      ω g h • (V (g * h) : Matrix (Fin D) (Fin D) ℂ))
    (hr : ∀ n, S ≤ r n + 1) (hab : ∀ n, (a n).val + 2 * S ≤ (b n).val + 1) :
    ∃ L R, IsApproxEdgeFamily l (fun n ↦ normalizedMPVState A (N n))
      (fun n ↦ ballAlgebra d (a n) (r n)) (fun n ↦ ballAlgebra d (b n) (r n))
      (fun g n ↦ toEuclideanCLM (n := Fin (N n) → Fin d) (𝕜 := ℂ)
        (regionOp (u g) (Finset.Icc (a n) (b n)))) ω L R := by
  have hinj : Kraus.IsInjective (Kraus.block A S) :=
    (Kraus.isNBlkInjective_iff_isInjective_block A S).mp hA
  choose L hL using fun g ↦ exists_isLeftEdgeOp hinj (V g : Matrix (Fin D) (Fin D) ℂ)
  choose R hR using fun g ↦ exists_isRightEdgeOp hinj (invMat (V g))
  have hχ : ∀ g, ‖χ g‖ = 1 := fun g ↦
    norm_eq_one_of_rotatePhysical_eq_smul ⟨S, hS, hA⟩ (huu g) (hu g)
  have ha : ∀ n, (a n).val + S ≤ N n := fun n ↦ by have := hab n; have := (b n).isLt; omega
  have hb : ∀ n, (b n).val + 1 - S + S ≤ N n := fun n ↦ by
    have := hab n; have := (b n).isLt; omega
  refine ⟨fun g n ↦ toEuclideanCLM (n := Fin (N n) → Fin d) (𝕜 := ℂ)
      (χ g ^ (Finset.Icc (a n) (b n)).card •
        placeAlong (X := fun _ ↦ Fin d) (chainWindow (a n).val (ha n)) (L g)),
    fun g n ↦ toEuclideanCLM (n := Fin (N n) → Fin d) (𝕜 := ℂ)
      (placeAlong (X := fun _ ↦ Fin d) (chainWindow ((b n).val + 1 - S) (hb n)) (R g)),
    fun g n ↦ toEuclideanCLM_mem_ballAlgebra (SMulMemClass.smul_mem _
      (placeAlong_chainWindow_mem_supportedOperators_graphBall _ (by omega)
        (by have := hr n; omega) _)),
    fun g n ↦ toEuclideanCLM_mem_ballAlgebra
      (placeAlong_chainWindow_mem_supportedOperators_graphBall _ (by have := hr n; omega)
        (by have := hab n; omega) _),
    fun g ↦ ⟨‖L g‖, fun n ↦ ?_⟩, fun g ↦ ⟨‖R g‖, fun n ↦ ?_⟩, fun g ↦ ?_, fun g h ↦ ?_⟩
  · rw [norm_toEuclideanCLM, norm_smul, norm_pow, hχ, one_pow, one_mul]
    exact norm_placeAlong_le (X := fun _ ↦ Fin d) _ _
  · rw [norm_toEuclideanCLM]
    exact norm_placeAlong_le (X := fun _ ↦ Fin d) _ _
  · refine ApproxEq.of_eq fun n ↦ ?_
    rw [← mul_apply_eq_comp, ← map_mul]
    refine (toEuclideanCLM_normalizedMPVState_eq_smul (c := 1) ?_).trans (one_smul _ _)
    rw [regionOp_Icc_mulVec_mpv hS (hu g) (hL g) (hR g) (c := (b n).val + 1 - S)
      (by have := hab n; omega) (by have := hab n; omega), smul_mul_assoc, Matrix.smul_mulVec,
      one_smul]
  · refine ApproxEq.of_eq fun n ↦ ?_
    rw [← map_star, ← map_mul, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    refine toEuclideanCLM_normalizedMPVState_eq_smul ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.star_eq_conjTranspose,
      regionOp_conj_placeAlong_mul_mulVec_mpv (huu g) (hu g) (hL g) (hL h) (hL (g * h)) (hV g h)
        (ha n) (fun k ↦ Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by simp),
          Fin.le_def.mpr (by have := hab n; simp; omega)⟩), smul_comm (ω g h), map_mul χ, mul_pow,
      mul_comm (χ g ^ _)]

end Sequence

end MPSTensor
