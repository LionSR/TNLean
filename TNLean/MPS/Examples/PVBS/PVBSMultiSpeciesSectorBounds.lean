/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesDecoupling

/-!
# Active-Volume Subspaces, Suffix Projections, and Duplicate-Sector Bounds for Multi-Species PVBS

This module defines the active-volume prefix and suffix ground subspaces for the open-chain
`n`-species PVBS Hamiltonian (`pvbsMultiOpenLeftGroundSpace` and `pvbsMultiOpenTailGroundSpace`),
characterizes their elements fiberwise, computes the exact action of the suffix ground projection
on concatenated and snoc'd multi-species ground states, and establishes the exponential martingale
overlap bound on every duplicate-species sector (`norm_sq_starProjection_tailGroundSpace_dup_le`).

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097.
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Section 3.
-/

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)

/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "ψOpen" => pvbsMultiOpenGroundState

variable {n : ℕ}

/-- Prefix ground subspace `U = ker H_{[0, M)}` inside `MSpace n (M + 1)`, consisting of states
annihilated by all open-chain bonds strictly to the left of the last site `M`. -/
def pvbsMultiOpenLeftGroundSpace (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (M : ℕ) :
    Submodule ℂ (MSpace n (M + 1)) :=
  ker (toEuclideanLin ((Hopen q η (M + 1)).restrict fun k => k.val + 1 < M).hamiltonian)

/-- Suffix ground subspace `V = ker H_{[K, K + L)}` inside `MSpace n (K + L)`, consisting of states
annihilated by all open-chain bonds supported inside the last `L` sites. -/
def pvbsMultiOpenTailGroundSpace (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (K L : ℕ) :
    Submodule ℂ (MSpace n (K + L)) :=
  ker (toEuclideanLin
    ((Hopen q η (K + L)).restrict fun k => K ≤ k.val ∧ k.val + 1 < K + L).hamiltonian)

/-- Explicit uniform constant in the exponential active-volume martingale C3 bound for a nonzero
noncritical parameter vector `q : Fin n → ℂ`. -/
def pvbsMultiC3Const (q : Fin n → ℂ) : ℝ :=
  let Cgt := pvbsGapDenomSum q * pvbsBoundaryScale q
  let Cdec := 2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2
  let Cerr := (2 : ℝ) ^ n * Cgt + 2 * Cdec
  (2 : ℝ) ^ n * Cgt + 34 * (n : ℝ) * pvbsBoundaryScale q + 32 * Cerr ^ 2 + 16 * Cdec ^ 2 +
    pvbsBoundaryScale q + Cgt

theorem pvbsMultiC3Const_nonneg (q : Fin n → ℂ) : 0 ≤ pvbsMultiC3Const q := by
  have := pvbsGapDenomSum_nonneg q; have := (pvbsBoundaryScale_pos q).le
  unfold pvbsMultiC3Const; positivity

/-- Weighted Cauchy-Schwarz inequality `‖∑ a_i d_i‖^2 ≤ (∑ a_i)(∑ a_i ‖d_i‖^2)` for nonnegative
real weights `a_i`. -/
theorem pvbsMulti_norm_sum_real_mul_sq_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (d : ι → ℂ) :
    ‖∑ i ∈ s, (a i : ℂ) * d i‖ ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * ‖d i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, (a i : ℂ) * d i‖ ≤
      ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * ‖d i‖) := by
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i hi), ← mul_assoc,
      Real.mul_self_sqrt (ha i hi)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * ‖d i‖)
  calc ‖∑ i ∈ s, (a i : ℂ) * d i‖ ^ 2
      ≤ (∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * ‖d i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i ∈ s, Real.sqrt (a i) ^ 2) * ∑ i ∈ s, (Real.sqrt (a i) * ‖d i‖) ^ 2 := h2
    _ = (∑ i ∈ s, a i) * ∑ i ∈ s, a i * ‖d i‖ ^ 2 := by
        congr 1
        · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
        · exact Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (ha i hi)]

/-- Fiberwise characterization of `pvbsMultiOpenLeftGroundSpace`: a vector belongs to
`ker H_{[0, M)}` iff every slice at a fixed last-site state `c` belongs to `ker H_M`. -/
theorem mem_pvbsMultiOpenLeftGroundSpace_iff {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (M : ℕ) (v : MSpace n (M + 1)) :
    v ∈ pvbsMultiOpenLeftGroundSpace q η M ↔
      ∀ c : Fin (n + 1), WithLp.toLp 2 (fun τ : Cfg (n + 1) M => v (Fin.snoc τ c)) ∈
        ker (toEuclideanLin (Hopen q η M).hamiltonian) := by
  have hpsd : ∀ k, ((Hopen q η (M + 1)).term k).PosSemidef := fun k =>
    Matrix.nonneg_iff_posSemidef.mp <| Interaction.ofPlaceAlong_term_nonneg _
      (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k
  have hpsdM : ∀ k, ((Hopen q η M).term k).PosSemidef := fun k =>
    Matrix.nonneg_iff_posSemidef.mp <| Interaction.ofPlaceAlong_term_nonneg _
      (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k
  rw [pvbsMultiOpenLeftGroundSpace,
    Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff hpsd]
  simp_rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hpsdM]
  have hsw (τ : Cfg (n + 1) M) (c : Fin (n + 1)) {j : ℕ} (hj : j + 1 < M) :
      Fin.snoc τ c ∘ Equiv.swap (⟨j, by omega⟩ : Fin (M + 1)) ⟨j + 1, by omega⟩ =
        Fin.snoc (τ ∘ Equiv.swap (⟨j, by omega⟩ : Fin M) ⟨j + 1, hj⟩) c := by
    have h1 : (⟨j, by omega⟩ : Fin (M + 1)) = (⟨j, by omega⟩ : Fin M).castSucc := rfl
    have h2 : (⟨j + 1, by omega⟩ : Fin (M + 1)) = (⟨j + 1, hj⟩ : Fin M).castSucc := rfl
    funext x; refine Fin.lastCases ?_ (fun a => ?_) x
    · simp only [Function.comp_apply, Fin.snoc_last]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), Fin.snoc_last]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, Equiv.swap_apply_def]
      rw [h1, h2]
      by_cases ha1 : a = ⟨j, by omega⟩
      · subst ha1; rw [ite_eq_left rfl, ite_eq_left rfl, Fin.snoc_castSucc]
      · by_cases ha2 : a = ⟨j + 1, hj⟩
        · subst ha2
          have hc1 : (⟨j + 1, hj⟩ : Fin M).castSucc ≠ (⟨j, by omega⟩ : Fin M).castSucc :=
            fun h => ha1 (Fin.castSucc_injective M h)
          rw [ite_eq_right hc1, ite_eq_left rfl, ite_eq_right ha1, ite_eq_left rfl,
            Fin.snoc_castSucc]
        · have hc1 : a.castSucc ≠ (⟨j, by omega⟩ : Fin M).castSucc :=
            fun h => ha1 (Fin.castSucc_injective M h)
          have hc2 : a.castSucc ≠ (⟨j + 1, hj⟩ : Fin M).castSucc :=
            fun h => ha2 (Fin.castSucc_injective M h)
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right ha1, ite_eq_right ha2,
            Fin.snoc_castSucc]
  constructor
  · intro hv c k
    have hM : 2 ≤ M := by have := k.isLt; omega
    have hk := hv ⟨k.val, by omega⟩ (by dsimp; omega)
    ext τ
    have hσ := congrArg (fun w : MSpace n (M + 1) => w (Fin.snoc τ c)) hk
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega)] at hσ
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hM]
    have ha0 : (⟨k.val, by omega⟩ : Fin (M + 1)) = (⟨k.val, by omega⟩ : Fin M).castSucc := rfl
    have ha1 : (⟨k.val + 1, by omega⟩ : Fin (M + 1)) = (⟨k.val + 1, by omega⟩ : Fin M).castSucc :=
      rfl
    rw [hsw τ c (j := k.val) (by omega), ha0, ha1, Fin.snoc_castSucc, Fin.snoc_castSucc] at hσ
    simpa only [PiLp.zero_apply] using hσ
  · intro hv k hk
    have hM : 2 ≤ M := by omega
    ext σ; obtain ⟨⟨c, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (M + 1) => Fin (n + 1)).surjective σ
    have hτ := congrArg (fun w : MSpace n M => w τ) (hv c ⟨k.val, by omega⟩)
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hM] at hτ
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega)]
    rw [Fin.snocEquiv_apply]
    have ha0 : (⟨k.val, by omega⟩ : Fin (M + 1)) = (⟨k.val, by omega⟩ : Fin M).castSucc := rfl
    have ha1 : (⟨k.val + 1, by omega⟩ : Fin (M + 1)) = (⟨k.val + 1, by omega⟩ : Fin M).castSucc :=
      rfl
    rw [hsw τ c (j := k.val) (by omega), ha0, ha1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    simpa only [PiLp.zero_apply] using hτ

/-- Fiberwise characterization of the suffix ground subspace `pvbsMultiOpenTailGroundSpace`: a
vector belongs to `ker H_{[K, K + L)}` iff every suffix slice at a fixed prefix `u` belongs to
`ker H_L`. -/
theorem mem_pvbsMultiOpenTailGroundSpace_iff {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (K L : ℕ) (v : MSpace n (K + L)) :
    v ∈ pvbsMultiOpenTailGroundSpace q η K L ↔
      ∀ u : Cfg (n + 1) K, WithLp.toLp 2 (fun τ : Cfg (n + 1) L => v (Fin.append u τ)) ∈
        ker (toEuclideanLin (Hopen q η L).hamiltonian) := by
  have hpsd : ∀ k, ((Hopen q η (K + L)).term k).PosSemidef := fun k =>
    Matrix.nonneg_iff_posSemidef.mp <| Interaction.ofPlaceAlong_term_nonneg _
      (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k
  have hpsdL : ∀ k, ((Hopen q η L).term k).PosSemidef := fun k =>
    Matrix.nonneg_iff_posSemidef.mp <| Interaction.ofPlaceAlong_term_nonneg _
      (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k
  rw [pvbsMultiOpenTailGroundSpace,
    Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff hpsd]
  simp_rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hpsdL]
  have hsw (u : Cfg (n + 1) K) (τ : Cfg (n + 1) L) {j : ℕ} (hj : j + 1 < L) :
      Fin.append u τ ∘ Equiv.swap (⟨K + j, by omega⟩ : Fin (K + L)) ⟨K + j + 1, by omega⟩ =
        Fin.append u (τ ∘ Equiv.swap (⟨j, by omega⟩ : Fin L) ⟨j + 1, hj⟩) := by
    have h1 : (⟨K + j, by omega⟩ : Fin (K + L)) = Fin.natAdd K ⟨j, by omega⟩ := rfl
    have h2 : (⟨K + j + 1, by omega⟩ : Fin (K + L)) = Fin.natAdd K ⟨j + 1, hj⟩ :=
      Fin.ext (by simp [Nat.add_assoc])
    funext x; refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · simp only [Function.comp_apply, Fin.append_left]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right, Equiv.swap_apply_def]
      rw [h1, h2]
      by_cases hb1 : b = ⟨j, by omega⟩
      · subst hb1; rw [ite_eq_left rfl, ite_eq_left rfl, Fin.append_right]
      · by_cases hb2 : b = ⟨j + 1, hj⟩
        · subst hb2
          have hc1 : Fin.natAdd K (⟨j + 1, hj⟩ : Fin L) ≠ Fin.natAdd K ⟨j, by omega⟩ :=
            fun h => hb1 (Fin.natAdd_injective L K h)
          rw [ite_eq_right hc1, ite_eq_left rfl, ite_eq_right hb1, ite_eq_left rfl,
            Fin.append_right]
        · have hc1 : Fin.natAdd K b ≠ Fin.natAdd K ⟨j, by omega⟩ :=
            fun h => hb1 (Fin.natAdd_injective L K h)
          have hc2 : Fin.natAdd K b ≠ Fin.natAdd K ⟨j + 1, hj⟩ :=
            fun h => hb2 (Fin.natAdd_injective L K h)
          rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hb1, ite_eq_right hb2,
            Fin.append_right]
  constructor
  · intro hv u j
    have hL : 2 ≤ L := by have := j.isLt; omega
    have hj := hv ⟨K + j.val, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
    ext τ
    have hσ := congrArg (fun w : MSpace n (K + L) => w (Fin.append u τ)) hj
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega)] at hσ
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hL]
    have ha0 : (⟨K + j.val, by omega⟩ : Fin (K + L)) = Fin.natAdd K ⟨j.val, by omega⟩ := rfl
    have ha1 : (⟨K + j.val + 1, by omega⟩ : Fin (K + L)) = Fin.natAdd K ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by simp [Nat.add_assoc])
    rw [hsw u τ (j := j.val) (by omega), ha0, ha1, Fin.append_right, Fin.append_right] at hσ
    simpa only [PiLp.zero_apply] using hσ
  · intro hv k hk
    have hL : 2 ≤ L := by omega
    ext σ; obtain ⟨⟨u, τ⟩, rfl⟩ := (Fin.appendEquiv K L).surjective σ
    have hτ := congrArg (fun w : MSpace n L => w τ) (hv u ⟨k.val - K, by omega⟩)
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hL] at hτ
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega)]
    have hApp : (Fin.appendEquiv K L) (u, τ) = Fin.append u τ := rfl
    rw [hApp]
    have hkEq : K + (k.val - K) = k.val := by omega
    have ha0 : (⟨k.val, by omega⟩ : Fin (K + L)) = Fin.natAdd K ⟨k.val - K, by omega⟩ :=
      Fin.ext (by simp [hkEq])
    have ha1 : (⟨k.val + 1, by omega⟩ : Fin (K + L)) = Fin.natAdd K ⟨k.val - K + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    have hsw' :
        Fin.append u τ ∘ Equiv.swap (⟨k.val, by omega⟩ : Fin (K + L)) ⟨k.val + 1, by omega⟩ =
        Fin.append u (τ ∘ Equiv.swap (⟨k.val - K, by omega⟩ : Fin L) ⟨k.val - K + 1, by omega⟩) :=
      by
      have h0 : (⟨k.val, by omega⟩ : Fin (K + L)) = ⟨K + (k.val - K), by omega⟩ :=
        Fin.ext (by simp [hkEq])
      have h1 : (⟨k.val + 1, by omega⟩ : Fin (K + L)) = ⟨K + (k.val - K) + 1, by omega⟩ :=
        Fin.ext (by simp [hkEq])
      rw [h0, h1]; exact hsw u τ (j := k.val - K) (by omega)
    rw [hsw', ha0, ha1, Fin.append_right, Fin.append_right]
    simpa only [PiLp.zero_apply] using hτ

/-- Action of the suffix ground projection on a product state `pvbsMultiAppendVec f g`. -/
theorem starProjection_tailGroundSpace_appendVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K L : ℕ} (hL : n ≤ L)
    (f : MSpace n K) (g : MSpace n L) :
    (pvbsMultiOpenTailGroundSpace q η K L).starProjection (pvbsMultiAppendVec f g) =
      ∑ B : Finset (Fin n),
        (⟪ψOpen q η L B, g⟫_ℂ / (pvbsPartitionFn q L B : ℂ)) •
          pvbsMultiAppendVec f (ψOpen q η L B) := by
  let V := pvbsMultiOpenTailGroundSpace q η K L
  have hmem : ∀ B : Finset (Fin n), pvbsMultiAppendVec f (ψOpen q η L B) ∈ V := fun B => by
    rw [mem_pvbsMultiOpenTailGroundSpace_iff hη]; intro u
    have h : WithLp.toLp 2 (fun τ => pvbsMultiAppendVec f (ψOpen q η L B) (Fin.append u τ)) =
        f u • ψOpen q η L B := by ext τ; simp [pvbsMultiAppendVec_append]
    rw [h]; exact Submodule.smul_mem _ _ (pvbsMultiOpenGroundState_mem_ker hq hη L B)
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.sum_mem _ fun B _ => Submodule.smul_mem _ _ (hmem B)) ?_
  rw [Submodule.mem_orthogonal]; intro z hz
  rw [mem_pvbsMultiOpenTailGroundSpace_iff hη] at hz
  let r : MSpace n L := g - ∑ B : Finset (Fin n),
    (⟪ψOpen q η L B, g⟫_ℂ / (pvbsPartitionFn q L B : ℂ)) • ψOpen q η L B
  have hsub : pvbsMultiAppendVec f g - ∑ B : Finset (Fin n),
        (⟪ψOpen q η L B, g⟫_ℂ / (pvbsPartitionFn q L B : ℂ)) •
          pvbsMultiAppendVec f (ψOpen q η L B) = pvbsMultiAppendVec f r := by
    ext σ; simp only [r, pvbsMultiAppendVec, WithLp.ofLp_toLp, PiLp.sub_apply, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub]
  have hr_orth (C : Finset (Fin n)) : ⟪ψOpen q η L C, r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single C (fun B _ hBC => by
        rw [inner_pvbsMultiOpenGroundState_eq_zero q η L hBC.symm, mul_zero]) (by simp),
      inner_pvbsMultiOpenGroundState_self q hη, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (pvbsPartitionFn_pos hq ((by simpa using C.card_le_univ : C.card ≤ n).trans hL)).ne'),
      sub_self]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.appendEquiv K L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hzu : WithLp.toLp 2 (fun τ => z (Fin.append u τ)) ∈
      Submodule.span ℂ (Set.range fun S : {S : Finset (Fin n) // S.card ≤ L} =>
        ψOpen q η L S.val) := ker_pvbsMultiOpenInteraction_eq_span hq hη L ▸ hz u
  have hinner : ∑ τ : Cfg (n + 1) L,
      pvbsMultiAppendVec f r (Fin.append u τ) * (starRingEnd ℂ) (z (Fin.append u τ)) =
      f u * ⟪WithLp.toLp 2 (fun τ => z (Fin.append u τ)), r⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_; rw [pvbsMultiAppendVec_append]; ring
  change ∑ τ : Cfg (n + 1) L,
      pvbsMultiAppendVec f r (Fin.append u τ) * (starRingEnd ℂ) (z (Fin.append u τ)) = 0
  rw [hinner]
  have hzr : ⟪WithLp.toLp 2 (fun τ => z (Fin.append u τ)), r⟫_ℂ = 0 := by
    refine Submodule.span_induction (p := fun y _ => ⟪y, r⟫_ℂ = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy => by simp [inner_add_left, hx, hy])
      (fun _ _ _ hx => by simp [inner_smul_left, hx]) hzu
    rintro _ ⟨C, rfl⟩; exact hr_orth C.val
  rw [hzr, mul_zero]

/-- Exact suffix projection of `pvbsMultiSnocVec (ψOpen q η (K + l) S) 0`. -/
theorem starProjection_tailGroundSpace_snoc_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K l : ℕ} (hl : n ≤ l)
    (S : Finset (Fin n)) :
    (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsMultiSnocVec (ψOpen q η (K + l) S) 0) =
      ∑ B ∈ S.powerset, (pvbsSplitCoeff q η K (S \ B) B *
        (pvbsPartitionFn q l B : ℂ) / (pvbsPartitionFn q (l + 1) B : ℂ)) •
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B) := by
  have hsplit : pvbsMultiSnocVec (ψOpen q η (K + l) S) 0 = ∑ B ∈ S.powerset,
      pvbsSplitCoeff q η K (S \ B) B •
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (pvbsMultiSnocVec (ψOpen q η l B) 0) := by
    rw [pvbsMultiOpenGroundState_append_decomp q η K l S]
    simp_rw [← pvbsMultiSnocVec_append_eq]
    ext σ; simp only [pvbsMultiSnocVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hzero (C B : Finset (Fin n)) :
      ⟪∑ a ∈ C, pvbsSplitCoeff q η l (C.erase a) {a} •
          pvbsMultiSnocVec (ψOpen q η l (C.erase a)) a.succ,
        pvbsMultiSnocVec (ψOpen q η l B) 0⟫_ℂ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_left, inner_pvbsMultiSnocVec, ite_eq_right (Fin.succ_ne_zero a), mul_zero]
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul, starProjection_tailGroundSpace_appendVec hq hη (by omega)]
  rw [Finset.sum_eq_single B (fun C _ hCB => ?_) (by simp)]
  · rw [pvbsMultiOpenGroundState_snoc_decomp q η l B, inner_add_left, hzero, add_zero,
      inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη,
      smul_smul, mul_div_assoc]
  · rw [pvbsMultiOpenGroundState_snoc_decomp q η l C, inner_add_left, hzero, add_zero,
      inner_pvbsMultiSnocVec, ite_eq_left rfl,
      inner_pvbsMultiOpenGroundState_eq_zero q η l hCB, zero_div, zero_smul]

/-- Exact suffix projection of `pvbsMultiSnocVec (ψOpen q η (K + l) T) a.succ`. -/
theorem starProjection_tailGroundSpace_snoc_succ {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K l : ℕ} (hl : n ≤ l)
    (T : Finset (Fin n)) (a : Fin n) :
    (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsMultiSnocVec (ψOpen q η (K + l) T) a.succ) =
      ∑ B ∈ (T.erase a).powerset, (pvbsSplitCoeff q η K (T \ B) B *
        (star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ)) /
          (pvbsPartitionFn q (l + 1) (insert a B) : ℂ)) •
        pvbsMultiAppendVec (ψOpen q η K (T \ B)) (ψOpen q η (l + 1) (insert a B)) := by
  have hsplit : pvbsMultiSnocVec (ψOpen q η (K + l) T) a.succ = ∑ B ∈ T.powerset,
      pvbsSplitCoeff q η K (T \ B) B •
        pvbsMultiAppendVec (ψOpen q η K (T \ B)) (pvbsMultiSnocVec (ψOpen q η l B) a.succ) := by
    rw [pvbsMultiOpenGroundState_append_decomp q η K l T]
    simp_rw [← pvbsMultiSnocVec_append_eq]
    ext σ; simp only [pvbsMultiSnocVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hinner_succ (C B : Finset (Fin n)) :
      ⟪ψOpen q η (l + 1) C, pvbsMultiSnocVec (ψOpen q η l B) a.succ⟫_ℂ =
        if a ∉ B ∧ C = insert a B then
          star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ) else 0 := by
    rw [pvbsMultiOpenGroundState_snoc_decomp q η l C, inner_add_left, inner_pvbsMultiSnocVec,
      ite_eq_right (Fin.succ_ne_zero a).symm, zero_add, sum_inner]
    by_cases haC : a ∈ C
    · rw [Finset.sum_eq_single a (fun b _ hba => by
        rw [inner_smul_left, inner_pvbsMultiSnocVec,
          ite_eq_right (fun h => hba (Fin.succ_injective n h)), mul_zero])
        (fun hnot => absurd haC hnot)]
      rw [inner_smul_left, inner_pvbsMultiSnocVec, ite_eq_left rfl]
      by_cases hCB : C.erase a = B
      · have haB : a ∉ B := hCB ▸ Finset.notMem_erase a C
        have hCeq : C = insert a B := hCB ▸ (Finset.insert_erase haC).symm
        rw [ite_eq_left ⟨haB, hCeq⟩, hCB, inner_pvbsMultiOpenGroundState_self q hη]; rfl
      · rw [inner_pvbsMultiOpenGroundState_eq_zero q η l hCB, mul_zero, ite_eq_right]
        rintro ⟨haB, rfl⟩; exact hCB (Finset.erase_insert haB)
    · rw [Finset.sum_eq_zero fun b hb => by
        rw [inner_smul_left, inner_pvbsMultiSnocVec,
          ite_eq_right (fun h : b.succ = a.succ => haC ((Fin.succ_injective n h) ▸ hb)),
          mul_zero], ite_eq_right]
      rintro ⟨_, rfl⟩; exact haC (Finset.mem_insert_self a B)
  have hterm (B : Finset (Fin n)) :
      (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsSplitCoeff q η K (T \ B) B •
          pvbsMultiAppendVec (ψOpen q η K (T \ B)) (pvbsMultiSnocVec (ψOpen q η l B) a.succ)) =
      if a ∉ B then
        (pvbsSplitCoeff q η K (T \ B) B *
          (star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ)) /
            (pvbsPartitionFn q (l + 1) (insert a B) : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (T \ B)) (ψOpen q η (l + 1) (insert a B))
      else 0 := by
    rw [map_smul, starProjection_tailGroundSpace_appendVec hq hη (by omega)]
    by_cases haB : a ∉ B
    · rw [ite_eq_left haB, Finset.sum_eq_single (insert a B) (fun C _ hne => by
          rw [hinner_succ, ite_eq_right fun h => hne h.2, zero_div, zero_smul]) (by simp),
        hinner_succ, ite_eq_left ⟨haB, rfl⟩, smul_smul]; congr 1; ring
    · rw [ite_eq_right haB, Finset.sum_eq_zero fun C _ => by
          rw [hinner_succ, ite_eq_right fun h => haB h.1, zero_div, zero_smul], smul_zero]
  rw [hsplit, map_sum]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hpow : T.powerset.filter (fun B => a ∉ B) = (T.erase a).powerset := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [hpow]

/-- Right-localized species migration bound: moving a species `b` with `1 < ‖q b‖` from the prefix
`[0, K)` into the suffix `[K, K + l)` gains a factor of at least `(Cgt * r^(2l))⁻¹`. -/
theorem pvbsMulti_stepGt_bound {q : Fin n → ℂ} {K l : ℕ} (hl : n ≤ l)
    {B A : Finset (Fin n)} {b : Fin n} (hbA : b ∈ A) (hbB : b ∉ B) (hqb : 1 < ‖q b‖) :
    pvbsPartitionFn q K A * pvbsPartitionFn q l B ≤
      (pvbsGapDenomSum q * pvbsBoundaryScale q) * pvbsMultiDecayRate q ^ (2 * l) *
        ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (A.erase b) *
          pvbsPartitionFn q l (insert b B)) := by
  have hqb0 : 0 < ‖q b‖ := zero_lt_one.trans hqb
  have hA1 : pvbsPartitionFn q K A ≤
      (‖q b‖ ^ 2) ^ K / (‖q b‖ ^ 2 - 1) * pvbsPartitionFn q K (A.erase b) := by
    have h1 := pvbsPartitionFn_insert_le q K (Finset.notMem_erase b A)
    rw [Finset.insert_erase hbA] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (geom_sum_le_of_one_lt (by nlinarith only [hqb]) K)
      (pvbsPartitionFn_nonneg q K _))
  have hB1 : (‖q b‖ ^ 2) ^ (l - n) * pvbsPartitionFn q l B ≤
      pvbsPartitionFn q l (insert b B) := pvbsPartitionFn_insert_ge_right hbB hqb hl
  have hB2 : pvbsPartitionFn q l B ≤
      ‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l * pvbsPartitionFn q l (insert b B) := by
    have hpow : (‖q b‖ ^ 2) ^ (l - n) * (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l) = 1 := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 (l - n), mul_comm 2 l,
        show l * 2 = (l - n) * 2 + 2 * n by omega, pow_add]; field_simp [hqb0.ne']
    calc pvbsPartitionFn q l B
        = ((‖q b‖ ^ 2) ^ (l - n) * pvbsPartitionFn q l B) *
            (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l) := by
          rw [mul_right_comm, hpow, one_mul]
      _ ≤ pvbsPartitionFn q l (insert b B) * (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l) :=
          mul_le_mul_of_nonneg_right hB1 (by positivity)
      _ = _ := by ring
  have hDq0 := pvbsGapDenomSum_nonneg q
  have hCgt0 : 0 ≤ pvbsGapDenomSum q * pvbsBoundaryScale q :=
    mul_nonneg hDq0 (pvbsBoundaryScale_pos q).le
  have hcoef : (‖q b‖ ^ 2 - 1)⁻¹ * (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l) ≤
      pvbsGapDenomSum q * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) := by
    rw [← mul_assoc]
    refine mul_le_mul (mul_le_mul (inv_sub_one_le_pvbsGapDenomSum q hqb)
        (norm_pow_le_pvbsBoundaryScale q b) (by positivity) hDq0) ?_ (by positivity) hCgt0
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (norm_inv_le_pvbsMultiDecayRate q hqb) _
  have hsub_pos : 0 < ‖q b‖ ^ 2 - 1 := by nlinarith only [hqb]
  have hZK := pvbsPartitionFn_nonneg q K (A.erase b)
  have hZl := pvbsPartitionFn_nonneg q l (insert b B)
  calc pvbsPartitionFn q K A * pvbsPartitionFn q l B
      ≤ ((‖q b‖ ^ 2) ^ K / (‖q b‖ ^ 2 - 1) * pvbsPartitionFn q K (A.erase b)) *
          (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l * pvbsPartitionFn q l (insert b B)) :=
        mul_le_mul hA1 hB2 (pvbsPartitionFn_nonneg q l B) (by positivity)
    _ = ((‖q b‖ ^ 2 - 1)⁻¹ * (‖q b‖ ^ (2 * n) * (‖q b‖⁻¹ ^ 2) ^ l)) *
          ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (A.erase b) *
            pvbsPartitionFn q l (insert b B)) := by rw [div_eq_mul_inv]; ring
    _ ≤ pvbsGapDenomSum q * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
          ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (A.erase b) *
            pvbsPartitionFn q l (insert b B)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Left-localized boundary weight bound: placing a species `a` with `0 < ‖q a‖ < 1` at the right
endpoint `l` of `[0, l + 1)` carries weight at most `Pq * r^(2l)` relative to `Z_{l+1}(B ∪ {a})`. -/
theorem pvbsMulti_stepLt_bound {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {l : ℕ} (hl : n ≤ l)
    {B : Finset (Fin n)} {a : Fin n} (haB : a ∉ B) (hqa : ‖q a‖ < 1) :
    (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B ≤
      pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
        pvbsPartitionFn q (l + 1) (insert a B) := by
  have hqa0 : 0 < ‖q a‖ := norm_pos_iff.mpr (hq0 a)
  have h1 := pvbsPartitionFn_insert_ge_left (L := l + 1) haB hqa (by omega)
  have h2 : pvbsPartitionFn q l B ≤ pvbsPartitionFn q (l + 1) B := pvbsPartitionFn_le_succ q l B
  have h3 : pvbsPartitionFn q l B ≤
      ‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q (l + 1) (insert a B) := by
    have hpow : (‖q a‖ ^ 2) ^ n * ‖q a‖⁻¹ ^ (2 * n) = 1 := by
      rw [← pow_mul, inv_pow]; field_simp [hqa0.ne']
    calc pvbsPartitionFn q l B ≤ pvbsPartitionFn q (l + 1) B := h2
      _ = ((‖q a‖ ^ 2) ^ n * pvbsPartitionFn q (l + 1) B) * ‖q a‖⁻¹ ^ (2 * n) := by
          rw [mul_right_comm, hpow, one_mul]
      _ ≤ pvbsPartitionFn q (l + 1) (insert a B) * ‖q a‖⁻¹ ^ (2 * n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  calc (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B
      ≤ (‖q a‖ ^ 2) ^ l * (‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q (l + 1) (insert a B)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (‖q a‖⁻¹ ^ (2 * n) * (‖q a‖ ^ 2) ^ l) * pvbsPartitionFn q (l + 1) (insert a B) := by ring
    _ ≤ (pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l)) *
          pvbsPartitionFn q (l + 1) (insert a B) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (norm_inv_pow_le_pvbsBoundaryScale q a) ?_
          (by positivity) (pvbsBoundaryScale_pos q).le) (pvbsPartitionFn_nonneg q _ _)
        rw [← pow_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pvbsMultiDecayRate q hqa) _

/-- **Duplicate-sector exponential C3 bound.** For any species set `S`, any duplicate species
`a ∈ S`, and any scalar `c : ℂ`, the suffix ground projection contracts `c • (ψ_M(S) ⊗ |a⟩)` by
at most `pvbsMultiC3Const q * r^(2l)` in squared norm. -/
theorem norm_sq_starProjection_tailGroundSpace_dup_le {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η)
    {K l : ℕ} (hl : n ≤ l) {S : Finset (Fin n)} {a : Fin n} (haS : a ∈ S) (c : ℂ) :
    ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (c • pvbsMultiSnocVec (ψOpen q η (K + l) S) a.succ)‖ ^ 2 ≤
      pvbsMultiC3Const q * pvbsMultiDecayRate q ^ (2 * l) *
        ‖c • pvbsMultiSnocVec (ψOpen q η (K + l) S) a.succ‖ ^ 2 := by
  classical
  let M := K + l
  let r := pvbsMultiDecayRate q
  let Pq := pvbsBoundaryScale q
  let Cgt := pvbsGapDenomSum q * Pq
  let Ctot := pvbsMultiC3Const q
  have hDq0 := pvbsGapDenomSum_nonneg q
  have hPq0 := pvbsBoundaryScale_pos q
  have hCgt0 : 0 ≤ Cgt := mul_nonneg hDq0 hPq0.le
  have hr0 := pvbsMultiDecayRate_nonneg q
  have hZpos (L : ℕ) (hL : n ≤ L) (T : Finset (Fin n)) : 0 < pvbsPartitionFn q L T :=
    pvbsPartitionFn_pos hq0 ((by simpa using T.card_le_univ : T.card ≤ n).trans hL)
  rw [map_smul, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_assoc,
    mul_comm (Ctot * r ^ (2 * l)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [starProjection_tailGroundSpace_snoc_succ hq0 hη hl S a]
  have horth : ∀ B₁ ∈ (S.erase a).powerset, ∀ B₂ ∈ (S.erase a).powerset, B₁ ≠ B₂ →
      ⟪((pvbsSplitCoeff q η K (S \ B₁) B₁ *
          (star (pvbsSplitCoeff q η l B₁ {a}) * (pvbsPartitionFn q l B₁ : ℂ)) /
            (pvbsPartitionFn q (l + 1) (insert a B₁) : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (S \ B₁)) (ψOpen q η (l + 1) (insert a B₁))),
        ((pvbsSplitCoeff q η K (S \ B₂) B₂ *
          (star (pvbsSplitCoeff q η l B₂ {a}) * (pvbsPartitionFn q l B₂ : ℂ)) /
            (pvbsPartitionFn q (l + 1) (insert a B₂) : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (S \ B₂)) (ψOpen q η (l + 1) (insert a B₂)))⟫_ℂ = 0 := by
    intro B₁ hB₁ B₂ hB₂ hne
    have hne' : insert a B₁ ≠ insert a B₂ := fun h => by
      have h1 : a ∉ B₁ := (Finset.subset_erase.mp (Finset.mem_powerset.mp hB₁)).2
      have h2 : a ∉ B₂ := (Finset.subset_erase.mp (Finset.mem_powerset.mp hB₂)).2
      have heq := congrArg (·.erase a) h
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at heq
      exact hne heq
    rw [inner_smul_left, inner_smul_right, inner_pvbsMultiAppendVec,
      inner_pvbsMultiOpenGroundState_eq_zero q η (l + 1) hne', mul_zero, mul_zero, mul_zero]
  have hnorm_sum : ‖∑ B ∈ (S.erase a).powerset,
        (pvbsSplitCoeff q η K (S \ B) B *
          (star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ)) /
            (pvbsPartitionFn q (l + 1) (insert a B) : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) (insert a B))‖ ^ 2 =
      ∑ B ∈ (S.erase a).powerset,
        (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B *
          ((‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B / pvbsPartitionFn q (l + 1) (insert a B)) := by
    rw [norm_sq_sum_of_inner_eq_zero horth]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hZ1 : 0 < pvbsPartitionFn q (l + 1) (insert a B) := hZpos (l + 1) (by omega) _
    have hmn : ‖pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) (insert a B))‖ ^ 2 =
        pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q (l + 1) (insert a B) := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) (insert a B)))
      rw [inner_pvbsMultiAppendVec, inner_pvbsMultiOpenGroundState_self q hη,
        inner_pvbsMultiOpenGroundState_self q hη] at h
      exact Complex.ofReal_injective (by push_cast; exact h.symm)
    rw [norm_smul, mul_pow, hmn, norm_div, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (pvbsPartitionFn_nonneg q l B),
      Real.norm_of_nonneg hZ1.le, div_pow, mul_pow, mul_pow, norm_pvbsSplitCoeff hη,
      norm_pvbsSplitCoeff hη, Finset.prod_singleton]
    have hZ := hZ1.ne'
    generalize pvbsPartitionFn q (l + 1) (insert a B) = Z₁ at hZ ⊢
    generalize pvbsPartitionFn q l B = Z₂
    generalize pvbsPartitionFn q K (S \ B) = Z₃
    field_simp
  have hsnoc_norm : ‖pvbsMultiSnocVec (ψOpen q η M S) a.succ‖ ^ 2 = pvbsPartitionFn q M S := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pvbsMultiSnocVec (ψOpen q η M S) a.succ)
    rw [inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη] at h
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  rw [hnorm_sum, hsnoc_norm]
  rcases lt_or_gt_of_ne (hq1 a) with hlt | hgt
  · calc ∑ B ∈ (S.erase a).powerset,
          (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B *
            ((‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B / pvbsPartitionFn q (l + 1) (insert a B))
        ≤ ∑ B ∈ (S.erase a).powerset,
            (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B *
              (Pq * r ^ (2 * l)) := by
          refine Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
              (pvbsPartitionFn_nonneg q K _)) (pvbsPartitionFn_nonneg q l _))
          rw [div_le_iff₀ (hZpos (l + 1) (by omega) (insert a B))]
          exact pvbsMulti_stepLt_bound hq0 hl
            (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2 hlt
      _ ≤ Pq * r ^ (2 * l) * pvbsPartitionFn q M S := by
          rw [← Finset.sum_mul, mul_comm, show M = K + l from rfl, pvbsPartitionFn_add]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.powerset_mono.mpr (Finset.erase_subset a S)) fun _ _ _ =>
              mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
                (pvbsPartitionFn_nonneg q K _)) (pvbsPartitionFn_nonneg q l _)) (by positivity)
      _ ≤ Ctot * r ^ (2 * l) * pvbsPartitionFn q M S := by
          have hle : Pq ≤ Ctot := by
            dsimp [Ctot, pvbsMultiC3Const]
            have : 0 ≤ (2 : ℝ) ^ n * Cgt := by positivity
            have : 0 ≤ 34 * (n : ℝ) * Pq := by positivity
            have : 0 ≤ (32 : ℝ) * ((2 : ℝ) ^ n * Cgt +
                2 * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * Pq ^ 2)) ^ 2 := by positivity
            have : 0 ≤ (16 : ℝ) * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * Pq ^ 2) ^ 2 := by
              positivity
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
            (pvbsPartitionFn_nonneg q M S)
  · calc ∑ B ∈ (S.erase a).powerset,
          (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B *
            ((‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B / pvbsPartitionFn q (l + 1) (insert a B))
        ≤ ∑ B ∈ (S.erase a).powerset,
            (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B := by
          refine Finset.sum_le_sum fun B hB => mul_le_of_le_one_right
            (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
              (pvbsPartitionFn_nonneg q K _)) (pvbsPartitionFn_nonneg q l _)) ?_
          rw [div_le_one (hZpos (l + 1) (by omega) (insert a B)), pvbsPartitionFn_succ]
          have haB : a ∉ B := (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2
          have hle := Finset.single_le_sum
            (f := fun b => (‖q b‖ ^ 2) ^ l * pvbsPartitionFn q l ((insert a B).erase b))
            (fun _ _ => mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q l _))
            (Finset.mem_insert_self a B)
          rw [Finset.erase_insert haB] at hle
          linarith only [pvbsPartitionFn_nonneg q l (insert a B), hle]
      _ ≤ ∑ B ∈ (S.erase a).powerset, Cgt * r ^ (2 * l) *
            ((∏ j ∈ insert a B, (‖q j‖ ^ 2) ^ K) *
              pvbsPartitionFn q K (S \ insert a B) * pvbsPartitionFn q l (insert a B)) := by
          refine Finset.sum_le_sum fun B hB => ?_
          have haB : a ∉ B := (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2
          have haSB : a ∈ S \ B := Finset.mem_sdiff.mpr ⟨haS, haB⟩
          have hsdiff : (S \ B).erase a = S \ insert a B := by ext x; simp; tauto
          have hst := pvbsMulti_stepGt_bound (K := K) hl haSB haB hgt
          rw [hsdiff] at hst
          calc (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B
              = (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) *
                  (pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B) := by ring
            _ ≤ (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (Cgt * r ^ (2 * l) *
                  ((‖q a‖ ^ 2) ^ K * pvbsPartitionFn q K (S \ insert a B) *
                    pvbsPartitionFn q l (insert a B))) :=
                mul_le_mul_of_nonneg_left hst (Finset.prod_nonneg fun _ _ => by positivity)
            _ = Cgt * r ^ (2 * l) * ((∏ j ∈ insert a B, (‖q j‖ ^ 2) ^ K) *
                  pvbsPartitionFn q K (S \ insert a B) * pvbsPartitionFn q l (insert a B)) := by
                rw [Finset.prod_insert haB]; ring
      _ ≤ Cgt * r ^ (2 * l) * pvbsPartitionFn q M S := by
          rw [← Finset.mul_sum, show M = K + l from rfl, pvbsPartitionFn_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ B ∈ (S.erase a).powerset, (∏ j ∈ insert a B, (‖q j‖ ^ 2) ^ K) *
                  pvbsPartitionFn q K (S \ insert a B) * pvbsPartitionFn q l (insert a B)
              = ∑ C ∈ (S.erase a).powerset.image (insert a), (∏ j ∈ C, (‖q j‖ ^ 2) ^ K) *
                  pvbsPartitionFn q K (S \ C) * pvbsPartitionFn q l C :=
                (Finset.sum_image (f := fun C => (∏ j ∈ C, (‖q j‖ ^ 2) ^ K) *
                    pvbsPartitionFn q K (S \ C) * pvbsPartitionFn q l C) fun B₁ h1 B₂ h2 heq => by
                  have ha1 := (Finset.subset_erase.mp (Finset.mem_powerset.mp h1)).2
                  have ha2 := (Finset.subset_erase.mp (Finset.mem_powerset.mp h2)).2
                  simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
                    congrArg (·.erase a) heq).symm
            _ ≤ ∑ C ∈ S.powerset, (∏ j ∈ C, (‖q j‖ ^ 2) ^ K) *
                  pvbsPartitionFn q K (S \ C) * pvbsPartitionFn q l C :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun C hC => by
                    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
                    exact Finset.mem_powerset.mpr (Finset.insert_subset haS
                      ((Finset.mem_powerset.mp hB).trans (Finset.erase_subset a S))))
                  (fun _ _ _ => mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
                    (pvbsPartitionFn_nonneg q K _)) (pvbsPartitionFn_nonneg q l _))
      _ ≤ Ctot * r ^ (2 * l) * pvbsPartitionFn q M S := by
          have hle : Cgt ≤ Ctot := by
            dsimp [Ctot, pvbsMultiC3Const]
            have : 0 ≤ (2 : ℝ) ^ n * Cgt := by positivity
            have : 0 ≤ 34 * (n : ℝ) * Pq := by positivity
            have : 0 ≤ (32 : ℝ) * ((2 : ℝ) ^ n * Cgt +
                2 * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * Pq ^ 2)) ^ 2 := by positivity
            have : 0 ≤ (16 : ℝ) * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * Pq ^ 2) ^ 2 := by
              positivity
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
            (pvbsPartitionFn_nonneg q M S)

/-- General vector in the single-occupancy sector `S ⊆ Fin n` of the prefix ground space
`G_M ⊗ ℂ^{n+1}` on `M + 1` sites. -/
def pvbsMultiSingleSectorVec (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (M : ℕ)
    (S : Finset (Fin n)) (c₀ : ℂ) (c : Fin n → ℂ) : MSpace n (M + 1) :=
  c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0 +
    ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ

/-- Exact squared norm of a single-occupancy sector vector in rescaled coordinates. -/
theorem norm_sq_pvbsMultiSingleSectorVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (M : ℕ) (S : Finset (Fin n))
    (c₀ : ℂ) (c : Fin n → ℂ) :
    let w : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q M S)
      fun a => if a ∈ S then (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) else 0
    let d : Option (Fin n) → ℂ := Option.elim' c₀
      fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
    ‖pvbsMultiSingleSectorVec q η M S c₀ c‖ ^ 2 =
      ∑ t ∈ insert none (S.image some), w t * ‖d t‖ ^ 2 := by
  classical
  intro w d
  have h0 : ⟪c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0,
      ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ⟫_ℂ = 0 := by
    rw [inner_sum]; refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
      ite_eq_right (Fin.succ_ne_zero a).symm, mul_zero, mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← sq, ← sq, ← sq] at hpy
  have hn0 : ‖c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0‖ ^ 2 = w none * ‖d none‖ ^ 2 := by
    have h1 : ‖pvbsMultiSnocVec (ψOpen q η M S) 0‖ ^ 2 = pvbsPartitionFn q M S := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pvbsMultiSnocVec (ψOpen q η M S) 0)
      rw [inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη] at h
      exact Complex.ofReal_injective (by push_cast; exact h.symm)
    rw [norm_smul, mul_pow, h1]; dsimp [w, d]; ring
  have hnsum : ‖∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ‖ ^ 2 =
      ∑ a ∈ S, w (some a) * ‖d (some a)‖ ^ 2 := by
    have horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        ⟪c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ,
          c b • pvbsMultiSnocVec (ψOpen q η M (S.erase b)) b.succ⟫_ℂ = 0 := fun a _ b _ hab => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (fun h => hab (Fin.succ_injective n h)), mul_zero, mul_zero]
    rw [norm_sq_sum_of_inner_eq_zero horth]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hna : ‖pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ‖ ^ 2 =
        pvbsPartitionFn q M (S.erase a) := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ)
      rw [inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη] at h
      exact Complex.ofReal_injective (by push_cast; exact h.symm)
    have hγsq : ‖pvbsSplitCoeff q η M (S.erase a) {a}‖ ^ 2 = (‖q a‖ ^ 2) ^ M := by
      simpa using norm_pvbsSplitCoeff hη M (S.erase a) {a}
    rw [norm_smul, mul_pow, hna]; dsimp [w, d]
    rw [ite_eq_left ha, ite_eq_left ha, norm_div, div_pow, hγsq]
    have hqpos : 0 < (‖q a‖ ^ 2) ^ M := pow_pos (sq_pos_of_pos (norm_pos_iff.mpr (hq0 a))) M
    field_simp [hqpos.ne']
  rw [pvbsMultiSingleSectorVec, hpy, hn0, hnsum, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]

/-- Exact inner product of `ψOpen q η (M + 1) S` with a single-occupancy sector vector. -/
theorem inner_groundState_pvbsMultiSingleSectorVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (M : ℕ) (S : Finset (Fin n))
    (c₀ : ℂ) (c : Fin n → ℂ) :
    let w : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q M S)
      fun a => if a ∈ S then (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) else 0
    let d : Option (Fin n) → ℂ := Option.elim' c₀
      fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
    ⟪ψOpen q η (M + 1) S, pvbsMultiSingleSectorVec q η M S c₀ c⟫_ℂ =
      ∑ t ∈ insert none (S.image some), (w t : ℂ) * d t := by
  classical
  intro w d
  rw [pvbsMultiSingleSectorVec, pvbsMultiOpenGroundState_snoc_decomp q η M S, inner_add_left,
    inner_add_right, inner_add_right, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have h01 : ⟪pvbsMultiSnocVec (ψOpen q η M S) 0,
      ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (Fin.succ_ne_zero a).symm, mul_zero]
  have h10 : ⟪∑ a ∈ S, pvbsSplitCoeff q η M (S.erase a) {a} •
        pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ,
      c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0⟫_ℂ = 0 := by
    rw [sum_inner]; exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (Fin.succ_ne_zero a), mul_zero, mul_zero]
  have h00 : ⟪pvbsMultiSnocVec (ψOpen q η M S) 0,
      c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0⟫_ℂ = (w none : ℂ) * d none := by
    rw [inner_smul_right, inner_pvbsMultiSnocVec, ite_eq_left rfl,
      inner_pvbsMultiOpenGroundState_self q hη]; dsimp [w, d]; ring
  have h11 : ⟪∑ a ∈ S, pvbsSplitCoeff q η M (S.erase a) {a} •
        pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ,
      ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ⟫_ℂ =
      ∑ a ∈ S, (w (some a) : ℂ) * d (some a) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [inner_sum, Finset.sum_eq_single a (fun b _ hba => by
        rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
          ite_eq_right (fun h => hba (Fin.succ_injective n h).symm), mul_zero, mul_zero])
        (fun h => absurd ha h),
      inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec, ite_eq_left rfl,
      inner_pvbsMultiOpenGroundState_self q hη]
    have hγne : pvbsSplitCoeff q η M (S.erase a) {a} ≠ 0 := by
      unfold pvbsSplitCoeff
      exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_pvbsCrossPhase hη]; exact zero_lt_one))
        (pow_ne_zero _ (by simp [hq0 a]))
    have hγsq : (starRingEnd ℂ) (pvbsSplitCoeff q η M (S.erase a) {a}) *
        pvbsSplitCoeff q η M (S.erase a) {a} = (((‖q a‖ ^ 2) ^ M : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show ‖pvbsSplitCoeff q η M (S.erase a) {a}‖ ^ 2 = (‖q a‖ ^ 2) ^ M by
          simpa using norm_pvbsSplitCoeff hη M _ {a}]
    dsimp [w, d]; rw [ite_eq_left ha, ite_eq_left ha]; push_cast at hγsq ⊢
    rw [← hγsq]; field_simp [hγne]
  rw [h01, h10, h00, h11, add_zero, zero_add]

end MPSTensor
