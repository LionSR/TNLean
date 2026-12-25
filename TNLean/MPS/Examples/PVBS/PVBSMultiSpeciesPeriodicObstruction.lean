/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicExactGap
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicBounds

/-!
# Sharp Finite-Ring Zero-Vacuum Obstruction for Multi-Species Periodic PVBS at `N = n + 1`

Establishes that the ring-length threshold `N ≥ N₀(q)` in the exact periodic-ring thermodynamic
gap theorem (`exists_threshold_isGapped_pvbsMultiRing_conjectured`) is genuinely necessary for
every species count `n ≥ 3` (unlike `n = 1`, where `N ≥ 2` already suffices):

1. **Cyclic pair-separation sine profile:** `pvbsRingPairSin N u v = sin(π ((v - u) mod N) / N)`
   is symmetric, vanishes on the diagonal, is strictly positive for `u ≠ v`, and obeys the exact
   cyclic two-body Laplacian identity with eigenvalue `2 (1 - cos(π / N))` on every pair `u ≠ v`
   (`N ≥ 3`).
2. **Exact zero-vacuum periodic ring spin wave (`N = n + 1`, `n ≥ 2`):** on the zero-vacuum sector
   with species `0` occurring at two sites `{x, y}` and each remaining species `k ≠ 0` occurring
   once, `pvbsMultiRingSpinWave n hn` with amplitude `pvbsRingPairSin (n + 1) x y` is nonzero,
   orthogonal to `ker H^{ring}_{c, 1, n + 1}`, and an exact eigenvector of
   `H^{ring}_{fun _ => c, fun _ _ => 1, n + 1}` with eigenvalue `2 (1 - cos(π / (n + 1)))` for
   every nonzero complex parameter `c ≠ 0`.
3. **Sharp `N = n + 1` refutation and gap collapse (`n ≥ 3`):** whenever `c ≠ 0` satisfies
   `2 (1 - cos(π / (n + 1))) < (1 - ‖c‖)² / (1 + ‖c‖²)`, `H^{ring}_{c, 1, n + 1}` fails to be
   gapped with `pvbsMultiConjecturedGap (fun _ => c)`. In particular, for every `n ≥ 3`,
   `r = 1 / 10` witnesses failure of the conjectured gap at `N = n + 1`, and for every `ε > 0`,
   there exist `n ≥ 3` and `r ∈ (0, 1)` whose conjectured gap exceeds `1 - ε` while
   `H^{ring}_{r, 1, n + 1}` fails to have spectral gap `ε`.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097, Section II, equations (1)–(8).
-/

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder Topology
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Equiv (swap)
open Finset (univ)

open scoped PVBS

variable {n : ℕ}

/-! ### Section 1: Cyclic pair-separation sine profile and two-body ring Laplacian -/

/-- Cyclic pair-separation sine profile `sin(π ((v - u) mod N) / N)` on a ring of `N` sites. -/
def pvbsRingPairSin (N : ℕ) (u v : Fin N) : ℝ :=
  Real.sin (Real.pi * (((v.val + N - u.val) % N : ℕ) : ℝ) / (N : ℝ))

private theorem pvbsRingPairSin_self (N : ℕ) (u : Fin N) : pvbsRingPairSin N u u = 0 := by
  simp [pvbsRingPairSin]

private theorem cyclicDist_bounds {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    1 ≤ (v.val + N - u.val) % N ∧ (v.val + N - u.val) % N < N := by
  have hu := u.isLt; have hv := v.isLt
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hN : 0 < N := by omega
  refine ⟨?_, Nat.mod_lt _ hN⟩
  by_cases hlt : u.val < v.val
  · rw [show v.val + N - u.val = N + (v.val - u.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem pvbsRingPairSin_symm {N : ℕ} (u v : Fin N) :
    pvbsRingPairSin N v u = pvbsRingPairSin N u v := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hu := u.isLt; have hv := v.isLt; have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hsum : (u.val + N - v.val) % N + (v.val + N - u.val) % N = N := by
      by_cases hlt : u.val < v.val
      · rw [Nat.mod_eq_of_lt (by omega),
          show v.val + N - u.val = N + (v.val - u.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show u.val + N - v.val = N + (u.val - v.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hcast : (((u.val + N - v.val) % N : ℕ) : ℝ) =
        (N : ℝ) - (((v.val + N - u.val) % N : ℕ) : ℝ) := by
      have : (((u.val + N - v.val) % N + (v.val + N - u.val) % N : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum
      push_cast at this; linarith
    simp only [pvbsRingPairSin, hcast]
    rw [show Real.pi * ((N : ℝ) - (((v.val + N - u.val) % N : ℕ) : ℝ)) / (N : ℝ) =
        Real.pi - Real.pi * (((v.val + N - u.val) % N : ℕ) : ℝ) / (N : ℝ) by
      field_simp [hN.ne'], Real.sin_pi_sub]

private theorem pvbsRingPairSin_pos {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    0 < pvbsRingPairSin N u v := by
  obtain ⟨h1, hlt⟩ := cyclicDist_bounds huv
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (((v.val + N - u.val) % N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_lt : (((v.val + N - u.val) % N : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hN]; nlinarith [Real.pi_pos]

private theorem cyclicPred_val {N : ℕ} [NeZero N] (u : Fin N) :
    ((cyclicSuccessorEquiv N).symm u).val = if u.val = 0 then N - 1 else u.val - 1 := by
  let u' := (cyclicSuccessorEquiv N).symm u
  have hstep : (u'.val + 1) % N = u.val := by
    have h := congrArg Fin.val ((cyclicSuccessorEquiv_apply u').symm.trans
      ((cyclicSuccessorEquiv N).apply_symm_apply u))
    simpa [cyclicForwardSite] using h
  have hu' := u'.isLt; have hu := u.isLt
  by_cases h0 : u.val = 0
  · rw [ite_eq_left h0]
    by_contra hne
    have hlt : u'.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt, h0] at hstep; omega
  · rw [ite_eq_right h0]
    by_cases htop : u'.val + 1 = N
    · rw [htop, Nat.mod_self] at hstep; exact absurd hstep.symm h0
    · have hlt : u'.val + 1 < N := by omega
      rw [Nat.mod_eq_of_lt hlt] at hstep; omega

private theorem pvbsRingPairSin_fwd_add_bwd {N : ℕ} (hN : 3 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    haveI : NeZero N := ⟨by omega⟩;
    pvbsRingPairSin N (cyclicForwardSite u 1) v +
        pvbsRingPairSin N ((cyclicSuccessorEquiv N).symm u) v =
      2 * Real.cos (Real.pi / (N : ℝ)) * pvbsRingPairSin N u v := by
  let : NeZero N := ⟨by omega⟩
  set d : ℕ := (v.val + N - u.val) % N
  obtain ⟨hd1, hdN⟩ := cyclicDist_bounds huv
  have hu := u.isLt; have hv := v.isLt; have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfwd_dist : (v.val + N - (cyclicForwardSite u 1).val) % N = d - 1 := by
    change (v.val + N - (u.val + 1) % N) % N = (v.val + N - u.val) % N - 1
    by_cases htop : u.val + 1 = N
    · rw [htop, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hv,
        show v.val + N - u.val = v.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show u.val + 1 < N by omega)]
      by_cases hlt : u.val < v.val
      · have h1 : (v.val + N - u.val) % N = v.val - u.val := by
          rw [show v.val + N - u.val = N + (v.val - u.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (v.val + N - (u.val + 1)) % N = v.val - (u.val + 1) := by
          rw [show v.val + N - (u.val + 1) = N + (v.val - (u.val + 1)) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hfwd : pvbsRingPairSin N (cyclicForwardSite u 1) v =
      Real.sin (Real.pi * ((d : ℝ) - 1) / (N : ℝ)) := by
    rw [pvbsRingPairSin, hfwd_dist, Nat.cast_sub hd1, Nat.cast_one]
  have hbwd : pvbsRingPairSin N ((cyclicSuccessorEquiv N).symm u) v =
      Real.sin (Real.pi * ((d : ℝ) + 1) / (N : ℝ)) := by
    have hbwd_mod : (v.val + N - ((cyclicSuccessorEquiv N).symm u).val) % N = (d + 1) % N := by
      rw [cyclicPred_val u]
      by_cases h0 : u.val = 0
      · rw [ite_eq_left h0]
        have hd_eq : d = v.val := by
          dsimp only [d]; rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        rw [hd_eq, show v.val + N - (N - 1) = v.val + 1 by omega]
      · rw [ite_eq_right h0]
        by_cases hlt : u.val < v.val
        · have hd_eq : d = v.val - u.val := by
            dsimp only [d]
            rw [show v.val + N - u.val = N + (v.val - u.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq, show v.val + N - (u.val - 1) = N + (v.val - u.val + 1) by omega,
            Nat.add_mod_left]
        · have hd_eq : d = v.val + N - u.val := by
            dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_eq, show v.val + N - (u.val - 1) = v.val + N - u.val + 1 by omega]
    simp only [pvbsRingPairSin, hbwd_mod]
    by_cases htop : d + 1 = N
    · rw [htop, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
        show (d : ℝ) + 1 = (N : ℝ) by exact_mod_cast htop,
        mul_div_cancel_right₀ Real.pi hNpos.ne', Real.sin_pi]
    · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; rfl
  rw [hfwd, hbwd]
  change Real.sin (Real.pi * ((d : ℝ) - 1) / (N : ℝ)) +
      Real.sin (Real.pi * ((d : ℝ) + 1) / (N : ℝ)) =
    2 * Real.cos (Real.pi / (N : ℝ)) * Real.sin (Real.pi * (d : ℝ) / (N : ℝ))
  set θ : ℝ := Real.pi * (d : ℝ) / (N : ℝ)
  set δ : ℝ := Real.pi / (N : ℝ)
  rw [show Real.pi * ((d : ℝ) - 1) / (N : ℝ) = θ - δ by dsimp [θ, δ]; ring,
    show Real.pi * ((d : ℝ) + 1) / (N : ℝ) = θ + δ by dsimp [θ, δ]; ring,
    Real.sin_sub, Real.sin_add]
  ring

private theorem sum_ring_pairSin {N : ℕ} (hN : 3 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    haveI : NeZero N := ⟨by omega⟩;
    (∑ s : Fin N,
        let t := cyclicForwardSite s 1
        if (s = u ∧ t = v) ∨ (s = v ∧ t = u) then pvbsRingPairSin N u v
        else (pvbsRingPairSin N u v - pvbsRingPairSin N (swap s t u) (swap s t v)) / 2) =
      2 * (1 - Real.cos (Real.pi / (N : ℝ))) * pvbsRingPairSin N u v := by
  let : NeZero N := ⟨by omega⟩
  let uF := cyclicForwardSite u 1
  let uB := (cyclicSuccessorEquiv N).symm u
  let vF := cyclicForwardSite v 1
  let vB := (cyclicSuccessorEquiv N).symm v
  have hpt (s : Fin N) :
      (let t := cyclicForwardSite s 1
        if (s = u ∧ t = v) ∨ (s = v ∧ t = u) then pvbsRingPairSin N u v
        else (pvbsRingPairSin N u v - pvbsRingPairSin N (swap s t u) (swap s t v)) / 2) =
      (if s = u then (pvbsRingPairSin N u v - pvbsRingPairSin N uF v) / 2 else 0) +
      (if cyclicForwardSite s 1 = u then (pvbsRingPairSin N u v - pvbsRingPairSin N uB v) / 2
        else 0) +
      (if s = v then (pvbsRingPairSin N u v - pvbsRingPairSin N u vF) / 2 else 0) +
      (if cyclicForwardSite s 1 = v then (pvbsRingPairSin N u v - pvbsRingPairSin N u vB) / 2
        else 0) := by
    dsimp only
    set t := cyclicForwardSite s 1
    have hst : s ≠ t := fun h =>
      cyclicSuccessorEquiv_ne (by omega) s ((cyclicSuccessorEquiv_apply s).trans h.symm)
    have hs_eq_uB (ht : t = u) : s = uB :=
      (Equiv.eq_symm_apply _).mpr ((cyclicSuccessorEquiv_apply s).trans ht)
    have hs_eq_vB (ht : t = v) : s = vB :=
      (Equiv.eq_symm_apply _).mpr ((cyclicSuccessorEquiv_apply s).trans ht)
    by_cases hsu : s = u
    · subst hsu
      have htu : t ≠ s := hst.symm
      by_cases htv : t = v
      · subst htv
        have hsvB : s = vB := hs_eq_vB rfl
        have huF : uF = t := rfl
        simp only [true_and, true_or, ↓reduceIte, huv, htu, huF, ← hsvB,
          pvbsRingPairSin_self]; ring
      · have huF : uF = t := rfl
        rw [ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩); exacts [htv h, huv h]),
          ite_eq_left rfl, ite_eq_right htu, ite_eq_right huv, ite_eq_right htv,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.symm (Ne.symm htv), huF]
        ring
    · by_cases htu : t = u
      · have hsB : s = uB := hs_eq_uB htu
        by_cases hsv : s = v
        · subst hsv
          have hvF : vF = u := htu
          simp only [hsu, htu, huv, true_and, or_true, ↓reduceIte, hvF, ← hsB,
            pvbsRingPairSin_self]; ring
        · have htv : t ≠ v := fun h => huv (htu.symm.trans h)
          rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hsu h, hsv h]),
            ite_eq_right hsu, ite_eq_left htu, ite_eq_right hsv, ite_eq_right htv,
            ← htu, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hsv) (Ne.symm htv),
            hsB]
          ring
      · by_cases hsv : s = v
        · subst hsv
          have hvF : vF = t := rfl
          have htv : t ≠ s := hst.symm
          rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [hsu h, htu h]),
            ite_eq_right hsu, ite_eq_right htu, ite_eq_left rfl, ite_eq_right htv,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hsu) (Ne.symm htu), Equiv.swap_apply_left, hvF]
          ring
        · by_cases htv : t = v
          · have hsB : s = vB := hs_eq_vB htv
            rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hsu h, hsv h]),
              ite_eq_right hsu, ite_eq_right htu, ite_eq_right hsv, ite_eq_left htv,
              ← htv, Equiv.swap_apply_of_ne_of_ne (Ne.symm hsu) (Ne.symm htu),
              Equiv.swap_apply_right, hsB]
            ring
          · rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hsu h, hsv h]),
              ite_eq_right hsu, ite_eq_right htu, ite_eq_right hsv, ite_eq_right htv,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hsu) (Ne.symm htu),
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hsv) (Ne.symm htv)]
            ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs_u : (∑ s : Fin N, if s = u then (pvbsRingPairSin N u v - pvbsRingPairSin N uF v) / 2
      else 0) = (pvbsRingPairSin N u v - pvbsRingPairSin N uF v) / 2 := by simp
  have hs_v : (∑ s : Fin N, if s = v then (pvbsRingPairSin N u v - pvbsRingPairSin N u vF) / 2
      else 0) = (pvbsRingPairSin N u v - pvbsRingPairSin N u vF) / 2 := by simp
  have ht_u : (∑ s : Fin N, if cyclicForwardSite s 1 = u then
      (pvbsRingPairSin N u v - pvbsRingPairSin N uB v) / 2 else 0) =
      (pvbsRingPairSin N u v - pvbsRingPairSin N uB v) / 2 := by
    rw [Finset.sum_eq_single uB
      (fun s _ hne => ite_eq_right fun h => hne <|
        (Equiv.eq_symm_apply _).mpr ((cyclicSuccessorEquiv_apply s).trans h))
      (fun h => absurd (Finset.mem_univ _) h),
      ite_eq_left ((cyclicSuccessorEquiv_apply uB).symm.trans
        ((cyclicSuccessorEquiv N).apply_symm_apply u))]
  have ht_v : (∑ s : Fin N, if cyclicForwardSite s 1 = v then
      (pvbsRingPairSin N u v - pvbsRingPairSin N u vB) / 2 else 0) =
      (pvbsRingPairSin N u v - pvbsRingPairSin N u vB) / 2 := by
    rw [Finset.sum_eq_single vB
      (fun s _ hne => ite_eq_right fun h => hne <|
        (Equiv.eq_symm_apply _).mpr ((cyclicSuccessorEquiv_apply s).trans h))
      (fun h => absurd (Finset.mem_univ _) h),
      ite_eq_left ((cyclicSuccessorEquiv_apply vB).symm.trans
        ((cyclicSuccessorEquiv N).apply_symm_apply v))]
  rw [hs_u, ht_u, hs_v, ht_v]
  have hlap_u := pvbsRingPairSin_fwd_add_bwd hN huv
  have hlap_v := pvbsRingPairSin_fwd_add_bwd hN huv.symm
  rw [pvbsRingPairSin_symm u vF, pvbsRingPairSin_symm u vB, pvbsRingPairSin_symm u v] at hlap_v
  dsimp only [uF, uB, vF, vB] at *; linarith

/-! ### Section 2: Zero-vacuum periodic ring spin wave and exact eigenvector theorem -/

/-- A configuration of the ring of `n + 1` sites with the first species twice and every other
species once. -/
def IsRingSpinWaveCfg (hn : 2 ≤ n) (σ : Cfg (n + 1) (n + 1)) : Prop :=
  (univ.filter fun s : Fin (n + 1) => σ s = (⟨0, by omega⟩ : Fin n).succ).card = 2 ∧
    (∀ k : Fin n, k.val ≠ 0 →
      (univ.filter fun s : Fin (n + 1) => σ s = k.succ).card = 1)

private theorem isRingSpinWaveCfg_ne_zero (hn : 2 ≤ n) {σ : Cfg (n + 1) (n + 1)}
    (hσ : IsRingSpinWaveCfg hn σ) (s : Fin (n + 1)) : σ s ≠ 0 := by
  let F (i : Fin n) : Finset (Fin (n + 1)) := univ.filter fun x : Fin (n + 1) => σ x = i.succ
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) F := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun x hxi hxj =>
      hij (Fin.succ_injective n ((Finset.mem_filter.mp hxi).2.symm.trans
        (Finset.mem_filter.mp hxj).2))
  have hUcard : (univ.biUnion F).card = n + 1 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj trivial trivial hij)]
    let sp0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sp0),
      show (F sp0).card = 2 from hσ.1,
      Finset.sum_congr rfl fun k hk => hσ.2 k (fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ sp0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have heq : univ.biUnion F = univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hUcard])
  have hs_mem : s ∈ univ.biUnion F := heq ▸ Finset.mem_univ s
  obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hs_mem
  rw [(Finset.mem_filter.mp hsi).2]; exact Fin.succ_ne_zero i

private theorem isRingSpinWaveCfg_swap_iff (hn : 2 ≤ n) (σ : Cfg (n + 1) (n + 1))
    (a b : Fin (n + 1)) : IsRingSpinWaveCfg hn (σ ∘ swap a b) ↔ IsRingSpinWaveCfg hn σ := by
  have hcard (c : Fin (n + 1)) :
      (univ.filter fun x : Fin (n + 1) => (σ ∘ swap a b) x = c).card =
        (univ.filter fun x : Fin (n + 1) => σ x = c).card :=
    Finset.card_bij (fun x _ => swap a b x) (fun _ hx => by simpa using hx)
      (fun _ _ _ _ h => (swap a b).injective h)
      (fun y hy => ⟨swap a b y, by simpa using hy, by simp⟩)
  simp only [IsRingSpinWaveCfg, hcard]

open Classical in
/-- The amplitude of a ring spin-wave configuration, given by the pair sine at the two positions of
the first species. -/
def pvbsRingSpinWaveAmp (hn : 2 ≤ n) (σ : Cfg (n + 1) (n + 1)) : ℝ :=
  let F := univ.filter fun s : Fin (n + 1) => σ s = (⟨0, by omega⟩ : Fin n).succ
  if hne : F.Nonempty then
    pvbsRingPairSin (n + 1) (F.min' hne) (F.max' hne)
  else 0

private theorem pvbsRingSpinWaveAmp_eq_pairSin (hn : 2 ≤ n) {σ : Cfg (n + 1) (n + 1)}
    (hσ : IsRingSpinWaveCfg hn σ) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hu : σ u = (⟨0, by omega⟩ : Fin n).succ) (hv : σ v = (⟨0, by omega⟩ : Fin n).succ) :
    pvbsRingSpinWaveAmp hn σ = pvbsRingPairSin (n + 1) u v := by
  classical
  set F := univ.filter fun s : Fin (n + 1) => σ s = (⟨0, by omega⟩ : Fin n).succ
  have hcard : F.card = 2 := hσ.1
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : {u, v} ⊆ F := Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  have hF : F = {u, v} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hcard])).symm
  have hmin : F.min' hne ∈ ({u, v} : Finset _) := hF ▸ Finset.min'_mem F hne
  have hmax : F.max' hne ∈ ({u, v} : Finset _) := hF ▸ Finset.max'_mem F hne
  have hlt : F.min' hne ≠ F.max' hne := fun heq => huv <| by
    have huF : u ∈ F := hF ▸ Finset.mem_insert_self u {v}
    have hvF : v ∈ F := hF ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    exact le_antisymm ((Finset.le_max' F u huF).trans (heq.symm.trans_le (Finset.min'_le F v hvF)))
      ((Finset.le_max' F v hvF).trans (heq.symm.trans_le (Finset.min'_le F u huF)))
  rw [pvbsRingSpinWaveAmp, dite_eq_left hne]
  rw [Finset.mem_insert, Finset.mem_singleton] at hmin hmax
  rcases hmin with h1 | h1 <;> rcases hmax with h2 | h2
  · exact absurd (h1.trans h2.symm) hlt
  · rw [h1, h2]
  · rw [h1, h2, pvbsRingPairSin_symm]
  · exact absurd (h1.trans h2.symm) hlt

open Classical in
/-- Zero-vacuum `n`-species periodic ring spin wave at length `N = n + 1` (`n ≥ 2`), supported on
configurations with species `0` duplicated at `{x, y}` and each remaining species occurring once,
with amplitude `pvbsRingPairSin (n + 1) x y`. -/
def pvbsMultiRingSpinWave (n : ℕ) (hn : 2 ≤ n) : MSpace n (n + 1) :=
  WithLp.toLp 2 fun σ =>
    if IsRingSpinWaveCfg hn σ then (pvbsRingSpinWaveAmp hn σ : ℂ) else 0

private theorem pvbsLocalStep_uniform_one {c : ℂ} (hc : c ≠ 0) {a b : Fin (n + 1)}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (x y : ℂ) :
    pvbsLocalStep (fun _ : Fin n => c) (fun _ _ => 1) a b x y = (x - y) / 2 := by
  obtain ⟨ia, hia⟩ := Fin.exists_succ_eq.mpr ha0
  obtain ⟨ib, hib⟩ := Fin.exists_succ_eq.mpr hb0
  have hqa : extP (fun _ : Fin n => c) a = c := by rw [← hia]; rfl
  have hqb : extP (fun _ : Fin n => c) b = c := by rw [← hib]; rfl
  have he : extE (fun _ _ : Fin n => (1 : ℂ)) b a = 1 := by
    rw [← hia, ← hib]; rfl
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hd : ‖c‖ ^ 2 + ‖c‖ ^ 2 ≠ 0 := by positivity
  have hdc : ((‖c‖ : ℂ) ^ 2 + (‖c‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd
  have hmul : star c * c = (‖c‖ : ℂ) ^ 2 := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [pvbsLocalStep, hab, ↓reduceIte, hqa, hqb, he, one_mul, hd]
  push_cast; rw [hmul]; field_simp [hdc]; ring

/-- `pvbsMultiRingSpinWave n hn` is nonzero for every `n ≥ 2`. -/
theorem pvbsMultiRingSpinWave_ne_zero (hn : 2 ≤ n) : pvbsMultiRingSpinWave n hn ≠ 0 := by
  let sp0 : Fin n := ⟨0, by omega⟩
  let σ₀ : Cfg (n + 1) (n + 1) := fun j =>
    if j.val = 0 then sp0.succ
    else if hj : j.val < n then (⟨j.val, hj⟩ : Fin n).succ else sp0.succ
  have hF0 : (univ.filter fun s : Fin (n + 1) => σ₀ s = sp0.succ) =
      {⟨0, by omega⟩, ⟨n, by omega⟩} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, σ₀]
    split_ifs with h0 hlt
    · simp [Fin.ext_iff, h0]
    · constructor
      · intro h; exfalso; have := congrArg Fin.val h; simp only [Fin.val_succ, sp0] at this; omega
      · rintro (h | h) <;> (have := congrArg Fin.val h; dsimp at this; omega)
    · have hs := s.isLt; simp only [Fin.ext_iff, true_iff]; right; omega
  have hσ₀ : IsRingSpinWaveCfg hn σ₀ := by
    refine ⟨by rw [hF0, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))], fun k hk => ?_⟩
    rw [show (univ.filter fun s : Fin (n + 1) => σ₀ s = k.succ) = {⟨k.val, by omega⟩} by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, σ₀]
      split_ifs with h0 hlt
      · exact ⟨fun h => absurd (congrArg Fin.val (Fin.succ_injective n h)).symm hk,
          fun h => absurd (congrArg Fin.val h ▸ h0) hk⟩
      · simp only [Fin.ext_iff, Fin.val_succ]; omega
      · have hs := s.isLt; have hk' := k.isLt
        exact ⟨fun h => absurd (congrArg Fin.val (Fin.succ_injective n h)).symm hk,
          fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩]
    exact Finset.card_singleton _
  intro h0
  have hval := congrArg (fun v : MSpace n (n + 1) => v σ₀) h0
  simp only [pvbsMultiRingSpinWave, WithLp.ofLp_toLp, hσ₀, ↓reduceIte, PiLp.zero_apply] at hval
  have hne0n : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  rw [pvbsRingSpinWaveAmp_eq_pairSin hn hσ₀ hne0n
    (by simp [σ₀, sp0]) (by simp [σ₀, sp0, show n ≠ 0 by omega])] at hval
  exact (pvbsRingPairSin_pos hne0n).ne' (Complex.ofReal_eq_zero.mp hval)

/-- **Exact zero-vacuum periodic ring spin-wave eigenvector at `N = n + 1` (`n ≥ 2`).**
For every `n ≥ 2` and every nonzero `c : ℂ`, `pvbsMultiRingSpinWave n hn` is an exact eigenvector
of `H^{ring}_{fun _ => c, fun _ _ => 1, n + 1}` with eigenvalue `2 (1 - cos(π / (n + 1)))`. -/
theorem toEuclideanLin_pvbsMultiRing_spinWave_exact_eigenvector (hn : 2 ≤ n) {c : ℂ}
    (hc : c ≠ 0) :
    toEuclideanLin (Hring (fun _ : Fin n => c) (fun _ _ => 1) (n + 1)).hamiltonian
        (pvbsMultiRingSpinWave n hn) =
      ((2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) : ℝ) : ℂ) • pvbsMultiRingSpinWave n hn := by
  let q : Fin n → ℂ := fun _ => c
  let η : Fin n → Fin n → ℂ := fun _ _ => 1
  have hη : IsPVBSExchangePhase η := isPVBSExchangePhase_one n
  let Ψ := pvbsMultiRingSpinWave n hn
  ext σ
  simp only [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hσ : IsRingSpinWaveCfg hn σ
  · obtain ⟨u, v, huv, hF⟩ := Finset.card_eq_two.mp hσ.1
    have hu : σ u = (⟨0, by omega⟩ : Fin n).succ :=
      (Finset.mem_filter.mp (show u ∈ univ.filter (fun s : Fin (n + 1) =>
        σ s = (⟨0, by omega⟩ : Fin n).succ) from hF ▸ Finset.mem_insert_self u {v})).2
    have hv : σ v = (⟨0, by omega⟩ : Fin n).succ :=
      (Finset.mem_filter.mp (show v ∈ univ.filter (fun s : Fin (n + 1) =>
        σ s = (⟨0, by omega⟩ : Fin n).succ) from
          hF ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
    have hΨσ : Ψ σ = (pvbsRingPairSin (n + 1) u v : ℂ) := by
      simp [Ψ, pvbsMultiRingSpinWave, hσ, pvbsRingSpinWaveAmp_eq_pairSin hn hσ huv hu hv]
    have hterm (s : Fin (n + 1)) :
        toEuclideanLin ((Hring q η (n + 1)).term s) Ψ σ =
          ((let t := cyclicForwardSite s 1
            if (s = u ∧ t = v) ∨ (s = v ∧ t = u) then pvbsRingPairSin (n + 1) u v
            else (pvbsRingPairSin (n + 1) u v -
              pvbsRingPairSin (n + 1) (swap s t u) (swap s t v)) / 2 : ℝ) : ℂ) := by
      set t := cyclicForwardSite s 1
      have hst : s ≠ t := fun h =>
        cyclicSuccessorEquiv_ne (by omega) s ((cyclicSuccessorEquiv_apply s).trans h.symm)
      have hsw_cfg : IsRingSpinWaveCfg hn (σ ∘ swap s t) :=
        (isRingSpinWaveCfg_swap_iff hn σ s t).mpr hσ
      have hΨsw : Ψ (σ ∘ swap s t) =
          (pvbsRingPairSin (n + 1) (swap s t u) (swap s t v) : ℂ) := by
        simp only [Ψ, pvbsMultiRingSpinWave, WithLp.ofLp_toLp, hsw_cfg, ↓reduceIte]
        rw [pvbsRingSpinWaveAmp_eq_pairSin hn hsw_cfg ((swap s t).injective.ne huv)
          (by rw [Function.comp_apply, Equiv.swap_apply_self]; exact hu)
          (by rw [Function.comp_apply, Equiv.swap_apply_self]; exact hv)]
      rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη (by omega : 2 ≤ n + 1) s Ψ σ]
      change pvbsLocalStep q η (σ s) (σ t) (Ψ σ) (Ψ (σ ∘ swap s t)) =
        ((if (s = u ∧ t = v) ∨ (s = v ∧ t = u) then pvbsRingPairSin (n + 1) u v
          else (pvbsRingPairSin (n + 1) u v -
            pvbsRingPairSin (n + 1) (swap s t u) (swap s t v)) / 2 : ℝ) : ℂ)
      rw [hΨσ, hΨsw]
      have hs0 : σ s ≠ 0 := isRingSpinWaveCfg_ne_zero hn hσ s
      have ht0 : σ t ≠ 0 := isRingSpinWaveCfg_ne_zero hn hσ t
      by_cases hst_eq : σ s = σ t
      · have hsp0 : σ s = (⟨0, by omega⟩ : Fin n).succ := by
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hs0
          by_cases hk0 : k.val = 0
          · rw [← hk, show k = ⟨0, by omega⟩ from Fin.ext hk0]
          · exfalso
            have hc1 := hσ.2 k hk0
            have h1 : s ∈ univ.filter fun z : Fin (n + 1) => σ z = k.succ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩
            have h2 : t ∈ univ.filter fun z : Fin (n + 1) => σ z = k.succ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst_eq.symm.trans hk.symm⟩
            have hge2 : 2 ≤ (univ.filter fun z : Fin (n + 1) => σ z = k.succ).card := by
              rw [← Finset.card_pair hst]
              exact Finset.card_le_card
                (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
            omega
        have hsF : s ∈ ({u, v} : Finset _) :=
          hF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp0⟩
        have htF : t ∈ ({u, v} : Finset _) :=
          hF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst_eq.symm.trans hsp0⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hsF htF
        have hpair : (s = u ∧ t = v) ∨ (s = v ∧ t = u) := by
          rcases hsF with rfl | rfl <;> rcases htF with h2 | h2
          · exact absurd h2.symm hst
          · exact Or.inl ⟨rfl, h2⟩
          · exact Or.inr ⟨rfl, h2⟩
          · exact absurd h2.symm hst
        simp only [pvbsLocalStep, hst_eq, ↓reduceIte, ht0, hpair]
      · have hnot : ¬ ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hst_eq (hu.trans hv.symm)
          · exact hst_eq (hv.trans hu.symm)
        rw [pvbsLocalStep_uniform_one hc hs0 ht0 hst_eq, ite_eq_right hnot]
        push_cast; rfl
    change (∑ s : Fin (n + 1), toEuclideanLin ((Hring q η (n + 1)).term s) Ψ σ) =
      ((2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) : ℝ) : ℂ) * Ψ σ
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, sum_ring_pairSin (by omega : 3 ≤ n + 1) huv, hΨσ]
    push_cast; ring
  · have hΨ0 : Ψ σ = 0 := by simp [Ψ, pvbsMultiRingSpinWave, hσ]
    rw [hΨ0, mul_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [toEuclideanLin_pvbsMultiRingInteraction_term_apply q hη (by omega : 2 ≤ n + 1) s Ψ σ]
    have hsw : ¬ IsRingSpinWaveCfg hn (σ ∘ swap s (cyclicForwardSite s 1)) := fun h =>
      hσ ((isRingSpinWaveCfg_swap_iff hn σ s _).mp h)
    have hΨsw : Ψ (σ ∘ swap s (cyclicForwardSite s 1)) = 0 := by
      simp [Ψ, pvbsMultiRingSpinWave, hsw]
    rw [hΨ0, hΨsw]; simp [pvbsLocalStep]

private theorem two_mul_one_sub_cos_pi_div_pos (hn : 2 ≤ n) :
    0 < 2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) := by
  have hm : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlt : Real.cos (Real.pi / (n + 1 : ℝ)) < 1 := by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ n + 1 by omega)))
      (div_pos Real.pi_pos hm)
  linarith

/-- `pvbsMultiRingSpinWave n hn` is orthogonal to `ker H^{ring}_{fun _ => c, fun _ _ => 1, n + 1}`
for every `n ≥ 2` and `c ≠ 0`. -/
theorem pvbsMultiRingSpinWave_mem_orthogonal_ker (hn : 2 ≤ n) {c : ℂ} (hc : c ≠ 0) :
    pvbsMultiRingSpinWave n hn ∈
      (ker (toEuclideanLin
        (Hring (fun _ : Fin n => c) (fun _ _ => 1) (n + 1)).hamiltonian))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  have hsym := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_pvbsMultiRingInteraction_hamiltonian (fun _ : Fin n => c)
      (fun _ _ => 1) (N := n + 1))).isSymmetric
  have hmul : ((2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) : ℝ) : ℂ) *
      ⟪u, pvbsMultiRingSpinWave n hn⟫_ℂ = 0 := by
    rw [← inner_smul_right, ← toEuclideanLin_pvbsMultiRing_spinWave_exact_eigenvector hn hc,
      ← hsym u _, LinearMap.mem_ker.mp hu, inner_zero_left]
  exact (mul_eq_zero.mp hmul).resolve_left
    (Complex.ofReal_ne_zero.mpr (two_mul_one_sub_cos_pi_div_pos hn).ne')

/-! ### Section 3: Sharp `N = n + 1` obstruction and finite-ring gap collapse -/

/-- For every `n ≥ 2`, `c ≠ 0`, and `γ > 2 (1 - cos(π / (n + 1)))`, `H^{ring}_{c, 1, n + 1}` is
not gapped above `0` with gap `γ`. -/
theorem not_isGapped_pvbsMultiRing_succ_of_gt_ringSpinWave (hn : 2 ≤ n) {c : ℂ} (hc : c ≠ 0)
    {γ : ℝ} (hγ : 2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) < γ) :
    ¬ ManyBody.IsGapped
      (Hring (fun _ : Fin n => c) (fun _ _ => 1) (n + 1)).hamiltonian 0 γ := by
  intro hgap
  have heig := toEuclideanLin_pvbsMultiRing_spinWave_exact_eigenvector hn hc
  rcases hgap.2 _ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, pvbsMultiRingSpinWave_ne_zero hn⟩) with h0 | hle
  · exact (two_mul_one_sub_cos_pi_div_pos hn).ne' (Complex.ofReal_injective h0)
  · have := Complex.real_le_real.mp hle; linarith

/-- Whenever `c ≠ 0` satisfies `2 (1 - cos(π / (n + 1))) < (1 - ‖c‖)² / (1 + ‖c‖²)`,
`H^{ring}_{c, 1, n + 1}` fails to be gapped with `pvbsMultiConjecturedGap (fun _ => c)`. -/
theorem not_isGapped_pvbsMultiRing_succ_conjectured (hn : 2 ≤ n) {c : ℂ} (hc : c ≠ 0)
    (hlt : 2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) < (1 - ‖c‖) ^ 2 / (1 + ‖c‖ ^ 2)) :
    ¬ ManyBody.IsGapped (Hring (fun _ : Fin n => c) (fun _ _ => 1) (n + 1)).hamiltonian 0
      (pvbsMultiConjecturedGap (fun _ : Fin n => c) (by omega)) := by
  have hconj : pvbsMultiConjecturedGap (fun _ : Fin n => c) (by omega) =
      (1 - ‖c‖) ^ 2 / (1 + ‖c‖ ^ 2) := by
    refine le_antisymm (pvbsMultiConjecturedGap_le_species _ (by omega) ⟨0, by omega⟩) ?_
    rw [pvbsMultiConjecturedGap, Finset.le_inf'_iff]; intro _ _; exact le_rfl
  rw [hconj]; exact not_isGapped_pvbsMultiRing_succ_of_gt_ringSpinWave hn hc hlt

/-- **Sharp `N = n + 1` necessity of the length threshold `N₀(q)` for every `n ≥ 3`.**
For every species count `n ≥ 3`, there exists `r ∈ (0, 1)` (explicitly `r = 1 / 10`) such that
`H^{ring}_{r, 1, n + 1}` fails to be gapped with `pvbsMultiConjecturedGap (fun _ => (r : ℂ))`. -/
theorem exists_not_isGapped_pvbsMultiRing_succ_conjectured (hn : 3 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ¬ ManyBody.IsGapped (Hring (fun _ : Fin n => (r : ℂ)) (fun _ _ => 1) (n + 1)).hamiltonian 0
        (pvbsMultiConjecturedGap (fun _ : Fin n => (r : ℂ)) (by omega)) := by
  refine ⟨1 / 10, by norm_num, by norm_num, ?_⟩
  refine not_isGapped_pvbsMultiRing_succ_conjectured (by omega) (by norm_num) ?_
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / (n + 1 : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by exact_mod_cast (show 4 ≤ n + 1 by omega)))
  rw [Real.cos_pi_div_four] at hcos_ge
  have hsqrt : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    have h1 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hnorm : ‖((1 / 10 : ℝ) : ℂ)‖ = 1 / 10 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hnorm]; norm_num at hsqrt ⊢; linarith

/-- **Finite-ring zero-vacuum gap collapse at `N = n + 1` as `n → ∞`.**
For every `ε > 0`, there exist `n ≥ 3` and `r ∈ (0, 1)` such that the conjectured gap
`(1 - r)² / (1 + r²)` exceeds `1 - ε`, while `H^{ring}_{r, 1, n + 1}` fails to have spectral gap
`ε`. -/
theorem exists_pvbsMultiRing_succ_gap_collapse_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      1 - ε < (1 - r) ^ 2 / (1 + r ^ 2) ∧
      ¬ ManyBody.IsGapped
        (Hring (fun _ : Fin n => (r : ℂ)) (fun _ _ => 1) (n + 1)).hamiltonian 0 ε := by
  have ht : Filter.Tendsto (fun n : ℕ => 2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))))
      Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun n : ℕ => Real.pi / (n + 1 : ℝ)) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds
        ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    have hcos := (Real.continuous_cos.tendsto 0).comp hdiv
    simpa [Function.comp_def, Real.cos_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos).const_mul 2
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  let n : ℕ := max 3 N₀
  have hn3 : 3 ≤ n := le_max_left 3 N₀
  have hlt : 2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) < ε := hN₀ n (le_max_right 3 N₀)
  let r : ℝ := min (1 / 4) (ε / 4)
  have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
  have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_le : r ≤ ε / 4 := min_le_right _ _
  have hconj_gt : 1 - ε < (1 - r) ^ 2 / (1 + r ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hr14 : r ≤ 1 / 4 := min_le_left _ _
    nlinarith [sq_nonneg r]
  exact ⟨n, hn3, r, hr_pos, hr_lt1, hconj_gt,
    not_isGapped_pvbsMultiRing_succ_of_gt_ringSpinWave (by omega)
      (Complex.ofReal_ne_zero.mpr hr_pos.ne') hlt⟩

end MPSTensor
