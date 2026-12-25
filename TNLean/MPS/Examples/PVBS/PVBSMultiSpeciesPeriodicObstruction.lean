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

/-- The profile is `|sin(π m / N)|` for every integer `m` congruent to `v - u` modulo `N`. -/
private theorem pvbsRingPairSin_eq_abs {N : ℕ} {u v : Fin N} {m k : ℤ}
    (h : m = v.val - u.val + N * k) : pvbsRingPairSin N u v = |Real.sin (Real.pi * m / N)| := by
  have hN : 0 < N := Fin.pos u
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set d := (v.val + N - u.val) % N with hd
  have hdN : (d : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt _ hN).le
  have hmod : (N * ((v.val + N - u.val) / N) + d : ℤ) = v.val + N - u.val := by
    rw [hd, Int.natCast_emod, Nat.cast_sub (by omega), Nat.cast_add]
    exact Int.mul_ediv_add_emod _ _
  obtain ⟨j, hj⟩ : ∃ j : ℤ, m = d + j * N :=
    ⟨k - 1 + ((v.val + N - u.val) / N : ℤ), by linear_combination h - hmod⟩
  have hnn : 0 ≤ Real.sin (Real.pi * d / N) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_of_le_mul₀ (by positivity) Real.pi_pos.le (by gcongr))
  rw [hj, show Real.pi * ((d + j * N : ℤ) : ℝ) / N = Real.pi * d / N + j * Real.pi by
    push_cast; field_simp, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul,
    abs_of_nonneg hnn]
  rfl

private theorem pvbsRingPairSin_self (N : ℕ) (u : Fin N) : pvbsRingPairSin N u u = 0 := by
  simp [pvbsRingPairSin]

private theorem pvbsRingPairSin_symm {N : ℕ} (u v : Fin N) :
    pvbsRingPairSin N v u = pvbsRingPairSin N u v := by
  rw [pvbsRingPairSin_eq_abs (u := v) (m := -(v.val - u.val)) (k := 0) (by ring),
    pvbsRingPairSin_eq_abs (u := u) (m := v.val - u.val) (k := 0) (by ring), Int.cast_neg,
    mul_neg, neg_div, Real.sin_neg, abs_neg]

/-- Two distinct sites are at a cyclic distance `d` with `1 ≤ d ≤ N - 1`. -/
private theorem exists_cyclicDist {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    ∃ d k : ℤ, d = v.val - u.val + N * k ∧ 1 ≤ d ∧ d + 1 ≤ N := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨v.val - u.val, 0, by ring, by omega, by omega⟩
  · exact ⟨v.val - u.val + N, 1, by ring, by omega, by omega⟩

private theorem pvbsRingPairSin_pos {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    0 < pvbsRingPairSin N u v := by
  obtain ⟨d, k, hd, h1, h2⟩ := exists_cyclicDist huv
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos u)
  have h1' : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have h2' : (d : ℝ) + 1 ≤ N := by exact_mod_cast h2
  rw [pvbsRingPairSin_eq_abs hd]
  refine abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ hN]; nlinarith [Real.pi_pos]

private theorem pvbsRingPairSin_fwd_add_bwd {N : ℕ} (hN : 3 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    haveI : NeZero N := ⟨by omega⟩;
    pvbsRingPairSin N (cyclicForwardSite u 1) v +
        pvbsRingPairSin N ((cyclicSuccessorEquiv N).symm u) v =
      2 * Real.cos (Real.pi / (N : ℝ)) * pvbsRingPairSin N u v := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨d, k, hd, h1, h2⟩ := exists_cyclicDist huv
  have hsucc (x : Fin N) :
      ((cyclicForwardSite x 1).val : ℤ) = x.val + 1 - N * ((x.val + 1) / N) := by
    have := Nat.div_add_mod (x.val + 1) N
    zify at this
    change (((x.val + 1) % N : ℕ) : ℤ) = _
    push_cast; linear_combination this
  have hpred := hsucc ((cyclicSuccessorEquiv N).symm u)
  rw [← cyclicSuccessorEquiv_apply, Equiv.apply_symm_apply] at hpred
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1' : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have h2' : (d : ℝ) + 1 ≤ N := by exact_mod_cast h2
  have habs {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ N) :
      |Real.sin (Real.pi * x / N)| = Real.sin (Real.pi * x / N) :=
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_of_le_mul₀ hNpos.le Real.pi_pos.le (by gcongr)))
  rw [pvbsRingPairSin_eq_abs hd,
    pvbsRingPairSin_eq_abs (u := cyclicForwardSite u 1) (m := d - 1) (k := k - (u.val + 1) / N)
      (by rw [hsucc]; linear_combination hd),
    pvbsRingPairSin_eq_abs (u := (cyclicSuccessorEquiv N).symm u) (m := d + 1)
      (k := k + (((cyclicSuccessorEquiv N).symm u).val + 1) / N)
      (by linear_combination hd - hpred)]
  push_cast
  rw [habs (by linarith) (by linarith), habs (by linarith) (by linarith),
    habs (by linarith) (by linarith),
    show Real.pi * ((d : ℝ) - 1) / N = Real.pi * d / N - Real.pi / N by ring,
    show Real.pi * ((d : ℝ) + 1) / N = Real.pi * d / N + Real.pi / N by ring,
    Real.sin_sub, Real.sin_add]
  ring

/-- For a function `f` of two sites that vanishes on the diagonal, the change of `f u v` under the
exchange of `s` and `t` splits into the four hops `u ↔ s`, `u ↔ t`, `v ↔ s`, `v ↔ t`. -/
private theorem pair_sub_swap_eq {X : Type*} [DecidableEq X] {f : X → X → ℝ} (hf : ∀ x, f x x = 0)
    {s t u v : X} (hst : s ≠ t) (huv : u ≠ v) :
    (if (s = u ∧ t = v) ∨ (s = v ∧ t = u) then f u v
      else (f u v - f (swap s t u) (swap s t v)) / 2) =
      (if s = u then (f u v - f t v) / 2 else 0) + (if t = u then (f u v - f s v) / 2 else 0) +
      (if s = v then (f u v - f u t) / 2 else 0) + (if t = v then (f u v - f u s) / 2 else 0) := by
  rcases eq_or_ne s u with rfl | hsu
  · rcases eq_or_ne t v with rfl | htv
    · simp [hst, hst.symm, hf]
    · simp [hst.symm, huv, huv.symm, htv, htv.symm, Equiv.swap_apply_of_ne_of_ne]
  · rcases eq_or_ne t u with rfl | htu
    · rcases eq_or_ne s v with rfl | hsv
      · simp [hst, hst.symm, hf]
      · simp [hsu, hsv, hsv.symm, huv, huv.symm, Equiv.swap_apply_of_ne_of_ne]
    · rcases eq_or_ne s v with rfl | hsv
      · simp [hst.symm, hsu, htu, hsu.symm, htu.symm, Equiv.swap_apply_of_ne_of_ne]
      · rcases eq_or_ne t v with rfl | htv
        · simp [hst, hsu, htu, hsu.symm, htu.symm, Equiv.swap_apply_of_ne_of_ne]
        · simp [hsu, htu, hsv, htv, hsu.symm, htu.symm, hsv.symm, htv.symm,
            Equiv.swap_apply_of_ne_of_ne]

private theorem sum_ring_pairSin {N : ℕ} (hN : 3 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    haveI : NeZero N := ⟨by omega⟩;
    (∑ s : Fin N,
        let t := cyclicForwardSite s 1
        if (s = u ∧ t = v) ∨ (s = v ∧ t = u) then pvbsRingPairSin N u v
        else (pvbsRingPairSin N u v - pvbsRingPairSin N (swap s t u) (swap s t v)) / 2) =
      2 * (1 - Real.cos (Real.pi / (N : ℝ))) * pvbsRingPairSin N u v := by
  let : NeZero N := ⟨by omega⟩
  let e := cyclicSuccessorEquiv N
  have hst (s : Fin N) : s ≠ e s := (cyclicSuccessorEquiv_ne (by omega) s).symm
  have hsum (g : Fin N → ℝ) (x : Fin N) : ∑ s, (if e s = x then g s else 0) = g (e.symm x) := by
    simp [← Equiv.eq_symm_apply]
  simp only [← cyclicSuccessorEquiv_apply]
  rw [Finset.sum_congr rfl fun s _ => pair_sub_swap_eq (f := pvbsRingPairSin N)
    (pvbsRingPairSin_self N) (hst s) huv]
  simp only [Finset.sum_add_distrib, e, hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlap_u := pvbsRingPairSin_fwd_add_bwd hN huv
  have hlap_v := pvbsRingPairSin_fwd_add_bwd hN huv.symm
  simp only [← cyclicSuccessorEquiv_apply] at hlap_u hlap_v
  rw [pvbsRingPairSin_symm u, pvbsRingPairSin_symm u, pvbsRingPairSin_symm u v] at hlap_v
  linarith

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
