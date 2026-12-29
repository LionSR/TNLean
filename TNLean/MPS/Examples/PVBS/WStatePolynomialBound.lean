/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCut
public import TNLean.MPS.Examples.PVBS.WStatePeriodic
import TNLean.MPS.CanonicalForm.Periodic.ActiveBlocks
import TNLean.MPS.Examples.PVBS.WStateCanonicalBound

/-!
# Unconditional all-length cubic bond-dimension lower bound for the W state

Any translation-invariant matrix product state `A : MPSTensor 2 D` representing a nonzero scalar
multiple of the `N`-site W state satisfies an unconditional cubic upper bound on `N` in terms of
`D` for **every** positive length `N > 0`:
\[
  N < 2 \bigl(6 D^2 + (D - 1)(18 D^2 + D + 1)\bigr) \le 36 D^3,
\]
i.e. `D = Ω(N^{1/3})`, strictly sharper than the review's `D³ log D = Ω(N)`
(`arXiv:2011.12127`, line 2362) across all positive lengths `N > 0`.

Unlike `WStateCanonicalBound` (which requires `N` to have no divisor in `[2, D]`), this
bound holds for **every** positive integer `N` — including powers of `2` and arbitrary smooth
composite lengths — with no canonical-form, injectivity, or divisor hypothesis on `A` or `N`.

The key inputs are Shitov's quadratic quantum Wielandt bound (`s_*² + 2 s_* - 3`) applied to the
smallest cyclic sector `s_* ≤ D / m` and propagated to every sector at blocked length `k_* + 1`
(giving the quadratic cyclic word-span threshold `6 D²` in `PeriodicCyclicWordSpan`), together
with `periodic_multiblock_simultaneous_span` (`PeriodicBlockSeparation`), which separates the
surviving periodic blocks directly inside their cyclic matrix subspaces without blocking by
`lcm(m_1, ..., m_b)`. This resolves the asymptotic lower-bound gap in
`docs/paper-gaps/rmp_w_state_ti_bound.tex`.

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, Section "W state",
  lines 2182--2225.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, line 2362.
* Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete,
  Wolf and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open MPTensor

namespace MPSTensor

/-! ### One-dimensional cyclic sectors -/

/-- A matrix commuting with an orthogonal projection of rank one acts on its range as a scalar. -/
private theorem exists_mul_eq_smul_of_finrank_projRange_eq_one {D : ℕ}
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : IsOrthogonalProjection P)
    (hRank : Module.finrank ℂ (projRange P) = 1) (M : Matrix (Fin D) (Fin D) ℂ)
    (hcomm : P * M = M * P) : ∃ lam : ℂ, P * M = lam • P := by
  obtain ⟨lam, hlam, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hRank
    ((Matrix.toLin' P ∘ₗ Matrix.toLin' M).restrict (p := projRange P) (q := projRange P)
      fun x _ ↦ LinearMap.mem_range_self _ _)
  refine ⟨lam, Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)⟩
  have h := congrArg Subtype.val
    (LinearMap.congr_fun hlam ⟨Matrix.toLin' P x, LinearMap.mem_range_self _ x⟩)
  have hPM : P * M = P * (M * P) := by rw [← hcomm, ← Matrix.mul_assoc, hP.right]
  rw [hPM]
  simpa [← Matrix.mulVec_mulVec] using h

/-- A word whose length is a multiple of `m` commutes with the cyclic projections. -/
private theorem proj_comm_evalWord {D m : ℕ} {A : MPSTensor 2 D}
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ} (hShift : ∀ u i, Q u * A i = A i * Q (u + 1))
    (w : List (Fin 2)) (hw : m ∣ w.length) (u : ZMod m) :
    Q u * Kraus.evalWord A w = Kraus.evalWord A w * Q u := by
  have h (v : ZMod m) :
      Q v * Kraus.evalWord A w = Kraus.evalWord A w * Q (v + (w.length : ZMod m)) := by
    clear hw
    induction w generalizing v with
    | nil => simp
    | cons a w ih =>
      rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hShift, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, List.length_cons, Nat.cast_succ, add_assoc, add_comm (1 : ZMod m)]
  rw [h, (ZMod.natCast_eq_zero_iff _ _).mpr hw, add_zero]

/-- Blocks with at most two cyclic sectors in total, all of dimension one, do not represent a
nonzero multiple of the W state on `N = L * k` sites when every period divides `L` and `k ≥ 3`:
the words `(1 0^{L-1})^t (0^L)^{k-t}` have the amplitudes of at most two product states. -/
private theorem not_wIndicator_of_finrank_projRange_eq_one {b N L k : ℕ} {d m : Fin b → ℕ}
    [∀ j, NeZero (m j)] (B : (j : Fin b) → MPSTensor 2 (d j)) (coef : Fin b → ℂ)
    {Q : ∀ j, ZMod (m j) → Matrix (Fin (d j)) (Fin (d j)) ℂ}
    (hProj : ∀ j u, IsOrthogonalProjection (Q j u)) (hSum : ∀ j, ∑ u, Q j u = 1)
    (hShift : ∀ j u i, Q j u * B j i = B j i * Q j (u + 1))
    (hRank : ∀ j u, Module.finrank ℂ (projRange (Q j u)) = 1)
    (hcard : ∑ j, m j ≤ 2) (hL : 0 < L) (hm : ∀ j, m j ∣ L) (hk : 3 ≤ k) (hN : N = L * k)
    {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, ∑ j, coef j * mpv (B j) σ = c * wIndicator N σ) : False := by
  let v (i : Fin 2) : List (Fin 2) := i :: List.replicate (L - 1) 0
  have hv (i : Fin 2) : (v i).length = L := by simp [v]; omega
  choose x hx using fun (i : Fin 2) (s : Σ j, ZMod (m j)) ↦
    exists_mul_eq_smul_of_finrank_projRange_eq_one (hProj s.1 s.2) (hRank s.1 s.2) _
      (proj_comm_evalWord (hShift s.1) (v i) (hv i ▸ hm s.1) s.2)
  refine not_sum_pow_mul_pow_eq (ι := Σ j, ZMod (m j)) (by simpa [ZMod.card] using hcard)
    (by omega : 2 ≤ k) (fun _ ↦ hk) (fun s ↦ coef s.1) (x 0) (x 1) hc (fun t _ _ htk ↦ ?_)
  let w : List (Fin 2) := (List.replicate t (v 1) ++ List.replicate (k - t) (v 0)).flatten
  have hw_len : w.length = N := by
    simp only [w, List.length_flatten, List.map_append, List.map_replicate, hv, List.sum_append,
      List.sum_replicate, smul_eq_mul]
    rw [← Nat.add_mul, Nat.add_sub_cancel' htk, hN, mul_comm]
  have hw_count : w.count 1 = t := by simp [w, v, List.count_flatten, List.count_replicate]
  have hpow (j : Fin b) (l : List (Fin 2)) (n : ℕ) :
      Kraus.evalWord (B j) (List.replicate n l).flatten = Kraus.evalWord (B j) l ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, Kraus.evalWord_append, ih, pow_succ']
  have hQpow {D : ℕ} {P M : Matrix (Fin D) (Fin D) ℂ} {lam : ℂ} (h : P * M = lam • P) (n : ℕ) :
      P * M ^ n = lam ^ n • P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, h, smul_smul, pow_succ]
  subst hw_len
  have hWσ := hW fun i ↦ w[i]
  simp only [mpv, coeff, wIndicator_apply, List.ofFn_getElem, hw_count, Fin.getElem_fin] at hWσ
  rw [show (if t = 1 then c else 0) = c * if t = 1 then 1 else 0 by split_ifs <;> simp, ← hWσ,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.one_mul (Kraus.evalWord (B j) w), ← hSum j, Matrix.sum_mul, Matrix.trace_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
  dsimp only [w]
  rw [List.flatten_append, Kraus.evalWord_append, hpow, hpow, ← Matrix.mul_assoc,
    hQpow (hx 1 ⟨j, u⟩), Matrix.smul_mul, hQpow (hx 0 ⟨j, u⟩), smul_smul, Matrix.trace_smul,
    trace_eq_finrank_projRange (hProj j u), hRank j u, Nat.cast_one, smul_eq_mul, mul_one]

/-! ### Main unconditional all-length polynomial W-state lower bound -/

private theorem wIndicator_single_zero {N : ℕ} (hN : 0 < N) :
    wIndicator N (Pi.single (M := fun _ : Fin N ↦ Fin 2) ⟨0, hN⟩ (1 : Fin 2)) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [wIndicator_apply, List.ofFn_succ]
  have h0 : Pi.single (M := fun _ : Fin (k + 1) ↦ Fin 2) ⟨0, Nat.succ_pos k⟩ (1 : Fin 2) 0 = 1 := by
    simp
  have htail : (fun i : Fin k ↦
      Pi.single (M := fun _ : Fin (k + 1) ↦ Fin 2) ⟨0, Nat.succ_pos k⟩ (1 : Fin 2) i.succ) =
      fun _ ↦ (0 : Fin 2) := funext fun i ↦ by
    simp [Fin.succ_ne_zero]
  rw [h0, htail, List.ofFn_const, List.count_cons_self]
  simp [List.count_replicate]

/-- Step 3 of `not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks`: cutting the chain at
`R = periodicMultiBlockSpanLength D b` bounds the total sector-pair dimension by `2`. -/
private theorem sum_mul_finrank_projRange_le_two_of_blocks
    {D N b : ℕ} {d m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (B : (j : Fin b) → MPSTensor 2 (d j)) (coef : Fin b → ℂ) {c : ℂ}
    (hN_ge : 2 * periodicMultiBlockSpanLength D D ≤ N)
    (hb_le : b ≤ D) (hd_le : ∀ j, d j ≤ D) (hm_le_d : ∀ j, m j ≤ d j)
    (hPerB : ∀ j, IsPeriodic (m j) (B j)) (hm_dvd : ∀ j, m j ∣ N)
    (hcoef_ne : ∀ j, coef j ≠ 0) (hDistinct : BlocksNotGaugePhaseEquiv B)
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound D))
    (hWB : ∀ σ : Cfg 2 N, ∑ j : Fin b, coef j * mpv (B j) σ = c * wIndicator N σ) :
    ∑ j : Fin b, ∑ u : ZMod (m j),
      Module.finrank ℂ (projRange ((C j).Q u)) *
        Module.finrank ℂ (projRange ((C j).Q
          (u + (periodicMultiBlockSpanLength D b : ZMod (m j))))) ≤ 2 := by
  classical
  -- Step 3: Cut `N = R + R'` with `R = L_sep ≤ R'` and bound total dual-cyclic finrank by `2`.
  let R := periodicMultiBlockSpanLength D b
  have hR_le : R ≤ periodicMultiBlockSpanLength D D := by
    dsimp only [R, periodicMultiBlockSpanLength]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hb_le 1)) _
  have h2R_le : 2 * R ≤ N := (Nat.mul_le_mul_left 2 hR_le).trans hN_ge
  let R' := N - R
  have hRR' : R + R' = N := Nat.add_sub_cancel' (by omega)
  have hR'_ge : R ≤ R' := by omega
  refine le_trans (Finset.sum_le_sum fun j _ ↦
    sum_mul_finrank_projRange_le_dualCyclic (C j).proj (C j).ortho R) ?_
  rw [← finrank_span_periodic_cut B coef C hRR' hm_dvd hcoef_ne
    (periodic_multiblock_simultaneous_span B hPerB hd_le hm_le_d C hDistinct le_rfl)
    (periodic_multiblock_simultaneous_span B hPerB hd_le hm_le_d C hDistinct hR'_ge)]
  refine le_trans (Submodule.finrank_mono ?_) (finrank_span_wIndicator_append_le_two R)
  rw [Submodule.span_le]
  rintro _ ⟨τ, rfl⟩
  have hfun : (fun σ : Cfg 2 R ↦ ∑ j, coef j * (Kraus.evalWord (B j) (List.ofFn σ) *
      Kraus.evalWord (B j) (List.ofFn τ)).trace) =
      c • fun σ : Cfg 2 R ↦ wIndicator (R + R') (Fin.append σ τ) := by
    funext σ
    have hlist : List.ofFn ((Fin.append σ τ) ∘ finCongr hRR'.symm) =
        List.ofFn σ ++ List.ofFn τ := by
      rw [← List.ofFn_fin_append σ τ]
      exact List.ext_getElem (by simp [hRR']) fun _ _ _ ↦ by
        simp only [List.getElem_ofFn, Function.comp_apply, finCongr_apply, Fin.cast_mk]
    have hWσ := hWB ((Fin.append σ τ) ∘ finCongr hRR'.symm)
    simpa only [wIndicator_apply, mpv, coeff, hlist, Kraus.evalWord_append, Pi.smul_apply,
      smul_eq_mul, List.ofFn_fin_append] using hWσ
  dsimp only
  rw [hfun]
  exact Submodule.smul_mem _ _ (wIndicator_append_mem_span τ)

private theorem not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks
    {D N b : ℕ} {d m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (B : (j : Fin b) → MPSTensor 2 (d j)) (coef : Fin b → ℂ) {c : ℂ}
    (hD_pos : 0 < D) (hN : 0 < N) (hN_ge : 2 * periodicMultiBlockSpanLength D D ≤ N)
    (hb_le : b ≤ D) (hd_le : ∀ j, d j ≤ D) (hm_le_d : ∀ j, m j ≤ d j)
    (hPerB : ∀ j, IsPeriodic (m j) (B j)) (hm_dvd : ∀ j, m j ∣ N)
    (hcoef_ne : ∀ j, coef j ≠ 0) (hc : c ≠ 0)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound D))
    (hWB : ∀ σ : Cfg 2 N, ∑ j : Fin b, coef j * mpv (B j) σ = c * wIndicator N σ) :
    False := by
  classical
  let R := periodicMultiBlockSpanLength D b
  have hfin_tot : ∑ j : Fin b, ∑ u : ZMod (m j),
      Module.finrank ℂ (projRange ((C j).Q u)) *
        Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) ≤ 2 :=
    sum_mul_finrank_projRange_le_two_of_blocks B coef hN_ge hb_le hd_le hm_le_d hPerB hm_dvd
      hcoef_ne hDistinct C hWB
  -- Step 4: the sector dimensions satisfy `x + y ≤ x * y + 1`, so `∑ j, (2 * d j - m j) ≤ 2`.
  -- Hence `∑ j, m j ≤ 2` and `d j = m j`, and every sector dimension is `1`.
  have hrank_pos : ∀ j (u : ZMod (m j)), 1 ≤ Module.finrank ℂ (projRange ((C j).Q u)) :=
    fun j u ↦ finrank_projRange_pos ((C j).ne_zero u)
  have hsum_rank (j : Fin b) : ∑ u : ZMod (m j), Module.finrank ℂ (projRange ((C j).Q u)) = d j :=
    sum_finrank_projRange_eq (C j).proj (C j).sum_eq_one
  have hblock : ∑ j : Fin b, (2 * (d j - m j) + m j) ≤ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hfin_tot
    have h : ∑ u : ZMod (m j), (Module.finrank ℂ (projRange ((C j).Q u)) +
        Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j)))))) ≤
        ∑ u : ZMod (m j), (Module.finrank ℂ (projRange ((C j).Q u)) *
          Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) + 1) :=
      Finset.sum_le_sum fun u _ ↦ by
        obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (hrank_pos j u)
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (hrank_pos j (u + (R : ZMod (m j))))
        rw [hx, hy]; ring_nf; omega
    have hshift : ∑ u : ZMod (m j),
        Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) = d j :=
      (Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ ↦ rfl).trans (hsum_rank j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, hsum_rank] at h
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at h
    have := hm_le_d j
    omega
  have hsum_m : ∑ j : Fin b, m j ≤ 2 :=
    (Finset.sum_le_sum fun j _ ↦ Nat.le_add_left _ _).trans hblock
  have hd_eq_m (j : Fin b) : d j = m j := by
    have h := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hblock
    have := hm_le_d j
    have := (hPerB j).period_pos
    omega
  have hrank_one (j : Fin b) (u : ZMod (m j)) :
      Module.finrank ℂ (projRange ((C j).Q u)) = 1 :=
    ((Finset.sum_eq_sum_iff_of_le fun u _ ↦ hrank_pos j u).mp
      (by simp [hsum_rank, hd_eq_m, ZMod.card]) u (Finset.mem_univ u)).symm
  -- Step 5: every period divides `L = 1` or `L = 2`, and `L` divides `N`.
  have hN_ge6 : 6 ≤ N := by
    have h1 : 3 ≤ periodicWordSpanBound D := by
      dsimp only [periodicWordSpanBound]
      have : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD_pos
      omega
    have h2 : periodicWordSpanBound D ≤ periodicMultiBlockSpanLength D D := Nat.le_add_right _ _
    omega
  obtain ⟨L, hL0, hL2, hmL, k, hk⟩ : ∃ L, 0 < L ∧ L ≤ 2 ∧ (∀ j, m j ∣ L) ∧ L ∣ N := by
    by_cases h : ∀ j, m j = 1
    · exact ⟨1, one_pos, one_le_two, fun j ↦ (h j).dvd, one_dvd N⟩
    · push Not at h
      obtain ⟨j₀, hj₀⟩ := h
      have hm12 (j : Fin b) : m j = 1 ∨ m j = 2 := by
        have := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum_m
        have := (hPerB j).period_pos
        omega
      refine ⟨2, two_pos, le_rfl, fun j ↦ ?_, (hm12 j₀).resolve_left hj₀ ▸ hm_dvd j₀⟩
      rcases hm12 j with h | h <;> simp [h]
  exact not_wIndicator_of_finrank_projRange_eq_one B coef (fun j ↦ (C j).proj)
    (fun j ↦ (C j).sum_eq_one) (fun j ↦ (C j).shift) hrank_one hsum_m hL0 hmL
    (by interval_cases L <;> omega) hk hc hWB

private theorem bondDim_pos_of_wIndicator {D N : ℕ} (A : MPSTensor 2 D) (hN : 0 < N)
    {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) : 0 < D := by
  by_contra hD0
  have hD : D = 0 := by omega
  subst hD
  have h0 := hW (Pi.single ⟨0, hN⟩ 1)
  rw [wIndicator_single_zero hN, mul_one] at h0
  exact hc (h0.symm.trans (by simp [mpv, coeff, Matrix.trace]))

/-- **Unconditional all-length cubic W-state lower bound:**
for **every** positive length `N > 0` and **any** `A : MPSTensor 2 D` representing a nonzero
multiple of the `N`-site W state,
\[
  N < 2 \bigl(6 D^2 + (D - 1)(18 D^2 + D + 1)\bigr).
\]
No canonical-form, injectivity, primitivity, or squarefree hypothesis is assumed.
Source context: arXiv:2011.12127, line 2362; arXiv:quant-ph/0608197, lines 2182--2225;
`docs/paper-gaps/rmp_w_state_ti_bound.tex`. -/
theorem lt_periodic_wState_poly_bound {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * periodicMultiBlockSpanLength D D := by
  classical
  have hD_pos : 0 < D := bondDim_pos_of_wIndicator A hN hc hW
  by_contra hN_ge
  push Not at hN_ge
  obtain ⟨b, d, m, B, coef, hPerB, hm_dvd, hcoef_ne, hDistinct, hSum_d, hsame⟩ :=
    exists_active_periodic_blocks A hN
  have : ∀ j : Fin b, NeZero (m j) := fun j ↦ ⟨(hPerB j).period_pos.ne'⟩
  have hd_le : ∀ j : Fin b, d j ≤ D := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hSum_d
  have hb_le : b ≤ D := by
    calc b = ∑ _ : Fin b, 1 := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin b, d j := Finset.sum_le_sum fun j _ ↦
        Nat.pos_of_ne_zero (hPerB j).bondDim_ne_zero
      _ ≤ D := hSum_d
  have hWB : ∀ σ : Cfg 2 N, ∑ j : Fin b, coef j * mpv (B j) σ = c * wIndicator N σ :=
    fun σ ↦ (hsame σ).trans (hW σ)
  have hC_ex : ∀ j : Fin b, m j ≤ d j ∧
      Nonempty (PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound D)) :=
    fun j ↦ exists_cyclic_wordSpan_eq_of_isPeriodic (B j) (hPerB j) (hd_le j)
  exact not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks B coef hD_pos hN hN_ge hb_le hd_le
    (fun j ↦ (hC_ex j).left) hPerB hm_dvd hcoef_ne hc hDistinct
    (fun j ↦ Classical.choice (hC_ex j).right) hWB

/-- **Unconditional all-length cubic W-state bound `N < 36 * D ^ 3`:**
every translation-invariant MPS representation of a nonzero multiple of the `N`-site W state at
**any** positive length `N > 0` satisfies `N < 36 * D ^ 3`, i.e. `D = Ω(N^{1/3})`, strictly
sharper than the review's `D³ log D = Ω(N)` (`arXiv:2011.12127`, line 2362). -/
theorem lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 36 * D ^ 3 := by
  have hD : 0 < D := bondDim_pos_of_wIndicator A hN hc hW
  have hlt := lt_periodic_wState_poly_bound A hN hc hW
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  have hle : 2 * periodicMultiBlockSpanLength (k + 1) (k + 1) ≤ 36 * (k + 1) ^ 3 := by
    dsimp only [periodicMultiBlockSpanLength, periodicPairSeparationLength, periodicWordSpanBound]
    rw [Nat.add_sub_cancel]
    have hquad : 2 * k * (k + 2) ≤ 24 * (k + 1) ^ 2 := by nlinarith only
    have h3 : 36 * (k + 1) ^ 3 = 36 * k * (k + 1) ^ 2 + 36 * (k + 1) ^ 2 := by ring
    have hlhs : 2 * (6 * (k + 1) ^ 2 + k * (3 * (6 * (k + 1) ^ 2) + (k + 1) + 1)) =
        36 * k * (k + 1) ^ 2 + 12 * (k + 1) ^ 2 + 2 * k * (k + 2) := by ring
    omega
  exact lt_of_lt_of_le hlt hle

/-- **Unconditional all-length cubic bound for exact periodic W-state representations:**
every `IsPeriodicWState A N` at any positive length `N > 0` satisfies `N < 36 * D ^ 3`. -/
theorem lt_thirtySix_mul_pow_three_of_isPeriodicWState {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) (hW : IsPeriodicWState A N) :
    N < 36 * D ^ 3 :=
  lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator A hN one_ne_zero
    (fun σ ↦ by simpa using hW σ)

end MPSTensor
