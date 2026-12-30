/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.CutEvaluation
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBondGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.SectorControl

/-!
# An alternating cut through a periodic sector

A sector of rank \(r\) supplies matrix units at every long block length divisible
by its period. Using \(2q+1\) successive blocks on alternating sides of a cut
extracts the identity on \(2q\) independent virtual indices. Hence some physical
Schmidt rank is at least \(r^{2q}\). The final block absorbs the leftover sites.

The alternating cut refines the product-structure argument for exact
MPS-under-permutations in Florido-Llinàs et al., arXiv:2410.19541, Appendix E.
-/

@[expose] public section

noncomputable section

open MPTensor ManyBody Module

namespace MPSTensor

variable {d D b n r q L R : ℕ} {dim : Fin b → ℕ}
    {B : (j : Fin b) → MPSTensor d (dim j)}

private lemma exists_corner_matrix_units {P : Matrix (Fin D) (Fin D) ℂ}
    (hP : P * P = P) (hr : finrank ℂ (projRange P) = r) :
    ∃ E : Fin r → Fin r → Matrix (Fin D) (Fin D) ℂ,
      (∀ i j, P * E i j * P = E i j) ∧ (∀ i, (E i i).trace = 1) ∧
      ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := by
  obtain ⟨L, R, hLR, hRL⟩ := exists_factorization_of_finrank_projRange hP hr
  refine ⟨fun i j ↦ L * Matrix.single i j (1 : ℂ) * R, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    have hPL : P * L = L :=
      (congrArg (· * L) hLR.symm).trans (by rw [Matrix.mul_assoc, hRL, Matrix.mul_one])
    have hRP : R * P = R :=
      (congrArg (R * ·) hLR.symm).trans (by rw [← Matrix.mul_assoc, hRL, Matrix.one_mul])
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPL, Matrix.mul_assoc, hRP]
  · intro i
    dsimp only
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRL, Matrix.one_mul,
      Matrix.trace_single_eq_same]
  · intro i j k s
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ R L, hRL, Matrix.mul_one,
      Matrix.mul_assoc L]
    split
    · subst k
      rw [Matrix.single_mul_single_same, one_mul]
    · rename_i h
      rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.mul_zero, Matrix.zero_mul]

private abbrev Indices (r q : ℕ) := Fin q → Fin r × Fin r

/-- The row carries the incoming virtual index. Each pair of new blocks compares
two indices, passing the second row index to the rest of the chain. -/
private lemma matrix_unit_test [NeZero r] (E F : Fin r → Fin r → BlockMatrices dim)
    (hmul : ∀ i j k l, F i j * E k l = if j = k then E i l else 0)
    (hL : ∀ i j, F i j ∈ Submodule.span ℂ (Set.range (wordTuple B L)))
    (hR : ∀ i j, E i j ∈ Submodule.span ℂ (Set.range (wordTuple B R))) (q : ℕ) :
    IsCutEvaluation B (2 * q * L + R)
      (fun (x : Fin r × Indices r q) (y : Indices r q) ↦ if x.2 = y then E x.1 0 else 0) := by
  classical
  induction q with
  | zero =>
    rw [mul_zero, zero_mul, zero_add]
    convert IsCutEvaluation.left (Y := Indices r 0)
      (fun x : Fin r × Indices r 0 ↦ E x.1 0) (fun _ ↦ hR _ _) using 1
    funext x y
    exact ite_eq_left (Subsingleton.elim _ _)
  | succ q ih =>
    rw [show 2 * (q + 1) * L + R = L + (L + (2 * q * L + R)) by ring]
    let X := Fin r × Indices r (q + 1)
    let Y := Indices r (q + 1)
    let p := fun x : X ↦ ((x.2 0).2, Fin.tail x.2)
    let z := fun y : Y ↦ Fin.tail y
    have h₁ := IsCutEvaluation.left (Y := Y) (fun x : X ↦ F x.1 (x.2 0).1)
      (fun _ ↦ hL _ _)
    have h₂ := IsCutEvaluation.right (X := X) (fun y : Y ↦ F (y 0).1 (y 0).2)
      (fun _ ↦ hL _ _)
    convert h₁.mul (h₂.mul (ih.reindex p z)) using 1
    funext x y
    have he : x.2 = y ↔ (x.2 0).1 = (y 0).1 ∧ (x.2 0).2 = (y 0).2 ∧
        Fin.tail x.2 = Fin.tail y := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨ha, hb, ht⟩
        exact funext (Fin.cases (Prod.ext ha hb) fun i ↦ congrFun ht i)
    dsimp only [p, z]
    simp only [he]
    by_cases ht : Fin.tail x.2 = Fin.tail y
    · rw [ite_eq_left ht, hmul]
      by_cases hb : (x.2 0).2 = (y 0).2
      · simp only [ht, hb, ↓reduceIte, hmul, and_true]
      · simp [ht, hb, Ne.symm hb]
    · simp [ht]

/-- The last block of length \(R\) supplies matrix units. Previous blocks of
length \(L\) only need to act like matrix units on their range. -/
theorem exists_cutRank_ge_of_matrix_units [NeZero r] (E F : Fin r → Fin r → BlockMatrices dim)
    (hmul : ∀ i j k l, F i j * E k l = if j = k then E i l else 0)
    (hL : ∀ i j, F i j ∈ Submodule.span ℂ (Set.range (wordTuple B L)))
    (hR : ∀ i j, E i j ∈ Submodule.span ℂ (Set.range (wordTuple B R)))
    (τ : BlockMatrices dim →ₗ[ℂ] ℂ) (hτ : τ (E 0 0) ≠ 0) (hn : 2 * q * L + R = n) :
    ∃ S : Finset (Fin n), r ^ (2 * q) ≤ cutRank S (fun σ ↦ τ (wordTuple B n σ)) := by
  classical
  subst n
  obtain ⟨S, hS⟩ := ((matrix_unit_test E F hmul hL hR q).reindex
    (fun x : Indices r q ↦ (0, x)) id).exists_cutRank_ge τ
  let M := Matrix.of fun x y : Indices r q ↦ τ (if x = y then E 0 0 else 0)
  have hM : M = τ (E 0 0) • (1 : Matrix (Indices r q) (Indices r q) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [M, hij]
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hM, Matrix.det_smul, Matrix.det_one,
      mul_one]
    exact pow_ne_zero _ hτ
  refine ⟨S, le_trans ?_ hS⟩
  change r ^ (2 * q) ≤ M.rank
  rw [Matrix.rank_of_isUnit M hu]
  simp [Indices, pow_mul, sq]

/-- For \(n\) divisible by the period of the chosen block, the last block
automatically has the right cyclic degree. All other blocks are eliminated
by simultaneous separation. -/
theorem exists_cutRank_ge_sector_pow_of_length {m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (hp : ∀ j, IsPeriodic (m j) (B j))
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound (dim j)))
    (hne : BlocksNotGaugePhaseEquiv B) (hD : ∑ j, dim j ≤ D)
    (j : Fin b) (u : ZMod (m j)) (hdvd : m j ∣ n)
    {c : Fin b → ℂ} (hc : c j ≠ 0)
    (hdiv : m j ∣ L) (hL : periodicWordSpanBound D ≤ L ∨
      ∃ k, L = k * m j ∧ (wordSpanBound (finrank ℂ (projRange ((C j).Q u))) ≤ k ∨
        ∃ v, wordSpanBound (finrank ℂ (projRange ((C j).Q v))) + 1 ≤ k))
    (hfit : 2 * q * L + periodicWordSpanBound D ≤ n) :
    ∃ S : Finset (Fin n), finrank ℂ (projRange ((C j).Q u)) ^ (2 * q) ≤
      cutRank S (fun σ : Fin n → Fin d ↦ ∑ i, c i * mpv (B i) σ) := by
  classical
  let r := finrank ℂ (projRange ((C j).Q u))
  let : NeZero r := ⟨(finrank_projRange_pos ((C j).ne_zero u)).ne'⟩
  obtain ⟨E, hE, htr, hmul⟩ := exists_corner_matrix_units ((C j).proj u).2 (r := r) rfl
  let T : Fin r → Fin r → BlockMatrices dim := fun i k ↦ Pi.single j (E i k)
  have hT (i k a l : Fin r) : T i k * T a l = if k = a then T i l else 0 := by
    simp only [T, ← Pi.single_mul, hmul]
    split <;> simp
  have hspan (L : ℕ) (hl : periodicWordSpanBound D ≤ L) (hpL : m j ∣ L) (i k : Fin r) :
      T i k ∈ Submodule.span ℂ (Set.range (wordTuple B L)) := by
    refine periodic_multiblock_simultaneous_span_quadratic hp C hne hD hl _ fun t ↦ ?_
    by_cases ht : t = j
    · subst t
      have hx := (C j).proj_mul_mul_proj_mem u L (E i k)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpL, add_zero, hE] at hx
      simpa only [T, Pi.single_eq_same] using hx
    · simp only [T, Pi.single_eq_of_ne ht, Submodule.zero_mem]
  have hU (i k : Fin r) : ∃ U ∈ Submodule.span ℂ (Set.range (wordTuple B L)),
      ∀ a l : Fin r, U * T a l = if k = a then T i l else 0 := by
    rcases hL with hl | ⟨s, rfl, hs⟩
    · exact ⟨T i k, hspan L hl hdiv i k, hT i k⟩
    obtain ⟨W, hW, hw⟩ : ∃ W ∈ Kraus.wordSpan (B j) (s * m j),
        W * (C j).Q u = E i k := by
      rcases hs with h | ⟨v, h⟩
      · exact (C j).exists_word_mul_proj u rfl h (hE i k)
      · exact (C j).exists_word_mul_proj_via u v rfl h (hE i k)
    have hmap : Kraus.wordSpan (B j) (s * m j) ≤
        (Submodule.span ℂ (Set.range (wordTuple B (s * m j)))).map (LinearMap.proj j) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨σ, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨σ, rfl⟩, rfl⟩
    obtain ⟨U, hmem, hj⟩ := hmap hW
    change U j = W at hj
    refine ⟨U, hmem, fun a l ↦ ?_⟩
    rw [← hT]
    funext t
    by_cases ht : t = j
    · subst t
      have hfix : (C j).Q u * E a l = E a l := by
        calc
          _ = (C j).Q u * ((C j).Q u * E a l * (C j).Q u) := by rw [hE]
          _ = E a l := by rw [← mul_assoc, ← mul_assoc, ((C j).proj u).2, hE]
      simp only [Pi.mul_apply, T, Pi.single_eq_same, hj]
      rw [← hw, mul_assoc, hfix]
    · simp [T, Pi.single_eq_of_ne ht]
  choose F hF hFT using hU
  let τ : BlockMatrices dim →ₗ[ℂ] ℂ := ∑ i, c i •
    (Matrix.traceLinearMap (Fin (dim i)) ℂ ℂ ∘ₗ LinearMap.proj i)
  have hτ : τ (T 0 0) ≠ 0 := by
    simp only [τ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.traceLinearMap_apply, smul_eq_mul, T]
    rw [Finset.sum_eq_single j (fun t _ ht ↦ by simp [Pi.single_eq_of_ne ht]) (by simp)]
    simpa [htr] using hc
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le (show 2 * q * L ≤ n by omega)
  have hdiv' : m j ∣ R := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdiv (2 * q))).mpr
    (hR ▸ hdvd)
  have he (σ : Fin n → Fin d) : τ (wordTuple B n σ) = ∑ i, c i * mpv (B i) σ := by
    simp [τ, wordTuple, mpv_eq, coeff_eq]
  rw [← funext he]
  exact exists_cutRank_ge_of_matrix_units T F hFT hF
    (hspan R (by omega) hdiv') τ hτ hR.symm

/-- Route each of the short blocks through a sector of rank `s`. One
period suffices for rank one. -/
theorem exists_cutRank_ge_sector_pow_via {m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (hp : ∀ j, IsPeriodic (m j) (B j))
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound (dim j)))
    (hne : BlocksNotGaugePhaseEquiv B) (hD : ∑ j, dim j ≤ D)
    (j : Fin b) (u v : ZMod (m j)) (hdvd : m j ∣ n)
    {c : Fin b → ℂ} (hc : c j ≠ 0)
    (hn : 2 * q * (finrank ℂ (projRange ((C j).Q v)) ^ 2 * m j) +
      periodicWordSpanBound D ≤ n) :
    ∃ S : Finset (Fin n), finrank ℂ (projRange ((C j).Q u)) ^ (2 * q) ≤
      cutRank S (fun σ : Fin n → Fin d ↦ ∑ i, c i * mpv (B i) σ) := by
  let s := finrank ℂ (projRange ((C j).Q v))
  refine exists_cutRank_ge_sector_pow_of_length hp C hne hD j u hdvd hc
    (dvd_mul_left _ _) (Or.inr ⟨s ^ 2, rfl, Or.inr ⟨v, ?_⟩⟩) hn
  change wordSpanBound s + 1 ≤ s ^ 2
  have hpos : 0 < s := finrank_projRange_pos ((C j).ne_zero v)
  have h := blockInjectivityBound_add s
  unfold wordSpanBound
  split
  · exact Nat.pow_pos hpos
  · omega

/-- A smallest sector has rank `s ≤ d/m`. At every cut its contribution
to the total rank can be counted at least `m` times at cost `s²`. -/
theorem PeriodicCyclicSpanData.exists_small_sector {m L₀ : ℕ} [NeZero m]
    {A : MPSTensor d D} (C : PeriodicCyclicSpanData A m L₀) :
    ∃ v, let s := finrank ℂ (projRange (C.Q v))
         s * m ≤ D ∧ (∀ u, s ≤ finrank ℂ (projRange (C.Q u))) ∧
           ∀ k, s ^ 2 * m ≤ finrank ℂ (cyclicBoundarySpace C.Q k) := by
  let f (u : ZMod m) := finrank ℂ (projRange (C.Q u))
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have h (u) := hv u (Finset.mem_univ u)
  refine ⟨v, ?_, h, fun k ↦ ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ f v) (g := f)
        (fun u _ ↦ h u)).trans_eq (sum_finrank_projRange_eq C.proj C.sum_eq_one)
  · rw [finrank_cyclicBoundarySpace C.proj C.ortho C.sum_eq_one]
    have he : f v ^ 2 * m = ∑ _ : ZMod m, f v * f v := by simp [pow_two, ZMod.card, mul_comm]
    rw [he]
    exact Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul (h u) (h _)

/-- At period `m` and block dimension `d`, the cost per repeated segment is
at most `⌊d²/m⌋`. The final segment isolates the block once. -/
theorem exists_cutRank_ge_sector_pow {m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (hp : ∀ j, IsPeriodic (m j) (B j))
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound (dim j)))
    (hne : BlocksNotGaugePhaseEquiv B) (hD : ∑ j, dim j ≤ D)
    (j : Fin b) (u : ZMod (m j)) (hdvd : m j ∣ n)
    {c : Fin b → ℂ} (hc : c j ≠ 0)
    (hn : 2 * q * (dim j ^ 2 / m j) + periodicWordSpanBound D ≤ n) :
    ∃ S : Finset (Fin n), finrank ℂ (projRange ((C j).Q u)) ^ (2 * q) ≤
      cutRank S (fun σ : Fin n → Fin d ↦ ∑ i, c i * mpv (B i) σ) := by
  obtain ⟨v, hv, _, _⟩ := (C j).exists_small_sector
  refine exists_cutRank_ge_sector_pow_via hp C hne hD j u v hdvd hc
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _).trans hn)
  apply (Nat.le_div_iff_mul_le (hp j).period_pos).mpr
  rw [mul_assoc, ← pow_two, ← mul_pow]
  exact Nat.pow_le_pow_left hv 2

end MPSTensor
