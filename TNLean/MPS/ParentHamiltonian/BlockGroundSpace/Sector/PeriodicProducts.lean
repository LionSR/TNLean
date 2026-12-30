/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.AlternatingCut
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.AlternatingLength
public import TNLean.MPS.Tensor.ProductRank.Periodic

/-!
# Exact MPS under permutations

An exact MPS under permutations of bond at most \(K\) has Schmidt rank at most
\(K\) across every cut (Florido-Llinàs et al., arXiv:2410.19541, Definition 1).
Once a long periodic description exists, its minimum bond is at most \(K\).
A higher-dimensional sector would then give an alternating cut with more than
\(K\) independent Schmidt vectors. The remaining one-dimensional sectors yield
a sum of product states, with at most one term per bond coordinate.

This gives a finite-size square-root lower bound in the setting of Corollary 4
of that paper. All statements here concern exact representations.
-/

@[expose] public section

noncomputable section

open MPTensor ManyBody Module

namespace MPSTensor

variable {d D N m L₀ b q K : ℕ}

/-- A periodic block with rank-one sectors gives the translated copies of a
single product. The same local factors work at every compatible length. -/
theorem PeriodicCyclicSpanData.exists_product_coefficients [NeZero m]
    {A : MPSTensor d D} (C : PeriodicCyclicSpanData A m L₀)
    (hr : ∀ u, finrank ℂ (projRange (C.Q u)) = 1) :
    ∃ v : ZMod m → Fin d → ℂ, ∀ n : ℕ, m ∣ n → ∀ σ : Fin n → Fin d,
      mpv A σ = ∑ u : ZMod m, ∏ t, v (u + (t.val : ZMod m)) (σ t) := by
  choose L R hLR hRL using fun u ↦ exists_factorization_of_finrank_projRange
    (C.proj u).2 (hr u)
  let v := fun u i ↦ (R u * A i * L (u + 1)) 0 0
  have hv (u) (i) : R u * A i = v u i • R (u + 1) := by
    have hQ : R u * C.Q u = R u := by
      rw [← hLR, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
    have h1 : R u * A i * L (u + 1) = v u i • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp [v]
    calc
      _ = R u * C.Q u * A i := by rw [hQ]
      _ = R u * A i * L (u + 1) * R (u + 1) := by
        rw [Matrix.mul_assoc, C.shift, ← hLR, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.smul_mul, Matrix.one_mul]
  have hw (n : ℕ) (σ : Fin n → Fin d) (u : ZMod m) :
      R u * Kraus.evalWord A (List.ofFn σ) =
        (∏ t, v (u + (t.val : ZMod m)) (σ t)) • R (u + (n : ZMod m)) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, Kraus.evalWord_cons, ← Matrix.mul_assoc, hv, Matrix.smul_mul,
        ih, smul_smul, Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_succ,
        add_assoc, add_comm (1 : ZMod m)]
  refine ⟨v, fun n hn σ ↦ ?_⟩
  rw [mpv_eq, coeff_eq]
  calc
    _ = (Kraus.evalWord A (List.ofFn σ) * ∑ u, C.Q u).trace := by
      rw [C.sum_eq_one, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hLR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hw,
        (ZMod.natCast_eq_zero_iff _ _).mpr hn, add_zero, Matrix.smul_mul, hRL,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]

private lemma product_sum {dim p : Fin b → ℕ} [∀ j, NeZero (p j)]
    {B : (j : Fin b) → MPSTensor d (dim j)}
    (hp : ∀ j, IsPeriodic (p j) (B j))
    (C : ∀ j, PeriodicCyclicSpanData (B j) (p j) (periodicWordSpanBound (dim j)))
    (hdvd : ∀ j, p j ∣ N) (hD : ∑ j, dim j ≤ D) (c : Fin b → ℂ)
    (h : ∀ j u, finrank ℂ (projRange ((C j).Q u)) = 1) :
    HasTensorRankLE (fun σ : Fin N → Fin d ↦ ∑ j, c j * mpv (B j) σ) D := by
  choose v hv using fun j ↦ (C j).exists_product_coefficients (h j)
  refine ⟨(Σ j, ZMod (p j)), inferInstance, fun i ↦ c i.1,
    fun i t ↦ v i.1 (i.2 + (t.val : ZMod (p i.1))), ?_, fun σ ↦ ?_⟩
  · simp only [Fintype.card_sigma, ZMod.card]
    exact (Finset.sum_le_sum fun j _ ↦
      (exists_cyclic_wordSpan_eq_of_isPeriodic (B j) (hp j) (le_refl (dim j))).1).trans hD
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hv j N (hdvd j), Finset.mul_sum]

/-- **Product structure or a large alternating cut.** For every \(q\) fitting on
the ring, either there are at most \(D\) product terms or some physical cut has
rank at least \(4^q\). The tensor need not be in canonical form. -/
theorem hasTensorRankLE_or_exists_cutRank_ge (T : MPSTensor d D)
    (hN : 0 < N) (hn : 2 * q * D ^ 2 + periodicWordSpanBound D ≤ N) :
    HasTensorRankLE (mpv T (N := N)) D ∨
      ∃ S : Finset (Fin N), 4 ^ q ≤ cutRank S (mpv T (N := N)) := by
  classical
  obtain ⟨b, dim, p, B, c, hp, hdvd, hc, hne, hD, he⟩ := exists_active_periodic_blocks T hN
  let : ∀ j, NeZero (p j) := fun j ↦ ⟨(hp j).period_pos.ne'⟩
  have hex := fun j ↦ exists_cyclic_wordSpan_eq_of_isPeriodic (B j) (hp j) (le_refl (dim j))
  let C := fun j ↦ Classical.choice (hex j).2
  by_cases h : ∀ j u, finrank ℂ (projRange ((C j).Q u)) = 1
  · left
    rw [← funext he]
    exact product_sum hp C hdvd hD c h
  · right
    push Not at h
    obtain ⟨j, u, hu⟩ := h
    have hj : dim j ≤ D := (Finset.single_le_sum (f := dim)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hD
    have hl := (Nat.div_le_self (dim j ^ 2) (p j)).trans (Nat.pow_le_pow_left hj 2)
    obtain ⟨S, hS⟩ := exists_cutRank_ge_sector_pow hp C hne hD j u (hdvd j) (hc j)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _).trans hn)
    have hpos := finrank_projRange_pos ((C j).ne_zero u)
    rw [← funext he]
    refine ⟨S, le_trans ?_ hS⟩
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_left (by omega) _

private lemma strict_rank_of_large_sector {m : ℕ} [NeZero m]
    {A : MPSTensor d D} (C : PeriodicCyclicSpanData A m L₀)
    {u : ZMod m} (hu : 2 ≤ finrank ℂ (projRange (C.Q u))) (k : ℕ) :
    D < finrank ℂ (cyclicBoundarySpace C.Q k) := by
  rw [finrank_cyclicBoundarySpace C.proj C.ortho C.sum_eq_one]
  refine lt_of_eq_of_lt (sum_finrank_projRange_eq C.proj C.sum_eq_one).symm
    (Finset.sum_lt_sum (fun _ _ ↦ Nat.le_mul_of_pos_right _ (finrank_projRange_pos
      (C.ne_zero _))) ⟨u - k, Finset.mem_univ _, ?_⟩)
  rw [sub_add_cancel]
  exact lt_mul_of_one_lt_right (finrank_projRange_pos (C.ne_zero _)) hu

/-- A long exact ring with minimum periodic bond \(D\) and all Schmidt ranks at
most \(K \ge D\) has ordinary tensor rank at most \(D\). Since the middle cut has
rank at least \(D\), this bound on the number of product terms is attained. -/
theorem IsBondMinimalAt.hasTensorRankLE_of_all_cuts {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N)
    (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hn : rankRigidityLength D K ≤ N) : HasTensorRankLE (mpv T (N := N)) D := by
  classical
  obtain ⟨b, dim, p, B, c, hp, hdvd, hc, hne, hD, he⟩ := hT.exists_active_periodic_blocks hN
  let : ∀ j, NeZero (p j) := fun j ↦ ⟨(hp j).period_pos.ne'⟩
  have hex := fun j ↦ exists_cyclic_wordSpan_eq_of_isPeriodic (B j) (hp j) (le_refl (dim j))
  let C := fun j ↦ Classical.choice (hex j).2
  rw [← funext he] at hcuts ⊢
  refine product_sum hp C hdvd hD.le c fun j u ↦ ?_
  let r := finrank ℂ (projRange ((C j).Q u))
  have hpos : 0 < r := finrank_projRange_pos ((C j).ne_zero u)
  by_contra hne1
  have hr : 2 ≤ r := by change r ≠ 1 at hne1; omega
  -- One saturated cut bounds all small-sector costs simultaneously.
  let L := periodicWordSpanBound D
  have hfit : 2 * L ≤ N := (le_max_left _ _).trans hn
  have hbound : ∑ i, finrank ℂ (cyclicBoundarySpace (C i).Q L) ≤ K := by
    rw [← cutRank_eq_sum_finrank_cyclicBoundarySpace hp C hne hD.le hdvd hc (by omega)
      le_rfl (show L ≤ N - L by omega)]
    exact hcuts _
  have hlt : D < K := by
    refine lt_of_lt_of_le ?_ hbound
    exact lt_of_eq_of_lt hD.symm (Finset.sum_lt_sum
      (fun i _ ↦ (C i).bond_le_finrank_cyclicBoundarySpace _)
      ⟨j, Finset.mem_univ _, strict_rank_of_large_sector (C j) hr _⟩)
  obtain ⟨v, hv, hmin, hv'⟩ := (C j).exists_small_sector
  have hs := hv.trans ((Finset.single_le_sum (f := dim)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hD.le)
  have hk := (hv' L).trans ((Finset.single_le_sum (f := fun i ↦
    finrank ℂ (cyclicBoundarySpace (C i).Q L)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans hbound)
  obtain ⟨q, hq, hlen⟩ := exists_alternating_length hr (finrank_projRange_pos ((C j).ne_zero v))
    (hmin u) (hp j).period_pos hs hk hlt
  obtain ⟨S, hS⟩ := exists_cutRank_ge_sector_pow_via hp C hne hD.le j u v (hdvd j)
    (hc j) (hlen.trans hn)
  exact hq.not_ge (hS.trans (hcuts S))

/-- On the small-bond side, the minimum periodic bond, the middle Schmidt
rank and the ordinary tensor rank coincide. -/
theorem IsBondMinimalAt.ranks_eq_of_all_cuts {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N)
    (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hn : rankRigidityLength D K ≤ N) :
    cutRank (interval N 0 (N / 2)) (mpv T (N := N)) = D ∧
      ∀ r, HasTensorRankLE (mpv T (N := N)) r ↔ D ≤ r := by
  have h := hT.hasTensorRankLE_of_all_cuts hN hcuts hn
  have hl : 2 * periodicWordSpanBound D ≤ N := (le_max_left _ _).trans hn
  have hm := (hT.le_cutRank_or_length_lt hN).resolve_right hl.not_gt
  refine ⟨le_antisymm (h.cutRank_le _) hm, fun r ↦ ⟨fun hr ↦ hm.trans (hr.cutRank_le _), ?_⟩⟩
  intro hr
  obtain ⟨I, inst, c, v, hI, he⟩ := h
  exact ⟨I, inst, c, v, hI.trans hr, he⟩

/-- A short product decomposition on a sufficiently long cyclic ring determines
both the minimum homogeneous periodic bond and the middle Schmidt rank. -/
theorem HasTensorRankLE.exists_minimal_periodic_eq {ψ : (Fin N → Fin d) → ℂ}
    (hr : HasTensorRankLE ψ K) (hN : 0 < N)
    (hti : ∀ s σ, ψ (OBCChainTensor.cyclicTranslateConfig s σ) = ψ σ)
    (hn : 2 * periodicWordSpanBound K ≤ N) :
    ∃ D ≤ K, ∃ T : MPSTensor d D, IsBondMinimalAt T N ∧
      (∀ σ, mpv T σ = ψ σ) ∧ cutRank (interval N 0 (N / 2)) ψ = D ∧
      ∀ r, HasTensorRankLE ψ r ↔ D ≤ r := by
  have := pred_sq_lt_periodicWordSpanBound K
  obtain ⟨E, hE, A, hA⟩ := hr.exists_mpv_eq hti (by omega)
  obtain ⟨D, T, hd, hT, he⟩ := exists_bondMinimalAt A N
  have hDK := hd.trans hE
  have heq (σ) : mpv T σ = ψ σ := (he σ).trans (hA σ)
  refine ⟨D, hDK, T, hT, heq, ?_⟩
  rw [← funext heq] at hr ⊢
  exact hT.ranks_eq_of_all_cuts hN hr.cutRank_le ((rankRigidityLength_le hDK).trans hn)

/-- **Finite obstruction at every length.** If every bipartition has
Schmidt rank at most \(K\) but more than \(K\) product states are needed,
the ring must be shorter than the rigidity threshold. There is no lower
bound on \(N\) in terms of \(K\). -/
theorem length_lt_rankRigidityLength_of_not_tensorRankLE (T : MPSTensor d D)
    (hN : 0 < N) (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hrank : ¬ HasTensorRankLE (mpv T (N := N)) K) :
    N < rankRigidityLength D K := by
  by_contra! hl
  obtain ⟨E, A, hE, hA, he⟩ := exists_bondMinimalAt T N
  rw [← funext he] at hcuts hrank
  have hfit := (rankRigidityLength_mono hE K).trans hl
  have hm := (hA.ranks_eq_of_all_cuts hN hcuts hfit).2 K
  have hmid := (hA.le_cutRank_or_length_lt hN).resolve_right
    (not_lt_of_ge ((le_max_left _ _).trans hfit))
  exact hrank (hm.mpr (hmid.trans (hcuts _)))

/-- **Square-root obstruction for exact MPS under permutations.** Beyond
twice the uniform threshold for the rank ceiling \(K\), the minimum
homogeneous periodic bond strictly exceeds \(\sqrt{N/2}\). -/
theorem length_lt_twice_wordSpanBound_of_not_tensorRankLE (T : MPSTensor d D)
    (hN : 0 < N) (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hrank : ¬ HasTensorRankLE (mpv T (N := N)) K)
    (hn : 2 * periodicWordSpanBound K ≤ N) :
    N < 2 * periodicWordSpanBound D := by
  have h := length_lt_rankRigidityLength_of_not_tensorRankLE T hN hcuts hrank
  unfold rankRigidityLength at h
  omega

open Filter in
/-- A bounded family of exact Schmidt ranks with tensor rank eventually
above that ceiling forces periodic bond \(\Omega(\sqrt N)\). Both the
letters and the physical dimension may vary with the length. -/
theorem eventually_length_lt_twice_wordSpanBound {d D : ℕ → ℕ}
    (T : ∀ N, MPSTensor (d N) (D N))
    (hcuts : ∀ᶠ N in atTop, ∀ S : Finset (Fin N), cutRank S (mpv (T N) (N := N)) ≤ K)
    (hrank : ∀ᶠ N in atTop, ¬ HasTensorRankLE (mpv (T N) (N := N)) K) :
    ∀ᶠ N in atTop, N < 2 * periodicWordSpanBound (D N) := by
  filter_upwards [hcuts, hrank, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * periodicWordSpanBound K)] with N hc hr hN hn
  exact length_lt_twice_wordSpanBound_of_not_tensorRankLE (T N) hN hc hr hn

end MPSTensor
