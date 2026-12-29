/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.AlternatingCut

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

/-- Ordinary tensor rank at most \(K\), expressed as an exact sum of product states.
No relation between the local factors at different sites is required. -/
def HasTensorRankLE (ψ : (Fin N → Fin d) → ℂ) (K : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (v : I → Fin N → Fin d → ℂ),
    Fintype.card I ≤ K ∧ ∀ σ, ψ σ = ∑ i, c i * ∏ t, v i t (σ t)

/-- The tensor rank bounds every physical Schmidt rank. -/
theorem HasTensorRankLE.cutRank_le {ψ : (Fin N → Fin d) → ℂ} (h : HasTensorRankLE ψ K)
    (S : Finset (Fin N)) : cutRank S ψ ≤ K := by
  classical
  obtain ⟨I, _, c, v, hI, he⟩ := h
  let L : Matrix (RegionConfig (fun _ : Fin N ↦ Fin d) S) I ℂ :=
    Matrix.of fun σ i ↦ c i * ∏ t : {t // t ∈ S}, v i t (σ t)
  let R : Matrix I (ComplConfig (fun _ : Fin N ↦ Fin d) S) ℂ :=
    Matrix.of fun i τ ↦ ∏ t : {t // t ∉ S}, v i t (τ t)
  have hM : cutMatrix S ψ = L * R := by
    ext σ τ
    rw [cutMatrix_apply, he, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t ↦ t ∈ S)]
    have hL (t : {t // t ∈ S}) : (cutEquiv _ S).symm (σ, τ) t = σ t :=
      cutEquiv_symm_apply_mem σ τ t.property
    have hR (t : {t // t ∉ S}) : (cutEquiv _ S).symm (σ, τ) t = τ t :=
      cutEquiv_symm_apply_not_mem σ τ t.property
    simp only [L, R, Matrix.of_apply, mul_assoc, hL, hR]
    rw [Subsingleton.elim (Subtype.fintype fun t ↦ t ∈ S) (Finset.Subtype.fintype S)]
  rw [cutRank, hM]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans hI)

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
    (hN : 0 < N) (hn : 2 * q * (6 * D ^ 2 + D) + 6 * D ^ 2 ≤ N) :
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
    obtain ⟨S, hS⟩ := exists_cutRank_ge_sector_pow hp C hne hD j u (hdvd j) (hc j) hn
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

/-- Pick enough pairs of short blocks for the virtual dimension to exceed \(K\).
Their combined length is at most \(6mK\). -/
private lemma exists_short_pairs {r : ℕ} (hr : 2 ≤ r) (hk : r ^ 2 ≤ K) :
    ∃ q, K < r ^ (2 * q) ∧ 2 * q * (r ^ 2 + 2 * r - 3) ≤ 6 * K := by
  let q := K / r ^ 2 + 1
  have hsq : 1 < r ^ 2 := by nlinarith
  refine ⟨q, ?_, ?_⟩
  · rw [pow_mul]
    refine lt_of_lt_of_le (Nat.lt_mul_div_succ K (show 0 < r ^ 2 by omega)) ?_
    dsimp only [q]
    rw [pow_succ' (r ^ 2) (K / r ^ 2)]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_self hsq)
  · have h1 : q * r ^ 2 ≤ 2 * K := by
      dsimp only [q]
      rw [Nat.add_mul, one_mul]
      exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hk).trans (by omega)
    have h2 : 2 * (r ^ 2 + 2 * r - 3) ≤ 3 * r ^ 2 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      have : 4 * (2 + s) ≤ (2 + s) ^ 2 + 6 := by nlinarith
      omega
    calc
      _ = q * (2 * (r ^ 2 + 2 * r - 3)) := by ring
      _ ≤ q * (3 * r ^ 2) := Nat.mul_le_mul_left _ h2
      _ ≤ 6 * K := by nlinarith

/-- A long exact ring with minimum periodic bond \(D\) and all Schmidt ranks at
most \(K \ge D\) has ordinary tensor rank at most \(D\). Since the middle cut has
rank at least \(D\), this bound on the number of product terms is attained. -/
theorem IsBondMinimalAt.hasTensorRankLE_of_all_cuts {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N) (hDK : D ≤ K)
    (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hn : 6 * D ^ 2 + 6 * D * K ≤ N) : HasTensorRankLE (mpv T (N := N)) D := by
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
  have hbound (k : ℕ) (hl : 6 * D ^ 2 ≤ k) (hr : k + 6 * D ^ 2 ≤ N) :
      ∑ i, finrank ℂ (cyclicBoundarySpace (C i).Q k) ≤ K := by
    rw [← cutRank_eq_sum_finrank_cyclicBoundarySpace hp C hne hD.le hdvd hc (by omega)
      hl (by omega)]
    exact hcuts _
  -- The excess dimension of this sector makes even the shortest saturated cut strict.
  have hlt : D < K := by
    have hmid := hbound (6 * D ^ 2) le_rfl (by nlinarith)
    refine lt_of_lt_of_le ?_ hmid
    exact lt_of_eq_of_lt hD.symm (Finset.sum_lt_sum
      (fun i _ ↦ (C i).bond_le_finrank_cyclicBoundarySpace _)
      ⟨j, Finset.mem_univ _, strict_rank_of_large_sector (C j) hr _⟩)
  -- A cut aligned to the chosen period sees the square of its sector dimension.
  have hm : p j ≤ D := (hex j).1.trans
    ((Finset.single_le_sum (f := dim) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hD.le)
  have hrK : r ^ 2 ≤ K := by
    let k := p j * (6 * D ^ 2 / p j + 1)
    have hk : 6 * D ^ 2 < k := Nat.lt_mul_div_succ _ (hp j).period_pos
    have hk' : k ≤ 6 * D ^ 2 + D := by
      dsimp only [k]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p j)]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hm
    have hl : k + 6 * D ^ 2 ≤ N := by nlinarith [Nat.mul_le_mul_left D hlt]
    refine le_trans ?_ (hbound k hk.le hl)
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦
      finrank ℂ (cyclicBoundarySpace (C i).Q k)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    rw [finrank_cyclicBoundarySpace (C j).proj (C j).ortho (C j).sum_eq_one]
    have h0 : (k : ZMod (p j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (f := fun v ↦ finrank ℂ (projRange ((C j).Q v)) *
        finrank ℂ (projRange ((C j).Q (v + k)))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
    rw [h0, add_zero, sq]
  -- Isolate the sector only once, then pay the short single-sector cost per pair.
  obtain ⟨q, hq, hlen⟩ := exists_short_pairs hr hrK
  let l := r ^ 2 + 2 * r - 3
  have hfit : 2 * q * (l * p j) + 6 * D ^ 2 ≤ N := by
    have hbudget := Nat.mul_le_mul hlen hm
    rw [← Nat.mul_assoc]
    exact (Nat.add_le_add_right hbudget _).trans (by nlinarith)
  obtain ⟨S, hS⟩ := exists_cutRank_ge_sector_pow_of_length hp C hne hD.le j u (hdvd j)
    (hc j) (dvd_mul_left _ _) (Or.inr ⟨l, rfl, le_rfl⟩) hfit
  exact hq.not_ge (hS.trans (hcuts S))

/-- On the small-bond side, the minimum periodic bond, the middle Schmidt
rank and the ordinary tensor rank coincide. -/
theorem IsBondMinimalAt.ranks_eq_of_all_cuts {T : MPSTensor d D}
    (hT : IsBondMinimalAt T N) (hN : 0 < N) (hDK : D ≤ K)
    (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hn : 6 * D ^ 2 + 6 * D * K ≤ N) :
    cutRank (interval N 0 (N / 2)) (mpv T (N := N)) = D ∧
      ∀ r, HasTensorRankLE (mpv T (N := N)) r ↔ D ≤ r := by
  have h := hT.hasTensorRankLE_of_all_cuts hN hDK hcuts hn
  have hl : 12 * D ^ 2 ≤ N := by nlinarith
  have hm := (hT.le_cutRank_or_length_lt hN).resolve_right hl.not_gt
  refine ⟨le_antisymm (h.cutRank_le _) hm, fun r ↦ ⟨fun hr ↦ hm.trans (hr.cutRank_le _), ?_⟩⟩
  intro hr
  obtain ⟨I, inst, c, v, hI, he⟩ := h
  exact ⟨I, inst, c, v, hI.trans hr, he⟩

/-- **Square-root obstruction for exact MPS under permutations.** Suppose every
bipartition has Schmidt rank at most \(K\), but more than \(K\) product states
are needed. At every length \(N\ge 12K^2\), every homogeneous periodic
representation has \(N < 12D^2\). -/
theorem length_lt_twelve_mul_sq_of_not_tensorRankLE (T : MPSTensor d D)
    (hN : 0 < N) (hcuts : ∀ S : Finset (Fin N), cutRank S (mpv T (N := N)) ≤ K)
    (hrank : ¬ HasTensorRankLE (mpv T (N := N)) K) (hn : 12 * K ^ 2 ≤ N) :
    N < 12 * D ^ 2 := by
  by_contra! hl
  obtain ⟨E, A, hE, hA, he⟩ := exists_bondMinimalAt T N
  rw [← funext he] at hcuts hrank
  have hEK : E ≤ K := by
    rcases hA.le_cutRank_or_length_lt hN with h | h
    · exact h.trans (hcuts _)
    · exact False.elim (h.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2)).trans hl))
  have hfit : 6 * E ^ 2 + 6 * E * K ≤ N := by nlinarith [Nat.pow_le_pow_left hEK 2]
  obtain ⟨I, inst, c, v, hcard, hh⟩ := hA.hasTensorRankLE_of_all_cuts hN hEK hcuts hfit
  exact hrank ⟨I, inst, c, v, hcard.trans hEK, hh⟩

open Filter in
/-- In particular, if the exact Schmidt ranks of a family are uniformly bounded by
\(K\) and its tensor ranks eventually exceed \(K\), every choice of periodic
descriptions has bond \(\Omega(\sqrt N)\). Both the letters and the physical
dimension may vary with the length. -/
theorem eventually_length_lt_twelve_mul_sq {d D : ℕ → ℕ}
    (T : ∀ N, MPSTensor (d N) (D N))
    (hcuts : ∀ᶠ N in atTop, ∀ S : Finset (Fin N), cutRank S (mpv (T N) (N := N)) ≤ K)
    (hrank : ∀ᶠ N in atTop, ¬ HasTensorRankLE (mpv (T N) (N := N)) K) :
    ∀ᶠ N in atTop, N < 12 * D N ^ 2 := by
  filter_upwards [hcuts, hrank, eventually_ge_atTop 1,
    eventually_ge_atTop (12 * K ^ 2)] with N hc hr hN hn
  exact length_lt_twelve_mul_sq_of_not_tensorRankLE (T N) hN hc hr hn

end MPSTensor
