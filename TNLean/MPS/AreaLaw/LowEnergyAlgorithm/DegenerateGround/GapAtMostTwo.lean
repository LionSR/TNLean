/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Sites.SupportedDecomposition
public import QICLean.Analysis.Order.WeylMonotonicity

/-!
# The gap of a nearest-neighbour chain is at most two

Let `H = ∑ i, h i` be a nearest-neighbour chain with `0 ≤ h i ≤ 1`, let `μ` be its least
spectral value, and let the remaining spectrum lie in `[μ + γ, ∞)` and be nonempty. Then
`γ ≤ 2`, whatever the dimension of the ground space and without frustration-freeness.

Remove the bond `m`. What remains is `A m + B m`, with `A m` the sum of the bonds before `m`
and `B m` the sum of the bonds after `m`. These act on complementary sets of sites, so
`t m = max (spec (A m)) + min (spec (B m))` is a spectral value of `H - h m`. Two facts
determine the sequence `t`:

* Since `H - 1 ≤ H - h m ≤ H`, Weyl monotonicity puts the spectrum of `H - h m`
  outside the open interval from `μ` to `μ + γ - 1`.
* Passing from `m` to `m + 1` adds one bond to `A` and removes one from `B`, so
  `t (m + 1) ≤ t m + 1`.

If `γ > 2`, steps of at most one cannot cross an interval of length `γ - 1`. The sequence starts
at `t 0 = min (spec (H - h 0)) ≤ μ`, so it stays at most `μ`; but it ends at the largest spectral
value of `H`, which exceeds `μ`.

The bound is attained by the frustration-free chain of three two-level systems whose two bonds
both act as `|1⟩⟨1|` on the middle site.

## Main results

* `TNLean.MPS.AreaLaw.add_mem_spectrum_of_disjoint_supports`: spectral values of two operators on
  disjoint sets of sites add.
* `TNLean.MPS.AreaLaw.ALVV.gap_le_two`: the gap is at most two.
* `TNLean.MPS.AreaLaw.ALVV.exists_frustrationFree_bondInteraction_gap_two`: the bound is sharp.

## References

* I. Arad, Z. Landau, U. Vazirani and T. Vidick, arXiv:1602.08828v2, Assumption (DG),
  lines 275–279, and the normalization `0 ≤ h_i ≤ 1`, lines 267 and 806. The source states no
  bound on `γ`.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace TNLean.MPS.AreaLaw

section Spectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real number is a spectral value of a Hermitian matrix exactly when it has a nonzero
eigenvector. -/
private theorem mem_spectrum_real_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    t ∈ spectrum ℝ A ↔ ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = (t : ℂ) • v := by
  constructor
  · intro ht
    obtain ⟨k, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ ht
    refine ⟨WithLp.ofLp (hA.eigenvectorBasis k), fun h ↦ ?_, by
      simpa using hA.mulVec_eigenvectorBasis k⟩
    exact hA.eigenvectorBasis.orthonormal.ne_zero k ((WithLp.ofLp_injective 2) h)
  · rintro ⟨v, hv, hAv⟩
    have hev : Module.End.HasEigenvalue (toEuclideanLin A) (t : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 v)
        ⟨Module.End.mem_eigenspace_iff.mpr ((WithLp.ofLp_injective 2) hAv),
          fun h ↦ hv (congrArg WithLp.ofLp h)⟩
    obtain ⟨k, hk⟩ := hA.hasEigenvalue_toEuclideanLin_iff.mp hev
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact ⟨k, (Complex.ofReal_inj.mp hk).symm⟩

private theorem exists_mem_spectrum_le [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ a ∈ spectrum ℝ A, A ≤ algebraMap ℝ _ a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  refine ⟨hA.eigenvalues k, hA.eigenvalues_mem_spectrum_real k,
    (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mpr fun x hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
  exact hk j (Finset.mem_univ j)

private theorem exists_mem_spectrum_ge [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ a ∈ spectrum ℝ A, algebraMap ℝ _ a ≤ A := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  refine ⟨hA.eigenvalues k, hA.eigenvalues_mem_spectrum_real k,
    (algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mpr fun x hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
  exact hk j (Finset.mem_univ j)

/-- If `H - 1 ≤ Z ≤ H` and the spectrum of `H` misses the open interval from `μ` to `μ + γ`, then
the spectrum of `Z` misses the open interval from `μ` to `μ + γ - 1`. -/
private theorem le_or_le_of_mem_spectrum_of_le {H Z : Matrix n n ℂ} (hH : H.IsHermitian)
    (hZ : Z.IsHermitian) (hZH : Z ≤ H) (hHZ : H ≤ Z + 1) {mu gamma : ℝ}
    (hgap : ∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) {t : ℝ} (ht : t ∈ spectrum ℝ Z) :
    t ≤ mu ∨ mu + gamma - 1 ≤ t := by
  obtain ⟨k, rfl⟩ := hZ.spectrum_real_eq_range_eigenvalues ▸ ht
  have hlow := hZ.eigenvalues_mono hH hZH k
  have hup : hH.eigenvalues k ≤ hZ.eigenvalues k + 1 := by
    have h := hH.eigenvalues₀_mono
      (hZ.add ((IsSelfAdjoint.all (1 : ℝ)).algebraMap (Matrix n n ℂ)).isHermitian)
      (by rwa [map_one]) ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm k)
    rwa [hZ.eigenvalues₀_add_algebraMap] at h
  rcases hgap _ (hH.eigenvalues_mem_spectrum_real k) with h | h
  · exact Or.inl (h ▸ hlow)
  · exact Or.inr (by linarith)

end Spectrum

section DisjointSupports

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- **Spectral values of operators on disjoint sets of sites add.** If `A` is supported inside a
set of sites `S` and `B` outside it, and both are Hermitian, then the sum of a spectral value of
`A` and one of `B` is a spectral value of `A + B`: the product of an eigenvector of `A` on `S` and
an eigenvector of `B` on the complement is an eigenvector of the sum. -/
theorem add_mem_spectrum_of_disjoint_supports {S : Finset V}
    {A B : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAS : A ∈ ManyBody.supportedOperators (fun _ : V ↦ Fin q) S)
    (hBS : B ∈ ManyBody.supportedOperators (fun _ : V ↦ Fin q) Sᶜ)
    {a b : ℝ} (ha : a ∈ spectrum ℝ A) (hb : b ∈ spectrum ℝ B) :
    a + b ∈ spectrum ℝ (A + B) := by
  obtain ⟨v, hv, hAv⟩ := (mem_spectrum_real_iff hA a).mp ha
  obtain ⟨w, hw, hBw⟩ := (mem_spectrum_real_iff hB b).mp hb
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hv
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hw
  let e := ManyBody.cutEquiv (fun _ : V ↦ Fin q) S
  -- Read both eigenvector equations along a slice of the cut.
  have hAslice (x x' : {v // v ∈ S} → Fin q) (y y' : {v // v ∉ S} → Fin q) :
      A (e.symm (x, y)) (e.symm (x', y')) =
        A (e.symm (x, (e σ).2)) (e.symm (x', (e σ).2)) * (1 : Matrix _ _ ℂ) y y' :=
    congrFun (congrFun (ManyBody.IsSupportedOn.cutOperator_eq_kronecker_one (n := fun _ : V ↦ q)
      hAS subset_rfl (e σ).2) (x, y)) (x', y')
  have hBslice (x x' : {v // v ∈ S} → Fin q) (y y' : {v // v ∉ S} → Fin q) :
      B (e.symm (x, y)) (e.symm (x', y')) =
        (1 : Matrix _ _ ℂ) x x' * B (e.symm ((e τ).1, y)) (e.symm ((e τ).1, y')) :=
    congrFun (congrFun (ManyBody.IsSupportedOn.cutOperator_eq_one_kronecker (n := fun _ : V ↦ q)
      hBS (Finset.disjoint_left.mpr fun _ h h' ↦ Finset.mem_compl.mp h h') (e τ).1) (x, y)) (x', y')
  have hAe (x : {v // v ∈ S} → Fin q) :
      ∑ x', A (e.symm (x, (e σ).2)) (e.symm (x', (e σ).2)) * v (e.symm (x', (e σ).2)) =
        a * v (e.symm (x, (e σ).2)) := by
    have h := congrFun hAv (e.symm (x, (e σ).2))
    rw [mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type] at h
    rw [← smul_eq_mul (a := (a : ℂ)), ← Pi.smul_apply, ← h]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_eq_single (e σ).2 (fun y _ hy ↦ by
      rw [hAslice, one_apply_ne hy.symm, mul_zero, zero_mul]) (by simp)]
  have hBe (y : {v // v ∉ S} → Fin q) :
      ∑ y', B (e.symm ((e τ).1, y)) (e.symm ((e τ).1, y')) * w (e.symm ((e τ).1, y')) =
        b * w (e.symm ((e τ).1, y)) := by
    have h := congrFun hBw (e.symm ((e τ).1, y))
    rw [mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type_right] at h
    rw [← smul_eq_mul (a := (b : ℂ)), ← Pi.smul_apply, ← h]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.sum_eq_single (e τ).1 (fun x _ hx ↦ by
      rw [hBslice, one_apply_ne hx.symm, zero_mul, zero_mul]) (by simp)]
  refine (mem_spectrum_real_iff (hA.add hB) _).mpr
    ⟨fun ρ ↦ v (e.symm ((e ρ).1, (e σ).2)) * w (e.symm ((e τ).1, (e ρ).2)), ?_, ?_⟩
  · refine Function.ne_iff.mpr ⟨e.symm ((e σ).1, (e τ).2), ?_⟩
    simpa using ⟨hσ, hτ⟩
  · funext ρ
    obtain ⟨⟨x, y⟩, rfl⟩ := e.symm.surjective ρ
    rw [add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, add_mul]
    congr 1
    · rw [mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      rw [← mul_assoc, ← hAe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.sum_eq_single y (fun y' _ hy ↦ by
        rw [hAslice, one_apply_ne hy.symm, mul_zero, zero_mul]) (by simp),
        hAslice, one_apply_eq, mul_one, mul_assoc]
    · rw [mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type_right]
      simp only [Equiv.apply_symm_apply]
      rw [mul_left_comm, ← hBe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [Finset.sum_eq_single x (fun x' _ hx ↦ by
        rw [hBslice, one_apply_ne hx.symm, zero_mul, zero_mul]) (by simp),
        hBslice, one_apply_eq, one_mul, mul_left_comm]

end DisjointSupports

end TNLean.MPS.AreaLaw

namespace TNLean.MPS.AreaLaw.ALVV

open ManyBody (interval)

/-- **The gap of a nearest-neighbour chain is at most two.** Let `0 ≤ h_i ≤ 1` be the terms of a
nearest-neighbour chain whose Hamiltonian has a spectral value `mu`, a larger one, and no spectral
value other than `mu` below `mu + gamma`. Then `gamma ≤ 2`. Neither the ground-space dimension nor
frustration-freeness enters. The normalization and the gap are those of ALVV,
arXiv:1602.08828v2, lines 267, 806 and Assumption (DG), lines 275–279. -/
theorem gap_le_two {L q : ℕ} (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) {mu nu gamma : ℝ}
    (hmu : mu ∈ spectrum ℝ Φ.hamiltonian) (hnu : nu ∈ spectrum ℝ Φ.hamiltonian) (hmunu : mu < nu)
    (hgap : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = mu ∨ mu + gamma ≤ z) :
    gamma ≤ 2 := by
  by_contra! hγ
  have hherm (s : Finset (Fin (L - 1))) : (Φ.partialHamiltonian s).IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hH : Φ.hamiltonian.IsHermitian := hherm Finset.univ
  obtain ⟨k₀, -⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hmu
  have : Nonempty (Fin L → Fin q) := ⟨k₀⟩
  -- The bonds before and after `m`.
  let l (m : ℕ) : Finset (Fin (L - 1)) := Finset.univ.filter fun i ↦ i.val < m
  let r (m : ℕ) : Finset (Fin (L - 1)) := Finset.univ.filter fun i ↦ m < i.val
  let A (m : ℕ) := Φ.partialHamiltonian (l m)
  let B (m : ℕ) := Φ.partialHamiltonian (r m)
  have hmono {s t : Finset (Fin (L - 1))} (hst : s ⊆ t) :
      Φ.partialHamiltonian s ≤ Φ.partialHamiltonian t :=
    Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ h0 i
  -- Adding at most one bond raises a partial Hamiltonian by at most one.
  have hone {s t : Finset (Fin (L - 1))} {m : ℕ} (hst : s ⊆ t)
      (hts : ∀ i ∈ t, i ∉ s → i.val = m) :
      Φ.partialHamiltonian t ≤ Φ.partialHamiltonian s + 1 := by
    have hcard : (t \ s).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
      rw [Finset.mem_sdiff] at hi hj
      exact Fin.ext ((hts i hi.1 hi.2).trans (hts j hj.1 hj.2).symm)
    have hsum : ∑ i ∈ t \ s, Φ.term i ≤ 1 := by
      rcases (t \ s).eq_empty_or_nonempty with h | ⟨i, hi⟩
      · rw [h, Finset.sum_empty]
        exact zero_le_one
      · rw [Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi, fun j hj ↦ Finset.card_le_one.mp hcard j hj i hi⟩, Finset.sum_singleton]
        exact h1 i
    calc Φ.partialHamiltonian t = Φ.partialHamiltonian s + ∑ i ∈ t \ s, Φ.term i := by
          rw [add_comm]; exact (Finset.sum_sdiff hst).symm
      _ ≤ _ := add_le_add le_rfl hsum
  -- The chain without bond `m` splits into the two sides.
  have hAB (m : ℕ) : A m + B m = Φ.partialHamiltonian (l m ∪ r m) := by
    refine (Finset.sum_union (Finset.disjoint_left.mpr fun i hi hj ↦ ?_)).symm
    simp only [l, r, Finset.mem_filter] at hi hj
    omega
  have hdich {m : ℕ} {a b : ℝ} (ha : a ∈ spectrum ℝ (A m)) (hb : b ∈ spectrum ℝ (B m)) :
      a + b ≤ mu ∨ mu + gamma - 1 ≤ a + b := by
    have hmem := add_mem_spectrum_of_disjoint_supports (S := interval L 0 (m + 1))
      (hherm (l m)) (hherm (r m))
      (Subalgebra.sum_mem _ fun i hi ↦ ManyBody.supportedOperators_mono (fun v hv ↦ by
        simp only [l, Finset.mem_filter] at hi
        rw [ManyBody.mem_interval] at hv ⊢
        omega) (Φ.mem i))
      (Subalgebra.sum_mem _ fun i hi ↦ ManyBody.supportedOperators_mono (fun v hv ↦ by
        simp only [r, Finset.mem_filter] at hi
        rw [Finset.mem_compl, ManyBody.mem_interval]
        rw [ManyBody.mem_interval] at hv
        omega) (Φ.mem i)) ha hb
    refine le_or_le_of_mem_spectrum_of_le hH ((hherm _).add (hherm _)) ?_ ?_ hgap hmem
    · exact (hAB m).trans_le (hmono (Finset.subset_univ _))
    · refine (hone (m := m) (Finset.subset_univ _) fun i _ hi ↦ ?_).trans_eq
        (congrArg (· + 1) (hAB m).symm)
      simp only [l, r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
  -- The largest value on the left plus the least value on the right never exceeds `mu`.
  have hclaim (m : ℕ) : ∃ a ∈ spectrum ℝ (A m), ∃ b ∈ spectrum ℝ (B m),
      A m ≤ algebraMap ℝ _ a ∧ a + b ≤ mu := by
    induction m with
    | zero =>
      have hA0 : A 0 = 0 := by simp [A, l, ManyBody.Interaction.partialHamiltonian]
      obtain ⟨b, hb, hbB⟩ := exists_mem_spectrum_ge (hherm (r 0))
      refine ⟨0, by rw [hA0]; simp, b, hb, by rw [hA0]; simp, ?_⟩
      rw [zero_add]
      exact (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp
        (hbB.trans (hmono (Finset.subset_univ _))) mu hmu
    | succ m ih =>
      obtain ⟨a, -, b, hb, haA, hab⟩ := ih
      obtain ⟨a', ha', haA'⟩ := exists_mem_spectrum_le (hherm (l (m + 1)))
      obtain ⟨b', hb', hbB'⟩ := exists_mem_spectrum_ge (hherm (r (m + 1)))
      have hb'b : b' ≤ b := (algebraMap_le_iff_le_spectrum (hherm (r m)).isSelfAdjoint).mp
        (hbB'.trans (hmono fun i hi ↦ by
          simp only [r, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)) b hb
      have ha'a : a' ≤ a + 1 := by
        refine (le_algebraMap_iff_spectrum_le (hherm (l (m + 1))).isSelfAdjoint).mp ?_ a' ha'
        rw [map_add, map_one]
        refine (hone (s := l m) (m := m) (fun i hi ↦ ?_) fun i hi hi' ↦ ?_).trans
          (add_le_add haA le_rfl)
        all_goals
          simp only [l, Finset.mem_filter, Finset.mem_univ, true_and] at *
          omega
      refine ⟨a', ha', b', hb', haA', ?_⟩
      rcases hdich ha' hb' with h | h
      · exact h
      · linarith
  obtain ⟨a, -, b, hb, haA, hab⟩ := hclaim (L - 1)
  have hB : B (L - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [r, Finset.mem_filter] at hi
    omega
  have hAH : A (L - 1) = Φ.hamiltonian :=
    Finset.sum_congr (Finset.filter_true_of_mem fun i _ ↦ i.isLt) fun _ _ ↦ rfl
  have hb0 : b = 0 := by rw [hB] at hb; simpa using hb
  rw [hAH] at haA
  have := (le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp haA nu hnu
  linarith

/-- For a positive-semidefinite nearest-neighbour interaction, `0 ∈ spectrum ℝ H`
implies frustration freeness. -/
theorem isFrustrationFree_of_zero_mem_spectrum {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (hzero : (0 : ℝ) ∈ spectrum ℝ Φ.hamiltonian) :
    Φ.IsFrustrationFree := by
  have hpos : ∀ i, (Φ.term i).PosSemidef := fun i ↦ Matrix.nonneg_iff_posSemidef.mp (h0 i)
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  obtain ⟨k, hk⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hzero
  have hmem : hH.eigenvectorBasis k ∈ Φ.zeroSpace := by
    rw [Φ.zeroSpace_eq_groundSpace hpos]
    exact ManyBody.eigenvectorBasis_mem_groundSpace hH hk
  refine Φ.isFrustrationFree_of_zeroSpace_ne_bot hpos ?_
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hH.eigenvectorBasis.orthonormal.ne_zero k hmem

/-- **Sharpness of `γ ≤ 2`.** On three qubits, taking both nearest-neighbour
terms to be `I ⊗ |1⟩⟨1| ⊗ I` gives a frustration-free positive-contraction
chain with spectrum `{0, 2}`, four-dimensional ground space, and exact gap `2`.
Documented in `docs/paper-gaps/alvv16_approximation_parameters.tex`. -/
theorem exists_frustrationFree_bondInteraction_gap_two :
    ∃ Φ : ManyBody.BondInteraction 3 2,
      (∀ i, 0 ≤ Φ.term i) ∧ (∀ i, Φ.term i ≤ 1) ∧ Φ.IsFrustrationFree ∧
      let H : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := Φ.hamiltonian
      (0 : ℝ) ∈ spectrum ℝ H ∧ (2 : ℝ) ∈ spectrum ℝ H ∧
      (∀ z ∈ spectrum ℝ H, z = 0 ∨ 0 + 2 ≤ z) ∧
      Module.finrank ℂ (ManyBody.groundSpace H 0) = 4 := by
  classical
  let d : (Fin 3 → Fin 2) → ℂ := fun σ ↦ if σ 1 = 1 then 1 else 0
  let Φ : ManyBody.BondInteraction 3 2 :=
    { term := fun _ ↦ diagonal d
      mem := fun i ↦ ManyBody.diagonal_mem_supportedOperators fun σ τ h ↦ by
        have h1 : (1 : Fin 3) ∈ interval 3 i.val (i.val + 2) := by
          rw [ManyBody.mem_interval]
          fin_cases i <;> simp
        simp only [d, h 1 h1] }
  have h0 (i) : 0 ≤ Φ.term i := by
    rw [nonneg_iff_posSemidef]
    refine PosSemidef.diagonal fun σ ↦ ?_
    simp only [d]
    split_ifs <;> simp
  have h1 (i) : Φ.term i ≤ 1 := by
    rw [le_iff, ← diagonal_one]
    change (diagonal _ - diagonal d).PosSemidef
    rw [diagonal_sub]
    refine PosSemidef.diagonal fun σ ↦ ?_
    simp only [d]
    split_ifs <;> simp
  have hH : Φ.hamiltonian = diagonal fun σ ↦ if σ 1 = 1 then (2 : ℂ) else 0 := by
    change ∑ _i : Fin 2, diagonal d = _
    rw [Fin.sum_univ_two, diagonal_add]
    congr 1
    funext σ
    simp only [d]
    split_ifs <;> norm_num
  have hspec (z : ℝ) : z ∈ spectrum ℝ Φ.hamiltonian ↔ z = 0 ∨ z = 2 := by
    rw [← spectrum.algebraMap_mem_iff ℂ, hH, spectrum_diagonal, Set.mem_range,
      Complex.coe_algebraMap]
    constructor
    · rintro ⟨σ, hσ⟩
      split_ifs at hσ
      · exact Or.inr (by exact_mod_cast hσ.symm)
      · exact Or.inl (by exact_mod_cast hσ.symm)
    · rintro (rfl | rfl)
      · exact ⟨fun _ ↦ 0, by simp⟩
      · exact ⟨fun _ ↦ 1, by simp⟩
  have hzero : (0 : ℝ) ∈ spectrum ℝ Φ.hamiltonian := (hspec 0).mpr (Or.inl rfl)
  refine ⟨Φ, h0, h1, isFrustrationFree_of_zero_mem_spectrum Φ h0 hzero, hzero,
    (hspec 2).mpr (Or.inr rfl), fun z hz ↦ ((hspec z).mp hz).imp_right fun h ↦ by linarith, ?_⟩
  -- The ground space is the kernel, of dimension `8 - 4`.
  have hker : ManyBody.groundSpace Φ.hamiltonian 0 =
      LinearMap.ker (toEuclideanLin Φ.hamiltonian) := by
    ext v
    rw [ManyBody.mem_groundSpace_iff, LinearMap.mem_ker]
    simp
  have hrank := (toEuclideanLin Φ.hamiltonian).finrank_range_add_finrank_ker
  have hr : Module.finrank ℂ (LinearMap.range (toEuclideanLin Φ.hamiltonian)) = 4 := by
    rw [toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin, hH, rank_diagonal]
    simp only [ne_eq, ite_eq_right_iff, OfNat.ofNat_ne_zero, imp_false, not_not]
    decide
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3 → Fin 2)) = 8 := by simp
  rw [hker]
  exact Nat.add_left_cancel (hr ▸ hrank.trans hdim)

end TNLean.MPS.AreaLaw.ALVV
