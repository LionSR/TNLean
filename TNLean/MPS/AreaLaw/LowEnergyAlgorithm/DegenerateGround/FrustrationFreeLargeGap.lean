/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.LargeGapComparison

/-!
# Sharp frustration-free gap bound and rank-independent uncapped area law

For any frustration-free nearest-neighbour chain `H = ∑ i, h_i` with local
contraction terms `0 ≤ h_i ≤ 1` and a nontrivial spectral gap `γ` above the
ground energy `μ` (in the sense of Assumption (DG) of Arad, Landau, Vazirani
and Vidick, arXiv:1602.08828v2, lines 275–279), we prove the sharp,
rank-independent upper bound `γ ≤ 2`.

The proof considers, for each site `j`, the common ground space `S_j` of all
bonds not incident to `j`. Every single-site operator on `{j}` commutes with
those bonds and therefore maps the global ground space `G` into `S_j`. If
`S_j = G` held for every site `j`, then `G` would be invariant under all
single-site operators and, being nonzero, would equal the whole Hilbert space,
contradicting the existence of a second spectral value. Hence some site `j`
admits a nonzero vector `w ∈ S_j ∩ Gᗮ`. Only the at most two bonds touching
`j` contribute to `⟨w, (H - μ) w⟩`, each by at most `‖w‖²`, giving `γ ≤ 2`.
The three-qubit interaction `h_0 = h_1 = I ⊗ |1⟩⟨1| ⊗ I` shows that `2` is
sharp.

Consequently `max γ 1 ≤ 2`, which eliminates the rank-dependent factor
`1 + log r / log q` from `LargeGapComparison` and yields the uncapped
fixed-cut, global MPS, simultaneous designated-cut + global MPS, and regional
von Neumann entropy conclusions of Theorem 4.9 (`thm:al-dg`, source lines
1048–1099) for every frustration-free chain. Documented in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

open ManyBody (cutMatrix interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw.ALVV

section FrustrationFreeGapUpperBound

/-- A nonzero subspace of a chain Hilbert space that is invariant under every
single-site placed operator is the whole space. -/
theorem eq_top_of_invariant_singleSite_place {L q : ℕ}
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hGne : G ≠ ⊥)
    (hinv : ∀ (j : Fin L)
      (K : Matrix (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j})
        (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j}) ℂ)
      (v : EuclideanSpace ℂ (Fin L → Fin q)),
      v ∈ G → Matrix.toEuclideanLin (ManyBody.place {j} K) v ∈ G) :
    G = ⊤ := by
  classical
  obtain ⟨v, hvG, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGne
  have hcoord : ∃ σ : Fin L → Fin q, v σ ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    ext σ
    exact h σ
  obtain ⟨σ, hσ⟩ := hcoord
  have hfilter : ∀ k : ℕ, k ≤ L →
      WithLp.toLp 2 (fun τ : Fin L → Fin q ↦
        if ∀ i : Fin L, i.val < k → τ i = σ i then v τ else 0) ∈ G := by
    intro k hk
    induction k with
    | zero =>
      have heq : WithLp.toLp 2 (fun τ : Fin L → Fin q ↦
          if ∀ i : Fin L, i.val < 0 → τ i = σ i then v τ else 0) = v := by
        ext τ
        simp
      rw [heq]
      exact hvG
    | succ k ih =>
      have hkL : k < L := Nat.lt_of_succ_le hk
      let j : Fin L := ⟨k, hkL⟩
      let d : ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j} → ℂ :=
        fun a ↦ if a ⟨j, Finset.mem_singleton_self j⟩ = σ j then 1 else 0
      have hstep := hinv j (Matrix.diagonal d) _ (ih (Nat.le_of_succ_le hk))
      convert hstep using 1
      ext τ
      have hmul := ManyBody.place_diagonal_mulVec (X := fun _ : Fin L ↦ Fin q) (D := {j}) d
        (fun ρ ↦ if ∀ i : Fin L, i.val < k → ρ i = σ i then v ρ else 0) τ
      change (if ∀ i : Fin L, i.val < k + 1 → τ i = σ i then v τ else 0) =
        (ManyBody.place {j} (Matrix.diagonal d) *ᵥ
          fun ρ ↦ if ∀ i : Fin L, i.val < k → ρ i = σ i then v ρ else 0) τ
      rw [hmul]
      by_cases hτj : τ j = σ j
      · have hiff : (∀ i : Fin L, i.val < k + 1 → τ i = σ i) ↔
            (∀ i : Fin L, i.val < k → τ i = σ i) := by
          constructor
          · intro h i hi; exact h i (by omega)
          · intro h i hi
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
            · exact h i hlt
            · have : i = j := Fin.ext heq
              simpa [this] using hτj
        rw [if_congr hiff rfl rfl]
        simp [d, hτj]
      · have hnot : ¬ (∀ i : Fin L, i.val < k + 1 → τ i = σ i) := fun h ↦
          hτj (h j (by simp [j]))
        simp only [hnot, ite_false]
        simp [d, hτj]
  have hsingleσ : EuclideanSpace.single σ (1 : ℂ) ∈ G := by
    have hL := hfilter L le_rfl
    have heq : WithLp.toLp 2 (fun τ : Fin L → Fin q ↦
        if ∀ i : Fin L, i.val < L → τ i = σ i then v τ else 0) =
        v σ • EuclideanSpace.single σ (1 : ℂ) := by
      ext τ
      have hiff : (∀ i : Fin L, i.val < L → τ i = σ i) ↔ τ = σ :=
        ⟨fun h ↦ funext fun i ↦ h i i.isLt, fun h i _ ↦ congrFun h i⟩
      change (if ∀ i : Fin L, i.val < L → τ i = σ i then v τ else 0) =
        v σ * (EuclideanSpace.single σ (1 : ℂ)) τ
      rw [if_congr hiff rfl rfl, PiLp.single_apply]
      by_cases hτ : τ = σ
      · subst hτ; simp
      · simp [hτ]
    rw [heq] at hL
    have hsmul := Submodule.smul_mem G (v σ)⁻¹ hL
    simpa [smul_smul, inv_mul_cancel₀ hσ] using hsmul
  have hsingle : ∀ τ : Fin L → Fin q, EuclideanSpace.single τ (1 : ℂ) ∈ G := by
    intro τ
    let cfg : ℕ → Fin L → Fin q := fun k i ↦ if i.val < k then τ i else σ i
    have hstep : ∀ k : ℕ, k ≤ L → EuclideanSpace.single (cfg k) (1 : ℂ) ∈ G := by
      intro k hk
      induction k with
      | zero =>
        have h0 : cfg 0 = σ := funext fun i ↦ by simp [cfg]
        rw [h0]
        exact hsingleσ
      | succ k ih =>
        have hkL : k < L := Nat.lt_of_succ_le hk
        let j : Fin L := ⟨k, hkL⟩
        let aTo : ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j} := fun _ ↦ τ j
        let aFrom : ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j} := fun _ ↦ σ j
        let K : Matrix (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j})
            (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j}) ℂ :=
          Matrix.single aTo aFrom 1
        have hK := hinv j K _ (ih (Nat.le_of_succ_le hk))
        convert hK using 1
        ext ρ
        have hmul := ManyBody.place_mulVec_apply (X := fun _ : Fin L ↦ Fin q) (D := {j}) K
          (WithLp.ofLp (EuclideanSpace.single (cfg k) (1 : ℂ))) ρ
        change (EuclideanSpace.single (cfg (k + 1)) (1 : ℂ)) ρ =
          (ManyBody.place {j} K *ᵥ WithLp.ofLp (EuclideanSpace.single (cfg k) (1 : ℂ))) ρ
        rw [hmul]
        have hsum :
            (∑ a, K (fun u ↦ ρ u) a *
              (WithLp.ofLp (EuclideanSpace.single (cfg k) (1 : ℂ)))
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j}).symm
                  (a, (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j} ρ).2))) =
            if (fun u : {v // v ∈ ({j} : Finset (Fin L))} ↦ ρ u) = aTo then
              (WithLp.ofLp (EuclideanSpace.single (cfg k) (1 : ℂ)))
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j}).symm
                  (aFrom, (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j} ρ).2))
            else 0 := by
          rw [Finset.sum_eq_single aFrom]
          · by_cases hρ : (fun u : {v // v ∈ ({j} : Finset (Fin L))} ↦ ρ u) = aTo
            · simp [K, hρ]
            · simp [K, hρ, Ne.symm hρ]
          · intro b _ hb
            simp [K, hb.symm]
          · intro hmem
            exact absurd (Finset.mem_univ aFrom) hmem
        rw [hsum]
        have hiff :
            ((fun u : {v // v ∈ ({j} : Finset (Fin L))} ↦ ρ u) = aTo ∧
              (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j}).symm
                (aFrom, (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j} ρ).2) = cfg k) ↔
            ρ = cfg (k + 1) := by
          constructor
          · rintro ⟨h1, h2⟩
            funext i
            have hi := congrFun h2 i
            by_cases hij : i = j
            · rw [hij]
              have hjval : ρ j = τ j := congrFun h1 ⟨j, Finset.mem_singleton_self j⟩
              simp [cfg, hjval, j]
            · have hnot : i ∉ ({j} : Finset (Fin L)) := by simp [hij]
              rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hnot] at hi
              have hne : i.val ≠ k := fun heq ↦ hij (Fin.ext heq)
              have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
              dsimp only [cfg] at hi ⊢
              rwa [if_congr hlt rfl rfl]
          · rintro rfl
            refine ⟨funext fun u ↦ ?_, funext fun i ↦ ?_⟩
            · have huj : u.1 = j := Finset.mem_singleton.mp u.2
              simp [aTo, cfg, huj, j]
            · by_cases hij : i = j
              · rw [hij]
                have hmem : j ∈ ({j} : Finset (Fin L)) := Finset.mem_singleton_self j
                rw [ManyBody.cutEquiv_symm_apply_mem _ _ hmem]
                simp [aFrom, cfg, j]
              · have hnot : i ∉ ({j} : Finset (Fin L)) := by simp [hij]
                rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hnot]
                have hne : i.val ≠ k := fun heq ↦ hij (Fin.ext heq)
                have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
                change (if i.val < k + 1 then τ i else σ i) = if i.val < k then τ i else σ i
                rw [if_congr hlt rfl rfl]
        change (EuclideanSpace.single (cfg (k + 1)) (1 : ℂ)) ρ =
          if (fun u : {v // v ∈ ({j} : Finset (Fin L))} ↦ ρ u) = aTo then
            (EuclideanSpace.single (cfg k) (1 : ℂ))
              ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j}).symm
                (aFrom, (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j} ρ).2))
          else 0
        rw [PiLp.single_apply, PiLp.single_apply]
        by_cases h1 : ρ = cfg (k + 1)
        · obtain ⟨h2, h3⟩ := hiff.mpr h1
          rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h1]
        · simp only [h1, ite_false]
          by_cases h2 : (fun u : {v // v ∈ ({j} : Finset (Fin L))} ↦ ρ u) = aTo
          · have h3 : (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j}).symm
                (aFrom, (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) {j} ρ).2) ≠ cfg k :=
              fun h3 ↦ h1 (hiff.mp ⟨h2, h3⟩)
            simp only [h2, h3, ite_true, ite_false]
          · simp only [h2, ite_false]
    have hL : cfg L = τ := funext fun i ↦ by simp [cfg, i.isLt]
    rw [← hL]
    exact hstep L le_rfl
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ τ : Fin L → Fin q, x τ • EuclideanSpace.single τ (1 : ℂ) := by
    ext ρ
    simp [Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem G fun τ _ ↦ Submodule.smul_mem G (x τ) (hsingle τ)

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

/-- **Sharp frustration-free gap upper bound.** Every frustration-free
nearest-neighbour chain with terms `0 ≤ h_i ≤ 1` and a nontrivial spectral gap
`γ` above the ground energy `μ` (in the sense of Assumption (DG) of ALVV,
arXiv:1602.08828v2, lines 275–279) satisfies `γ ≤ 2`, independently of the
chain length `L`, local dimension `q`, and ground-space degeneracy `r`. -/
theorem gap_le_two_of_isFrustrationFree (L q : ℕ)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ) :
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    gamma ≤ 2 := by
  classical
  intro H hmu hnu hmunu hgap
  have hH : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  rcases le_or_gt gamma 0 with hγ0 | hgamma
  · linarith
  obtain ⟨e, ψ₀, hψ₀, he⟩ := hff
  -- Each local minimum energy `e i` is nonnegative because `0 ≤ Φ.term i`.
  have he0 : ∀ i, 0 ≤ e i := by
    intro i
    have hnonneg : 0 ≤ (⟪ψ₀, Matrix.toEuclideanLin (Φ.term i) ψ₀⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (Matrix.nonneg_iff_posSemidef.mp (h0 i))).re_inner_nonneg_right ψ₀
    have heig : Matrix.toEuclideanLin (Φ.term i) ψ₀ = (e i : ℂ) • ψ₀ :=
      ManyBody.mem_groundSpace_iff.mp (he i).1
    rw [heig, inner_smul_right] at hnonneg
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hnonneg
    have hnorm : 0 < ‖ψ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ₀)
    nlinarith
  -- The sum of local minima `E = ∑ i, e i` equals the ground energy `mu`.
  set E : ℝ := ∑ i, e i
  have hE_mem : E ∈ spectrum ℝ H := by
    have hmem := Φ.mem_groundSpace_hamiltonian fun i ↦ (he i).1
    have hev : Module.End.HasEigenvalue (Matrix.toEuclideanLin H) (E : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hψ₀⟩
    obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp hev
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨k, (Complex.ofReal_inj.mp hk).symm⟩
  have hE_le : ∀ z ∈ spectrum ℝ H, E ≤ z := by
    have hle : algebraMap ℝ (Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) E ≤ H := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      exact Φ.sum_smul_one_le_hamiltonian fun i ↦ (he i).2
    exact (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp hle
  have hE_eq : E = mu := by
    rcases hgap E hE_mem with h | h
    · exact h
    · linarith [hE_le mu hmu]
  -- Identify `G` with `groundSpace H mu = ⨅ i, groundSpace (Φ.term i) (e i)`.
  set G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)) :=
    Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
  have hG_eq_ground : G = ManyBody.groundSpace H mu := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      have hkge : mu ≤ hH.eigenvalues k :=
        hE_eq ▸ hE_le _ (hH.eigenvalues_mem_spectrum_real k)
      exact ManyBody.eigenvectorBasis_mem_groundSpace hH (le_antisymm hk hkge)
    · intro x hx
      refine (Submodule.mem_spectralSpanLE_iff _ _ _ _).mpr fun k hk ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply]
      have hmul : H *ᵥ WithLp.ofLp (hH.eigenvectorBasis k) =
          (hH.eigenvalues k : ℂ) • WithLp.ofLp (hH.eigenvectorBasis k) := by
        simpa [Complex.coe_smul] using hH.mulVec_eigenvectorBasis k
      exact ManyBody.inner_eq_zero_of_mem_groundSpace hH (ne_of_gt hk) hmul hx
  have hG_iInf : G = ⨅ i, ManyBody.groundSpace (Φ.term i) (e i) := by
    rw [hG_eq_ground, ← hE_eq]
    exact Φ.groundSpace_hamiltonian_eq_iInf fun i ↦ (he i).2
  have hGne : G ≠ ⊥ := hH.spectralSpanLE_ne_bot_of_mem_spectrum hmu le_rfl
  have hGtop : G ≠ ⊤ := by
    obtain ⟨k, hk⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hnu
    intro htop
    have hmem : hH.eigenvectorBasis k ∈ G := htop ▸ Submodule.mem_top
    have h0' := (Submodule.mem_spectralSpanLE_iff _ _ _ _).mp hmem k (by rw [hk]; exact hmunu)
    simp [OrthonormalBasis.repr_self] at h0'
  -- For each site `j`, let `S j` be the common ground space of bonds not touching `j`.
  let S : Fin L → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)) := fun j ↦
    ⨅ (i : Fin (L - 1)) (_ : j ∉ interval L i.val (i.val + 2)),
      ManyBody.groundSpace (Φ.term i) (e i)
  have hG_le_S (j : Fin L) : G ≤ S j := by
    rw [hG_iInf]
    exact le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le _ i
  have hplace_mem (j : Fin L)
      (K : Matrix (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j})
        (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j}) ℂ)
      (v : EuclideanSpace ℂ (Fin L → Fin q)) (hv : v ∈ G) :
      Matrix.toEuclideanLin (ManyBody.place {j} K) v ∈ S j := by
    rw [hG_iInf] at hv
    refine Submodule.mem_iInf _ |>.mpr fun i ↦ Submodule.mem_iInf _ |>.mpr fun hj ↦ ?_
    have hvi : Φ.term i *ᵥ WithLp.ofLp v = (e i : ℂ) • WithLp.ofLp v :=
      ManyBody.mem_groundSpace_iff_mulVec.mp (Submodule.mem_iInf _ |>.mp hv i)
    have hcomm := ManyBody.commute_of_mem_supportedOperators_of_disjoint
      (ManyBody.place_mem_supportedOperators (X := fun _ : Fin L ↦ Fin q) K) (Φ.mem i)
      (Finset.disjoint_singleton_left.mpr hj)
    rw [ManyBody.mem_groundSpace_iff_mulVec]
    change Φ.term i *ᵥ (ManyBody.place {j} K *ᵥ WithLp.ofLp v) =
      (e i : ℂ) • (ManyBody.place {j} K *ᵥ WithLp.ofLp v)
    rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hvi, Matrix.mulVec_smul]
  -- Some site `j` satisfies `¬ S j ≤ G`, since otherwise `G` would be invariant under all
  -- single-site operators and hence `G = ⊤`.
  have hex : ∃ j : Fin L, ¬ S j ≤ G := by
    by_contra hall
    push Not at hall
    exact hGtop (eq_top_of_invariant_singleSite_place G hGne fun j K v hv ↦
      hall j (hplace_mem j K v hv))
  obtain ⟨j, hj⟩ := hex
  obtain ⟨u, huS, huG⟩ : ∃ u ∈ S j, u ∉ G := Set.not_subset.mp hj
  -- Project `u` onto `Gᗮ`: `w := u - G.starProjection u` lies in `S j ∩ Gᗮ` and is nonzero.
  set w : EuclideanSpace ℂ (Fin L → Fin q) := u - G.starProjection u
  have hwS : w ∈ S j := Submodule.sub_mem (S j) huS (hG_le_S j (G.starProjection_apply_mem u))
  have hwG : w ∈ Gᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hw0 : w ≠ 0 := by
    intro h0w
    apply huG
    have heq : u = G.starProjection u := sub_eq_zero.mp h0w
    rw [heq]
    exact G.starProjection_apply_mem u
  -- Lower bound from the spectral gap on `Gᗮ`.
  have hlower : (mu + gamma) * ‖w‖ ^ 2 ≤ (⟪w, Matrix.toEuclideanLin H w⟫_ℂ).re :=
    hH.mul_norm_sq_le_re_inner_of_mem_orthogonal_ground hgap hwG
  -- Term-by-term upper bound: bonds disjoint from `j` give `0`, touching `j` at most `‖w‖²`.
  have hle_norm_sq (i : Fin (L - 1)) (x : EuclideanSpace ℂ (Fin L → Fin q)) :
      (⟪x, Matrix.toEuclideanLin (Φ.term i) x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
    have hpos : 0 ≤ (⟪x, Matrix.toEuclideanLin (1 - Φ.term i) x⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (Matrix.le_iff.mp (h1 i))).re_inner_nonneg_right x
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_sub_right, Complex.sub_re] at hpos
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hpos
    linarith
  have hterm (i : Fin (L - 1)) :
      (⟪w, Matrix.toEuclideanLin (Φ.term i) w⟫_ℂ).re - e i * ‖w‖ ^ 2 ≤
        if j ∈ interval L i.val (i.val + 2) then ‖w‖ ^ 2 else 0 := by
    split_ifs with hji
    · have hle1 := hle_norm_sq i w
      have hew : 0 ≤ e i * ‖w‖ ^ 2 := mul_nonneg (he0 i) (sq_nonneg _)
      linarith
    · have hmem : w ∈ ManyBody.groundSpace (Φ.term i) (e i) :=
        Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp hwS i) hji
      have heig : Matrix.toEuclideanLin (Φ.term i) w = (e i : ℂ) • w :=
        ManyBody.mem_groundSpace_iff.mp hmem
      rw [heig, inner_smul_right]
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, sub_self, le_refl]
  have hsum :
      (⟪w, Matrix.toEuclideanLin H w⟫_ℂ).re - mu * ‖w‖ ^ 2 ≤
        ((Finset.univ.filter fun i : Fin (L - 1) ↦
          j ∈ interval L i.val (i.val + 2)).card : ℝ) * ‖w‖ ^ 2 := by
    have hexpand : (⟪w, Matrix.toEuclideanLin H w⟫_ℂ).re - mu * ‖w‖ ^ 2 =
        ∑ i : Fin (L - 1), ((⟪w, Matrix.toEuclideanLin (Φ.term i) w⟫_ℂ).re - e i * ‖w‖ ^ 2) := by
      rw [← hE_eq]
      simp only [H, ManyBody.Interaction.hamiltonian, E, map_sum, LinearMap.sum_apply,
        inner_sum, Complex.re_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hexpand]
    simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  have hcard :
      (Finset.univ.filter fun i : Fin (L - 1) ↦ j ∈ interval L i.val (i.val + 2)).card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (t := Finset.range 2)
      (s := Finset.univ.filter fun i : Fin (L - 1) ↦ j ∈ interval L i.val (i.val + 2))
      (fun i : Fin (L - 1) ↦ j.val - i.val)
      (by
        intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        have hmem := ManyBody.mem_interval.mp hi.2
        rw [Finset.mem_coe, Finset.mem_range]
        dsimp only
        omega)
      (by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha' := ManyBody.mem_interval.mp ha.2
        have hb' := ManyBody.mem_interval.mp hb.2
        dsimp only at hab
        exact Fin.ext (by omega))
    simpa using h
  have hcardR :
      ((Finset.univ.filter fun i : Fin (L - 1) ↦
        j ∈ interval L i.val (i.val + 2)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have hnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  nlinarith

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
  let mid : Fin 3 := 1
  let d : ManyBody.RegionConfig (fun _ : Fin 3 ↦ Fin 2) {mid} → ℂ :=
    fun a ↦ if a ⟨mid, Finset.mem_singleton_self mid⟩ = 1 then 1 else 0
  let P : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := ManyBody.place {mid} (Matrix.diagonal d)
  have hP_diag :
      P = Matrix.diagonal (fun σ : Fin 3 → Fin 2 ↦ if σ mid = 1 then (1 : ℂ) else 0) := by
    ext σ τ
    simp only [P, ManyBody.place_apply, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ
      simp [d]
    · simp only [hστ, ite_false]
      split_ifs with hout hrest
      · exfalso
        apply hστ
        funext v
        by_cases hvm : v = mid
        · rw [hvm]
          exact congrFun hrest ⟨mid, Finset.mem_singleton_self mid⟩
        · exact hout v (by simp [hvm])
      · rfl
      · rfl
  let Φ : ManyBody.BondInteraction 3 2 :=
    { term := fun _ ↦ P
      mem := fun i ↦ by
        refine (ManyBody.place_mem_supportedOperators (X := fun _ : Fin 3 ↦ Fin 2)
          (Matrix.diagonal d)).mono ?_
        intro v hv
        have hvm : v = mid := Finset.mem_singleton.mp hv
        rw [hvm, ManyBody.mem_interval]
        fin_cases i <;> simp [mid] }
  have h0 : ∀ i, 0 ≤ Φ.term i := fun _ ↦ by
    change 0 ≤ P
    rw [hP_diag, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro σ
    split_ifs <;> simp
  have h1 : ∀ i, Φ.term i ≤ 1 := fun _ ↦ by
    change P ≤ 1
    rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) - P =
        Matrix.diagonal (fun σ : Fin 3 → Fin 2 ↦ if σ mid = 1 then (0 : ℂ) else 1) := by
      ext σ τ
      rw [Matrix.sub_apply, hP_diag, Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hστ : σ = τ
      · subst hστ; split_ifs <;> simp
      · simp [hστ]
    rw [hsub, Matrix.posSemidef_diagonal_iff]
    intro σ
    split_ifs <;> simp
  have hH_diag : Φ.hamiltonian =
      Matrix.diagonal (fun σ : Fin 3 → Fin 2 ↦ if σ mid = 1 then (2 : ℂ) else 0) := by
    change ∑ _i : Fin 2, P = _
    rw [Fin.sum_univ_two, hP_diag]
    ext σ τ
    rw [Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ; split_ifs <;> norm_num
    · simp [hστ]
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hmem_spec : ∀ σ : Fin 3 → Fin 2,
      (if σ mid = 1 then (2 : ℝ) else 0) ∈ spectrum ℝ Φ.hamiltonian := by
    intro σ
    let v : EuclideanSpace ℂ (Fin 3 → Fin 2) := EuclideanSpace.single σ (1 : ℂ)
    have hv0 : v ≠ 0 := by
      intro h
      have h1' : (1 : ℂ) = 0 := by simpa [v, PiLp.single_apply] using congrArg (· σ) h
      exact one_ne_zero h1'
    have heig : Matrix.toEuclideanLin Φ.hamiltonian v =
        (((if σ mid = 1 then (2 : ℝ) else 0) : ℝ) : ℂ) • v := by
      ext τ
      change (Φ.hamiltonian *ᵥ WithLp.ofLp v) τ =
        (((if σ mid = 1 then (2 : ℝ) else 0) : ℝ) : ℂ) * v τ
      rw [hH_diag, Matrix.mulVec_diagonal]
      change (if τ mid = 1 then (2 : ℂ) else 0) * (EuclideanSpace.single σ (1 : ℂ)) τ =
        (((if σ mid = 1 then (2 : ℝ) else 0) : ℝ) : ℂ) * (EuclideanSpace.single σ (1 : ℂ)) τ
      rw [PiLp.single_apply]
      by_cases hτσ : τ = σ
      · subst hτσ; split_ifs <;> simp
      · simp [hτσ]
    have hev : Module.End.HasEigenvalue (Matrix.toEuclideanLin Φ.hamiltonian)
        (((if σ mid = 1 then (2 : ℝ) else 0) : ℝ) : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig, hv0⟩
    obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp hev
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨k, (Complex.ofReal_inj.mp hk).symm⟩
  have hzero : (0 : ℝ) ∈ spectrum ℝ Φ.hamiltonian := by
    simpa [mid] using hmem_spec (fun _ ↦ 0)
  have htwo : (2 : ℝ) ∈ spectrum ℝ Φ.hamiltonian := by
    simpa [mid] using hmem_spec (fun _ ↦ 1)
  have hspec : ∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ 0 + 2 ≤ z := by
    intro z hz
    obtain ⟨k, hk⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hz
    have hvk0 : hH.eigenvectorBasis k ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero k
    have hexσ : ∃ σ : Fin 3 → Fin 2, hH.eigenvectorBasis k σ ≠ 0 := by
      by_contra h
      push Not at h
      exact hvk0 (by ext σ; exact h σ)
    obtain ⟨σ, hσ⟩ := hexσ
    have hmul : (Matrix.diagonal (fun ρ : Fin 3 → Fin 2 ↦ if ρ mid = 1 then (2 : ℂ) else 0) *ᵥ
        WithLp.ofLp (hH.eigenvectorBasis k)) σ = (z : ℂ) * (hH.eigenvectorBasis k) σ := by
      rw [← hH_diag]
      simpa [hk, Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis k) σ
    rw [Matrix.mulVec_diagonal] at hmul
    have hval : (if σ mid = 1 then (2 : ℂ) else 0) = (z : ℂ) :=
      mul_right_cancel₀ hσ hmul
    split_ifs at hval
    · right
      have hz2 : z = 2 := by exact_mod_cast hval.symm
      linarith
    · left
      exact_mod_cast hval.symm
  have hGdim : Module.finrank ℂ (ManyBody.groundSpace Φ.hamiltonian 0) = 4 := by
    have hker : ManyBody.groundSpace Φ.hamiltonian 0 =
        Submodule.span ℂ (Set.range fun σ : {σ : Fin 3 → Fin 2 // σ mid = 0} ↦
          EuclideanSpace.single σ.1 (1 : ℂ)) := by
      apply le_antisymm
      · intro x hx
        have hxmul := ManyBody.mem_groundSpace_iff_mulVec.mp hx
        have hzero_at : ∀ σ : Fin 3 → Fin 2, σ mid = 1 → x σ = 0 := by
          intro σ hσ1
          have h := congrFun hxmul σ
          rw [hH_diag, Matrix.mulVec_diagonal, hσ1] at h
          simpa using h
        have hxsum : x = ∑ σ : {σ : Fin 3 → Fin 2 // σ mid = 0},
            x σ.1 • EuclideanSpace.single σ.1 (1 : ℂ) := by
          ext τ
          change x τ = ∑ σ : {σ : Fin 3 → Fin 2 // σ mid = 0},
            x σ.1 * (EuclideanSpace.single σ.1 (1 : ℂ)) τ
          by_cases hτ : τ mid = 0
          · rw [Finset.sum_eq_single ⟨τ, hτ⟩]
            · simp
            · intro b _ hb
              have hne : τ ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm)
              simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · have hτ1 : τ mid = 1 := by
              have hlt : (τ mid).val < 2 := (τ mid).isLt
              have hne : (τ mid).val ≠ 0 := fun hv ↦ hτ (Fin.ext hv)
              exact Fin.ext (by omega)
            rw [hzero_at τ hτ1]
            symm
            apply Finset.sum_eq_zero
            intro b _
            have hne : τ ≠ b.1 := fun h ↦ hτ (h ▸ b.2)
            simp [hne]
        rw [hxsum]
        exact Submodule.sum_mem _ fun σ _ ↦
          Submodule.smul_mem _ (x σ.1) (Submodule.subset_span ⟨σ, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨σ, hσ0⟩, rfl⟩
        change EuclideanSpace.single σ (1 : ℂ) ∈ ManyBody.groundSpace Φ.hamiltonian 0
        rw [ManyBody.mem_groundSpace_iff_mulVec, hH_diag]
        funext τ
        rw [Matrix.mulVec_diagonal]
        change (if τ mid = 1 then (2 : ℂ) else 0) * (EuclideanSpace.single σ (1 : ℂ)) τ = _
        rw [PiLp.single_apply]
        by_cases hτσ : τ = σ
        · subst hτσ; simp [hσ0]
        · simp [hτσ]
    have hli : LinearIndependent ℂ (fun σ : {σ : Fin 3 → Fin 2 // σ mid = 0} ↦
        EuclideanSpace.single σ.1 (1 : ℂ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc σ
      have h : (∑ i : {σ : Fin 3 → Fin 2 // σ mid = 0},
          if σ.1 = i.1 then c i else 0) = 0 := by
        simpa [Pi.single_apply] using congrArg (· σ.1) hc
      rw [Finset.sum_eq_single σ] at h
      · simpa using h
      · intro b _ hb
        have hne : σ.1 ≠ b.1 := fun heq ↦ hb (Subtype.ext heq.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ σ) hm
    rw [hker, finrank_span_eq_card hli]
    decide
  exact ⟨Φ, h0, h1, isFrustrationFree_of_zero_mem_spectrum Φ h0 hzero, hzero, htwo, hspec, hGdim⟩

end FrustrationFreeGapUpperBound

section FrustrationFreeUncappedAreaLaw

private theorem uncapped_exponent_le_two_mul {K gamma u x : ℝ} (hK : 0 < K) (hgamma : 0 < gamma)
    (hγ2 : gamma ≤ 2) (hu : 0 ≤ u) (hx : 1 ≤ x) :
    K * max gamma 1 * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) ≤
    2 * K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) := by
  have hmax2 : max gamma 1 ≤ 2 := max_le hγ2 (by norm_num)
  have hP : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
  have hrest : 0 ≤ (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) := by positivity
  have hmul : K * max gamma 1 ≤ 2 * K := by nlinarith only [hK, hmax2]
  have hstep := mul_le_mul_of_nonneg_right hmul hrest
  linarith

private theorem log_u_nonneg {q : ℕ} {gamma : ℝ} (hgamma : 0 < gamma) :
    0 ≤ 1 + Real.log (q : ℝ) + Real.log (1 / min gamma 1) := by
  have hlogg : 0 ≤ Real.log (1 / min gamma 1) :=
    Real.log_nonneg ((one_le_div (lt_min hgamma (by norm_num))).2 (min_le_right gamma 1))
  linarith only [Real.log_natCast_nonneg q, hlogg]

/-- **Rank-independent uncapped fixed-cut approximation for frustration-free
chains.** For any frustration-free nearest-neighbour chain with `0 ≤ h_i ≤ 1`,
the sharp bound `γ ≤ 2` absorbs `max γ 1` into the universal constant `K`,
giving the uncapped fixed-cut conclusion of ALVV, arXiv:1602.08828v2,
Theorem 4.9, source lines 1048–1085, with a single factor `r` and no
rank-dependent multiplier in the exponent. -/
theorem exists_physical_dg_interval_normalized_approximation_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let J := interval L p r
      let beta := fun _ : Fin L ↦ Fin q
      let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
      let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
      let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
        (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
      let Tm := (U.trans Phi.symm).trans (TensorProduct.commIsometry ℂ
        (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
        (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
      let e := Tm.trans (Submodule.euclideanTensorEquiv (J → Fin q) ({v // v ∉ J} → Fin q)).symm
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ G : ℝ) +
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  obtain ⟨K, hK, hunc⟩ := exists_physical_dg_interval_normalized_approximation_uncapped
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J beta tau U Phi Tm e delta hdelta hdelta1 a ψ hψG hψ
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  obtain ⟨_hmax, hvec⟩ := hunc L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  obtain ⟨φ, hφ, hoverlap, hrank⟩ := hvec delta hdelta hdelta1 ψ hψG hψ
  have hlogg : 0 ≤ Real.log (1 / g) :=
    Real.log_nonneg ((one_le_div (lt_min hgamma (by norm_num))).2 (min_le_right gamma 1))
  have ha : 1 ≤ a := by
    dsimp only [a]; linarith only [hlogg, Real.log_nonneg ((one_le_div hdelta).2 hdelta1)]
  exact ⟨φ, hφ, hoverlap, hrank.trans (add_le_add le_rfl
    (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg (q := q) hgamma) ha))⟩

/-- **Rank-independent uncapped global MPS approximation for frustration-free
chains.** Absorbs `max γ 1 ≤ 2` into the universal constant `K` in the global
conclusion of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1080–1086. -/
theorem exists_physical_dg_normalized_isOpenMPS_approximation_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let b := 16 + Real.log (1 / g) + Real.log (16 * ((L : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log b) ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * B) (fun x ↦ Φ x) ∧
        1 - delta ≤ ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  obtain ⟨K, hK, hunc⟩ := exists_physical_dg_normalized_isOpenMPS_approximation_uncapped
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
    delta hdelta hdelta1 b
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  obtain ⟨_hmax, hglobal⟩ := hunc L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  obtain ⟨B, hB, hlogB, hvec⟩ := hglobal delta hdelta hdelta1
  have hlogg : 0 ≤ Real.log (1 / g) :=
    Real.log_nonneg ((one_le_div (lt_min hgamma (by norm_num))).2 (min_le_right gamma 1))
  have hb : 1 ≤ b := by
    have hL : (1 : ℝ) ≤ 16 * ((L : ℝ) + 1) / delta := by
      rw [le_div_iff₀ hdelta]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
    dsimp only [b]; linarith only [hlogg, Real.log_nonneg hL]
  exact ⟨B, hB, hlogB.trans
    (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg hgamma) hb), hvec⟩

/-- **Rank-independent uncapped designated-cut and global MPS witness for
frustration-free chains.** Every original unit ground vector of a
frustration-free nearest-neighbour chain admits one normalized open-boundary
MPS satisfying both the sharper designated-cut rank bound and the global bond
bound with the uncapped gap and no rank-dependent multiplier in the exponent,
together with strict overlap, squared Euclidean accuracy, and pure-state
trace-distance accuracy. ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines
1048–1086. -/
theorem exists_physical_dg_designated_isOpenMPS_approximation_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (64 / delta)
      let b := 16 + Real.log (1 / g) + Real.log (64 * ((L : ℝ) + 1) / delta)
      ∃ Bs Bg : ℕ, 1 ≤ Bs ∧ Bs ≤ Bg ∧
        Real.log (Bs : ℝ) ≤
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) ∧
        Real.log (Bg : ℝ) ≤
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log b) ∧
      ∀ (k0 : ℕ) (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * Bg) (fun x ↦ Φ x) ∧
        (cutMatrix (interval L 0 k0) Φ).rank ≤ Module.finrank ℂ G * Bs ∧
        1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 ∧
        Matrix.traceDistance
          (Matrix.vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)))
          (Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) ≤ delta := by
  obtain ⟨K, hK, hunc⟩ := exists_physical_dg_designated_isOpenMPS_approximation_uncapped
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
    delta hdelta hdelta1 a b
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  obtain ⟨_hmax, hdes⟩ := hunc L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  obtain ⟨Bs, Bg, hBs, hBsg, hlogBs, hlogBg, hvec⟩ := hdes delta hdelta hdelta1
  have hlogg : 0 ≤ Real.log (1 / g) :=
    Real.log_nonneg ((one_le_div (lt_min hgamma (by norm_num))).2 (min_le_right gamma 1))
  have ha : 1 ≤ a := by
    have hl := Real.log_nonneg ((one_le_div hdelta).2 (by linarith only [hdelta1] : delta ≤ 64))
    dsimp only [a]; linarith only [hlogg, hl]
  have hb : 1 ≤ b := by
    have hden : (1 : ℝ) ≤ 64 * ((L : ℝ) + 1) / delta := by
      rw [le_div_iff₀ hdelta]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
    dsimp only [b]; linarith only [hlogg, Real.log_nonneg hden]
  exact ⟨Bs, Bg, hBs, hBsg,
    hlogBs.trans (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg hgamma) ha),
    hlogBg.trans (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg hgamma) hb), hvec⟩

/-- **Rank-independent uncapped regional entropy bound for frustration-free
chains.** For any frustration-free nearest-neighbour chain with `0 ≤ h_i ≤ 1`,
every unit ground vector has regional von Neumann entropy at most
`log r + C / γ · (1 + log q + log (1 / min γ 1))³`, with a universal constant
`C > 0` and no rank-dependent multiplier in the remainder. ALVV,
arXiv:1602.08828v2, Theorem 4.9, entropy conclusion, source lines 1085–1099. -/
theorem exists_physical_dg_interval_entropy_bound_of_isFrustrationFree :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let J := interval L p r
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ManyBody.regionEntropy ψ J ≤ Real.log (Module.finrank ℂ G : ℝ) +
        Cbound / gamma * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  obtain ⟨Cbound, hC, hunc⟩ := exists_physical_dg_interval_entropy_bound_uncapped
  refine ⟨2 * Cbound, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ψ hψG hψ
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  have hmax2 : max gamma 1 ≤ 2 := max_le hγ2 (by norm_num)
  obtain ⟨_hmax, hent⟩ := hunc L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hbound := hent ψ hψG hψ
  have hfrac : Cbound * max gamma 1 / gamma ≤ 2 * Cbound / gamma :=
    div_le_div_of_nonneg_right (by nlinarith only [hC, hmax2]) hgamma.le
  have hstep := mul_le_mul_of_nonneg_right hfrac (pow_nonneg (log_u_nonneg (q := q) hgamma) 3)
  linarith

end FrustrationFreeUncappedAreaLaw

end TNLean.MPS.AreaLaw.ALVV
