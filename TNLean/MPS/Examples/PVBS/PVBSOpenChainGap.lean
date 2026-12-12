/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSComplexPhaseGap
import TNLean.MPS.Examples.PVBS.PVBSOneParticleWindow
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenRangeComparison
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.OpenParentGap
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.WholeIncrementSpectatorTransport

/-!
# Uniform multi-particle open-chain spectral gap for the one-species PVBS model

Proves that the canonical nearest-neighbour open-chain PVBS parent Hamiltonian
`parentChainInteraction (pvbsTensor q) 2 N` has a uniform positive spectral gap across the full
`2^N`-dimensional multi-particle Hilbert space for every complex parameter `q : ℂ` with `‖q‖ ≠ 1`
and every chain length `N ≥ 2`:

1. **`q = 0`:** the local terms collapse to `I ⊗ |1⟩⟨1|`, giving exact uniform gap `1`.
2. **Spatial reversal duality (`q ≠ 0`):** site reversal conjugates `H^{open}_{q, N}` directly to
   `H^{open}_{q⁻¹, N}`, reducing `0 < ‖q‖ < 1` to `1 < ‖q‖`.
3. **`1 < ‖q‖` via Nachtergaele's martingale method:** an explicit two-element orthogonal basis of
   the active martingale difference `E_n = G_n ⊗ ℂ² ∩ G_{n+1}ᗮ` gives the closed-form C3 bound
   `‖Q_n E_n‖ ≤ (∑_{j=0}^l ‖q‖^(2j))⁻¹/² ≤ ‖q‖⁻¹ ^ l`, yielding a uniform gap for `N ≥ l + 1` via
   open-chain range comparison and for all `N ≥ 2` by finite-dimensionality.
4. **Phase-diagram dichotomy:** combining the uniform gap for `‖q‖ ≠ 1` with the Dirichlet
   one-particle upper bound `1 - cos(π / N) → 0` at `‖q‖ = 1` shows that a uniform positive
   open-chain gap exists if and only if `‖q‖ ≠ 1`.

**Scope restriction (one species):** the general multi-species (`n ≥ 2`) thermodynamic gap
conjecture remains open. See `docs/paper-gaps/bn12_pvbs_periodic_gap.tex`.

## References

* Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8).
* Nachtergaele, arXiv:cond-mat/9410110, conditions C1–C3 and Theorem 2.1(i), lines 1030–1259.
-/

open scoped Matrix MatrixOrder BigOperators InnerProductSpace ComplexOrder ComplexConjugate
open scoped Topology
open Filter

namespace MPSTensor

/-! ### Section 1: Open-chain local terms and exact gap at `q = 0` -/

/-- Explicit occupation/hopping action of a single nearest-neighbour bond term of the canonical
open-chain PVBS parent Hamiltonian at an arbitrary complex parameter `q : ℂ`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(7). -/
theorem toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin (N + 1 - 2)) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin ((parentChainInteraction (pvbsTensor q) 2 N).term i) v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ ⟨i.val, by omega⟩).val + (σ ⟨i.val + 1, by omega⟩).val) * v σ -
        (if σ ⟨i.val, by omega⟩ = σ ⟨i.val + 1, by omega⟩ then 0
          else (if σ ⟨i.val, by omega⟩ = 0 then q else star q) *
            v (σ ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  let : NeZero N := ⟨by omega⟩
  rw [ManyBody.Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
    toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply q hN,
    show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
      Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]

/-- At `q = 0`, the open-chain PVBS parent Hamiltonian is the diagonal occupation operator
counting particles on all sites after site `0`. -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply {N : ℕ} (hN : 2 ≤ N)
    (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v σ =
      (∑ i : Fin (N + 1 - 2), ((σ ⟨i.val + 1, by omega⟩).val : ℂ)) * v σ := by
  rw [ManyBody.Interaction.hamiltonian, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply 0 hN]
  simp [← Finset.sum_mul]

private theorem groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) :
    ManyBody.groundSpace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 ≠ ⊥ := by
  rw [ManyBody.groundSpace_zero]; intro hbot
  have h := finrank_ker_hamiltonian_parentChainInteraction_pvbs q hN
  rw [hbot, finrank_bot] at h; omega

/-- At `q = 0`, the open-chain PVBS parent Hamiltonian has uniform spectral gap `1` across
all multi-particle sectors and every chain length `N ≥ 2`. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_zero {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 1 := by
  rw [ManyBody.isGapped_zero_iff_inner
    (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor 0) 2 N)]
  refine ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot 0 hN, fun v hv => ?_⟩
  have hre : (⟪v, Matrix.toEuclideanLin
      (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v⟫_ℂ).re =
      ∑ σ : Cfg 2 N, (∑ i : Fin (N + 1 - 2), ((σ ⟨i.val + 1, by omega⟩).val : ℝ)) * ‖v σ‖ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Matrix.toEuclideanLin
        (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian v σ) * conj (v σ)).re = _
    rw [toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply hN, mul_assoc,
      Complex.mul_conj]; simp [Complex.sq_norm]
  rw [hre, one_mul, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases htail : ∀ i : Fin (N + 1 - 2), σ ⟨i.val + 1, by omega⟩ = 0
  · have hker : WithLp.toLp 2 (Pi.single σ (1 : ℂ)) ∈ LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian) := by
      rw [LinearMap.mem_ker]; ext τ
      rw [toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_zero_apply hN]
      by_cases hτσ : τ = σ
      · subst hτσ; simp [htail]
      · simp [Pi.single_eq_of_ne hτσ]
    have hvσ : v σ = 0 := by
      have h := (Submodule.mem_orthogonal _ _).mp hv _ hker
      simpa [PiLp.inner_apply, RCLike.inner_apply, Pi.single_apply] using h
    simp [hvσ]
  · push Not at htail; obtain ⟨i, hi⟩ := htail
    have hpos : (1 : ℝ) ≤ (σ ⟨i.val + 1, by omega⟩).val := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))
    have hge : (1 : ℝ) ≤ ∑ j : Fin (N + 1 - 2), ((σ ⟨j.val + 1, by omega⟩).val : ℝ) :=
      hpos.trans (Finset.single_le_sum
        (f := fun j : Fin (N + 1 - 2) => ((σ ⟨j.val + 1, by omega⟩).val : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    simpa using mul_le_mul_of_nonneg_right hge (sq_nonneg ‖v σ‖)

/-- At `q = 0`, `1` is the exact open-chain spectral gap for every `N ≥ 2`. -/
theorem hamiltonian_parentChainInteraction_pvbs_zero_gap_exact {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 1 ∧
      ∀ γ : ℝ, ManyBody.IsGapped (parentChainInteraction (pvbsTensor 0) 2 N).hamiltonian 0 γ →
        γ ≤ 1 :=
  ⟨isGapped_hamiltonian_parentChainInteraction_pvbs_zero hN, fun _ hgap => by
    simpa using hamiltonian_parentChainInteraction_pvbs_gap_le_open_oneParticle 0 hN hgap⟩

/-! ### Section 2: Spatial reversal symmetry `q ↔ q⁻¹` for nonzero `q` -/

/-- Spatial site-reversal linear isometry on `EuclideanSpace ℂ (Cfg 2 N)`, sending
`v ↦ (σ ↦ v (σ ∘ Fin.rev))`. -/
noncomputable def pvbsSiteReverseEquiv (N : ℕ) :
    EuclideanSpace ℂ (Cfg 2 N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cfg 2 N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2)))

private theorem pvbsSiteReverseEquiv_symm_apply (N : ℕ) (v : EuclideanSpace ℂ (Cfg 2 N))
    (σ : Cfg 2 N) : (pvbsSiteReverseEquiv N).symm v σ = v (σ ∘ Fin.rev) := by
  rw [pvbsSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

private theorem pvbsSiteReverseEquiv_conj_apply (N : ℕ)
    (T : EuclideanSpace ℂ (Cfg 2 N) →ₗ[ℂ] EuclideanSpace ℂ (Cfg 2 N))
    (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    ((pvbsSiteReverseEquiv N).toLinearEquiv.conj T v) σ =
      T ((pvbsSiteReverseEquiv N).symm v) (σ ∘ Fin.rev) := by
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.coe_symm_toLinearEquiv]
  rw [pvbsSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

private theorem pvbs_term_rev_alg (q : ℂ) (hq : q ≠ 0) (a b : Fin 2) (x y : ℂ) :
    ((((‖q‖ ^ 2 : ℝ) : ℂ) * b.val + a.val) * x -
      (if b = a then 0 else (if b = 0 then q else star q) * y)) /
      (1 + (‖q‖ ^ 2 : ℝ) : ℂ) =
    ((((‖q⁻¹‖ ^ 2 : ℝ) : ℂ) * a.val + b.val) * x -
      (if a = b then 0 else (if a = 0 then q⁻¹ else star q⁻¹) * y)) /
      (1 + (‖q⁻¹‖ ^ 2 : ℝ) : ℂ) := by
  have hnq : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hq).ne'
  have hsq : (starRingEnd ℂ) q ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hq
  have hd : (1 + (‖q‖ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖q‖ ^ 2).ne'
  have hd' : (1 + ((‖q‖ : ℂ) ^ 2)⁻¹) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (‖q‖ ^ 2)⁻¹).ne'
  have hmul : q * (starRingEnd ℂ) q = (‖q‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [norm_inv, inv_pow]; push_cast; rw [div_eq_div_iff hd hd']
  fin_cases a <;> fin_cases b <;> simp
  · field_simp [hnq, hq]; linear_combination -y * (1 + (‖q‖ : ℂ) ^ 2) * hmul
  · field_simp [hnq, hsq]; linear_combination -y * (1 + (‖q‖ : ℂ) ^ 2) * hmul
  · field_simp [hnq]; ring

/-- Spatial site reversal conjugates the open-chain PVBS parent Hamiltonian at any nonzero `q : ℂ`
exactly to the open-chain PVBS parent Hamiltonian at `q⁻¹`. -/
theorem pvbsSiteReverseEquiv_conj_hamiltonian_parentChainInteraction
    (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    (pvbsSiteReverseEquiv N).toLinearEquiv.conj
        (Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian) =
      Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q⁻¹) 2 N).hamiltonian := by
  apply LinearMap.ext; intro v; apply PiLp.ext; intro σ
  rw [pvbsSiteReverseEquiv_conj_apply, ManyBody.Interaction.hamiltonian,
    ManyBody.Interaction.hamiltonian, map_sum, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_pvbs_complex_apply _ hN]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have hj0 : Fin.rev (⟨i.val, by omega⟩ : Fin N) = ⟨(Fin.rev i).val + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hj1 : Fin.rev (⟨i.val + 1, by omega⟩ : Fin N) = ⟨(Fin.rev i).val, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hrev2 : (σ ∘ Fin.rev) ∘ Fin.rev = σ := funext fun k => by simp
  have hswap : ((σ ∘ Fin.rev) ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩) ∘
      Fin.rev = σ ∘ Equiv.swap (⟨(Fin.rev i).val, by omega⟩ : Fin N)
        ⟨(Fin.rev i).val + 1, by omega⟩ := by
    funext k; simp only [Function.comp_apply]
    by_cases hk0 : k = ⟨(Fin.rev i).val, by omega⟩
    · subst hk0
      rw [show Fin.rev (⟨(Fin.rev i).val, by omega⟩ : Fin N) = ⟨i.val + 1, by omega⟩ by
            rw [← hj1, Fin.rev_rev],
        Equiv.swap_apply_right, Equiv.swap_apply_left, hj0]
    · by_cases hk1 : k = ⟨(Fin.rev i).val + 1, by omega⟩
      · subst hk1
        rw [show Fin.rev (⟨(Fin.rev i).val + 1, by omega⟩ : Fin N) = ⟨i.val, by omega⟩ by
              rw [← hj0, Fin.rev_rev],
          Equiv.swap_apply_left, Equiv.swap_apply_right, hj1]
      · have hr0 : Fin.rev k ≠ ⟨i.val, by omega⟩ := fun h =>
          hk1 (by simpa [hj0] using congrArg Fin.rev h)
        have hr1 : Fin.rev k ≠ ⟨i.val + 1, by omega⟩ := fun h =>
          hk0 (by simpa [hj1] using congrArg Fin.rev h)
        rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1, Equiv.swap_apply_of_ne_of_ne hk0 hk1, Fin.rev_rev]
  simp only [pvbsSiteReverseEquiv_symm_apply, Function.comp_apply, hj0, hj1, hswap, hrev2,
    Fin.revPerm_apply]
  exact pvbs_term_rev_alg q hq _ _ _ _

/-- For every nonzero complex parameter `q : ℂ` and `N ≥ 2`, the open-chain PVBS parent
Hamiltonians at `q` and `q⁻¹` have the exact same spectral gaps. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_inv_iff
    (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ ↔
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q⁻¹) 2 N).hamiltonian 0 γ := by
  have hconj := pvbsSiteReverseEquiv_conj_hamiltonian_parentChainInteraction q hq hN
  rw [ManyBody.isGapped_zero_iff, ManyBody.isGapped_zero_iff]
  refine ⟨fun h => ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot q⁻¹ hN,
      fun μ hμ => h.2 μ (((pvbsSiteReverseEquiv N).hasEigenvalue_iff_of_conj _ _ hconj μ).mpr hμ)⟩,
    fun h => ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot q hN,
      fun μ hμ => h.2 μ (((pvbsSiteReverseEquiv N).hasEigenvalue_iff_of_conj _ _ hconj μ).mp hμ)⟩⟩

/-! ### Section 3: Closed-form PVBS martingale C3 estimate -/

/-- Squared norm `∑_{j=0}^{m-1} ‖q‖^(2j)` of the `m`-site geometric one-particle PVBS vector. -/
noncomputable def pvbsGeomSum (q : ℂ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (‖q‖ ^ 2) ^ j

private theorem pvbsGeomSum_succ (q : ℂ) (m : ℕ) :
    pvbsGeomSum q (m + 1) = pvbsGeomSum q m + (‖q‖ ^ 2) ^ m := by
  simp [pvbsGeomSum, Finset.sum_range_succ]

private theorem pvbsGeomSum_succ' (q : ℂ) (m : ℕ) :
    pvbsGeomSum q (m + 1) = 1 + ‖q‖ ^ 2 * pvbsGeomSum q m := by
  unfold pvbsGeomSum; rw [geom_sum_succ, add_comm]

private theorem pvbsGeomSum_nonneg (q : ℂ) (m : ℕ) : 0 ≤ pvbsGeomSum q m :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem pvbsGeomSum_pos (q : ℂ) {m : ℕ} (hm : 0 < m) : 0 < pvbsGeomSum q m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pvbsGeomSum_succ']; have := pvbsGeomSum_nonneg q k; positivity

private theorem pvbsGeomSum_add (q : ℂ) (a b : ℕ) :
    pvbsGeomSum q (a + b) = pvbsGeomSum q a + (‖q‖ ^ 2) ^ a * pvbsGeomSum q b := by
  induction b with
  | zero => simp [pvbsGeomSum]
  | succ b ih =>
    rw [← Nat.add_assoc, pvbsGeomSum_succ, ih, pvbsGeomSum_succ, mul_add, pow_add, add_assoc]

private theorem pvbsVacuum_append (K L : ℕ) (u : Cfg 2 K) (w : Cfg 2 L) :
    pvbsVacuum (K + L) (Fin.append u w) = pvbsVacuum K u * pvbsVacuum L w := by
  have heq : Fin.append u w = (0 : Cfg 2 (K + L)) ↔ u = 0 ∧ w = 0 := by
    refine ⟨fun h => ⟨funext fun k => ?_, funext fun j => ?_⟩, ?_⟩
    · simpa using congrFun h (Fin.castAdd L k)
    · simpa using congrFun h (Fin.natAdd K j)
    · rintro ⟨rfl, rfl⟩; funext k
      exact Fin.addCases (fun _ => by simp) (fun _ => by simp) k
  simp only [pvbsVacuum, Pi.single_apply, heq]; split_ifs <;> simp_all

private theorem append_snoc {K L : ℕ} (u : Cfg 2 K) (w : Cfg 2 L) (c : Fin 2) :
    Fin.append (m := K) (n := L + 1) u (Fin.snoc w c) = Fin.snoc (Fin.append u w) c := by
  funext k; refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.snoc_last]
    have hl : Fin.last (K + L) = Fin.natAdd K (Fin.last L) := Fin.ext (by simp)
    rw [show Fin.last (K.add L) = Fin.natAdd K (Fin.last L) from hl, Fin.append_right,
      Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show (Fin.castAdd L i).castSucc = Fin.castAdd (L + 1) i from Fin.ext rfl,
        Fin.append_left, Fin.append_left]
    · rw [show (Fin.natAdd K i).castSucc = Fin.natAdd K i.castSucc from Fin.ext (by simp),
        Fin.append_right, Fin.snoc_castSucc, Fin.append_right]

private theorem pvbsEdge_append (q : ℂ) (K L : ℕ) (u : Cfg 2 K) (w : Cfg 2 L) :
    pvbsEdge q (K + L) (Fin.append u w) =
      pvbsEdge q K u * pvbsVacuum L w + q ^ K * pvbsVacuum K u * pvbsEdge q L w := by
  induction L with
  | zero =>
    have h : Fin.append u w = u := funext fun k => Fin.append_left u w k
    simp [h, pvbsEdge]
  | succ L ih =>
    obtain ⟨⟨c, w'⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (L + 1) => Fin 2).surjective w
    change pvbsEdge q (K + L + 1) (Fin.append (m := K) (n := L + 1) u (Fin.snoc w' c)) =
      pvbsEdge q K u * pvbsVacuum (L + 1) (Fin.snoc w' c) +
        q ^ K * pvbsVacuum K u * pvbsEdge q (L + 1) (Fin.snoc w' c)
    rw [append_snoc, pvbsEdge_snoc, pvbsVacuum_snoc, pvbsEdge_snoc, ih, pvbsVacuum_append]
    fin_cases c <;> simp [pow_add]; ring

private theorem inner_pvbsVacuum_self (N : ℕ) :
    ⟪WithLp.toLp 2 (pvbsVacuum N), WithLp.toLp 2 (pvbsVacuum N)⟫_ℂ = 1 := by simp [pvbsVacuum]

private theorem inner_pvbsVacuum_pvbsEdge (q : ℂ) (N : ℕ) :
    ⟪WithLp.toLp 2 (pvbsVacuum N), WithLp.toLp 2 (pvbsEdge q N)⟫_ℂ = 0 := by
  simp [pvbsVacuum, PiLp.inner_apply, RCLike.inner_apply]

private theorem inner_pvbsEdge_pvbsVacuum (q : ℂ) (N : ℕ) :
    ⟪WithLp.toLp 2 (pvbsEdge q N), WithLp.toLp 2 (pvbsVacuum N)⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_pvbsVacuum_pvbsEdge, map_zero]

private theorem inner_pvbsEdge_self (q : ℂ) (N : ℕ) :
    ⟪WithLp.toLp 2 (pvbsEdge q N), WithLp.toLp 2 (pvbsEdge q N)⟫_ℂ = (pvbsGeomSum q N : ℂ) := by
  induction N with
  | zero => simp [pvbsEdge, pvbsGeomSum]
  | succ N ih =>
    have hmul : (starRingEnd ℂ) q * q = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply] at ih ⊢
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Fin 2).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.sum_univ_two, Fin.consEquiv_apply, Finset.sum_add_distrib]
    have h0 : ∑ τ : Cfg 2 N, pvbsEdge q (N + 1) (Fin.cons 0 τ) *
        (starRingEnd ℂ) (pvbsEdge q (N + 1) (Fin.cons 0 τ)) =
        ((‖q‖ ^ 2 : ℝ) : ℂ) * (pvbsGeomSum q N : ℂ) := by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [pvbsEdge_cons_zero, map_mul]
      linear_combination (pvbsEdge q N τ * (starRingEnd ℂ) (pvbsEdge q N τ)) * hmul
    have h1 : ∑ τ : Cfg 2 N, pvbsEdge q (N + 1) (Fin.cons 1 τ) *
        (starRingEnd ℂ) (pvbsEdge q (N + 1) (Fin.cons 1 τ)) = 1 := by
      simpa only [pvbsEdge_cons_one, PiLp.inner_apply, RCLike.inner_apply] using
        inner_pvbsVacuum_self N
    rw [h0, h1, pvbsGeomSum_succ']; push_cast; ring

private noncomputable def snocVec {n : ℕ} (u : NSiteSpace (Fin 2) n) (b : Fin 2) :
    EuclideanSpace ℂ (Cfg 2 (n + 1)) :=
  WithLp.toLp 2 fun σ => if σ (Fin.last n) = b then u (Fin.init σ) else 0

private theorem snocVec_snoc {n : ℕ} (u : NSiteSpace (Fin 2) n) (b c : Fin 2) (τ : Cfg 2 n) :
    snocVec u b (Fin.snoc τ c) = if c = b then u τ else 0 := by simp [snocVec]

private theorem inner_snocVec {n : ℕ} (u₁ u₂ : NSiteSpace (Fin 2) n) (b₁ b₂ : Fin 2) :
    ⟪snocVec u₁ b₁, snocVec u₂ b₂⟫_ℂ =
      if b₁ = b₂ then ⟪WithLp.toLp 2 u₁, WithLp.toLp 2 u₂⟫_ℂ else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, snocVec_snoc]
  by_cases h : b₁ = b₂
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single b₁ (fun c _ hc => by simp [hc]) (by simp)]; simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro c _; by_cases hc : c = b₁
    · subst hc; simp [h]
    · simp [hc]

private theorem pvbsVac_eq_snocVec (n : ℕ) :
    WithLp.toLp 2 (pvbsVacuum (n + 1)) = snocVec (pvbsVacuum n) 0 := by
  ext σ; obtain ⟨⟨c, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2).surjective σ
  simpa only [Fin.snocEquiv_apply, snocVec_snoc] using pvbsVacuum_snoc n τ c

private theorem pvbsEdge_eq_snocVec (q : ℂ) (n : ℕ) :
    WithLp.toLp 2 (pvbsEdge q (n + 1)) =
      snocVec (pvbsEdge q n) 0 + q ^ n • snocVec (pvbsVacuum n) 1 := by
  ext σ; obtain ⟨⟨c, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2).surjective σ
  fin_cases c <;> simp [pvbsEdge_snoc, snocVec_snoc]

private noncomputable def appendVec {K L : ℕ} (f : NSiteSpace (Fin 2) K)
    (g : NSiteSpace (Fin 2) L) : EuclideanSpace ℂ (Cfg 2 (K + L)) :=
  WithLp.toLp 2 fun σ => f (fun k => σ (Fin.castAdd L k)) * g (fun j => σ (Fin.natAdd K j))

private theorem appendVec_append {K L : ℕ} (f : NSiteSpace (Fin 2) K) (g : NSiteSpace (Fin 2) L)
    (u : Cfg 2 K) (τ : Cfg 2 L) : appendVec f g (Fin.append u τ) = f u * g τ := by
  change f (fun k => Fin.append u τ (Fin.castAdd L k)) *
      g (fun j => Fin.append u τ (Fin.natAdd K j)) = f u * g τ
  simp only [Fin.append_left, Fin.append_right]

private theorem inner_appendVec {K L : ℕ} (f₁ f₂ : NSiteSpace (Fin 2) K)
    (g₁ g₂ : NSiteSpace (Fin 2) L) :
    ⟪appendVec f₁ g₁, appendVec f₂ g₂⟫_ℂ =
      ⟪WithLp.toLp 2 f₁, WithLp.toLp 2 f₂⟫_ℂ * ⟪WithLp.toLp 2 g₁, WithLp.toLp 2 g₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.appendEquiv K L).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change appendVec f₂ g₂ (Fin.append u τ) * (starRingEnd ℂ) (appendVec f₁ g₁ (Fin.append u τ)) = _
  rw [appendVec_append, appendVec_append, map_mul]; ring

private theorem appendVec_mem_openChainTailGroundSpaceES {K L : ℕ} (q : ℂ)
    (f : NSiteSpace (Fin 2) K) {g : NSiteSpace (Fin 2) L}
    (hg : g ∈ groundSpace (pvbsTensor q) L) :
    appendVec f g ∈ openChainTailGroundSpaceES (pvbsTensor q) K L := by
  rw [mem_openChainTailGroundSpaceES_iff]; intro u
  have h : tailRestrictₗ u (WithLp.linearEquiv 2 ℂ _ (appendVec f g)) = f u • g :=
    funext fun τ => appendVec_append f g u τ
  rw [h]; exact Submodule.smul_mem _ _ hg

private theorem appendVec_mem_orthogonal_openChainTailGroundSpaceES {K L : ℕ} (q : ℂ)
    (f : NSiteSpace (Fin 2) K) (g : EuclideanSpace ℂ (Cfg 2 L))
    (hvac : ⟪WithLp.toLp 2 (pvbsVacuum L), g⟫_ℂ = 0)
    (hedge : ⟪WithLp.toLp 2 (pvbsEdge q L), g⟫_ℂ = 0) :
    appendVec f g.ofLp ∈ (openChainTailGroundSpaceES (pvbsTensor q) K L)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz
  rw [mem_openChainTailGroundSpaceES_iff] at hz
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.appendEquiv K L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun u _ => ?_
  obtain ⟨a, b, hab⟩ := (mem_groundSpace_pvbsTensor_iff q L _).mp (hz u)
  have hinner : ∑ τ : Cfg 2 L, (appendVec f g.ofLp (Fin.append u τ)) *
      (starRingEnd ℂ) (z (Fin.append u τ)) =
      f u * ((starRingEnd ℂ) a * ⟪WithLp.toLp 2 (pvbsVacuum L), g⟫_ℂ +
        (starRingEnd ℂ) b * ⟪WithLp.toLp 2 (pvbsEdge q L), g⟫_ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hzu : z (Fin.append u τ) = a * pvbsVacuum L τ + b * pvbsEdge q L τ := congrFun hab τ
    rw [appendVec_append, hzu, map_add, map_mul, map_mul]; ring
  rw [show ∑ τ : Cfg 2 L, appendVec f g.ofLp (Fin.appendEquiv K L (u, τ)) *
      (starRingEnd ℂ) (z (Fin.appendEquiv K L (u, τ))) = _ from hinner, hvac, hedge]; simp

private theorem pvbs_snoc_append_identities (q : ℂ) (K l : ℕ) :
    snocVec (pvbsVacuum (K + l)) 1 =
      appendVec (pvbsVacuum K) (snocVec (pvbsVacuum l) 1).ofLp ∧
    snocVec (pvbsEdge q (K + l)) 0 =
      appendVec (pvbsEdge q K) (pvbsVacuum (l + 1)) +
        q ^ K • appendVec (pvbsVacuum K) (snocVec (pvbsEdge q l) 0).ofLp ∧
    snocVec (pvbsEdge q (K + l)) 1 =
      appendVec (pvbsEdge q K) (snocVec (pvbsVacuum l) 1).ofLp +
        q ^ K • appendVec (pvbsVacuum K) (snocVec (pvbsEdge q l) 1).ofLp := by
  have hsn (u : Cfg 2 K) (τ : Cfg 2 (l + 1)) :
      Fin.append (m := K) (n := l + 1) u τ =
        Fin.snoc (Fin.append u (Fin.init τ)) (τ (Fin.last l)) := by
    rw [← append_snoc, Fin.snoc_init_self]
  refine ⟨?_, ?_, ?_⟩ <;> (ext σ; obtain ⟨⟨u, τ⟩, rfl⟩ := (Fin.appendEquiv K (l + 1)).surjective σ)
  · change snocVec (pvbsVacuum (K + l)) 1 (Fin.append (m := K) (n := l + 1) u τ) =
      appendVec (pvbsVacuum K) (snocVec (pvbsVacuum l) 1).ofLp
        (Fin.append (m := K) (n := l + 1) u τ)
    rw [appendVec_append, hsn, snocVec_snoc, pvbsVacuum_append]
    change (if τ (Fin.last l) = 1 then _ else 0) =
      pvbsVacuum K u * (if τ (Fin.last l) = 1 then pvbsVacuum l (Fin.init τ) else 0)
    simp [mul_ite]
  · change snocVec (pvbsEdge q (K + l)) 0 (Fin.append (m := K) (n := l + 1) u τ) =
      appendVec (pvbsEdge q K) (pvbsVacuum (l + 1)) (Fin.append (m := K) (n := l + 1) u τ) +
        q ^ K * appendVec (pvbsVacuum K) (snocVec (pvbsEdge q l) 0).ofLp
          (Fin.append (m := K) (n := l + 1) u τ)
    rw [appendVec_append, appendVec_append, hsn, snocVec_snoc, pvbsEdge_append]
    have hvac : pvbsVacuum (l + 1) τ =
        if τ (Fin.last l) = 0 then pvbsVacuum l (Fin.init τ) else 0 := by
      simpa [snocVec] using congrFun (congrArg WithLp.ofLp (pvbsVac_eq_snocVec l)) τ
    change (if τ (Fin.last l) = 0 then _ else 0) = pvbsEdge q K u * pvbsVacuum (l + 1) τ +
      q ^ K * (pvbsVacuum K u * (if τ (Fin.last l) = 0 then pvbsEdge q l (Fin.init τ) else 0))
    rw [hvac]; split_ifs <;> ring
  · change snocVec (pvbsEdge q (K + l)) 1 (Fin.append (m := K) (n := l + 1) u τ) =
      appendVec (pvbsEdge q K) (snocVec (pvbsVacuum l) 1).ofLp
        (Fin.append (m := K) (n := l + 1) u τ) +
        q ^ K * appendVec (pvbsVacuum K) (snocVec (pvbsEdge q l) 1).ofLp
          (Fin.append (m := K) (n := l + 1) u τ)
    rw [appendVec_append, appendVec_append, hsn, snocVec_snoc, pvbsEdge_append]
    change (if τ (Fin.last l) = 1 then _ else 0) =
      pvbsEdge q K u * (if τ (Fin.last l) = 1 then pvbsVacuum l (Fin.init τ) else 0) +
      q ^ K * (pvbsVacuum K u * (if τ (Fin.last l) = 1 then pvbsEdge q l (Fin.init τ) else 0))
    split_ifs <;> ring

/-- The ratio governing the projected norm in the PVBS martingale bound is at most
`(∑_{j=0}^l ‖q‖^(2j))⁻¹`. -/
private theorem pvbs_tailRatio_le (q : ℂ) (K l : ℕ) (hSn : 0 < pvbsGeomSum q (K + l))
    (hSl1 : 0 < pvbsGeomSum q (l + 1)) :
    (‖q‖ ^ 2) ^ l * pvbsGeomSum q K / (pvbsGeomSum q (K + l) * pvbsGeomSum q (l + 1)) ≤
      (pvbsGeomSum q (l + 1))⁻¹ := by
  rw [div_le_iff₀ (mul_pos hSn hSl1), inv_mul_eq_div, mul_div_cancel_right₀ _ hSl1.ne']
  have h := pvbsGeomSum_add q l K; rw [Nat.add_comm l K] at h
  linarith [pvbsGeomSum_nonneg q l]

/-- For nested subspaces `W ≤ U`, the difference of the two orthogonal projections of `x`
lies in `U`, is orthogonal to `W`, and has squared norm at most `‖x‖ ^ 2`. -/
private theorem starProjection_sub_mem_and_norm_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U W : Submodule ℂ E)
    [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hWU : W ≤ U) (x : E) :
    (U.starProjection - W.starProjection) x ∈ U ∧ (U.starProjection - W.starProjection) x ∈ Wᗮ ∧
      ‖(U.starProjection - W.starProjection) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set v := (U.starProjection - W.starProjection) x
  have hvU : v ∈ U := Submodule.sub_mem U (Submodule.starProjection_apply_mem U x)
    (hWU (Submodule.starProjection_apply_mem W x))
  have hvW : v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    change ⟪y, U.starProjection.toLinearMap x - W.starProjection.toLinearMap x⟫_ℂ = 0
    rw [inner_sub_right, ← (Submodule.isSymmetricProjection_starProjection U).isSymmetric y x,
      ← (Submodule.isSymmetricProjection_starProjection W).isSymmetric y x]
    change ⟪U.starProjection y, x⟫_ℂ - ⟪W.starProjection y, x⟫_ℂ = 0
    rw [U.starProjection_eq_self_iff.mpr (hWU hy), W.starProjection_eq_self_iff.mpr hy, sub_self]
  refine ⟨hvU, hvW, ?_⟩
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) v (W.starProjection x)
    (by rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hvW _
      (Submodule.starProjection_apply_mem W x), map_zero])
  rw [show v + W.starProjection x = U.starProjection x from sub_add_cancel _ _,
    ← sq, ← sq, ← sq] at hpy
  have hUx : ‖U.starProjection x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le U x
  nlinarith [sq_nonneg ‖W.starProjection x‖, norm_nonneg (U.starProjection x), norm_nonneg x]

/-- Exact active-volume martingale norm bound for the one-species PVBS model: for every complex
parameter `q : ℂ` and `K ≥ 1`, `l ≥ 1`, the suffix ground projection composed with the martingale
difference on `K + l + 1` sites has operator norm at most `(∑_{j=0}^l ‖q‖^(2j))⁻¹/²`. -/
theorem norm_openChainTail_comp_martingaleDifference_pvbs_le
    (q : ℂ) {K l : ℕ} (hK : 1 ≤ K) (hl : 1 ≤ l) :
    let U := openChainLeftGroundSpaceES (pvbsTensor q) (K + l)
    let W := (groundSpace (pvbsTensor q) (K + l + 1)).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
    let V := openChainTailGroundSpaceES (pvbsTensor q) K (l + 1)
    ‖V.starProjection.comp (U.starProjection - W.starProjection)‖ ≤
      (Real.sqrt (pvbsGeomSum q (l + 1)))⁻¹ := by
  intro U W V
  let n := K + l
  let SK := pvbsGeomSum q K; let Sl := pvbsGeomSum q l; let Sl1 := pvbsGeomSum q (l + 1)
  let Sn := pvbsGeomSum q n; let Sn1 := pvbsGeomSum q (n + 1)
  have hSl1 : 0 < Sl1 := pvbsGeomSum_pos q (by omega)
  have hSn : 0 < Sn := pvbsGeomSum_pos q (by omega)
  have hSn1 : 0 < Sn1 := pvbsGeomSum_pos q (by omega)
  have hSl1c : (Sl1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSl1.ne'
  have hSn1c : (Sn1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSn1.ne'
  have hSn_split : Sn = SK + (‖q‖ ^ 2) ^ K * Sl := pvbsGeomSum_add q K l
  have hSn1_split : Sn1 = SK + (‖q‖ ^ 2) ^ K * Sl1 := by
    simpa [Sn1, n, Nat.add_assoc] using pvbsGeomSum_add q K (l + 1)
  have hSn1_succ : Sn1 = Sn + (‖q‖ ^ 2) ^ n := pvbsGeomSum_succ q n
  have hqmul (m : ℕ) : star q ^ m * q ^ m = (((‖q‖ ^ 2) ^ m : ℝ) : ℂ) := by
    rw [← mul_pow, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hstarmul (m : ℕ) :
      star q ^ m * (starRingEnd ℂ) (star q ^ m) = (((‖q‖ ^ 2) ^ m : ℝ) : ℂ) := by
    simpa [RCLike.star_def] using hqmul m
  have hconj_pow (m : ℕ) : (starRingEnd ℂ) (q ^ m) = star q ^ m := by rw [map_pow]; rfl
  let v₀₀ := snocVec (pvbsVacuum n) 0; let v₁₀ := snocVec (pvbsEdge q n) 0
  let v₀₁ := snocVec (pvbsVacuum n) 1; let v₁₁ := snocVec (pvbsEdge q n) 1
  let e₁ : EuclideanSpace ℂ (Cfg 2 (K + l + 1)) := (star q ^ n) • v₁₀ - (Sn : ℂ) • v₀₁
  let e₂ : EuclideanSpace ℂ (Cfg 2 (K + l + 1)) := v₁₁
  have he12 : ⟪e₁, e₂⟫_ℂ = 0 := by
    simp only [e₁, e₂, v₁₀, v₀₁, v₁₁, inner_sub_left, inner_smul_left, inner_snocVec]
    simp [inner_pvbsVacuum_pvbsEdge]
  have hne1 : ‖e₁‖ ^ 2 = Sn * Sn1 := by
    have h : ⟪e₁, e₁⟫_ℂ = ((Sn * Sn1 : ℝ) : ℂ) := by
      simp only [e₁, v₁₀, v₀₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_snocVec, ↓reduceIte, zero_ne_one, one_ne_zero, inner_pvbsEdge_self,
        inner_pvbsVacuum_self, mul_zero, sub_zero, zero_sub, mul_one, Complex.conj_ofReal]
      rw [show star q ^ n * ((starRingEnd ℂ) (star q ^ n) * (Sn : ℂ)) =
          (star q ^ n * (starRingEnd ℂ) (star q ^ n)) * (Sn : ℂ) by ring, hstarmul n, hSn1_succ]
      push_cast; ring
    exact Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₁).symm.trans h
  have hne2 : ‖e₂‖ ^ 2 = Sn := by
    have h : ⟪e₂, e₂⟫_ℂ = (Sn : ℂ) := by
      dsimp only [Sn]; simp only [e₂, v₁₁, inner_snocVec, ↓reduceIte, inner_pvbsEdge_self]
    exact Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₂).symm.trans h
  let w₁ : EuclideanSpace ℂ (Cfg 2 (K + l + 1)) :=
    (star q ^ n) • appendVec (pvbsEdge q K) (pvbsVacuum (l + 1)) -
      ((star q ^ l * (SK : ℂ)) / (Sl1 : ℂ)) • appendVec (pvbsVacuum K) (pvbsEdge q (l + 1))
  let w₂ : EuclideanSpace ℂ (Cfg 2 (K + l + 1)) :=
    (star q ^ l / (Sl1 : ℂ)) • appendVec (pvbsEdge q K) (pvbsEdge q (l + 1))
  have hvac_mem : pvbsVacuum (l + 1) ∈ groundSpace (pvbsTensor q) (l + 1) := by
    rw [groundSpace_pvbsTensor]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hedge_mem : pvbsEdge q (l + 1) ∈ groundSpace (pvbsTensor q) (l + 1) := by
    rw [groundSpace_pvbsTensor]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨hsn01, hsn10, hsn11⟩ := pvbs_snoc_append_identities q K l
  have hw1_proj : V.starProjection e₁ = w₁ := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (appendVec_mem_openChainTailGroundSpaceES q _ hvac_mem))
      (Submodule.smul_mem _ _ (appendVec_mem_openChainTailGroundSpaceES q _ hedge_mem))) ?_
    let r₁ : EuclideanSpace ℂ (Cfg 2 (l + 1)) :=
      (star q ^ n * q ^ K) • snocVec (pvbsEdge q l) 0 - (Sn : ℂ) • snocVec (pvbsVacuum l) 1 +
        ((star q ^ l * (SK : ℂ)) / (Sl1 : ℂ)) • WithLp.toLp 2 (pvbsEdge q (l + 1))
    have hdiff : e₁ - w₁ = appendVec (pvbsVacuum K) r₁.ofLp := by
      dsimp only [e₁, w₁, v₁₀, v₀₁]; rw [hsn10, hsn01]; ext σ
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, appendVec, r₁]; ring
    rw [hdiff]; refine appendVec_mem_orthogonal_openChainTailGroundSpaceES q _ r₁ ?_ ?_
    · rw [show r₁ = _ from rfl, inner_add_right, inner_sub_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_pvbsVacuum_pvbsEdge, pvbsVac_eq_snocVec,
        inner_snocVec, inner_snocVec]
      simp [inner_pvbsVacuum_pvbsEdge]
    · rw [show r₁ = _ from rfl, inner_add_right, inner_sub_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_pvbsEdge_self, pvbsEdge_eq_snocVec]
      simp only [inner_add_left, inner_smul_left, inner_snocVec, inner_pvbsEdge_self,
        inner_pvbsVacuum_self, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, add_zero,
        zero_add, mul_one, hconj_pow]
      have hstar_pow : star q ^ n * q ^ K = star q ^ l * (((‖q‖ ^ 2) ^ K : ℝ) : ℂ) := by
        rw [show n = K + l from rfl, pow_add, mul_right_comm, hqmul K, mul_comm]
      rw [hstar_pow, hSn_split]; push_cast; field_simp [hSl1c]; ring
  have hw2_proj : V.starProjection e₂ = w₂ := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (appendVec_mem_openChainTailGroundSpaceES q _ hedge_mem)) ?_
    let r₂ : EuclideanSpace ℂ (Cfg 2 (l + 1)) :=
      snocVec (pvbsVacuum l) 1 - (star q ^ l / (Sl1 : ℂ)) • WithLp.toLp 2 (pvbsEdge q (l + 1))
    have hdiff : e₂ - w₂ =
        appendVec (pvbsEdge q K) r₂.ofLp +
          q ^ K • appendVec (pvbsVacuum K) (snocVec (pvbsEdge q l) 1).ofLp := by
      dsimp only [e₂, w₂, v₁₁]; rw [hsn11]; ext σ
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, appendVec, r₂]; ring
    rw [hdiff]
    refine Submodule.add_mem _ (appendVec_mem_orthogonal_openChainTailGroundSpaceES q _ r₂ ?_ ?_)
      (Submodule.smul_mem _ _ (appendVec_mem_orthogonal_openChainTailGroundSpaceES q _ _ ?_ ?_))
    · rw [show r₂ = _ from rfl, inner_sub_right, inner_smul_right, inner_pvbsVacuum_pvbsEdge,
        pvbsVac_eq_snocVec, inner_snocVec]; simp
    · rw [show r₂ = _ from rfl, inner_sub_right, inner_smul_right, inner_pvbsEdge_self,
        pvbsEdge_eq_snocVec]
      simp only [inner_add_left, inner_smul_left, inner_snocVec, inner_pvbsVacuum_self,
        zero_ne_one, ↓reduceIte, zero_add, mul_one, hconj_pow]
      field_simp [hSl1c]; ring
    · rw [pvbsVac_eq_snocVec, inner_snocVec]; simp
    · rw [pvbsEdge_eq_snocVec, inner_add_left, inner_smul_left, inner_snocVec, inner_snocVec,
        inner_pvbsVacuum_pvbsEdge]; simp
  have hw12 : ⟪w₁, w₂⟫_ℂ = 0 := by
    simp only [w₁, w₂, inner_sub_left, inner_smul_left, inner_smul_right, inner_appendVec]
    simp [inner_pvbsVacuum_pvbsEdge]
  let c : ℝ := (‖q‖ ^ 2) ^ l * SK / (Sn * Sl1)
  have hnw1 : ‖w₁‖ ^ 2 = c * ‖e₁‖ ^ 2 := by
    have h : ⟪w₁, w₁⟫_ℂ = ((c * (Sn * Sn1) : ℝ) : ℂ) := by
      simp only [w₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_appendVec, inner_pvbsEdge_self, inner_pvbsVacuum_self, inner_pvbsVacuum_pvbsEdge,
        inner_pvbsEdge_pvbsVacuum, mul_zero, sub_zero, zero_sub, mul_one, one_mul, map_div₀,
        map_mul, Complex.conj_ofReal]
      have hA : star q ^ n * ((starRingEnd ℂ) (star q ^ n) * (SK : ℂ)) =
          (((‖q‖ ^ 2) ^ n : ℝ) : ℂ) * (SK : ℂ) := by rw [← mul_assoc, hstarmul n]
      have hB : star q ^ l * (SK : ℂ) / (Sl1 : ℂ) *
          -((starRingEnd ℂ) (star q ^ l) * (SK : ℂ) / (Sl1 : ℂ) * (Sl1 : ℂ)) =
          -((((‖q‖ ^ 2) ^ l : ℝ) : ℂ) * (SK : ℂ) ^ 2 / (Sl1 : ℂ)) := by
        field_simp [hSl1c]; linear_combination -(SK : ℂ) ^ 2 * hstarmul l
      rw [hA, hB]; dsimp only [c]; rw [hSn1_split, show n = K + l from rfl, pow_add]
      push_cast; field_simp [hSl1c, Complex.ofReal_ne_zero.mpr hSn.ne']; ring
    rw [hne1]; exact Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w₁).symm.trans h
  have hnw2 : ‖w₂‖ ^ 2 = c * ‖e₂‖ ^ 2 := by
    have h : ⟪w₂, w₂⟫_ℂ = ((c * Sn : ℝ) : ℂ) := by
      simp only [w₂, inner_smul_left, inner_smul_right, inner_appendVec, inner_pvbsEdge_self,
        map_div₀, Complex.conj_ofReal]
      have hB : star q ^ l / (Sl1 : ℂ) * ((starRingEnd ℂ) (star q ^ l) / (Sl1 : ℂ) *
          ((SK : ℂ) * (Sl1 : ℂ))) = (((‖q‖ ^ 2) ^ l : ℝ) : ℂ) * (SK : ℂ) / (Sl1 : ℂ) := by
        field_simp [hSl1c]; linear_combination (SK : ℂ) * hstarmul l
      rw [hB]; dsimp only [c]; push_cast; field_simp [hSl1c, Complex.ofReal_ne_zero.mpr hSn.ne']
    rw [hne2]; exact Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w₂).symm.trans h
  have hc_le : c ≤ Sl1⁻¹ := pvbs_tailRatio_le q K l hSn hSl1
  have hWU : W ≤ U := fun v hv => by
    rw [mem_openChainLeftGroundSpaceES_iff]
    exact groundSpace_inLeftGround (pvbsTensor q) n ((mem_map_groundSpace_iff _ _ v).mp hv)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let v := (U.starProjection - W.starProjection) x
  obtain ⟨hvU, hvW, hv_le⟩ : v ∈ U ∧ v ∈ Wᗮ ∧ ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    starProjection_sub_mem_and_norm_sq_le U W hWU x
  rw [mem_openChainLeftGroundSpaceES_iff] at hvU
  obtain ⟨a₀, b₀, h0⟩ := (mem_groundSpace_pvbsTensor_iff q n _).mp (hvU 0)
  obtain ⟨a₁, b₁, h1⟩ := (mem_groundSpace_pvbsTensor_iff q n _).mp (hvU 1)
  have hv_decomp : v = a₀ • v₀₀ + b₀ • v₁₀ + a₁ • v₀₁ + b₁ • v₁₁ := by
    ext σ; obtain ⟨⟨c', τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2).surjective σ
    fin_cases c'
    · simpa [v₀₀, v₁₀, v₀₁, v₁₁, snocVec_snoc] using congrFun h0 τ
    · simpa [v₀₀, v₁₀, v₀₁, v₁₁, snocVec_snoc] using congrFun h1 τ
  have ha0 : a₀ = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hvW (WithLp.toLp 2 (pvbsVacuum (n + 1))) (by
      rw [mem_map_groundSpace_iff, groundSpace_pvbsTensor]
      exact Submodule.subset_span (Set.mem_insert _ _))
    rw [pvbsVac_eq_snocVec, hv_decomp] at h
    simpa only [v₀₀, v₁₀, v₀₁, v₁₁, inner_add_right, inner_smul_right, inner_snocVec, ↓reduceIte,
      zero_ne_one, inner_pvbsVacuum_self, inner_pvbsVacuum_pvbsEdge, mul_one, mul_zero,
      add_zero] using h
  have hrel : b₀ * (Sn : ℂ) + star q ^ n * a₁ = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hvW (WithLp.toLp 2 (pvbsEdge q (n + 1))) (by
      rw [mem_map_groundSpace_iff, groundSpace_pvbsTensor]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [pvbsEdge_eq_snocVec, hv_decomp, ha0, zero_smul, zero_add] at h
    simp only [v₁₀, v₀₁, v₁₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_snocVec, ↓reduceIte, zero_ne_one, one_ne_zero, inner_pvbsEdge_self,
      inner_pvbsVacuum_self, inner_pvbsVacuum_pvbsEdge, mul_zero,
      add_zero, zero_add, mul_one, hconj_pow] at h
    linear_combination h
  let α : ℂ := (q ^ n * b₀ - a₁) / (Sn1 : ℂ)
  have hv_span : v = α • e₁ + b₁ • e₂ := by
    have hq_sn : q ^ n * star q ^ n + (Sn : ℂ) = (Sn1 : ℂ) := by
      rw [hSn1_succ, mul_comm, hqmul n]; push_cast; ring
    have hb0 : α * star q ^ n = b₀ := by
      dsimp only [α]; field_simp [hSn1c]; linear_combination b₀ * hq_sn - hrel
    have ha1 : α * -(Sn : ℂ) = a₁ := by
      dsimp only [α]; field_simp [hSn1c]; linear_combination a₁ * hq_sn - q ^ n * hrel
    rw [hv_decomp, ha0, zero_smul, zero_add]; dsimp only [e₁, e₂]
    rw [smul_sub, smul_smul, smul_smul, hb0, show α * (Sn : ℂ) = -a₁ by linear_combination -ha1,
      neg_smul, sub_neg_eq_add]
  have hnv_eq : ‖v‖ ^ 2 = ‖α‖ ^ 2 * ‖e₁‖ ^ 2 + ‖b₁‖ ^ 2 * ‖e₂‖ ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • e₁) (b₁ • e₂)
      (by rw [inner_smul_left, inner_smul_right, he12, mul_zero, mul_zero])
    rw [← hv_span, ← sq, ← sq, ← sq, norm_smul, norm_smul, mul_pow, mul_pow] at hpy
    exact hpy
  have hnVv : ‖V.starProjection v‖ ^ 2 = c * ‖v‖ ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • w₁) (b₁ • w₂)
      (by rw [inner_smul_left, inner_smul_right, hw12, mul_zero, mul_zero])
    rw [← show V.starProjection v = α • w₁ + b₁ • w₂ by
          rw [hv_span, map_add, map_smul, map_smul, hw1_proj, hw2_proj],
      ← sq, ← sq, ← sq, norm_smul, norm_smul, mul_pow, mul_pow, hnw1, hnw2] at hpy
    rw [hpy, hnv_eq]; ring
  have hsq : ‖V.starProjection v‖ ^ 2 ≤ ((Real.sqrt Sl1)⁻¹ * ‖x‖) ^ 2 := by
    rw [hnVv, mul_pow, inv_pow, Real.sq_sqrt hSl1.le]
    calc c * ‖v‖ ^ 2 ≤ Sl1⁻¹ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
      _ ≤ Sl1⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hv_le (by positivity)
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (by positivity)] at hle

/-- Open-chain PVBS kernel identity at every interaction range `R ≥ 2` and chain length `N ≥ R`. -/
theorem ker_hamiltonian_parentChainInteraction_pvbs_of_two_le (q : ℂ) {R N : ℕ}
    (hR : 2 ≤ R) (hRN : R ≤ N) :
    LinearMap.ker
        (Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) R N).hamiltonian) =
      ((groundSpace (pvbsTensor q) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  refine ker_hamiltonian_parentChainInteraction_eq_map_groundSpace_of_restriction_intersection
    (pvbsTensor q) (by omega) hRN fun M hM => ?_
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  exact groundSpace_pvbs_intersection q m

/-- Uniform fixed-ambient Nachtergaele condition C3 bound for the one-species PVBS parent
Hamiltonian of range `l + 1` at every nonzero `q : ℂ`, every `l ≥ 1`, and every chain length `N`.
Source: Nachtergaele, arXiv:cond-mat/9410110, condition C3, lines 1083–1094. -/
theorem pvbs_fixedAmbient_c3_bound (q : ℂ) (hq : q ≠ 0) {l : ℕ} (hl : 1 ≤ l) (N : ℕ) :
    ∀ n ∈ Finset.range N,
      ‖LinearMap.toContinuousLinearMap
        ((openIntervalGroundProjectionES (pvbsTensor q) (l + 1) l N n).comp
          ((fixedAmbientNestedGroundProjectionsES (pvbsTensor q) (l + 1) N).martingaleDifference
            n))‖ ≤ ‖q‖⁻¹ ^ l := by
  intro n hn; have hnN : n < N := Finset.mem_range.mp hn
  have hε0 : 0 ≤ ‖q‖⁻¹ ^ l := by positivity
  rcases lt_trichotomy n l with hnl | rfl | hln
  · rw [fixedAmbient_martingaleDifference_eq_zero_of_lt (pvbsTensor q) hnl, LinearMap.comp_zero,
      map_zero, norm_zero]; exact hε0
  · rw [openIntervalGroundProjectionES_comp_martingaleDifference_at_endpoint (pvbsTensor q) n N,
      map_zero, norm_zero]; exact hε0
  · obtain ⟨K, rfl⟩ : ∃ K, n = K + l := ⟨n - l, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, N = (K + l + 1) + r := ⟨N - (K + l + 1), by omega⟩
    have hspec := norm_suffixGroundProjection_comp_prefixDifference_le_active (pvbsTensor q)
      (R := l + 1) (l := l + 1) (n := K + l + 1) (r := r) (p := K + l) (by omega)
    have hleft : (leftBoundaryMapES (pvbsTensor q) (K + l) 1).range =
        openChainLeftGroundSpaceES (pvbsTensor q) (K + l) := by
      ext v; rw [mem_range_leftBoundaryMapES_iff_rightFiber, mem_openChainLeftGroundSpaceES_iff]
      refine ⟨fun hv j => ?_, fun hv s => ?_⟩
      · have hs := (mem_map_groundSpace_iff _ _ _).mp (hv (fun _ => j))
        rwa [rightFiber_rightSpectatorConfigLinearIsometryEquiv_one] at hs
      · rw [mem_map_groundSpace_iff, rightFiber_rightSpectatorConfigLinearIsometryEquiv_one]
        exact hv (s 0)
    have hactive := norm_openChainTail_comp_martingaleDifference_pvbs_le q (K := K) (l := l)
      (by omega) hl
    have hinv_le : (Real.sqrt (pvbsGeomSum q (l + 1)))⁻¹ ≤ ‖q‖⁻¹ ^ l := by
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      rw [inv_pow]; refine inv_anti₀ (by positivity) ?_
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ‖q‖ ^ l)]; refine Real.sqrt_le_sqrt ?_
      have hp : (‖q‖ ^ 2) ^ l ≤ pvbsGeomSum q (l + 1) := by
        rw [pvbsGeomSum_succ]; linarith [pvbsGeomSum_nonneg q l]
      simpa only [← pow_mul, mul_comm 2 l] using hp
    have hleft_ker : LinearMap.ker (Matrix.toEuclideanLin
        ((parentChainInteraction (pvbsTensor q) (l + 1) (K + l + 1)).restrict
          fun i ↦ i.val + (l + 1) ≤ K + l).hamiltonian) =
        openChainLeftGroundSpaceES (pvbsTensor q) (K + l) := by
      rw [ker_hamiltonian_prefix_parentChainInteraction_eq_range_leftBoundaryMapES (pvbsTensor q)
        (ker_hamiltonian_parentChainInteraction_pvbs_of_two_le q (R := l + 1) (N := K + l)
          (by omega) (by omega)), hleft]
    have hfull_ker : LinearMap.ker (Matrix.toEuclideanLin
        ((parentChainInteraction (pvbsTensor q) (l + 1) (K + l + 1)).restrict
          fun i ↦ i.val + (l + 1) ≤ K + l + 1).hamiltonian) =
        (groundSpace (pvbsTensor q) (K + l + 1)).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
      rw [hamiltonian_prefix_parentChainInteraction_self_eq_hamiltonian_parentChainInteraction]
      exact ker_hamiltonian_parentChainInteraction_pvbs_of_two_le q (R := l + 1) (N := K + l + 1)
        (by omega) (by omega)
    have htail_ker : LinearMap.ker (Matrix.toEuclideanLin
        ((parentChainInteraction (pvbsTensor q) (l + 1) (K + l + 1)).restrict
          fun i ↦ K + l + 1 - (l + 1) ≤ i.val ∧ i.val + (l + 1) ≤ K + l + 1).hamiltonian) =
        openChainTailGroundSpaceES (pvbsTensor q) K (l + 1) :=
      ker_hamiltonian_restrict_parentChainInteraction_eq_openChainTailGroundSpaceES
        (pvbsTensor q) (K := K) (L := l + 1) (by omega)
    refine hspec.trans (le_trans ?_ (hactive.trans hinv_le))
    simp only [openPrefixGroundProjectionES, hleft_ker, hfull_ker, htail_ker]; exact le_rfl

/-! ### Section 4: Uniform multi-particle open-chain gap and phase-diagram dichotomy -/

/-- For every complex parameter `q : ℂ` with `1 < ‖q‖`, there exists an overlap length `l ≥ 1`
such that the PVBS martingale decay bound `‖q‖⁻¹ ^ l` beats Nachtergaele's threshold
`1 / √(l + 1)`. -/
theorem exists_pvbs_martingale_overlap (q : ℂ) (hq : 1 < ‖q‖) :
    ∃ l : ℕ, 1 ≤ l ∧ ‖q‖⁻¹ ^ l < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) := by
  let r : ℝ := (‖q‖ ^ 2)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have ht : Tendsto (fun l : ℕ => ((l + 1 : ℕ) : ℝ) * r ^ l) atTop (𝓝 0) := by
    simpa [add_mul, Nat.cast_add, Nat.cast_one] using
      (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  obtain ⟨l, hlt, hl1⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨l, hl1, ?_⟩
  have hsqrt : 0 < Real.sqrt ((l + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [lt_div_iff₀ hsqrt]
  have hsq : (‖q‖⁻¹ ^ l * Real.sqrt ((l + 1 : ℕ) : ℝ)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    simpa [r, inv_pow, ← pow_mul, mul_comm 2 l, mul_comm] using hlt
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

/-- Explicit quantitative Nachtergaele martingale gap for the range-`(l + 1)` open-chain PVBS
parent Hamiltonian: whenever `1 ≤ l` and `‖q‖⁻¹ ^ l < 1 / √(l + 1)`, every nonzero eigenvalue at
every chain length `N` is at least `(1 - ‖q‖⁻¹ ^ l * √(l + 1)) ^ 2`.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1(i), lines 1119–1130. -/
theorem hamiltonian_parentChainInteraction_pvbs_long_gap (q : ℂ) (hq : q ≠ 0)
    {l N : ℕ} (hl : 1 ≤ l) (hlt : ‖q‖⁻¹ ^ l < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ)) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) (l + 1) N).hamiltonian) μ →
        μ = 0 ∨ (((1 - ‖q‖⁻¹ ^ l * Real.sqrt ((l + 1 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) ≤ μ :=
  hamiltonian_parentChainInteraction_gap_of_fixedAmbient_c3 (pvbsTensor q) (by positivity) hlt
    (pvbs_fixedAmbient_c3_bound q hq hl N)

/-- Explicit quantitative nearest-neighbour open-chain spectral gap for `N ≥ l + 1`: combining
the range-`(l + 1)` martingale gap with a finite-interval local comparison
`κ • P_{l+1} ≤ H^{open}_{q, l+1}` yields the uniform gap
`κ * (1 - ‖q‖⁻¹ ^ l * √(l + 1)) ^ 2 / l` across all multi-particle sectors. -/
theorem isGapped_hamiltonian_parentChainInteraction_pvbs_of_local_comparison
    (q : ℂ) (hq : q ≠ 0) {l N : ℕ} (hl : 1 ≤ l) (hN : l + 1 ≤ N)
    (hlt : ‖q‖⁻¹ ^ l < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ)) {κ : ℝ} (hκ : 0 < κ)
    (hLocal : (κ : ℂ) • LinearMap.toMatrix' (parentInteraction (pvbsTensor q) (l + 1)) ≤
      (parentChainInteraction (pvbsTensor q) 2 (l + 1)).hamiltonian) :
    ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0
      (κ * (1 - ‖q‖⁻¹ ^ l * Real.sqrt ((l + 1 : ℕ) : ℝ)) ^ 2 / l) := by
  rw [ManyBody.isGapped_zero_iff]
  refine ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot q (by omega), ?_⟩
  have h := toEuclideanLin_hamiltonian_chainTranslates_gap_of_long_gap_at_length (pvbsTensor q)
    (LinearMap.toMatrix' (parentInteraction (pvbsTensor q) 2))
    (posSemidef_toMatrix'_parentInteraction (pvbsTensor q) 2) (by omega) hκ hLocal
    (ker_hamiltonian_parentChainInteraction_pvbs q (by omega))
    (ker_hamiltonian_parentChainInteraction_pvbs_of_two_le q (by omega) hN)
    (hamiltonian_parentChainInteraction_pvbs_long_gap q hq hl hlt)
  have hsub : ((l + 1 - 2 + 1 : ℕ) : ℝ) = (l : ℝ) := by
    exact_mod_cast (by omega : l + 1 - 2 + 1 = l)
  simpa only [parentChainInteraction, hsub] using h

/-- Uniform multi-particle open-chain spectral gap in the right-localized regime `1 < ‖q‖`,
covering every chain length `N ≥ 2`. -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_one_lt_norm
    (q : ℂ) (hq : 1 < ‖q‖) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  obtain ⟨l, hl, hlt⟩ := exists_pvbs_martingale_overlap q hq
  obtain ⟨κ, _, hκ, _, hLocal, _⟩ :=
    exists_pos_toMatrix'_parentInteraction_hamiltonian_parentChainInteraction_comparison
      (pvbsTensor q) (ker_hamiltonian_parentChainInteraction_pvbs q (by omega : 2 ≤ l + 1))
  have hsqrt : 0 < Real.sqrt ((l + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hγ0 : 0 < κ * (1 - ‖q‖⁻¹ ^ l * Real.sqrt ((l + 1 : ℕ) : ℝ)) ^ 2 / l := by
    have hpos : 0 < 1 - ‖q‖⁻¹ ^ l * Real.sqrt ((l + 1 : ℕ) : ℝ) :=
      sub_pos.mpr ((lt_div_iff₀ hsqrt).mp hlt)
    positivity
  obtain ⟨γ, hγ, hAll⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ => ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun N _ _ hle hgap => ManyBody.forall_hasEigenvalue_mono hle hgap)
    (fun N => ManyBody.exists_pos_forall_hasEigenvalue
      (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N))
    hγ0 (M := l + 1) fun N hN =>
      (ManyBody.isGapped_zero_iff.mp
        (isGapped_hamiltonian_parentChainInteraction_pvbs_of_local_comparison
          q hq0 hl hN hlt hκ hLocal)).2
  exact ⟨γ, hγ, fun {N} hN => ManyBody.isGapped_zero_iff.mpr
    ⟨groundSpace_hamiltonian_parentChainInteraction_pvbs_ne_bot q hN, hAll N⟩⟩

/-- **Full open-chain multi-particle uniform spectral gap for the one-species PVBS model:**
for every noncritical complex parameter `q : ℂ` (`‖q‖ ≠ 1`), there exists `γ > 0` such that the
canonical nearest-neighbour open-chain PVBS parent Hamiltonian on `N` sites is gapped above `0`
with gap `γ` across all particle-number sectors for every `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8);
Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1(i). -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs
    (q : ℂ) (hq : ‖q‖ ≠ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ := by
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨1, zero_lt_one, fun hN => isGapped_hamiltonian_parentChainInteraction_pvbs_zero hN⟩
  · rcases lt_or_gt_of_ne hq with hlt | hgt
    · have hinv : 1 < ‖q⁻¹‖ := by
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hlt
      obtain ⟨γ, hγ, hgap⟩ :=
        exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_one_lt_norm q⁻¹ hinv
      exact ⟨γ, hγ, fun hN =>
        (isGapped_hamiltonian_parentChainInteraction_pvbs_inv_iff q hq0 hN γ).mpr (hgap hN)⟩
    · exact exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_one_lt_norm q hgt

/-- At every unit-modulus parameter `‖q‖ = 1` (arbitrary phase), the open-chain PVBS parent
Hamiltonian has no positive uniform spectral gap across all `N ≥ 2`. -/
theorem not_exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_norm_eq_one
    (q : ℂ) (hq : ‖q‖ = 1) :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ := by
  rintro ⟨γ, hγ, hgap⟩
  have ht : Tendsto (fun N : ℕ => 1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa [hq] using tendsto_pvbsOpenOneParticleGap q
  have hle : γ ≤ 0 := ge_of_tendsto ht (by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact hamiltonian_parentChainInteraction_pvbs_gap_le_open_oneParticle q hN (hgap hN))
  linarith

/-- Complete open-chain phase-diagram characterization for the one-species PVBS model: the
nearest-neighbour open-chain parent Hamiltonian has a uniform positive multi-particle spectral gap
across all `N ≥ 2` if and only if `‖q‖ ≠ 1`. -/
theorem exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_iff (q : ℂ) :
    (∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ}, 2 ≤ N →
      ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) ↔
      ‖q‖ ≠ 1 :=
  ⟨fun h h1 =>
      not_exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs_of_norm_eq_one q h1 h,
    exists_pos_isGapped_hamiltonian_parentChainInteraction_pvbs q⟩

end MPSTensor
