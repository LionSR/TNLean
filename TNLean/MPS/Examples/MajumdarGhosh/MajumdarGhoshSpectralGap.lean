/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhoshOpenGap

/-!
# Uniform spectral gap of the Majumdar–Ghosh chain and ring

Lifts the uniform even open-chain spectral gap `majumdarGhoshEvenOpenGap` from
`TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhoshOpenGap` to:

* All open chains `N ≥ 3` (even and odd) with explicit gap
  `majumdarGhoshOpenGap = (1 / 12)(1 - √(2 / 3))² > 1 / 360`.
* All even periodic rings `N ≥ 4` for the range-three parent Hamiltonian `H_{N,MG}^{(3)}`, via the
  exact zero-defect two-cut projector identity `P_A P_B = P_ring`, with explicit gap
  `majumdarGhoshPeriodicGap = (1 / 6)(1 - √(2 / 3))² > 1 / 180`.
* All even periodic rings `N ≥ 4` for the physical spin-`½` Majumdar–Ghosh Heisenberg Hamiltonian
  `H_N = ∑ S_i · S_{i+1} + ½ ∑ S_i · S_{i+2}` with explicit gap
  `majumdarGhoshHamiltonianGap = (1 / 8)(1 - √(2 / 3))² > 1 / 240` above `-3N / 8`.

## References

* Nachtergaele, arXiv:cond-mat/9601095, Section 3.1; arXiv:cond-mat/9410110, Theorem 2.1(ii).
* Affleck, Kennedy, Lieb, Tasaki, *Valence bond ground states in isotropic quantum
  antiferromagnets*, Comm. Math. Phys. 115 (1988), 477–528.
* Cirac, Pérez-García, Schuch, Verstraete, arXiv:2011.12127, Appendix A, lines 2397–2405.
-/

open scoped Matrix MatrixOrder BigOperators InnerProductSpace ComplexOrder ComplexConjugate
open Matrix Finset

noncomputable section

namespace MPSTensor

private lemma inner_cfg_eq {n : ℕ} (u v : EuclideanSpace ℂ (Cfg 2 n)) :
    ⟪u, v⟫_ℂ = ∑ σ : Cfg 2 n, v σ * conj (u σ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]

private lemma majumdarGhoshSinglet_antisymm (a b : Fin 2) :
    majumdarGhoshSinglet a b = -majumdarGhoshSinglet b a := by
  fin_cases a <;> fin_cases b <;> simp [majumdarGhoshSinglet, majumdarGhoshSingletY]

private lemma singlet_symm_decomp (g : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) :
    g a b = ((g 1 0 - g 0 1) / (2 * Complex.invSqrtTwo)) * majumdarGhoshSinglet a b +
      (g a b + g b a) / 2 := by
  have hs := Complex.invSqrtTwo_ne_zero
  fin_cases a <;> fin_cases b <;>
    simp [majumdarGhoshSinglet, majumdarGhoshSingletY] <;> field_simp [hs] <;> ring

private lemma pairProduct_append_of_even {α : Type*} (f : α → α → ℂ) :
    ∀ {l₁ : List α}, Even l₁.length → ∀ l₂ : List α,
      pairProduct f (l₁ ++ l₂) = pairProduct f l₁ * pairProduct f l₂
  | [], _, _ => by simp
  | [_], h, _ => by simp at h
  | a :: b :: t, h, l₂ => by
      have ht : Even t.length := by
        simpa [Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add_one] using h
      simp only [List.cons_append, pairProduct_cons_cons, pairProduct_append_of_even f ht l₂,
        mul_assoc]

private lemma list_ofFn_inner_append {m n : ℕ} (τ : Fin (m + 1) → Fin 2)
    (ω : Fin (n + 1) → Fin 2) :
    (List.ofFn fun j : Fin (m + n) =>
        Fin.append (m := m + 1) (n := n + 1) τ ω (Fin.cast (by omega) j.succ.castSucc)) =
      List.ofFn (Fin.tail τ) ++ List.ofFn (Fin.init ω) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_; rw [List.getElem_ofFn]
  have hi' : i < m + n := by simpa using hi
  by_cases h : i < m
  · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn,
      show Fin.cast (by omega) (⟨i, hi'⟩ : Fin (m + n)).succ.castSucc =
        Fin.castAdd (n + 1) ⟨i + 1, by omega⟩ from Fin.ext (by simp), Fin.append_left]; rfl
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn,
      show Fin.cast (by omega) (⟨i, hi'⟩ : Fin (m + n)).succ.castSucc =
        Fin.natAdd (m + 1) ⟨i - m, by omega⟩ from Fin.ext (by simp; omega), Fin.append_right]
    exact congrArg ω (Fin.ext (by simp))

/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

/-! ### Section 1: Uniform open-chain spectral gap for all lengths `N ≥ 3` -/

/-- Explicit uniform spectral gap `(1 / 12)(1 - √(2 / 3))² > 1 / 360` for open chains `N ≥ 3`. -/
def majumdarGhoshOpenGap : ℝ := majumdarGhoshEvenOpenGap / 4

theorem majumdarGhoshOpenGap_gt_inv_360 : (1 / 360 : ℝ) < majumdarGhoshOpenGap := by
  rw [majumdarGhoshOpenGap]; linarith only [majumdarGhoshEvenOpenGap_gt_inv_90]

theorem majumdarGhoshOpenGap_pos : 0 < majumdarGhoshOpenGap :=
  lt_trans (by norm_num) majumdarGhoshOpenGap_gt_inv_360

/-- **Uniform open-chain spectral gap of the Majumdar–Ghosh parent Hamiltonian:** for every
`N ≥ 3`, every nonzero eigenvalue of `H_{N,MG}^{(3)}` is at least
`majumdarGhoshOpenGap = (1 / 12)(1 - √(2 / 3))² > 1 / 360`.
Source: Nachtergaele, arXiv:cond-mat/9601095, Section 3.1; AKLT (1988). -/
theorem majumdarGhosh_parentChainInteraction_three_gap {N : ℕ} (hN : 3 ≤ N) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 N).hamiltonian) μ →
        μ = 0 ∨ (majumdarGhoshOpenGap : ℂ) ≤ μ := by
  have hle_even : majumdarGhoshOpenGap ≤ majumdarGhoshEvenOpenGap := by
    rw [majumdarGhoshOpenGap]; linarith only [majumdarGhoshEvenOpenGap_pos]
  have hle_23 : majumdarGhoshEvenOpenGap ≤ 2 / 3 := by
    rw [majumdarGhoshEvenOpenGap]; have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hpos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3); nlinarith only [hsq, hpos]
  rcases Nat.even_or_odd N with he | ho
  · exact ManyBody.forall_hasEigenvalue_mono hle_even
      (majumdarGhosh_parentChainInteraction_three_gap_even he (by obtain ⟨k, rfl⟩ := he; omega))
  · rcases (show N = 3 ∨ 5 ≤ N by obtain ⟨k, rfl⟩ := ho; omega) with rfl | hN5
    · exact ManyBody.forall_hasEigenvalue_mono (hle_even.trans (hle_23.trans (by norm_num)))
        (unit_gap_hamiltonian_parentChainInteraction_self majumdarGhoshTensor 3)
    · obtain ⟨r, rfl⟩ : ∃ r, N = 2 * r + 5 := ⟨(N - 5) / 2, by obtain ⟨k, rfl⟩ := ho; omega⟩
      let A := majumdarGhoshTensor; let I := parentChainInteraction A 3 (2 * r + 5)
      let H := Matrix.toEuclideanLin I.hamiltonian
      let pL : Fin (2 * r + 5 + 1 - 3) → Prop := fun i => i.val + 3 ≤ 2 * r + 4
      let pR : Fin (2 * r + 5 + 1 - 3) → Prop :=
        fun i => 2 * r + 5 - 4 ≤ i.val ∧ i.val + 3 ≤ 2 * r + 5
      let HL := Matrix.toEuclideanLin (I.restrict pL).hamiltonian
      let HR := Matrix.toEuclideanLin (I.restrict pR).hamiltonian
      let G := (groundSpace A (2 * r + 5)).map
        (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) (2 * r + 5))).symm.toLinearMap
      have hnn := fun i => Matrix.nonneg_iff_posSemidef.mpr
        (posSemidef_parentChainInteraction_term A 3 (2 * r + 5) i)
      have hPL := Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_hamiltonian_restrict_parentChainInteraction A 3 (2 * r + 5) pL)
      have hPR := Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_hamiltonian_restrict_parentChainInteraction A 3 (2 * r + 5) pR)
      have hLL : HL ≤ H := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr
        (ManyBody.Interaction.hamiltonian_restrict_le hnn pL)
      have hLR : HR ≤ H := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr
        (ManyBody.Interaction.hamiltonian_restrict_le hnn pR)
      have hU_eq : LinearMap.ker HL = openChainLeftGroundSpaceES A (2 * r + 4) := by
        rw [show HL = _ from rfl,
          ker_hamiltonian_prefix_parentChainInteraction_eq_range_leftBoundaryMapES
            A (R := 3) (n := 2 * r + 4) (r := 1)
            (majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega) (by omega))]
        ext v; rw [mem_range_leftBoundaryMapES_iff_rightFiber, mem_openChainLeftGroundSpaceES_iff]
        refine ⟨fun hv j => ?_, fun hv s => by
          rw [mem_map_groundSpace_iff, rightFiber_rightSpectatorConfigLinearIsometryEquiv_one]
          exact hv (s 0)⟩
        have hs := (mem_map_groundSpace_iff _ _ _).mp (hv (fun _ => j))
        change WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) (2 * r + 4))
            (ContinuousLinearMap.rightFiber
              (rightSpectatorConfigLinearIsometryEquiv (2 * r + 4) 1 v) (fun _ => j)) ∈ _ at hs
        rwa [rightFiber_rightSpectatorConfigLinearIsometryEquiv_one] at hs
      have hV_eq : LinearMap.ker HR = openChainTailGroundSpaceES A (2 * r + 1) 4 :=
        (ker_hamiltonian_restrict_parentChainInteraction_eq_of_local_kernel A
          (R := 3) (W := 4) (N := 2 * r + 5) (n := 2 * r + 5) (by omega) (by omega) (by omega)
          le_rfl (majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega)
            (by omega))).trans
          (ker_hamiltonian_restrict_parentChainInteraction_eq_openChainTailGroundSpaceES
            A (K := 2 * r + 1) (L := 4) (by omega))
      have hW_eq : LinearMap.ker H = G :=
        majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (R := 3) (N := 2 * r + 5)
          (by omega) (by omega)
      let S₀ : Set (EuclideanSpace ℂ (Cfg 2 (2 * r + 5))) :=
        {w | ∀ τ : Cfg 2 (2 * r + 1), ∃ t : Fin 2 → Fin 2 → ℂ, (∀ a b, t a b = t b a) ∧
          ∀ ω : Cfg 2 4, w (Fin.append (m := 2 * r + 1) (n := 4) τ ω) =
            majumdarGhoshSingletY (ω 0) (ω 1) * t (ω 2) (ω 3)}
      have hdecomp : ∀ v ∈ openChainLeftGroundSpaceES A (2 * r + 4), ∃ g ∈ G, v - g ∈ S₀ := by
        intro v hv; let s := majumdarGhoshSinglet; rw [mem_openChainLeftGroundSpaceES_iff] at hv
        choose α B hX using fun c : Fin 2 =>
          (majumdarGhosh_mem_groundSpace_even_iff (M := 2 * r + 2) ⟨r + 1, by omega⟩ _).mp (hv c)
        let lam (a : Fin 2) : ℂ := (B 0 a 1 - B 1 a 0) / (2 * Complex.invSqrtTwo)
        let g : EuclideanSpace ℂ (Cfg 2 (2 * r + 5)) := WithLp.toLp 2 fun σ =>
          lam (σ 0) * pairProduct s (List.ofFn (Fin.tail σ)) +
            α (σ (Fin.last (2 * r + 4))) * pairProduct s (List.ofFn (Fin.init σ))
        refine ⟨g, (mem_map_groundSpace_iff _ _ _).mpr
            (majumdarGhosh_mem_groundSpace_odd_of_form lam α _ fun _ => rfl),
          fun τ => ⟨fun d e => Complex.invSqrtTwo * pairProduct s (List.ofFn (Fin.tail τ)) *
            ((B e (τ 0) d + B d (τ 0) e) / 2), fun _ _ => by ring, fun ω => ?_⟩⟩
        let σ : Cfg 2 (2 * r + 5) := Fin.append (m := 2 * r + 1) (n := 4) τ ω
        let ω3 : Cfg 2 3 := ![ω 0, ω 1, ω 2]
        have hinit_eq : Fin.init σ = Fin.append (m := 2 * r + 1) (n := 3) τ ω3 := by
          have hω : ω = Fin.append (m := 3) (n := 1) ω3 ![ω 3] := by ext i; fin_cases i <;> rfl
          funext i
          have h1 : σ i.castSucc = Fin.append (m := 2 * r + 4) (n := 1)
              (Fin.append (m := 2 * r + 1) (n := 3) τ ω3) ![ω 3] i.castSucc := by
            rw [show σ = Fin.append (m := 2 * r + 1) (n := 4) τ
              (Fin.append (m := 3) (n := 1) ω3 ![ω 3]) from
              congrArg (Fin.append (m := 2 * r + 1) (n := 4) τ) hω]
            exact (congrFun (Fin.append_assoc τ ω3 ![ω 3]) i.castSucc).symm
          exact h1.trans (Fin.append_left _ _ i)
        have hinit : v σ = α (σ (Fin.last (2 * r + 4))) * pairProduct s (List.ofFn (Fin.init σ)) +
            B (σ (Fin.last (2 * r + 4))) (σ 0) (Fin.init σ (Fin.last (2 * r + 3))) * pairProduct s
              (List.ofFn fun k : Fin (2 * r + 2) => (Fin.init σ) k.succ.castSucc) := by
          have h1 := hX (σ (Fin.last (2 * r + 4))) (Fin.init σ)
          change v (Fin.snoc (Fin.init σ) (σ (Fin.last (2 * r + 4)))) = _ at h1
          rwa [Fin.snoc_init_self] at h1
        have h0 : σ 0 = τ 0 := (congrArg σ (Fin.ext rfl)).trans (Fin.append_left τ ω 0)
        have h2 : Fin.init σ (Fin.last (2 * r + 3)) = ω 2 := by
          rw [hinit_eq]; exact (congrArg _ (Fin.ext (by simp))).trans (Fin.append_right τ ω3 2)
        have h3 : σ (Fin.last (2 * r + 4)) = ω 3 :=
          (congrArg σ (Fin.ext (by simp))).trans (Fin.append_right τ ω 3)
        have htail_σ : List.ofFn (Fin.tail σ) =
            List.ofFn (Fin.tail τ) ++ [ω 0, ω 1, ω 2, ω 3] := by
          rw [List.ofFn_succ', List.concat_eq_append, show Fin.tail σ (Fin.last (2 * r + 3)) = ω 3
            from h3]
          simpa [List.ofFn_succ, Fin.init, Fin.tail] using
            congrArg (· ++ [ω 3]) (list_ofFn_inner_append (m := 2 * r) (n := 3) τ ω)
        have hmid : (List.ofFn fun k : Fin (2 * r + 2) => (Fin.init σ) k.succ.castSucc) =
            List.ofFn (Fin.tail τ) ++ [ω 0, ω 1] := by
          rw [hinit_eq]; simpa [ω3, List.ofFn_succ, Fin.init] using
            list_ofFn_inner_append (m := 2 * r) (n := 2) τ ω3
        change v σ - g σ = _
        rw [hinit]; change _ - (lam (σ 0) * pairProduct s (List.ofFn (Fin.tail σ)) + _) = _
        rw [h0, h2, h3, htail_σ, hmid, pairProduct_append_of_even s (by simp),
          pairProduct_append_of_even s (by simp)]
        simp only [pairProduct_cons_cons, pairProduct_nil, mul_one]
        have hsd := singlet_symm_decomp (fun d e => B e (τ 0) d) (ω 2) (ω 3)
        simp only [lam, s, majumdarGhoshSinglet] at hsd ⊢
        linear_combination (pairProduct majumdarGhoshSinglet (List.ofFn (Fin.tail τ)) *
          (Complex.invSqrtTwo * majumdarGhoshSingletY (ω 0) (ω 1))) * hsd
      have hDefect : ‖(LinearMap.ker H).starProjection -
          (LinearMap.ker HL).starProjection.comp (LinearMap.ker HR).starProjection‖ ≤
            (1 / 2 : ℝ) := by
        rw [norm_starProjection_sub_comp (hPR.ker_le_of_le hLR), hU_eq, hV_eq, hW_eq]
        have hpy := norm_starProjection_comp_sub_le_of_le_sup
          (openChainLeftGroundSpaceES A (2 * r + 4)) (openChainTailGroundSpaceES A (2 * r + 1) 4)
          G S₀ (by rw [← hW_eq, ← hU_eq]; exact hPL.ker_le_of_le hLL)
          (by rw [← hW_eq, ← hV_eq]; exact hPR.ker_le_of_le hLR)
          hdecomp (c := 1 / 4) (by norm_num) (by norm_num) fun w hw =>
            majumdarGhosh_norm_starProjection_openChainTailFour_le (2 * r + 1) hw
        rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hpy
      have hval : (majumdarGhoshEvenOpenGap / 2) * (1 - (1 / 2 : ℝ)) = majumdarGhoshOpenGap := by
        rw [majumdarGhoshOpenGap]; ring
      simpa only [hval] using forall_hasEigenvalue_of_two_sub_hamiltonians hPL hPR hLL hLR
        majumdarGhoshEvenOpenGap_pos.le (by norm_num : (1 / 2 : ℝ) < 1)
        (hamiltonian_prefix_parentChainInteraction_gap_of_local_gap A
          (R := 3) (n := 2 * r + 4) (q := 1) majumdarGhoshEvenOpenGap_pos
          (majumdarGhosh_parentChainInteraction_three_gap_even ⟨r + 2, by omega⟩ (by omega)))
        (ManyBody.forall_hasEigenvalue_mono hle_23
          (hamiltonian_restrict_parentChainInteraction_gap_of_local_gap A
            (R := 3) (W := 4) (N := 2 * r + 5) (n := 2 * r + 5) (by omega) (by omega) (by omega)
            le_rfl (κ := 2 / 3) (by norm_num) majumdarGhosh_parentChainInteraction_four_gap))
        hDefect

/-- The open-chain range-three Majumdar–Ghosh parent Hamiltonian is uniformly gapped above `0`
with gap `majumdarGhoshOpenGap` for every `N ≥ 3`. -/
theorem isGapped_hamiltonian_parentChainInteraction_majumdarGhosh {N : ℕ} (hN : 3 ≤ N) :
    ManyBody.IsGapped (parentChainInteraction majumdarGhoshTensor 3 N).hamiltonian 0
      majumdarGhoshOpenGap :=
  ManyBody.isGapped_zero_iff.mpr
    ⟨majumdarGhosh_groundSpace_parentChainInteraction_ne_bot (by omega) hN,
      majumdarGhosh_parentChainInteraction_three_gap hN⟩

/-! ### Section 2: Exact two-cut lift to even periodic rings (`N ≥ 4`) and Heisenberg Hamiltonian -/

section PeriodicRing

open Fin.CommRing

private lemma pairProduct_reverse : ∀ l : List (Fin 2), Even l.length →
    pairProduct majumdarGhoshSinglet l.reverse =
      (-1 : ℂ) ^ (l.length / 2) * pairProduct majumdarGhoshSinglet l
  | [], _ => by simp
  | [_], h => by simp at h
  | a :: b :: t, h => by
      have ht : Even t.length := by
        simpa [Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add_one] using h
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc,
        pairProduct_append_of_even _ (by simpa using ht), pairProduct_reverse t ht]
      simp only [List.singleton_append, pairProduct_cons_cons, pairProduct_nil, mul_one,
        List.length_cons, majumdarGhoshSinglet_antisymm b a]
      rw [show (t.length + 1 + 1) / 2 = t.length / 2 + 1 by omega, pow_succ]; ring

private lemma sum_eq_zero_of_invol {α : Type*} [Fintype α] (e : Equiv.Perm α) (f : α → ℂ)
    (hf : ∀ x, f (e x) = -f x) : ∑ x, f x = 0 := by
  have h : ∑ x, f (e x) = ∑ x, f x := Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp_rw [hf, Finset.sum_neg_distrib] at h; linear_combination -h / 2

private lemma isPositive_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) {A : E →ₗ[ℂ] E} (hA : A.IsPositive) : (e.toLinearEquiv.conj A).IsPositive :=
  ⟨fun x y => by
    change ⟪e (A (e.symm x)), y⟫_ℂ = ⟪x, e (A (e.symm y))⟫_ℂ
    rw [← e.symm.inner_map_map, e.symm_apply_apply, hA.isSymmetric, ← e.inner_map_map,
      e.apply_symm_apply],
   fun x => by
    change 0 ≤ (⟪e (A (e.symm x)), x⟫_ℂ).re
    rw [← e.symm.inner_map_map, e.symm_apply_apply]; exact hA.2 _⟩

private def cyclicShiftTwoEquiv (N : ℕ) [NeZero N] :
    EuclideanSpace ℂ (Cfg 2 N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Cfg 2 N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun σ j => σ (j - 2), invFun := fun σ j => σ (j + 2)
      left_inv := fun σ => by ext j; simp
      right_inv := fun σ => by ext j; simp }

private lemma cyclicShiftTwoEquiv_conj_ring {N : ℕ} (hN : 3 ≤ N) [NeZero N] :
    (cyclicShiftTwoEquiv N).toLinearEquiv.conj
        (Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian) =
      Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian := by
  have hfwd (k : Fin N) (r : ℕ) : cyclicForwardSite k r = k + (r : Fin N) :=
    Fin.ext (by simp [cyclicForwardSite, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod])
  have hswap (a b : Fin N) (σ : Cfg 2 N) :
      (fun j => ((fun l => σ (l + 2)) ∘ Equiv.swap a b) (j - 2)) =
        σ ∘ Equiv.swap (a + 2) (b + 2) := by
    ext j; simp only [Function.comp_apply]
    by_cases h1 : j = a + 2
    · subst h1; simp [Equiv.swap_apply_left]
    · by_cases h2 : j = b + 2
      · subst h2; simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (eq_add_of_sub_eq h))
            (fun h => h2 (eq_add_of_sub_eq h))]
  simp only [ManyBody.Interaction.hamiltonian, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight (2 : Fin N)) _ _ fun i =>
    LinearMap.ext fun v => PiLp.ext fun σ => ?_
  change Matrix.toEuclideanLin ((parentRingInteraction majumdarGhoshTensor 3 N).term i)
    ((cyclicShiftTwoEquiv N).symm v) (fun j => σ (j + 2)) =
    Matrix.toEuclideanLin ((parentRingInteraction majumdarGhoshTensor 3 N).term (i + 2)) v σ
  rw [majumdarGhosh_parentRingInteraction_three_term_apply hN,
    majumdarGhosh_parentRingInteraction_three_term_apply hN]
  have hsymm (u : EuclideanSpace ℂ (Cfg 2 N)) (τ : Cfg 2 N) :
      (cyclicShiftTwoEquiv N).symm u τ = u (fun j => τ (j - 2)) := by simp [cyclicShiftTwoEquiv]
  simp only [hsymm, hfwd, Nat.cast_one, Nat.cast_ofNat, hswap, add_right_comm i 1 2]

private lemma open_le_ring_hamiltonian {N : ℕ} [NeZero N] :
    Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 N).hamiltonian ≤
      Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian := by
  rw [Matrix.toEuclideanLin_le_toEuclideanLin_iff]
  have hle := Finset.sum_le_univ_sum_of_nonneg
    (fun i : Fin N => Matrix.nonneg_iff_posSemidef.mpr
      (posSemidef_parentRingInteraction_term majumdarGhoshTensor 3 i))
    (s := Finset.univ.filter fun i : Fin N => i.val + 3 ≤ N)
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ] at hle
  rw [parentChainInteraction,
    ManyBody.Interaction.hamiltonian_chainTranslates_eq_sum_nonwrappingStart _ (by omega : 0 < 3)]
  exact hle

private def boundaryTripletSet (r : ℕ) : Set (EuclideanSpace ℂ (Cfg 2 (2 * r + 4))) :=
  {v | ∃ t : Fin 2 → Fin 2 → ℂ, (∀ a b, t a b = t b a) ∧
    ∀ σ : Cfg 2 (2 * r + 4), v σ = t (σ 0) (σ (Fin.last (2 * r + 3))) *
      pairProduct majumdarGhoshSinglet (List.ofFn fun k : Fin (2 * r + 2) => σ k.succ.castSucc)}

private lemma pairCoveringOdd_eq {r : ℕ} (σ : Cfg 2 (2 * r + 4)) :
    pairCoveringOdd majumdarGhoshSinglet σ =
      pairProduct majumdarGhoshSinglet (List.ofFn fun k : Fin (2 * r + 2) => σ k.succ.castSucc) *
        majumdarGhoshSinglet (σ (Fin.last (2 * r + 3))) (σ 0) := by
  rw [← pairProduct_rotate_ofFn_eq_pairCoveringOdd _ ⟨r + 2, by omega⟩]
  have hrot : (List.ofFn σ).rotate 1 = (List.ofFn fun k : Fin (2 * r + 2) => σ k.succ.castSucc) ++
      [σ (Fin.last (2 * r + 3)), σ 0] := by
    rw [List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero, List.ofFn_succ',
      List.concat_eq_append, List.append_assoc]; rfl
  rw [hrot, pairProduct_append_of_even _ (by rw [List.length_ofFn]; exact ⟨r + 1, by omega⟩)]; simp

private lemma boundaryTripletSet_orth_ring {r : ℕ} {v : EuclideanSpace ℂ (Cfg 2 (2 * r + 4))}
    (hv : v ∈ boundaryTripletSet r) :
    v ∈ (LinearMap.ker (Matrix.toEuclideanLin
      (parentRingInteraction majumdarGhoshTensor 3 (2 * r + 4)).hamiltonian))ᗮ := by
  obtain ⟨t, ht, hvf⟩ := hv; rw [Submodule.mem_orthogonal]; intro w hw
  have hN : Even (2 * r + 4) := ⟨r + 2, by omega⟩
  have hw_span : WithLp.ofLp w ∈ Submodule.span ℂ
      {(pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) (2 * r + 4)),
        pairCoveringOdd majumdarGhoshSinglet} := by
    rw [← majumdarGhosh_ker_parentHamiltonian_eq_span hN (by omega), LinearMap.mem_ker]
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] at hw; exact hw
  obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hw_span
  have hrev_list {n : ℕ} (σ : Cfg 2 n) : List.ofFn (σ ∘ Fin.rev) = (List.ofFn σ).reverse := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply]
    exact congrArg σ (Fin.ext (by simp [Fin.rev]; omega))
  have hrev_mid (σ : Cfg 2 (2 * r + 4)) :
      (List.ofFn fun k : Fin (2 * r + 2) => (σ ∘ Fin.rev) k.succ.castSucc) =
        (List.ofFn fun k : Fin (2 * r + 2) => σ k.succ.castSucc).reverse := by
    rw [← hrev_list]; congr 1; funext k; exact congrArg σ (Fin.ext (by simp [Fin.rev]; omega))
  have hv_rev (σ : Cfg 2 (2 * r + 4)) : v (σ ∘ Fin.rev) = (-1 : ℂ) ^ (r + 1) * v σ := by
    rw [hvf, hvf, hrev_mid,
      pairProduct_reverse _ (by rw [List.length_ofFn]; exact ⟨r + 1, by omega⟩)]
    simp only [Function.comp_apply, Fin.rev_zero, Fin.rev_last, ht (σ (Fin.last (2 * r + 3))) (σ 0),
      List.length_ofFn, show (2 * r + 2) / 2 = r + 1 by omega]; ring
  have hw_rev (σ : Cfg 2 (2 * r + 4)) : w (σ ∘ Fin.rev) = (-1 : ℂ) ^ (r + 2) * w σ := by
    have hwa (τ : Cfg 2 (2 * r + 4)) : w τ = α * pairCoveringEven majumdarGhoshSinglet τ +
        β * pairCoveringOdd majumdarGhoshSinglet τ := by
      simpa [Pi.add_apply, Pi.smul_apply] using (congrFun hab τ).symm
    rw [hwa, hwa, ← pairProduct_ofFn_eq_pairCoveringEven _ hN,
      ← pairProduct_ofFn_eq_pairCoveringEven _ hN, pairCoveringOdd_eq, pairCoveringOdd_eq,
      hrev_list, hrev_mid,
      pairProduct_reverse _ (by rw [List.length_ofFn]; exact ⟨r + 2, by omega⟩),
      pairProduct_reverse _ (by rw [List.length_ofFn]; exact ⟨r + 1, by omega⟩)]
    simp only [Function.comp_apply, Fin.rev_zero, Fin.rev_last, List.length_ofFn,
      show (2 * r + 4) / 2 = r + 2 by omega, show (2 * r + 2) / 2 = r + 1 by omega,
      majumdarGhoshSinglet_antisymm (σ 0) (σ (Fin.last (2 * r + 3))), pow_succ]; ring
  rw [inner_cfg_eq]
  refine sum_eq_zero_of_invol (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))) _ fun σ => ?_
  change v (σ ∘ Fin.rev) * conj (w (σ ∘ Fin.rev)) = -(v σ * conj (w σ))
  rw [hv_rev, hw_rev, map_mul, map_pow, map_neg, map_one]
  have hp : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 2) = -1 := by
    rw [← pow_add, show r + 1 + (r + 2) = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  linear_combination (v σ * conj (w σ)) * hp

/-- **Exact two-cut projection identity on even periodic rings (`N ≥ 4`):** the open-chain ground
projection `P_A` and its two-site cyclic shift `P_B = T² P_A T⁻²` satisfy `P_A P_B = P_ring` with
zero projector defect. -/
theorem majumdarGhosh_ring_two_cut_projection_mul {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    [NeZero N] :
    let H_ring := Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian
    let H_A := Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 N).hamiltonian
    let H_B := (cyclicShiftTwoEquiv N).toLinearEquiv.conj H_A
    (LinearMap.ker H_A).starProjection.comp (LinearMap.ker H_B).starProjection =
      (LinearMap.ker H_ring).starProjection := by
  dsimp only
  obtain ⟨r, rfl⟩ : ∃ r, N = 2 * r + 4 := ⟨(N - 4) / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  have hN' : Even (2 * r + 4) := ⟨r + 2, by omega⟩
  let H_ring := Matrix.toEuclideanLin
    (parentRingInteraction majumdarGhoshTensor 3 (2 * r + 4)).hamiltonian
  let H_A := Matrix.toEuclideanLin
    (parentChainInteraction majumdarGhoshTensor 3 (2 * r + 4)).hamiltonian
  let H_B := (cyclicShiftTwoEquiv (2 * r + 4)).toLinearEquiv.conj H_A
  let W := LinearMap.ker H_ring; let U := LinearMap.ker H_A; let V := LinearMap.ker H_B
  have hconj_ring := cyclicShiftTwoEquiv_conj_ring (N := 2 * r + 4) (by omega)
  have hV_eq : V = U.map (cyclicShiftTwoEquiv (2 * r + 4)).toLinearMap :=
    (cyclicShiftTwoEquiv (2 * r + 4)).ker_eq_map_of_conj H_A H_B rfl
  have hU_decomp : ∀ v ∈ U, ∃ w ∈ W, v - w ∈ boundaryTripletSet r := by
    intro v hv
    rw [show U = LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction majumdarGhoshTensor 3 (2 * r + 4)).hamiltonian) from rfl,
      majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega) (by omega),
      mem_map_groundSpace_iff] at hv
    obtain ⟨c, t, hvt⟩ :=
      (majumdarGhosh_mem_groundSpace_even_iff (M := 2 * r + 2) ⟨r + 1, by omega⟩ _).mp hv
    let lam : ℂ := (t 1 0 - t 0 1) / (2 * Complex.invSqrtTwo)
    let w : EuclideanSpace ℂ (Cfg 2 (2 * r + 4)) := WithLp.toLp 2
      (c • (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) (2 * r + 4)) +
        (-lam) • pairCoveringOdd majumdarGhoshSinglet)
    refine ⟨w, ?_, fun a b => (t a b + t b a) / 2, fun _ _ => by ring, fun σ => ?_⟩
    · have h1 : WithLp.ofLp w ∈ LinearMap.ker (Matrix.toLin'
          (parentRingInteraction majumdarGhoshTensor 3 (2 * r + 4)).hamiltonian) := by
        rw [majumdarGhosh_ker_parentHamiltonian_eq_span hN' (by omega), Submodule.mem_span_pair]
        exact ⟨c, -lam, rfl⟩
      rw [LinearMap.mem_ker] at h1 ⊢; rw [Matrix.toLpLin_apply, WithLp.toLp_eq_zero]; exact h1
    · change v σ - (c * pairCoveringEven majumdarGhoshSinglet σ +
        (-lam) * pairCoveringOdd majumdarGhoshSinglet σ) = _
      rw [show v σ = _ from hvt σ, ← pairProduct_ofFn_eq_pairCoveringEven _ hN', pairCoveringOdd_eq,
        singlet_symm_decomp t (σ 0) (σ (Fin.last (2 * r + 3))),
        majumdarGhoshSinglet_antisymm (σ (Fin.last (2 * r + 3))) (σ 0)]
      simp only [lam]; ring
  have hshift_W (w : EuclideanSpace ℂ (Cfg 2 (2 * r + 4))) :
      w ∈ W ↔ cyclicShiftTwoEquiv (2 * r + 4) w ∈ W :=
    (cyclicShiftTwoEquiv (2 * r + 4)).mem_ker_iff_of_conj H_ring H_ring hconj_ring w
  have hWU : W ≤ U := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentChainInteraction majumdarGhoshTensor 3 (2 * r + 4))).ker_le_of_le
    open_le_ring_hamiltonian
  have hWV : W ≤ V := fun w hw => by
    rw [hV_eq]; refine ⟨(cyclicShiftTwoEquiv (2 * r + 4)).symm w, hWU ((hshift_W _).mpr ?_),
      (cyclicShiftTwoEquiv (2 * r + 4)).apply_symm_apply w⟩
    rwa [LinearIsometryEquiv.apply_symm_apply]
  have hT_orth_shiftT : ∀ x ∈ boundaryTripletSet r, ∀ y ∈ boundaryTripletSet r,
      ⟪cyclicShiftTwoEquiv (2 * r + 4) y, x⟫_ℂ = 0 := by
    rintro x ⟨tx, _, hxf⟩ y ⟨ty, hty, hyf⟩
    let s1 : Fin (2 * r + 4) := ⟨1, by omega⟩; let s2 : Fin (2 * r + 4) := ⟨2, by omega⟩
    let sw12 : Equiv.Perm (Fin (2 * r + 4)) := Equiv.swap s1 s2
    have h2v : (2 : Fin (2 * r + 4)).val = 2 := by
      simp [Nat.mod_eq_of_lt (by omega : 2 < 2 * r + 4)]
    have h0_2 : (0 : Fin (2 * r + 4)) + 2 = s2 := Fin.ext (by simp [s2])
    have hl_2 : Fin.last (2 * r + 3) + 2 = s1 := Fin.ext (by
      simp only [s1, Fin.val_add, Fin.val_last, h2v]
      rw [show 2 * r + 3 + 2 = (2 * r + 4) + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)])
    have hsw (a : Fin (2 * r + 4)) (h1 : a.val ≠ 1) (h2 : a.val ≠ 2) : sw12 a = a :=
      Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h))
        (fun h => h2 (congrArg Fin.val h))
    have hne_mid (k : Fin (2 * r + 2)) (c : ℕ) (hc : c = 1 ∨ c = 2) :
        (k.succ.castSucc + (2 : Fin (2 * r + 4))).val ≠ c := by
      rw [Fin.val_add, h2v]; simp only [Fin.val_castSucc, Fin.val_succ]
      change (k.val + 1 + 2) % (2 * r + 4) ≠ c
      by_cases hk : k.val + 3 < 2 * r + 4
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show k.val + 1 + 2 = 2 * r + 4 by omega, Nat.mod_self]; omega
    rw [inner_cfg_eq]
    refine sum_eq_zero_of_invol (Equiv.arrowCongr sw12 (Equiv.refl (Fin 2))) _ fun σ => ?_
    have hx_anti : x (σ ∘ sw12) = -x σ := by
      rw [hxf, hxf]
      have hmid (f : Cfg 2 (2 * r + 4)) :
          (List.ofFn fun k : Fin (2 * r + 2) => f k.succ.castSucc) =
          f s1 :: f s2 :: List.ofFn (fun k : Fin (2 * r) => f k.succ.succ.succ.castSucc) := by
        simp only [List.ofFn_succ]; rfl
      have htail : (fun k : Fin (2 * r) => (σ ∘ sw12) k.succ.succ.succ.castSucc) =
          fun k : Fin (2 * r) => σ k.succ.succ.succ.castSucc :=
        funext fun k => congrArg σ (hsw _ (by simp) (by simp))
      rw [hmid, hmid, htail, pairProduct_cons_cons, pairProduct_cons_cons]
      simp only [Function.comp_apply, hsw 0 (by simp) (by simp),
        hsw (Fin.last (2 * r + 3)) (by rw [Fin.val_last]; omega) (by rw [Fin.val_last]; omega),
        sw12, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [majumdarGhoshSinglet_antisymm]; ring
    have hy_sym : cyclicShiftTwoEquiv (2 * r + 4) y (σ ∘ sw12) =
        cyclicShiftTwoEquiv (2 * r + 4) y σ := by
      change y (fun j => (σ ∘ sw12) (j + 2)) = y (fun j => σ (j + 2))
      rw [hyf, hyf, h0_2, hl_2]
      have hmid : (fun k : Fin (2 * r + 2) => (σ ∘ sw12) (k.succ.castSucc + 2)) =
          fun k : Fin (2 * r + 2) => σ (k.succ.castSucc + 2) :=
        funext fun k => congrArg σ (hsw _ (hne_mid k 1 (Or.inl rfl)) (hne_mid k 2 (Or.inr rfl)))
      rw [hmid]; simp only [Function.comp_apply, sw12, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hty (σ s1) (σ s2)]
    change x (σ ∘ sw12) * conj (cyclicShiftTwoEquiv (2 * r + 4) y (σ ∘ sw12)) = _
    rw [hx_anti, hy_sym, neg_mul]
  have hzero : ‖W.starProjection - U.starProjection.comp V.starProjection‖ ≤ 0 := by
    rw [norm_starProjection_sub_comp hWV]
    simpa only [Real.sqrt_zero] using norm_starProjection_comp_sub_le_of_le_sup U V W
      (boundaryTripletSet r) hWU hWV hU_decomp (c := 0) le_rfl zero_le_one fun t ht => by
        have hVt : V.starProjection t = 0 := by
          rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]; intro y hy
          rw [hV_eq] at hy; obtain ⟨u, huU, rfl⟩ := hy
          obtain ⟨w₀, hw₀, ht₀⟩ := hU_decomp u huU
          rw [show u = w₀ + (u - w₀) by abel, map_add, inner_add_left]
          change ⟪cyclicShiftTwoEquiv (2 * r + 4) w₀, t⟫_ℂ +
            ⟪cyclicShiftTwoEquiv (2 * r + 4) (u - w₀), t⟫_ℂ = 0
          rw [(Submodule.mem_orthogonal W t).mp (boundaryTripletSet_orth_ring ht) _
              ((hshift_W w₀).mp hw₀), hT_orth_shiftT t ht (u - w₀) ht₀, add_zero]
        simp [hVt]
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm

/-- Explicit periodic parent gap `(1 / 6)(1 - √(2 / 3))² > 1 / 180` on even rings `N ≥ 4`. -/
def majumdarGhoshPeriodicGap : ℝ := majumdarGhoshEvenOpenGap / 2

theorem majumdarGhoshPeriodicGap_gt_inv_180 : (1 / 180 : ℝ) < majumdarGhoshPeriodicGap := by
  rw [majumdarGhoshPeriodicGap]; linarith only [majumdarGhoshEvenOpenGap_gt_inv_90]

theorem majumdarGhoshPeriodicGap_pos : 0 < majumdarGhoshPeriodicGap :=
  lt_trans (by norm_num) majumdarGhoshPeriodicGap_gt_inv_180

/-- **Uniform periodic spectral gap of the Majumdar–Ghosh parent Hamiltonian:** on every even
ring `N ≥ 4`, every nonzero eigenvalue of `H_{N,MG}^{(3)}` is at least
`majumdarGhoshPeriodicGap = (1 / 6)(1 - √(2 / 3))² > 1 / 180`. -/
theorem majumdarGhosh_parentRingInteraction_three_gap_even {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian) μ →
        μ = 0 ∨ (majumdarGhoshPeriodicGap : ℂ) ≤ μ := by
  have : NeZero N := ⟨by omega⟩
  let H_ring := Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian
  let H_A := Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 N).hamiltonian
  let H_B := (cyclicShiftTwoEquiv N).toLinearEquiv.conj H_A
  have hPA := Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentChainInteraction majumdarGhoshTensor 3 N)
  have hPB : H_B.IsPositive := isPositive_conj (cyclicShiftTwoEquiv N) hPA
  have hLA : H_A ≤ H_ring := open_le_ring_hamiltonian
  have hLB : H_B ≤ H_ring := by
    rw [LinearMap.le_def, show H_ring - H_B = (cyclicShiftTwoEquiv N).toLinearEquiv.conj
      (H_ring - H_A) by rw [map_sub, cyclicShiftTwoEquiv_conj_ring (N := N) (by omega)]]
    exact isPositive_conj (cyclicShiftTwoEquiv N) ((LinearMap.le_def ..).mp hLA)
  have hGapA := majumdarGhosh_parentChainInteraction_three_gap_even hN hN4
  have hDefect : ‖(LinearMap.ker H_ring).starProjection -
      (LinearMap.ker H_A).starProjection.comp (LinearMap.ker H_B).starProjection‖ ≤ (0 : ℝ) := by
    rw [majumdarGhosh_ring_two_cut_projection_mul hN hN4, sub_self, norm_zero]
  simpa only [sub_zero, mul_one, majumdarGhoshPeriodicGap] using
    forall_hasEigenvalue_of_two_sub_hamiltonians hPA hPB hLA hLB majumdarGhoshEvenOpenGap_pos.le
      zero_lt_one hGapA
      (fun μ hμ => hGapA μ
        (((cyclicShiftTwoEquiv N).hasEigenvalue_iff_of_conj H_A H_B rfl μ).mpr hμ)) hDefect

/-- The range-three periodic Majumdar–Ghosh parent Hamiltonian is uniformly gapped above `0`
with gap `majumdarGhoshPeriodicGap` on every even ring `N ≥ 4`. -/
theorem isGapped_hamiltonian_parentRingInteraction_majumdarGhosh {N : ℕ}
    (hN : Even N) (hN4 : 4 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.IsGapped (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian 0
      majumdarGhoshPeriodicGap := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.isGapped_zero_iff]
  refine ⟨?_, majumdarGhosh_parentRingInteraction_three_gap_even hN hN4⟩
  rw [ManyBody.groundSpace_zero]; intro hbot
  have h1 : (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ∈
      LinearMap.ker
        (Matrix.toLin' (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian) := by
    rw [majumdarGhosh_ker_parentHamiltonian_eq_span hN hN4]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hmem : WithLp.toLp 2 (pairCoveringEven majumdarGhoshSinglet : NSiteSpace (Fin 2) N) ∈
      LinearMap.ker
        (Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian) := by
    rw [LinearMap.mem_ker] at h1 ⊢
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.toLp_eq_zero]; exact h1
  rw [hbot, Submodule.mem_bot] at hmem
  exact (majumdarGhosh_pairCovering_linearIndependent hN hN4).ne_zero 0
    (by simpa [WithLp.toLp_eq_zero] using hmem)

end PeriodicRing

/-- Explicit uniform spectral gap `(1 / 8)(1 - √(2 / 3))² > 1 / 240` for the physical spin-`½`
Heisenberg Majumdar–Ghosh Hamiltonian on every even periodic ring `N ≥ 4`. -/
def majumdarGhoshHamiltonianGap : ℝ := (3 / 4 : ℝ) * majumdarGhoshPeriodicGap

theorem majumdarGhoshHamiltonianGap_gt_inv_240 : (1 / 240 : ℝ) < majumdarGhoshHamiltonianGap := by
  rw [majumdarGhoshHamiltonianGap]; linarith only [majumdarGhoshPeriodicGap_gt_inv_180]

theorem majumdarGhoshHamiltonianGap_pos : 0 < majumdarGhoshHamiltonianGap :=
  lt_trans (by norm_num) majumdarGhoshHamiltonianGap_gt_inv_240

/-- **Uniform spectral gap of the physical Majumdar–Ghosh Heisenberg Hamiltonian:** on every even
periodic ring of `N ≥ 4` spin-`½` sites, every eigenvalue `μ` of
`H_N = ∑ S_i · S_{i+1} + ½ ∑ S_i · S_{i+2}` is either the ground energy `-3N / 8` or real and at
least `-3N / 8 + majumdarGhoshHamiltonianGap` (`> -3N / 8 + 1 / 240`).
Source: Affleck–Kennedy–Lieb–Tasaki (1988); Nachtergaele, arXiv:cond-mat/9601095, Section 3.1;
Cirac et al., arXiv:2011.12127, Appendix A, lines 2397–2405. -/
theorem majumdarGhoshHamiltonian_spectral_gap {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (majumdarGhoshHamiltonian N) μ) :
    μ = (-(3 * N / 8 : ℝ) : ℂ) ∨
      ((-(3 * N / 8 : ℝ) + majumdarGhoshHamiltonianGap : ℝ) : ℂ) ≤ μ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hid := LinearMap.congr_fun
    (majumdarGhoshHamiltonian_add_eq_parentHamiltonian (N := N) (by omega)) v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hv.apply_eq_smul] at hid
  have hP_eig : Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian)
      ((4 / 3 : ℂ) * (μ + (3 * N / 8 : ℂ))) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 v)
      ⟨?_, by simpa [WithLp.toLp_eq_zero] using hv.right⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    ext σ; have hσ := congrFun hid σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply',
        Matrix.mulVecLin_apply] at hσ
    simp only [PiLp.smul_apply, smul_eq_mul]
    change ((parentRingInteraction majumdarGhoshTensor 3 N).hamiltonian *ᵥ v) σ = _
    linear_combination (4 / 3 : ℂ) * hσ.symm
  rcases majumdarGhosh_parentRingInteraction_three_gap_even hN hN4 _ hP_eig with h0 | hge
  · left; have h0' : μ + (3 * N / 8 : ℂ) = 0 := by linear_combination (3 / 4 : ℂ) * h0
    push_cast; linear_combination h0'
  · right; rw [Complex.le_def] at hge ⊢
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, majumdarGhoshHamiltonianGap] at hge ⊢
    norm_num at hge ⊢; exact ⟨by linarith only [hge.1, hge], by linarith only [hge.2, hge]⟩

/-- The physical spin-`½` Majumdar–Ghosh Hamiltonian is uniformly gapped above its ground energy
`-3N / 8` with gap `majumdarGhoshHamiltonianGap = (1 / 8)(1 - √(2 / 3))² > 1 / 240` on every even
periodic ring `N ≥ 4`. -/
theorem isGapped_majumdarGhoshHamiltonian {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ManyBody.IsGapped (LinearMap.toMatrix' (majumdarGhoshHamiltonian N))
      (-(3 * N / 8 : ℝ)) majumdarGhoshHamiltonianGap := by
  refine ⟨?_, fun μ hμ => ?_⟩
  · obtain ⟨v, hv⟩ := (majumdarGhoshHamiltonian_hasEigenvalue hN hN4).exists_hasEigenvector
    intro hbot
    have hmem : WithLp.toLp 2 v ∈
        ManyBody.groundSpace (LinearMap.toMatrix' (majumdarGhoshHamiltonian N))
          (-(3 * N / 8 : ℝ)) := by
      rw [ManyBody.mem_groundSpace_iff, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        LinearMap.toMatrix'_mulVec]
      ext σ; have hσ := congrFun hv.apply_eq_smul σ
      simp only [Pi.smul_apply, smul_eq_mul, PiLp.smul_apply] at hσ ⊢; push_cast; simpa using hσ
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv.right (by simpa [WithLp.toLp_eq_zero] using hmem)
  · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hμ' : Module.End.HasEigenvalue (majumdarGhoshHamiltonian N) μ := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := v.ofLp) ⟨?_, by simpa using hv.right⟩
      rw [Module.End.mem_eigenspace_iff]; have h := hv.apply_eq_smul
      rw [Matrix.toLpLin_apply, LinearMap.toMatrix'_mulVec] at h
      ext σ; simpa using congrArg (fun u : EuclideanSpace ℂ (Cfg 2 N) => u σ) h
    simpa only [Complex.ofReal_neg] using majumdarGhoshHamiltonian_spectral_gap hN hN4 hμ'

end MPSTensor

end
