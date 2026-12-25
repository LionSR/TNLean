/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.InstanceShortcuts
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhoshDimer
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.OpenChain
public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedProjections
public import TNLean.MPS.Tensor.GroundSpace.CyclicWindow
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhoshLowerBound
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenRangeComparison
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.WholeIncrementSpectatorTransport
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.Martingale.AbstractCriterion
import TNLean.MPS.Examples.MajumdarGhosh.MajumdarGhoshGroundSpace
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedOpenGap
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.SparseGroupedOpenGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicWindowPermutation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Even open-chain spectral gap of the Majumdar–Ghosh parent Hamiltonian

Proves an explicit, length-independent positive spectral gap lower bound for the frustration-free
range-three Majumdar–Ghosh parent Hamiltonian `H_{N,MG}^{(3)} = ∑_i P^{3/2}_{i,i+1,i+2}` on all
even open chains `N ≥ 4`, together with the open-boundary ground-space structure and the
four-site tail projection bound used to lift the gap to odd open chains and periodic rings:

* Exact open-boundary ground-space dimensions: `5` for even `N ≥ 4` and `4` for odd `N ≥ 3`,
  together with the singlet-dimer characterization on open chains.
* Exact four-site open-chain spectral gap `2 / 3` via a rank-eight sum-of-squares identity.
* Grouped Nachtergaele `C3′` bound `ε = 1 / √3 < 1 / √2` for `p = 2, 2p = 4`, yielding the
  range-four even open-chain gap `(1 - √(2 / 3))²` and the range-three even open-chain gap
  `majumdarGhoshEvenOpenGap = (1 / 3)(1 - √(2 / 3))² > 1 / 90` for all even `N ≥ 4`.
* Fiberwise four-site tail projection bound `‖P_tail w‖² ≤ (1 / 4) ‖w‖²` for vectors in the
  ground space of the leftmost `m + 3` sites that are orthogonal to the full ground space.

## References

* Nachtergaele, arXiv:cond-mat/9601095, Section 3.1; arXiv:cond-mat/9410110, Theorem 2.1(ii).
* Affleck, Kennedy, Lieb, Tasaki, *Valence bond ground states in isotropic quantum
  antiferromagnets*, Comm. Math. Phys. 115 (1988), 477–528.
* Cirac, Pérez-García, Schuch, Verstraete, arXiv:2011.12127, Appendix A, lines 2397–2405.
-/

@[expose] public section

open scoped Matrix MatrixOrder BigOperators InnerProductSpace ComplexOrder ComplexConjugate
open Matrix Finset

noncomputable section

namespace MPSTensor

/-! ### Section 1: Open-chain ground space and singlet-dimer characterization -/

private abbrev mgGroundES (N : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Cfg 2 N)) :=
  (groundSpace majumdarGhoshTensor N).map
    (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) N)).symm.toLinearMap

/-- For every range `R ≥ 3` and open-chain length `N ≥ R`, the kernel of the range-`R` open-chain
Majumdar–Ghosh parent Hamiltonian is the open-boundary MPS space `𝒢_N`.
Source: Nachtergaele, arXiv:cond-mat/9601095, Section 3.1. -/
theorem majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace {R N : ℕ}
    (hR : 3 ≤ R) (hRN : R ≤ N) :
    LinearMap.ker
        (Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor R N).hamiltonian) =
      (groundSpace majumdarGhoshTensor N).map
        (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) N)).symm.toLinearMap :=
  ker_hamiltonian_parentChainInteraction_eq_map_groundSpace_of_restriction_intersection
    majumdarGhoshTensor (by omega) hRN fun _ _ => majumdarGhosh_groundSpace_intersection (by omega)

private lemma majumdarGhoshGrading_eq_diagonal :
    majumdarGhoshGrading = diagonal ![1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma majumdarGhoshGrading_mul_single {i j : Fin 3} {c : ℂ}
    (h : (![1, -1, -1] : Fin 3 → ℂ) i = c * (![1, -1, -1] : Fin 3 → ℂ) j) :
    majumdarGhoshGrading * single i j (1 : ℂ) =
      c • (single i j (1 : ℂ) * majumdarGhoshGrading) := by
  ext a b
  rw [majumdarGhoshGrading_eq_diagonal, diagonal_mul, Matrix.smul_apply, mul_diagonal,
    single_apply]
  split_ifs with hab
  · obtain ⟨rfl, rfl⟩ := hab
    rw [h, mul_one, one_mul, smul_eq_mul]
  · rw [mul_zero, zero_mul, smul_zero]

private lemma finrank_groundSpace_of_parity_coords {N n : ℕ} (hN3 : 3 ≤ N)
    (p : Fin n → Fin 3 × Fin 3) (hinj : Function.Injective p)
    (hBp : ∀ k, majumdarGhoshGrading * single (p k).1 (p k).2 (1 : ℂ) =
      (-1 : ℂ) ^ N • (single (p k).1 (p k).2 (1 : ℂ) * majumdarGhoshGrading))
    (hspan : ∀ X, majumdarGhoshGrading * X = (-1 : ℂ) ^ N • (X * majumdarGhoshGrading) →
      X = ∑ k, X (p k).1 (p k).2 • single (p k).1 (p k).2 (1 : ℂ)) :
    Module.finrank ℂ (groundSpace majumdarGhoshTensor N) = n := by
  let B : Fin n → Matrix (Fin 3) (Fin 3) ℂ := fun k => single (p k).1 (p k).2 1
  have hsp : groundSpace majumdarGhoshTensor N =
      Submodule.span ℂ (Set.range fun k => groundSpaceMap majumdarGhoshTensor N (B k)) := by
    refine le_antisymm (fun ψ hψ => ?_) (Submodule.span_le.mpr fun _ ⟨k, hk⟩ => hk ▸ ⟨B k, rfl⟩)
    obtain ⟨X, hXp, rfl⟩ := majumdarGhosh_exists_parity_rep hψ; rw [hspan X hXp, map_sum]
    exact Submodule.sum_mem _ fun k _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hli : LinearIndependent ℂ (fun k : Fin n => groundSpaceMap majumdarGhoshTensor N (B k)) :=
    Fintype.linearIndependent_iff.mpr fun c hc k => by
      have hXp : majumdarGhoshGrading * (∑ j, c j • B j) =
          (-1 : ℂ) ^ N • ((∑ j, c j • B j) * majumdarGhoshGrading) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hBp j, smul_comm]
      have hk := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (p k).1 (p k).2)
        (majumdarGhosh_eq_zero_of_groundSpaceMap_eq_zero hN3 hXp
          (by simpa [map_sum, map_smul] using hc))
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.single,
        Matrix.of_apply, Matrix.zero_apply] at hk
      rw [Finset.sum_eq_single k (fun j _ hjk => by
        have hne : ¬((p j).1 = (p k).1 ∧ (p j).2 = (p k).2) :=
          fun h => hjk (hinj (Prod.ext h.1 h.2))
        simp [hne]) (by simp)] at hk; simpa using hk
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- For every even `N ≥ 4`, the open-boundary ground space `𝒢_N` has dimension `5`. -/
theorem majumdarGhosh_finrank_groundSpace_even {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    Module.finrank ℂ (groundSpace majumdarGhoshTensor N) = 5 := by
  refine finrank_groundSpace_of_parity_coords (by omega)
    ![(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)] (by decide) (fun k => ?_) (fun X hX => ?_)
  · refine majumdarGhoshGrading_mul_single ?_
    rw [hN.neg_one_pow]; fin_cases k <;> simp
  · rw [hN.neg_one_pow, one_smul] at hX; obtain ⟨a, b, c, d⟩ := majumdarGhosh_entries_of_even hX
    ext i j
    simp only [Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply, single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d]

/-- For every odd `N ≥ 3`, the open-boundary ground space `𝒢_N` has dimension `4`. -/
theorem majumdarGhosh_finrank_groundSpace_odd {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) :
    Module.finrank ℂ (groundSpace majumdarGhoshTensor N) = 4 := by
  refine finrank_groundSpace_of_parity_coords hN3
    ![(0, 1), (0, 2), (1, 0), (2, 0)] (by decide) (fun k => ?_) (fun X hX => ?_)
  · refine majumdarGhoshGrading_mul_single ?_
    rw [hN.neg_one_pow]; fin_cases k <;> simp
  · rw [hN.neg_one_pow, neg_one_smul] at hX
    obtain ⟨a, b, c, d, e⟩ := majumdarGhosh_entries_of_odd hX
    ext i j
    simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e]

/-- The open-chain Majumdar–Ghosh parent Hamiltonian has a nontrivial kernel for all `3 ≤ R ≤ N`. -/
theorem majumdarGhosh_groundSpace_parentChainInteraction_ne_bot {R N : ℕ}
    (hR : 3 ≤ R) (hRN : R ≤ N) :
    ManyBody.groundSpace (parentChainInteraction majumdarGhoshTensor R N).hamiltonian 0 ≠ ⊥ := by
  rw [ManyBody.groundSpace_zero, majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace hR hRN]
  intro hbot; have hfin := congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S) hbot
  rw [LinearEquiv.finrank_map_eq, finrank_bot] at hfin
  rcases Nat.even_or_odd N with he | ho
  · rw [majumdarGhosh_finrank_groundSpace_even he (by obtain ⟨k, rfl⟩ := he; omega)] at hfin; omega
  · rw [majumdarGhosh_finrank_groundSpace_odd ho (by omega)] at hfin; omega

/-- The inner product of two spin-chain vectors as a sum over configurations. -/
lemma inner_cfg_eq {n : ℕ} (u v : EuclideanSpace ℂ (Cfg 2 n)) :
    ⟪u, v⟫_ℂ = ∑ σ : Cfg 2 n, v σ * conj (u σ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]

private lemma sum_cfg_succ {n : ℕ} (f : Cfg 2 (n + 1) → ℂ) :
    ∑ σ : Cfg 2 (n + 1), f σ = ∑ a : Fin 2, ∑ τ : Cfg 2 n, f (Fin.cons a τ) := by
  rw [← Fintype.sum_prod_type']; exact (Fintype.sum_equiv (Fin.consEquiv _) _ f fun _ => rfl).symm

private lemma sum_cfg_four (f : Cfg 2 4 → ℂ) :
    ∑ σ : Cfg 2 4, f σ = ∑ a, ∑ b, ∑ c, ∑ e, f ![a, b, c, e] := by
  have h0 (g : Cfg 2 0 → ℂ) : ∑ τ : Cfg 2 0, g τ = g Fin.elim0 := Fintype.sum_unique _
  simp only [sum_cfg_succ, h0]; rfl

/-- The interior sites of a concatenated chain, listed as the interior of the left part, the two
sites at the junction, and the interior of the right part. -/
lemma list_ofFn_inner_append {m n : ℕ} (τ : Fin (m + 1) → Fin 2)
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

/-- A two-spin amplitude is a multiple of the singlet plus its symmetric part. -/
lemma singlet_symm_decomp (g : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) :
    g a b = ((g 1 0 - g 0 1) / (2 * Complex.invSqrtTwo)) * majumdarGhoshSinglet a b +
      (g a b + g b a) / 2 := by
  have hs := Complex.invSqrtTwo_ne_zero
  fin_cases a <;> fin_cases b <;>
    simp [majumdarGhoshSinglet, majumdarGhoshSingletY] <;> field_simp [hs] <;> ring

/-- The product over consecutive pairs is multiplicative when the first list has even length. -/
lemma pairProduct_append_of_even {α : Type*} (f : α → α → ℂ) :
    ∀ {l₁ : List α}, Even l₁.length → ∀ l₂ : List α,
      pairProduct f (l₁ ++ l₂) = pairProduct f l₁ * pairProduct f l₂
  | [], _, _ => by simp
  | [_], h, _ => by simp at h
  | a :: b :: t, h, l₂ => by
      have ht : Even t.length := by
        simpa [Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add_one] using h
      simp only [List.cons_append, pairProduct_cons_cons, pairProduct_append_of_even f ht l₂,
        mul_assoc]

private lemma majumdarGhosh_evalWord_00 (w : List (Fin 2)) :
    Kraus.evalWord majumdarGhoshTensor w 0 0 = pairProduct majumdarGhoshSinglet w := by
  simpa only [majumdarGhoshTensor_mul_apply_zero_zero] using evalWord_apply_hub_eq_pairProduct
    majumdarGhoshTensor 0 majumdarGhoshTensor_apply_eq_zero_of_ne_zero
    majumdarGhoshTensor_apply_zero_zero w

private lemma majumdarGhosh_evalWord_ne0 (a : Fin 2) (w : List (Fin 2)) {i : Fin 3} (hi : i ≠ 0) :
    Kraus.evalWord majumdarGhoshTensor (a :: w) i 0 =
      majumdarGhoshTensor a i 0 * pairProduct majumdarGhoshSinglet w := by
  rw [Kraus.evalWord_cons, Matrix.mul_apply, Finset.sum_eq_single 0
    (fun r _ hr => by rw [majumdarGhoshTensor_apply_eq_zero_of_ne_zero a i r hi hr, zero_mul])
    (by simp), majumdarGhosh_evalWord_00]

private lemma majumdarGhosh_evalWord_0ne (w : List (Fin 2)) (b : Fin 2) {j : Fin 3} (hj : j ≠ 0) :
    Kraus.evalWord majumdarGhoshTensor (w ++ [b]) 0 j =
      pairProduct majumdarGhoshSinglet w * majumdarGhoshTensor b 0 j := by
  rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
    Matrix.mul_apply, Finset.sum_eq_single 0
      (fun r _ hr => by rw [majumdarGhoshTensor_apply_eq_zero_of_ne_zero b r j hr hj, mul_zero])
      (by simp), majumdarGhosh_evalWord_00]

/-- Singlet-dimer characterization of the even open-chain Majumdar–Ghosh ground space `𝒢_{M+2}`:
a state lies in `𝒢_{M+2}` if and only if it is a linear combination of the full singlet covering
and the interior singlet covering with arbitrary boundary amplitudes on sites `0` and `M + 1`. -/
theorem majumdarGhosh_mem_groundSpace_even_iff {M : ℕ} (hM : Even M)
    (ψ : NSiteSpace (Fin 2) (M + 2)) :
    ψ ∈ groundSpace majumdarGhoshTensor (M + 2) ↔
      ∃ (c : ℂ) (t : Fin 2 → Fin 2 → ℂ), ∀ σ : Cfg 2 (M + 2),
        ψ σ = c * pairProduct majumdarGhoshSinglet (List.ofFn σ) +
          t (σ 0) (σ (Fin.last (M + 1))) *
            pairProduct majumdarGhoshSinglet (List.ofFn fun k : Fin M => σ k.succ.castSucc) := by
  let bd (X : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 2) : ℂ :=
    majumdarGhoshTensor a 1 0 * (majumdarGhoshTensor b 0 1 * X 1 1 +
      majumdarGhoshTensor b 0 2 * X 2 1) + majumdarGhoshTensor a 2 0 *
      (majumdarGhoshTensor b 0 1 * X 1 2 + majumdarGhoshTensor b 0 2 * X 2 2)
  have heval (X : Matrix (Fin 3) (Fin 3) ℂ)
      (hX : majumdarGhoshGrading * X = X * majumdarGhoshGrading) (σ : Cfg 2 (M + 2)) :
      groundSpaceMap majumdarGhoshTensor (M + 2) X σ =
        X 0 0 * pairProduct majumdarGhoshSinglet (List.ofFn σ) +
          bd X (σ 0) (σ (Fin.last (M + 1))) *
            pairProduct majumdarGhoshSinglet (List.ofFn fun k : Fin M => σ k.succ.castSucc) := by
    obtain ⟨x01, x02, x10, x20⟩ := majumdarGhosh_entries_of_even hX
    have hword : List.ofFn σ = σ 0 ::
        (List.ofFn (fun k : Fin M => σ k.succ.castSucc) ++ [σ (Fin.last (M + 1))]) := by
      rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append]; rfl
    have hnn (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) :
        Kraus.evalWord majumdarGhoshTensor (List.ofFn σ) i j = majumdarGhoshTensor (σ 0) i 0 *
          pairProduct majumdarGhoshSinglet (List.ofFn fun k : Fin M => σ k.succ.castSucc) *
          majumdarGhoshTensor (σ (Fin.last (M + 1))) 0 j := by
      rw [hword, Kraus.evalWord_cons, Matrix.mul_apply, Finset.sum_eq_single 0
        (fun r _ hr => by rw [majumdarGhoshTensor_apply_eq_zero_of_ne_zero _ i r hi hr, zero_mul])
        (by simp), majumdarGhosh_evalWord_0ne _ _ hj, mul_assoc]
    rw [groundSpaceMap_apply]; simp only [Matrix.trace_fin_three, Matrix.mul_apply,
      Fin.sum_univ_three, x01, x02, x10, x20, mul_zero, add_zero, zero_add, bd]
    rw [majumdarGhosh_evalWord_00, hnn 1 1 (by decide) (by decide),
      hnn 1 2 (by decide) (by decide), hnn 2 1 (by decide) (by decide),
      hnn 2 2 (by decide) (by decide)]; ring
  constructor
  · intro hψ; obtain ⟨X, hXp, rfl⟩ := majumdarGhosh_exists_parity_rep hψ
    rw [(hM.add (by decide : Even 2)).neg_one_pow, one_smul] at hXp
    exact ⟨X 0 0, bd X, heval X hXp⟩
  · rintro ⟨c, t, hψ⟩
    let X : Matrix (Fin 3) (Fin 3) ℂ := !![c, 0, 0; 0, -Real.sqrt 2 * t 1 0, Real.sqrt 2 * t 0 0;
      0, -Real.sqrt 2 * t 1 1, Real.sqrt 2 * t 0 1]
    refine ⟨X, funext fun σ => ?_⟩
    rw [heval X (by
      ext i j; rw [majumdarGhoshGrading_eq_diagonal, diagonal_mul, mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [X]) σ, hψ σ]; congr 1
    generalize σ 0 = a, σ (Fin.last (M + 1)) = b
    fin_cases a <;> fin_cases b <;>
      simp [bd, X, majumdarGhoshTensor, ← mul_assoc, Complex.invSqrtTwo_mul_sqrtTwo]

/-- Sufficient singlet-dimer condition for membership in the odd open-chain ground space
`𝒢_{M+1}`: any superposition of a left-free spin with dimers on sites `1..M` and a right-free spin
with dimers on sites `0..M-1` belongs to `𝒢_{M+1}`. -/
theorem majumdarGhosh_mem_groundSpace_odd_of_form {M : ℕ} (l r : Fin 2 → ℂ)
    (ψ : NSiteSpace (Fin 2) (M + 1))
    (hψ : ∀ σ : Cfg 2 (M + 1),
      ψ σ = l (σ 0) * pairProduct majumdarGhoshSinglet (List.ofFn (Fin.tail σ)) +
        r (σ (Fin.last M)) * pairProduct majumdarGhoshSinglet (List.ofFn (Fin.init σ))) :
    ψ ∈ groundSpace majumdarGhoshTensor (M + 1) := by
  let Y : Matrix (Fin 3) (Fin 3) ℂ :=
    !![0, -Real.sqrt 2 * l 1, Real.sqrt 2 * l 0; r 0, 0, 0; r 1, 0, 0]
  refine ⟨Y, funext fun σ => ?_⟩; rw [groundSpaceMap_apply, hψ σ]
  have hcons : List.ofFn σ = σ 0 :: List.ofFn (Fin.tail σ) := List.ofFn_succ
  have hsnoc : List.ofFn σ = List.ofFn (Fin.init σ) ++ [σ (Fin.last M)] := by
    rw [List.ofFn_succ', List.concat_eq_append]; rfl
  have htr : Matrix.trace (Kraus.evalWord majumdarGhoshTensor (List.ofFn σ) * Y) =
      Kraus.evalWord majumdarGhoshTensor (List.ofFn σ) 0 1 * r 0 +
      Kraus.evalWord majumdarGhoshTensor (List.ofFn σ) 0 2 * r 1 +
      Kraus.evalWord majumdarGhoshTensor (List.ofFn σ) 1 0 * (-Real.sqrt 2 * l 1) +
      Kraus.evalWord majumdarGhoshTensor (List.ofFn σ) 2 0 * (Real.sqrt 2 * l 0) := by
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Y]
  have h1 := majumdarGhosh_evalWord_ne0 (σ 0) (List.ofFn (Fin.tail σ)) (i := 1) (by decide)
  have h2 := majumdarGhosh_evalWord_ne0 (σ 0) (List.ofFn (Fin.tail σ)) (i := 2) (by decide)
  have h3 := majumdarGhosh_evalWord_0ne (List.ofFn (Fin.init σ)) (σ (Fin.last M)) (j := 1)
    (by decide)
  have h4 := majumdarGhosh_evalWord_0ne (List.ofFn (Fin.init σ)) (σ (Fin.last M)) (j := 2)
    (by decide)
  rw [← hcons] at h1 h2; rw [← hsnoc] at h3 h4; rw [htr, h1, h2, h3, h4]
  have ht (k : Fin 2) : (majumdarGhoshTensor k 0 1 * r 0 + majumdarGhoshTensor k 0 2 * r 1 = r k) ∧
      (majumdarGhoshTensor k 1 0 * (-Real.sqrt 2 * l 1) +
        majumdarGhoshTensor k 2 0 * (Real.sqrt 2 * l 0) = l k) := by
    fin_cases k <;> constructor <;>
      simp [majumdarGhoshTensor, ← mul_assoc, Complex.invSqrtTwo_mul_sqrtTwo]
  linear_combination pairProduct majumdarGhoshSinglet (List.ofFn (Fin.init σ)) *
      (ht (σ (Fin.last M))).1 +
    pairProduct majumdarGhoshSinglet (List.ofFn (Fin.tail σ)) * (ht (σ 0)).2

/-! ### Section 2: Pythagoras bound, fiberwise projection, and four-site gap `2 / 3` -/

/-- **Pythagoras projection-defect bound.** If `W ≤ U`, `W ≤ V`, every `e ∈ U` decomposes as
`e = u + w` with `u ∈ W` and `w ∈ S₀`, and `0 ≤ c ≤ 1` satisfies `‖P_V w‖² ≤ c ‖w‖²` on `S₀`, then
`‖P_V (P_U - P_W)‖ ≤ √c`. -/
theorem norm_starProjection_comp_sub_le_of_le_sup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (U V W : Submodule ℂ E) (S₀ : Set E) (hWU : W ≤ U) (hWV : W ≤ V)
    (hU : ∀ e ∈ U, ∃ u ∈ W, e - u ∈ S₀) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hS₀ : ∀ w ∈ S₀, ‖V.starProjection w‖ ^ 2 ≤ c * ‖w‖ ^ 2) :
    ‖V.starProjection.comp (U.starProjection - W.starProjection)‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x => ?_
  set e : E := (U.starProjection - W.starProjection) x
  have heW : e ∈ Wᗮ := (Submodule.mem_orthogonal W e).mpr fun y hy => by
    change ⟪y, U.starProjection x - W.starProjection x⟫_ℂ = 0
    rw [inner_sub_right, ← U.inner_starProjection_left_eq_right,
      ← W.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr (hWU hy),
      W.starProjection_eq_self_iff.mpr hy, sub_self]
  obtain ⟨u₀, hu₀, hw⟩ := hU e (Submodule.sub_mem U (U.starProjection_apply_mem x)
    (hWU (W.starProjection_apply_mem x)))
  set u : E := -u₀; have huW : u ∈ W := W.neg_mem hu₀
  have heu : ⟪e, u⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal W e).mp heW u huW, map_zero]
  have hnw : ‖e - u₀‖ ^ 2 = ‖e‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [sub_eq_add_neg]; simpa only [← sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) e u heu
  have hVu : V.starProjection u = u := V.starProjection_eq_self_iff.mpr (hWV huW)
  have hnVw : ‖V.starProjection (e - u₀)‖ ^ 2 = ‖V.starProjection e‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [sub_eq_add_neg, map_add, hVu]; simpa only [← sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (V.starProjection e) u
        (by rw [V.inner_starProjection_left_eq_right, hVu, heu])
  have hVe_le : ‖V.starProjection e‖ ^ 2 ≤ c * ‖e‖ ^ 2 := by
    have h1 := hS₀ (e - u₀) hw; rw [hnVw, hnw] at h1
    linarith only [h1, mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg ‖u‖)]
  have he_le : ‖e‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) e (W.starProjection x)
      (by rw [← inner_conj_symm, (Submodule.mem_orthogonal W e).mp heW _
        (W.starProjection_apply_mem x), map_zero])
    rw [show e + W.starProjection x = U.starProjection x from sub_add_cancel _ _,
      ← sq, ← sq, ← sq] at hpy
    linarith only [hpy, sq_nonneg ‖W.starProjection x‖,
      pow_le_pow_left₀ (norm_nonneg _) (U.norm_starProjection_apply_le x) 2]
  have hle := Real.le_sqrt_of_sq_le (show ‖V.starProjection e‖ ^ 2 ≤ (Real.sqrt c * ‖x‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hc0]; exact hVe_le.trans (mul_le_mul_of_nonneg_left he_le hc0))
  rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))] at hle

/-- Adjoint identity for the projector defect of two subspaces containing `W`:
when `W ≤ V`, `‖P_W - P_U P_V‖ = ‖P_V (P_U - P_W)‖`. -/
theorem norm_starProjection_sub_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {U V W : Submodule ℂ E} (hWV : W ≤ V) :
    ‖W.starProjection - U.starProjection.comp V.starProjection‖ =
      ‖V.starProjection.comp (U.starProjection - W.starProjection)‖ := by
  rw [ContinuousLinearMap.comp_sub, show V.starProjection.comp W.starProjection = W.starProjection
    from ContinuousLinearMap.ext fun x =>
      V.starProjection_eq_self_iff.mpr (hWV (W.starProjection_apply_mem x))]
  change ‖W.starProjection - U.starProjection * V.starProjection‖ =
    ‖V.starProjection * U.starProjection - W.starProjection‖
  rw [← norm_star (V.starProjection * U.starProjection - W.starProjection), star_sub, star_mul,
    (isSelfAdjoint_starProjection _).star_eq, (isSelfAdjoint_starProjection _).star_eq,
    (isSelfAdjoint_starProjection _).star_eq, norm_sub_rev]

/-- Two-sub-Hamiltonian spectral gap lift: if `0 ≤ H₁, H₂ ≤ H` each have spectral gap at least
`κ ≥ 0` and their ground projections have defect `‖P_{ker H} - P_{ker H₁} P_{ker H₂}‖ ≤ c < 1`,
then `H` has spectral gap at least `(κ / 2)(1 - c)`. -/
theorem forall_hasEigenvalue_of_two_sub_hamiltonians {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {H H₁ H₂ : E →ₗ[ℂ] E} (hP₁ : H₁.IsPositive)
    (hP₂ : H₂.IsPositive) (hL₁ : H₁ ≤ H) (hL₂ : H₂ ≤ H) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c < 1)
    (hG₁ : ∀ μ : ℂ, Module.End.HasEigenvalue H₁ μ → μ = 0 ∨ (κ : ℂ) ≤ μ)
    (hG₂ : ∀ μ : ℂ, Module.End.HasEigenvalue H₂ μ → μ = 0 ∨ (κ : ℂ) ≤ μ)
    (hDef : ‖(LinearMap.ker H).starProjection -
      (LinearMap.ker H₁).starProjection.comp (LinearMap.ker H₂).starProjection‖ ≤ c) :
    ∀ μ : ℂ, Module.End.HasEigenvalue H μ → μ = 0 ∨ (((κ / 2) * (1 - c) : ℝ) : ℂ) ≤ μ := by
  have hLower : ((κ / 2 : ℝ) : ℂ) • ((LinearMap.ker H₁)ᗮ.starProjection.toLinearMap +
      (LinearMap.ker H₂)ᗮ.starProjection.toLinearMap) ≤ H := by
    have h2 := smul_le_smul_of_nonneg_left
      ((add_le_add (hP₁.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue hG₁)
        (hP₂.smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue hG₂)).trans
        ((add_le_add hL₁ hL₂).trans_eq (two_smul ℂ H).symm))
      (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    convert h2 using 1
    · simp only [smul_add, smul_smul]; congr 1 <;> congr 1 <;> (push_cast; ring)
    · rw [smul_smul]; norm_num
  exact FrustrationFree.forall_hasEigenvalue_of_two_ground_projection_bounds H (LinearMap.ker H₁)
    (LinearMap.ker H₂) (by linarith) hc (hP₁.ker_le_of_le hL₁) (hP₂.ker_le_of_le hL₂) hLower hDef

private def tailFiberSet (K L : ℕ) (S : Set (EuclideanSpace ℂ (Cfg 2 L))) :
    Set (EuclideanSpace ℂ (Cfg 2 (K + L))) :=
  {w | ∀ τ : Cfg 2 K, WithLp.toLp 2 (fun ω : Cfg 2 L => w (Fin.append τ ω)) ∈ S}

private def tailFiberSubspace (K L : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (Cfg 2 L))) :
    Submodule ℂ (EuclideanSpace ℂ (Cfg 2 (K + L))) where
  carrier := tailFiberSet K L S
  zero_mem' _ := S.zero_mem
  add_mem' hu hv τ := S.add_mem (hu τ) (hv τ)
  smul_mem' c _ hv τ := S.smul_mem c (hv τ)

private lemma tailFiberSubspace_starProjection_norm_sq (K L : ℕ)
    (V : Submodule ℂ (EuclideanSpace ℂ (Cfg 2 L))) (w : EuclideanSpace ℂ (Cfg 2 (K + L))) :
    ‖(tailFiberSubspace K L V).starProjection w‖ ^ 2 =
      ∑ τ : Cfg 2 K, ‖V.starProjection (WithLp.toLp 2 fun ω => w (Fin.append τ ω))‖ ^ 2 ∧
    ‖w‖ ^ 2 = ∑ τ : Cfg 2 K, ‖WithLp.toLp 2 (fun ω : Cfg 2 L => w (Fin.append τ ω))‖ ^ 2 := by
  let fib (u : EuclideanSpace ℂ (Cfg 2 (K + L))) (τ : Cfg 2 K) : EuclideanSpace ℂ (Cfg 2 L) :=
    WithLp.toLp 2 fun ω => u (Fin.append τ ω)
  let p : EuclideanSpace ℂ (Cfg 2 (K + L)) := WithLp.toLp 2 fun σ =>
    V.starProjection (fib w ((Fin.appendEquiv K L).symm σ).1) ((Fin.appendEquiv K L).symm σ).2
  have hpfib (τ : Cfg 2 K) : fib p τ = V.starProjection (fib w τ) := by
    ext ω; change p (Fin.append τ ω) = _; simp [p, Fin.appendEquiv]
  have hsum_inner (u v : EuclideanSpace ℂ (Cfg 2 (K + L))) :
      ⟪u, v⟫_ℂ = ∑ τ : Cfg 2 K, ⟪fib u τ, fib v τ⟫_ℂ := by
    simp only [inner_cfg_eq]; rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv K L)
      (fun q => v (Fin.append q.1 q.2) * conj (u (Fin.append q.1 q.2)))
      (fun σ => v σ * conj (u σ)) (fun _ => rfl)).symm
  have hnorm_sum (u : EuclideanSpace ℂ (Cfg 2 (K + L))) :
      ‖u‖ ^ 2 = ∑ τ : Cfg 2 K, ‖fib u τ‖ ^ 2 := by
    have h := hsum_inner u u; simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    exact Complex.ofReal_injective (by push_cast; exact h)
  have hproj : (tailFiberSubspace K L V).starProjection w = p := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fun τ => by
      change fib p τ ∈ V; rw [hpfib]; exact V.starProjection_apply_mem _) fun g hg => ?_
    rw [hsum_inner]; refine Finset.sum_eq_zero fun τ _ => ?_
    have hsub : fib (w - p) τ = fib w τ - V.starProjection (fib w τ) := by
      ext ω; change w (Fin.append τ ω) - p (Fin.append τ ω) = _; rw [← hpfib τ]; rfl
    rw [hsub]; exact V.starProjection_inner_eq_zero (fib w τ) (fib g τ) (hg τ)
  exact ⟨by rw [hproj, hnorm_sum p]; exact Finset.sum_congr rfl fun τ _ => by rw [hpfib τ],
    hnorm_sum w⟩

private lemma openChainTailGroundSpaceES_eq_tailFiberSubspace (K L : ℕ) :
    openChainTailGroundSpaceES majumdarGhoshTensor K L = tailFiberSubspace K L (mgGroundES L) := by
  ext v; simp only [mem_openChainTailGroundSpaceES_iff, InTailGround, tailFiberSubspace,
    tailFiberSet, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    SetLike.mem_coe, mem_map_groundSpace_iff]; rfl

private lemma openChainTailGroundSpaceES_succ_eq_tailFiberSubspace (K : ℕ) :
    openChainTailGroundSpaceES majumdarGhoshTensor (K + 1) 4 =
      tailFiberSubspace K 5 (openChainTailGroundSpaceES majumdarGhoshTensor 1 4) := by
  ext v; rw [openChainTailGroundSpaceES_eq_tailFiberSubspace]
  simp only [tailFiberSubspace, tailFiberSet, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, SetLike.mem_coe,
    openChainTailGroundSpaceES_eq_tailFiberSubspace]
  refine ⟨fun hv τ a => ?_, fun hv u => ?_⟩
  · convert hv (Fin.append τ a) using 1
    ext ω; exact congrArg (fun x => v x) (Fin.append_assoc τ a ω).symm
  · let p := (Fin.appendEquiv K 1).symm u
    have hu : u = Fin.append p.1 p.2 := ((Fin.appendEquiv K 1).apply_symm_apply u).symm
    convert hv p.1 p.2 using 1
    ext ω; rw [hu]; exact congrArg (fun x => v x) (Fin.append_assoc p.1 p.2 ω)

/-- Explicit three-site transposition formula for each local term of the range-three
Majumdar–Ghosh parent ring interaction. -/
theorem majumdarGhosh_parentRingInteraction_three_term_apply {N : ℕ} (hN : 3 ≤ N) [NeZero N]
    (k : Fin N) (u : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin ((parentRingInteraction majumdarGhoshTensor 3 N).term k) u σ =
      (1 / 3 : ℂ) * (u (σ ∘ Equiv.swap k (cyclicForwardSite k 1)) +
        u (σ ∘ Equiv.swap (cyclicForwardSite k 1) (cyclicForwardSite k 2)) +
        u (σ ∘ Equiv.swap k (cyclicForwardSite k 2))) := by
  have hw (a b : Fin 3) :
      replaceWindow 3 k σ (extractWindow 3 k σ ∘ Equiv.swap a b) =
        σ ∘ Equiv.swap (cyclicForwardSite k a.val) (cyclicForwardSite k b.val) :=
    replaceWindow_extractWindow_comp_swap hN k σ a b
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    parentRingInteraction_term_mulVec_apply_of_le _ 3 N hN,
    ← majumdarGhoshTerm_shift_eq_parentInteraction, majumdarGhoshTerm_shift_apply]
  simp only [hw, Fin.val_zero, Fin.val_one, Fin.val_two, cyclicForwardSite_zero]

/-- Exact spectral gap `2 / 3` of the four-site open-chain Majumdar–Ghosh parent Hamiltonian
via the rank-eight exact sum-of-squares identity for `⟪H₄ v, H₄ v⟫ - (2 / 3) ⟪H₄ v, v⟫`. -/
theorem majumdarGhosh_parentChainInteraction_four_gap :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 4).hamiltonian) μ →
        μ = 0 ∨ ((2 / 3 : ℝ) : ℂ) ≤ μ := by
  let H4 := Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 4).hamiltonian
  refine FrustrationFree.forall_hasEigenvalue_of_martingale_of_finiteDimensional
    (by norm_num : (0 : ℝ) < 2 / 3) (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_parentChainInteraction majumdarGhoshTensor 3 4)) fun v => ?_
  have hH4 (a b c d : Fin 2) : H4 v ![a, b, c, d] = (1 / 3 : ℂ) *
      (v ![b, a, c, d] + 2 * v ![a, c, b, d] + v ![c, b, a, d] +
        v ![a, b, d, c] + v ![a, d, c, b]) := by
    have ht (i : Fin 2) : Matrix.toEuclideanLin
        ((parentChainInteraction majumdarGhoshTensor 3 4).term i) v ![a, b, c, d] =
        Matrix.toEuclideanLin ((parentRingInteraction majumdarGhoshTensor 3 4).term
          ⟨i.val, by omega⟩) v ![a, b, c, d] := by
      rw [ManyBody.Interaction.chainTranslates_term_eq_translationInvariant_term _
        (by omega : 0 < 3)]
    have hsum : H4 v ![a, b, c, d] =
        Matrix.toEuclideanLin ((parentChainInteraction majumdarGhoshTensor 3 4).term 0) v
          ![a, b, c, d] +
        Matrix.toEuclideanLin ((parentChainInteraction majumdarGhoshTensor 3 4).term 1) v
          ![a, b, c, d] := by simp [H4, ManyBody.LocalInteraction.hamiltonian, Fin.sum_univ_two]
    rw [hsum, ht 0, ht 1, majumdarGhosh_parentRingInteraction_three_term_apply (by omega),
      majumdarGhosh_parentRingInteraction_three_term_apply (by omega)]
    have hsw (p q : Fin 4) (σ' : Cfg 2 4)
        (h : ∀ k : Fin 4, (![a, b, c, d] : Cfg 2 4) (Equiv.swap p q k) = σ' k) :
        v ((![a, b, c, d] : Cfg 2 4) ∘ Equiv.swap p q) = v σ' := congrArg v (funext h)
    rw [hsw _ _ ![b, a, c, d] (fun k => by fin_cases k <;> rfl),
      hsw _ _ ![a, c, b, d] (fun k => by fin_cases k <;> rfl),
      hsw _ _ ![c, b, a, d] (fun k => by fin_cases k <;> rfl),
      hsw _ _ ![a, c, b, d] (fun k => by fin_cases k <;> rfl),
      hsw _ _ ![a, b, d, c] (fun k => by fin_cases k <;> rfl),
      hsw _ _ ![a, d, c, b] (fun k => by fin_cases k <;> rfl)]; ring
  let nsq (z : ℂ) : ℂ := conj z * z
  have hnsq (z : ℂ) : (nsq z).re = ‖z‖ ^ 2 := by
    simp only [nsq, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiff : ⟪H4 v, H4 v⟫_ℂ - (2 / 3 : ℂ) * ⟪H4 v, v⟫_ℂ =
      (8 / 3 : ℂ) * nsq (v ![0, 0, 0, 0]) + (8 / 3 : ℂ) * nsq (v ![1, 1, 1, 1]) +
      (2 / 3 : ℂ) * nsq (v ![0, 0, 0, 1] + v ![0, 0, 1, 0] + v ![0, 1, 0, 0] + v ![1, 0, 0, 0]) +
      (4 / 9 : ℂ) * nsq (v ![1, 0, 0, 0] - v ![0, 0, 0, 1]) +
      (4 / 9 : ℂ) * nsq (v ![0, 0, 1, 1] + v ![0, 1, 0, 1] + v ![0, 1, 1, 0] +
        v ![1, 0, 0, 1] + v ![1, 0, 1, 0] + v ![1, 1, 0, 0]) +
      (2 / 9 : ℂ) * nsq (v ![1, 1, 0, 0] + v ![1, 0, 1, 0] - v ![0, 1, 0, 1] - v ![0, 0, 1, 1]) +
      (2 / 3 : ℂ) * nsq (v ![0, 1, 1, 1] + v ![1, 0, 1, 1] + v ![1, 1, 0, 1] + v ![1, 1, 1, 0]) +
      (4 / 9 : ℂ) * nsq (v ![1, 1, 1, 0] - v ![0, 1, 1, 1]) := by
    rw [inner_cfg_eq, inner_cfg_eq, sum_cfg_four, sum_cfg_four]
    simp only [nsq, hH4, Fin.sum_univ_two, map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat]
    ring
  have hre := congrArg Complex.re hdiff
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat, zero_div, zero_mul, sub_zero,
    hnsq] at hre
  have hnn : 0 ≤ (⟪H4 v, H4 v⟫_ℂ).re - (2 / 3 : ℝ) * (⟪H4 v, v⟫_ℂ).re := by rw [hre]; positivity
  linarith only [hnn]

/-- Four-site local Loewner comparison: `(2 / 3) P_{𝒢₄^⊥} ≤ H_{4,MG}^{(3)}`. -/
theorem majumdarGhosh_parentChainInteraction_four_comparison :
    ((2 / 3 : ℝ) : ℂ) • LinearMap.toMatrix' (parentInteraction majumdarGhoshTensor 4) ≤
      (parentChainInteraction majumdarGhoshTensor 3 4).hamiltonian := by
  rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_smul,
    toEuclideanLin_toMatrix'_parentInteraction,
    ← majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (R := 3) (N := 4)
      (by omega) (by omega)]
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentChainInteraction majumdarGhoshTensor 3 4)
    ).smul_orthogonal_ker_projection_le_of_forall_hasEigenvalue
      majumdarGhosh_parentChainInteraction_four_gap

/-! ### Section 3: Grouped range-four martingale (`ε = 1/√3`) and uniform open-chain gap -/

private lemma norm_starProjection_groundSpace_four_eq (a : Fin 2)
    (t₁ : Fin 2 → Fin 2 → Fin 2 → ℂ) (ht₁ : ∀ c d e, t₁ c d e = t₁ d c e)
    (t₂ : Fin 2 → Fin 2 → ℂ) (ht₂ : ∀ d e, t₂ d e = t₂ e d) :
    ‖(mgGroundES 4).starProjection (WithLp.toLp 2 fun σ : Cfg 2 4 =>
      majumdarGhoshSingletY a (σ 0) * t₁ (σ 1) (σ 2) (σ 3) +
        majumdarGhoshSingletY (σ 0) (σ 1) * t₂ (σ 2) (σ 3))‖ ^ 2 =
      (1 / 2 : ℝ) * (∑ x : Fin 2, ∑ y : Fin 2, ‖t₂ x y‖ ^ 2) +
      (1 / 3 : ℝ) * ‖t₁ a 0 1 - t₁ a 1 0‖ ^ 2 := by
  let y := majumdarGhoshSingletY
  let w : EuclideanSpace ℂ (Cfg 2 4) := WithLp.toLp 2 fun σ =>
    y a (σ 0) * t₁ (σ 1) (σ 2) (σ 3) + y (σ 0) (σ 1) * t₂ (σ 2) (σ 3)
  let c0 : ℂ := (1 / 3 : ℂ) * (t₁ a 0 1 - t₁ a 1 0)
  let tp (x z : Fin 2) : ℂ := -(1 / 2 : ℂ) * t₂ x z + (1 / 2 : ℂ) * c0 * y x z
  let p : EuclideanSpace ℂ (Cfg 2 4) := WithLp.toLp 2 fun σ =>
    c0 * y (σ 0) (σ 1) * y (σ 2) (σ 3) + tp (σ 0) (σ 3) * y (σ 1) (σ 2)
  have hsy (u v : Fin 2) : (Real.sqrt 2 : ℂ) * majumdarGhoshSinglet u v = y u v := by
    rw [majumdarGhoshSinglet, ← mul_assoc, mul_comm (Real.sqrt 2 : ℂ),
      Complex.invSqrtTwo_mul_sqrtTwo, one_mul]
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hy00 : y 0 0 = 0 := rfl
  have hy01 : y 0 1 = -1 := rfl
  have hy10 : y 1 0 = 1 := rfl
  have hy11 : y 1 1 = 0 := rfl
  have hw (b c d e : Fin 2) : w ![b, c, d, e] = y a b * t₁ c d e + y b c * t₂ d e := rfl
  have hp (b c d e : Fin 2) : p ![b, c, d, e] = c0 * y b c * y d e +
      (-(1 / 2 : ℂ) * t₂ b e + (1 / 2 : ℂ) * c0 * y b e) * y c d := rfl
  have hc0 : c0 = (1 / 3 : ℂ) * (t₁ a 0 1 - t₁ a 1 0) := rfl
  have hyc (u v : Fin 2) : conj (majumdarGhoshSingletY u v) = majumdarGhoshSingletY u v := by
    fin_cases u <;> fin_cases v <;> simp [majumdarGhoshSingletY]
  have hproj : (mgGroundES 4).starProjection w = p := by
    have hmem : p ∈ mgGroundES 4 := (mem_map_groundSpace_iff _ _ _).mpr <|
      (majumdarGhosh_mem_groundSpace_even_iff (M := 2) (by decide) _).mpr
        ⟨2 * c0, fun u v => (Real.sqrt 2 : ℂ) * tp u v, fun σ => by
          have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
            norm_cast; exact Real.mul_self_sqrt (by norm_num)
          change c0 * y (σ 0) (σ 1) * y (σ 2) (σ 3) + tp (σ 0) (σ 3) * y (σ 1) (σ 2) = _
          simp only [List.ofFn_succ, List.ofFn_zero, pairProduct_cons_cons, pairProduct_nil,
            mul_one, show (Fin.last 3 : Fin 4) = 3 from rfl,
            show (Fin.succ 2 : Fin 4) = 3 from rfl, show (Fin.castSucc 2 : Fin 4) = 2 from rfl,
            Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_one, ← hsy]
          linear_combination (c0 * majumdarGhoshSinglet (σ 0) (σ 1) *
            majumdarGhoshSinglet (σ 2) (σ 3)) * h2⟩
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun g hg => ?_
    obtain ⟨cg, tg, hgt⟩ := (majumdarGhosh_mem_groundSpace_even_iff (M := 2) (by decide) _).mp
      ((mem_map_groundSpace_iff _ _ _).mp hg)
    have h1 : ∑ b, ∑ c, ∑ d, ∑ e, (w ![b, c, d, e] - p ![b, c, d, e]) * (y b c * y d e) = 0 := by
      simp only [Fin.sum_univ_two, hw, hp, hy00, hy01, hy10, hy11, hc0, ht₂ 1 0]
      obtain rfl | rfl := h01 a
      · simp only [hy00, hy01]; ring
      · simp only [hy10, hy11, ht₁ 1 0 1]; ring
    have h2 (b e : Fin 2) : ∑ c, ∑ d, (w ![b, c, d, e] - p ![b, c, d, e]) * y c d = 0 := by
      simp only [Fin.sum_univ_two, hw, hp, hy00, hy01, hy10, hy11, hc0]
      obtain rfl | rfl := h01 a
      all_goals
        obtain rfl | rfl := h01 b
        all_goals
          obtain rfl | rfl := h01 e
          all_goals
            simp only [hy00, hy01, hy10, hy11, ht₁ 1 0 0, ht₁ 1 0 1, ht₂ 1 0]
            ring
    have hg4 (b c d e : Fin 2) : conj (g ![b, c, d, e]) =
        (conj cg / 2) * (y b c * y d e) + (conj (tg b e) * Complex.invSqrtTwo) * y c d := by
      have h : g.ofLp ![b, c, d, e] =
          cg * (majumdarGhoshSinglet b c * majumdarGhoshSinglet d e) +
            tg b e * majumdarGhoshSinglet c d := by
        simpa [List.ofFn_succ, Fin.last] using hgt ![b, c, d, e]
      change conj (g.ofLp ![b, c, d, e]) = _
      rw [h]; simp only [map_add, map_mul, majumdarGhoshSinglet, Complex.conj_invSqrtTwo, hyc]
      linear_combination (conj cg * y b c * y d e) * Complex.invSqrtTwo_mul_self
    rw [← inner_conj_symm, inner_cfg_eq, sum_cfg_four]
    have h0 : ∑ b, ∑ c, ∑ d, ∑ e,
        (w ![b, c, d, e] - p ![b, c, d, e]) * conj (g ![b, c, d, e]) = 0 := by
      simp_rw [hg4, mul_add, Finset.sum_add_distrib]
      have hA : ∑ b, ∑ c, ∑ d, ∑ e,
          (w ![b, c, d, e] - p ![b, c, d, e]) * ((conj cg / 2) * (y b c * y d e)) = 0 := by
        have := congrArg ((conj cg / 2) * ·) h1; simp only [Finset.mul_sum, mul_zero] at this
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring).trans this
      have hB : ∑ b, ∑ c, ∑ d, ∑ e,
          (w ![b, c, d, e] - p ![b, c, d, e]) *
            (conj (tg b e) * Complex.invSqrtTwo * y c d) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hsw : ∑ c, ∑ d, ∑ e,
            (w ![b, c, d, e] - p ![b, c, d, e]) * (conj (tg b e) * Complex.invSqrtTwo * y c d) =
            ∑ e, (conj (tg b e) * Complex.invSqrtTwo) *
              ∑ c, ∑ d, (w ![b, c, d, e] - p ![b, c, d, e]) * y c d := by
          simp only [Fin.sum_univ_two]; ring
        rw [hsw]; exact Finset.sum_eq_zero fun e _ => by rw [h2 b e, mul_zero]
      rw [hA, hB, add_zero]
    simp only [PiLp.sub_apply, h0, map_zero]
  rw [hproj]
  have h1 : ⟪p, p⟫_ℂ = ⟪p, w⟫_ℂ := by
    rw [← hproj, Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  refine Complex.ofReal_injective ?_; push_cast
  rw [show (‖p‖ : ℂ) ^ 2 = ⟪p, p⟫_ℂ from (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p).symm,
    h1, inner_cfg_eq, sum_cfg_four]
  simp only [← Complex.conj_mul']
  simp only [Fin.sum_univ_two, hw, hp, hy00, hy01, hy10, hy11]
  obtain rfl | rfl := h01 a
  all_goals
    simp only [hy00, hy01, hy10, hy11, mul_zero, zero_mul, add_zero, zero_add, map_zero, mul_one,
      mul_neg, neg_mul, map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, map_sub, hc0,
      ht₁ 1 0 0, ht₁ 1 0 1, ht₂ 1 0]
    ring

private def localW5 : Set (EuclideanSpace ℂ (Cfg 2 5)) :=
  {w | ∃ (t₁ t₂ : Fin 2 → Fin 2 → Fin 2 → ℂ),
    (∀ c d e, t₁ c d e = t₁ d c e) ∧ (∀ a d e, t₂ a d e = t₂ a e d) ∧
    ∀ σ : Cfg 2 5, w σ = majumdarGhoshSingletY (σ 0) (σ 1) * t₁ (σ 2) (σ 3) (σ 4) +
      majumdarGhoshSingletY (σ 1) (σ 2) * t₂ (σ 0) (σ 3) (σ 4)}

private lemma norm_starProjection_tailFour_localW5
    {w : EuclideanSpace ℂ (Cfg 2 5)} (hw : w ∈ localW5) :
    ‖(openChainTailGroundSpaceES majumdarGhoshTensor 1 4).starProjection w‖ ^ 2 ≤
      (1 / 3 : ℝ) * ‖w‖ ^ 2 := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hwf⟩ := hw
  have hfib := tailFiberSubspace_starProjection_norm_sq 1 4 (mgGroundES 4) w
  have hfib_eq (τ : Cfg 2 1) : WithLp.toLp 2 (fun ω : Cfg 2 4 => w (Fin.append τ ω)) =
      WithLp.toLp 2 (fun ω : Cfg 2 4 =>
        majumdarGhoshSingletY (τ 0) (ω 0) * t₁ (ω 1) (ω 2) (ω 3) +
          majumdarGhoshSingletY (ω 0) (ω 1) * t₂ (τ 0) (ω 2) (ω 3)) := by
    ext ω; exact hwf (Fin.append τ ω)
  have hP : ‖(openChainTailGroundSpaceES majumdarGhoshTensor 1 4).starProjection w‖ ^ 2 =
      ∑ a : Fin 2, ((1 / 2 : ℝ) * (∑ x : Fin 2, ∑ y : Fin 2, ‖t₂ a x y‖ ^ 2) +
        (1 / 3 : ℝ) * ‖t₁ a 0 1 - t₁ a 1 0‖ ^ 2) := by
    rw [openChainTailGroundSpaceES_eq_tailFiberSubspace, hfib.1]
    have hsum : ∑ τ : Cfg 2 1,
        ‖(mgGroundES 4).starProjection (WithLp.toLp 2 fun ω => w (Fin.append τ ω))‖ ^ 2 =
        ∑ τ : Cfg 2 1, ((1 / 2 : ℝ) * (∑ x : Fin 2, ∑ y : Fin 2, ‖t₂ (τ 0) x y‖ ^ 2) +
          (1 / 3 : ℝ) * ‖t₁ (τ 0) 0 1 - t₁ (τ 0) 1 0‖ ^ 2) :=
      Finset.sum_congr rfl fun τ _ => by
        rw [hfib_eq τ, norm_starProjection_groundSpace_four_eq (τ 0) t₁ ht₁ (t₂ (τ 0)) (ht₂ (τ 0))]
    rw [hsum]; exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun _ => rfl)
  have hnw_c : (‖w‖ ^ 2 : ℂ) =
      2 * (∑ a, ∑ b, ∑ c, conj (t₁ a b c) * t₁ a b c) +
      2 * (∑ a, ∑ b, ∑ c, conj (t₂ a b c) * t₂ a b c) -
      ∑ a, ∑ b, ∑ c, (t₁ a b c * conj (t₂ a b c) + conj (t₁ a b c) * t₂ a b c) := by
    rw [show (‖w‖ : ℂ) ^ 2 = ⟪w, w⟫_ℂ from (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm,
      inner_cfg_eq, sum_cfg_succ]
    simp_rw [sum_cfg_four, show ∀ a b c d e : Fin 2, Fin.cons a ![b, c, d, e] = ![a, b, c, d, e]
      from fun _ _ _ _ _ => rfl]
    have hinner (d e : Fin 2) : ∑ a, ∑ b, ∑ c, w ![a, b, c, d, e] * conj (w ![a, b, c, d, e]) =
        2 * (∑ a, conj (t₁ a d e) * t₁ a d e) + 2 * (∑ a, conj (t₂ a d e) * t₂ a d e) -
        ∑ a, (t₁ a d e * conj (t₂ a d e) + conj (t₁ a d e) * t₂ a d e) := by
      simp [hwf, majumdarGhoshSingletY, Fin.sum_univ_two, map_add, map_mul]; ring
    rw [show ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, w ![a, b, c, d, e] * conj (w ![a, b, c, d, e]) =
        ∑ d, ∑ e, ∑ a, ∑ b, ∑ c, w ![a, b, c, d, e] * conj (w ![a, b, c, d, e]) by
      simp only [Fin.sum_univ_two]; ring]
    simp_rw [hinner]; simp only [Fin.sum_univ_two]; ring
  have hdiff : ‖w‖ ^ 2 -
      3 * ‖(openChainTailGroundSpaceES majumdarGhoshTensor 1 4).starProjection w‖ ^ 2 =
      2 * ‖t₁ 0 0 0 - (1 / 2 : ℂ) * t₂ 0 0 0‖ ^ 2 + 2 * ‖t₁ 1 1 1 - (1 / 2 : ℂ) * t₂ 1 1 1‖ ^ 2 +
      ‖t₁ 0 0 1 + t₁ 0 1 0 - t₂ 0 0 1‖ ^ 2 + 2 * ‖t₁ 0 1 0 - (1 / 2 : ℂ) * t₂ 1 0 0‖ ^ 2 +
      ‖t₁ 1 1 0 + t₁ 0 1 1 - t₂ 1 0 1‖ ^ 2 + 2 * ‖t₁ 0 1 1 - (1 / 2 : ℂ) * t₂ 0 1 1‖ ^ 2 := by
    rw [hP]; refine Complex.ofReal_injective ?_; push_cast; rw [hnw_c]
    simp only [← Complex.conj_mul', Fin.sum_univ_two, map_sub, map_add, map_mul, map_div₀,
      map_one, map_ofNat]; rw [ht₁ 1 0 0, ht₁ 1 0 1, ht₂ 0 1 0, ht₂ 1 1 0]; ring
  have hnn : 0 ≤ ‖w‖ ^ 2 -
      3 * ‖(openChainTailGroundSpaceES majumdarGhoshTensor 1 4).starProjection w‖ ^ 2 := by
    rw [hdiff]; positivity
  linarith only [hnn]

private def localSymTail4 : Set (EuclideanSpace ℂ (Cfg 2 4)) :=
  {v | ∃ t : Fin 2 → Fin 2 → ℂ, (∀ a b, t a b = t b a) ∧
    ∀ σ : Cfg 2 4, v σ = majumdarGhoshSingletY (σ 0) (σ 1) * t (σ 2) (σ 3)}

private lemma norm_starProjection_groundSpace_four_localSymTail4
    {v : EuclideanSpace ℂ (Cfg 2 4)} (hv : v ∈ localSymTail4) :
    ‖(mgGroundES 4).starProjection v‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨t, ht, hvf⟩ := hv
  have hv_eq : v = WithLp.toLp 2 (fun σ : Cfg 2 4 =>
      majumdarGhoshSingletY 0 (σ 0) * ((0 : Fin 2 → Fin 2 → Fin 2 → ℂ) (σ 1) (σ 2) (σ 3)) +
        majumdarGhoshSingletY (σ 0) (σ 1) * t (σ 2) (σ 3)) := by ext σ; simp [hvf]
  have hnv : ‖v‖ ^ 2 = 2 * ∑ x : Fin 2, ∑ y : Fin 2, ‖t x y‖ ^ 2 := by
    refine Complex.ofReal_injective ?_; push_cast
    rw [show (‖v‖ : ℂ) ^ 2 = ⟪v, v⟫_ℂ from (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm,
      inner_cfg_eq, sum_cfg_four]
    simp [← Complex.conj_mul', hvf, majumdarGhoshSingletY, Fin.sum_univ_two, map_mul]; ring
  conv_lhs => rw [hv_eq]
  rw [norm_starProjection_groundSpace_four_eq 0 0 (fun _ _ _ => rfl) t ht]
  simp only [Pi.zero_apply, sub_self, norm_zero, sq, mul_zero, add_zero, hnv]; linarith

private lemma majumdarGhosh_leftBoundaryTwo_decomp (k : ℕ) :
    ∀ v ∈ (leftBoundaryMapES majumdarGhoshTensor (2 * k + 4) 2).range,
      ∃ g ∈ mgGroundES (2 * k + 6), v - g ∈ tailFiberSet (2 * k + 1) 5 localW5 := by
  intro v hv; let s := majumdarGhoshSinglet; rw [mem_range_leftBoundaryMapES_iff_rightFiber] at hv
  choose α B hX using fun q : Cfg 2 2 =>
    (majumdarGhosh_mem_groundSpace_even_iff (M := 2 * k + 2) ⟨k + 1, by omega⟩ _).mp
      ((mem_map_groundSpace_iff _ _ _).mp (hv q))
  let α2 (d e : Fin 2) : ℂ := α ![d, e]; let B2 (a c d e : Fin 2) : ℂ := B ![d, e] a c
  let lam0 : ℂ := (α2 1 0 - α2 0 1) / (2 * Complex.invSqrtTwo)
  let mu (a e : Fin 2) : ℂ := (B2 a 1 0 e - B2 a 0 1 e) / (2 * Complex.invSqrtTwo)
  let g : EuclideanSpace ℂ (Cfg 2 (2 * k + 6)) := WithLp.toLp 2 fun σ =>
    lam0 * pairProduct s (List.ofFn σ) + mu (σ 0) (σ (Fin.last (2 * k + 5))) *
      pairProduct s (List.ofFn fun j : Fin (2 * k + 4) => σ j.succ.castSucc)
  refine ⟨g, (mem_map_groundSpace_iff _ _ _).mpr
      ((majumdarGhosh_mem_groundSpace_even_iff (M := 2 * k + 4) ⟨k + 2, by omega⟩ _).mpr
        ⟨lam0, mu, fun _ => rfl⟩),
    fun τ => ⟨fun c d e => Complex.invSqrtTwo * pairProduct s (List.ofFn (Fin.tail τ)) *
        ((B2 (τ 0) c d e + B2 (τ 0) d c e) / 2),
      fun a d e => Complex.invSqrtTwo * pairProduct s (List.ofFn (Fin.init τ)) *
        s (τ (Fin.last (2 * k))) a * ((α2 d e + α2 e d) / 2),
      fun _ _ _ => by ring, fun _ _ _ => by ring, fun ω => ?_⟩⟩
  let σ : Cfg 2 (2 * k + 6) := Fin.append (m := 2 * k + 1) (n := 5) τ ω
  let ω3 : Cfg 2 3 := ![ω 0, ω 1, ω 2]; let q : Cfg 2 2 := ![ω 3, ω 4]
  let u : Cfg 2 (2 * k + 4) := Fin.append (m := 2 * k + 1) (n := 3) τ ω3
  have hσ_eq : σ = Fin.append (m := 2 * k + 4) (n := 2) u q := by
    have hω : ω = Fin.append (m := 3) (n := 2) ω3 q := by ext i; fin_cases i <;> rfl
    funext i
    rw [show σ = Fin.append (m := 2 * k + 1) (n := 5) τ (Fin.append (m := 3) (n := 2) ω3 q) from
      congrArg (Fin.append (m := 2 * k + 1) (n := 5) τ) hω]
    exact (congrFun (Fin.append_assoc τ ω3 q) i).symm
  have hv_eq : v σ = α q * pairProduct s (List.ofFn u) +
      B q (u 0) (u (Fin.last (2 * k + 3))) *
        pairProduct s (List.ofFn fun j : Fin (2 * k + 2) => u j.succ.castSucc) := by
    have h1 := hX q u
    change (ContinuousLinearMap.rightFiber
      (rightSpectatorConfigLinearIsometryEquiv (2 * k + 4) 2 v) q) u = _ at h1
    rw [← h1]; change v σ = v (Fin.append (m := 2 * k + 4) (n := 2) u q); rw [hσ_eq]
  have h0 : σ 0 = τ 0 := (congrArg σ (Fin.ext rfl)).trans (Fin.append_left τ ω 0)
  have hu0 : u 0 = τ 0 := (congrArg u (Fin.ext rfl)).trans (Fin.append_left τ ω3 0)
  have hlast_u : u (Fin.last (2 * k + 3)) = ω 2 :=
    (congrArg u (Fin.ext (by simp))).trans (Fin.append_right τ ω3 2)
  have hlast_σ : σ (Fin.last (2 * k + 5)) = ω 4 :=
    (congrArg σ (Fin.ext (by simp))).trans (Fin.append_right τ ω 4)
  have hτ_snoc : List.ofFn τ = List.ofFn (Fin.init τ) ++ [τ (Fin.last (2 * k))] := by
    rw [List.ofFn_succ', List.concat_eq_append]; rfl
  have hlist_σ : List.ofFn σ =
      List.ofFn (Fin.init τ) ++ [τ (Fin.last (2 * k)), ω 0, ω 1, ω 2, ω 3, ω 4] := by
    rw [List.ofFn_fin_append, hτ_snoc, List.append_assoc]; simp [List.ofFn_succ]
  have hlist_u : List.ofFn u =
      List.ofFn (Fin.init τ) ++ [τ (Fin.last (2 * k)), ω 0, ω 1, ω 2] := by
    rw [List.ofFn_fin_append, hτ_snoc, List.append_assoc]; simp [ω3, List.ofFn_succ]
  have hmid_σ : (List.ofFn fun j : Fin (2 * k + 4) => σ j.succ.castSucc) =
      List.ofFn (Fin.tail τ) ++ [ω 0, ω 1, ω 2, ω 3] := by
    simpa [List.ofFn_succ, Fin.init] using list_ofFn_inner_append (m := 2 * k) (n := 4) τ ω
  have hmid_u : (List.ofFn fun j : Fin (2 * k + 2) => u j.succ.castSucc) =
      List.ofFn (Fin.tail τ) ++ [ω 0, ω 1] := by
    simpa [ω3, List.ofFn_succ, Fin.init] using list_ofFn_inner_append (m := 2 * k) (n := 2) τ ω3
  change v σ - g σ = _; rw [hv_eq]; change _ - (lam0 * pairProduct s (List.ofFn σ) + _) = _
  rw [h0, hu0, hlast_σ, hlast_u, hlist_σ, hlist_u, hmid_σ, hmid_u,
    pairProduct_append_of_even s (by simp), pairProduct_append_of_even s (by simp),
    pairProduct_append_of_even s (by simp), pairProduct_append_of_even s (by simp)]
  simp only [pairProduct_cons_cons, pairProduct_nil, mul_one]
  change α2 (ω 3) (ω 4) * _ + B2 (τ 0) (ω 2) (ω 3) (ω 4) * _ - _ = _
  have hd1 := singlet_symm_decomp α2 (ω 3) (ω 4)
  have hd2 := singlet_symm_decomp (fun c d => B2 (τ 0) c d (ω 4)) (ω 2) (ω 3)
  simp only [lam0, mu, s, majumdarGhoshSinglet] at hd1 hd2 ⊢
  linear_combination
    (pairProduct majumdarGhoshSinglet (List.ofFn (Fin.init τ)) *
      (Complex.invSqrtTwo * majumdarGhoshSingletY (τ (Fin.last (2 * k))) (ω 0) *
        (Complex.invSqrtTwo * majumdarGhoshSingletY (ω 1) (ω 2)))) * hd1 +
    (pairProduct majumdarGhoshSinglet (List.ofFn (Fin.tail τ)) *
      (Complex.invSqrtTwo * majumdarGhoshSingletY (ω 0) (ω 1))) * hd2

/-- Grouped Nachtergaele C3′ bound `ε = 1 / √3 < 1 / √2` for `p = 2, 2p = 4` on every even
Majumdar–Ghosh open chain of length `2M`.
Source: Nachtergaele, arXiv:cond-mat/9601095, Section 3.1; arXiv:cond-mat/9410110, condition C3′. -/
theorem majumdarGhosh_grouped_c3_bound (M : ℕ) :
    ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES majumdarGhoshTensor 2 (2 * M) n).comp
          ((groupedNestedGroundProjectionsES majumdarGhoshTensor 2 (2 * M)).martingaleDifference
            n))‖ ≤ 1 / Real.sqrt 3 := by
  refine grouped_martingaleDifference_norm_le_of_two_le majumdarGhoshTensor (by omega)
    (by positivity) fun n hn2 hnM => ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let A := majumdarGhoshTensor
  let K_tail := LinearMap.ker (Matrix.toEuclideanLin
    ((parentChainInteraction A 4 (2 * k + 6)).restrict
      fun i => 2 * k + 6 - 4 ≤ i.val ∧ i.val + 4 ≤ 2 * k + 6).hamiltonian)
  let rhs := ‖LinearMap.toContinuousLinearMap (K_tail.starProjection.toLinearMap.comp
    (openPrefixGroundProjectionES A 4 (2 * k + 6) (2 * k + 4) -
      openPrefixGroundProjectionES A 4 (2 * k + 6) (2 * k + 6)))‖
  have hspec : ‖LinearMap.toContinuousLinearMap
      ((groupedIntervalGroundProjectionES A 2 (2 * M) (k + 2)).comp
        ((groupedNestedGroundProjectionsES A 2 (2 * M)).martingaleDifference (k + 2)))‖ ≤ rhs := by
    have haux : ∀ (N r : ℕ), N = (2 * k + 6) + r →
        ‖LinearMap.toContinuousLinearMap ((groupedIntervalGroundProjectionES A 2 N (k + 2)).comp
          ((groupedNestedGroundProjectionsES A 2 N).martingaleDifference (k + 2)))‖ ≤ rhs := by
      rintro N r rfl
      have h := norm_suffixGroundProjection_comp_prefixDifference_le_active A
        (R := 4) (l := 4) (n := 2 * k + 6) (r := r) (p := 2 * k + 4) (by omega)
      exact h
    exact haux (2 * M) (2 * M - (2 * k + 6)) (by omega)
  have hleft_ker := ker_hamiltonian_prefix_parentChainInteraction_eq_range_leftBoundaryMapES
    A (R := 4) (n := 2 * k + 4) (r := 2)
    (majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega) (by omega))
  have hfull_ker : LinearMap.ker (Matrix.toEuclideanLin
      ((parentChainInteraction A 4 (2 * k + 6)).restrict
        fun i => i.val + 4 ≤ 2 * k + 6).hamiltonian) = mgGroundES (2 * k + 6) := by
    rw [hamiltonian_prefix_parentChainInteraction_self_eq_hamiltonian_parentChainInteraction]
    exact majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega) (by omega)
  have htail_ker : K_tail = openChainTailGroundSpaceES A (2 * k + 2) 4 :=
    ker_hamiltonian_restrict_parentChainInteraction_eq_openChainTailGroundSpaceES
      A (K := 2 * k + 2) (L := 4) (by omega)
  have hW_le_L : mgGroundES (2 * k + 6) ≤ (leftBoundaryMapES A (2 * k + 4) 2).range := by
    rw [← hleft_ker, ← hfull_ker]
    exact ker_hamiltonian_prefix_parentChainInteraction_antitone A 4 (2 * k + 6) (by omega)
  have hpy := norm_starProjection_comp_sub_le_of_le_sup
    (leftBoundaryMapES A (2 * k + 4) 2).range (openChainTailGroundSpaceES A (2 * k + 2) 4)
    (mgGroundES (2 * k + 6)) (tailFiberSet (2 * k + 1) 5 localW5) hW_le_L
    (map_groundSpace_le_openChainTailGroundSpaceES (K := 2 * k + 2) (l := 3))
    (majumdarGhosh_leftBoundaryTwo_decomp k) (c := 1 / 3) (by norm_num) (by norm_num)
    fun w hw => by
      let w' : EuclideanSpace ℂ (Cfg 2 ((2 * k + 1) + 5)) := w
      have hsq := tailFiberSubspace_starProjection_norm_sq (2 * k + 1) 5
        (openChainTailGroundSpaceES A 1 4) w'
      rw [openChainTailGroundSpaceES_succ_eq_tailFiberSubspace (2 * k + 1)]
      change ‖(tailFiberSubspace (2 * k + 1) 5 _).starProjection w'‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖w'‖ ^ 2
      rw [hsq.1, hsq.2, Finset.mul_sum]
      exact Finset.sum_le_sum fun τ _ => norm_starProjection_tailFour_localW5 (hw τ)
  refine hspec.trans ?_
  have hrhs : rhs =
      ‖(openChainTailGroundSpaceES A (2 * k + 2) 4).starProjection.comp
        ((leftBoundaryMapES A (2 * k + 4) 2).range.starProjection -
          (mgGroundES (2 * k + 6)).starProjection)‖ := by
    simp only [rhs, openPrefixGroundProjectionES, hleft_ker, hfull_ker, htail_ker]; rfl
  rw [hrhs]; simpa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)] using hpy

/-- Uniform spectral gap `(1 - √(2 / 3))²` of the range-four open-chain Majumdar–Ghosh parent
Hamiltonian on every even chain length `2M`.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 2.1(ii); arXiv:cond-mat/9601095,
Section 3.1. -/
theorem majumdarGhosh_parentChainInteraction_four_uniform_gap_even (M : ℕ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 4 (2 * M)).hamiltonian) μ →
        μ = 0 ∨ (((1 - Real.sqrt (2 / 3)) ^ 2 : ℝ) : ℂ) ≤ μ := by
  have hlt : 1 / Real.sqrt 3 < 1 / Real.sqrt 2 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hgap := hamiltonian_parentChainInteraction_gap_of_grouped_c3 majumdarGhoshTensor
    (p := 2) (M := M) (by omega) (ε := 1 / Real.sqrt 3) (by positivity) hlt
    (majumdarGhosh_grouped_c3_bound M)
  have hsimp : 1 / Real.sqrt 3 * Real.sqrt 2 = Real.sqrt (2 / 3) := by
    rw [one_div_mul_eq_div, Real.sqrt_div (by norm_num)]
  simpa only [hsimp] using hgap

/-- Explicit uniform spectral gap `(1 / 3)(1 - √(2 / 3))² > 1 / 90` for even open chains `N ≥ 4`. -/
def majumdarGhoshEvenOpenGap : ℝ := (1 / 3 : ℝ) * (1 - Real.sqrt (2 / 3)) ^ 2

theorem majumdarGhoshEvenOpenGap_gt_inv_90 : (1 / 90 : ℝ) < majumdarGhoshEvenOpenGap := by
  rw [majumdarGhoshEvenOpenGap]
  have hlt : Real.sqrt (2 / 3) < 49 / 60 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h : (11 / 60 : ℝ) ^ 2 < (1 - Real.sqrt (2 / 3)) ^ 2 :=
    pow_lt_pow_left₀ (by linarith only [hlt]) (by norm_num) two_ne_zero
  norm_num at h ⊢; linarith only [h]

theorem majumdarGhoshEvenOpenGap_pos : 0 < majumdarGhoshEvenOpenGap :=
  lt_trans (by norm_num) majumdarGhoshEvenOpenGap_gt_inv_90

/-- **Uniform even open-chain spectral gap:** for every even `N ≥ 4`, every nonzero eigenvalue of
`H_{N,MG}^{(3)}` is at least `majumdarGhoshEvenOpenGap = (1 / 3)(1 - √(2 / 3))² > 1 / 90`. -/
theorem majumdarGhosh_parentChainInteraction_three_gap_even {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction majumdarGhoshTensor 3 N).hamiltonian) μ →
        μ = 0 ∨ (majumdarGhoshEvenOpenGap : ℂ) ≤ μ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by obtain ⟨k, rfl⟩ := hN; omega⟩
  have h := toEuclideanLin_hamiltonian_chainTranslates_gap_of_long_gap_at_length
    majumdarGhoshTensor (LinearMap.toMatrix' (parentInteraction majumdarGhoshTensor 3))
    (posSemidef_toMatrix'_parentInteraction majumdarGhoshTensor 3)
    (R := 3) (W := 4) (N := 2 * M) (by omega) (by norm_num : (0 : ℝ) < 2 / 3)
    majumdarGhosh_parentChainInteraction_four_comparison
    (majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega) (by omega))
    (majumdarGhosh_ker_parentChainInteraction_eq_map_groundSpace (by omega) hN4)
    (majumdarGhosh_parentChainInteraction_four_uniform_gap_even M)
  have hval : (2 / 3 : ℝ) * (1 - Real.sqrt (2 / 3)) ^ 2 / ((4 - 3 + 1 : ℕ) : ℝ) =
      majumdarGhoshEvenOpenGap := by rw [majumdarGhoshEvenOpenGap]; norm_num; ring
  simpa only [parentChainInteraction, hval] using h

/-- Fiberwise four-site tail projection bound: if every `4`-site suffix fiber of `w` has the
singlet-triplet form `majumdarGhoshSingletY (ω 0) (ω 1) * t (ω 2) (ω 3)` with `t` symmetric, then
its projection onto the terminal four-site ground space satisfies `‖P_{tail} w‖² ≤ (1 / 4) ‖w‖²`. -/
theorem majumdarGhosh_norm_starProjection_openChainTailFour_le (K : ℕ)
    {w : EuclideanSpace ℂ (Cfg 2 (K + 4))}
    (hw : ∀ τ : Cfg 2 K, ∃ t : Fin 2 → Fin 2 → ℂ, (∀ a b, t a b = t b a) ∧
      ∀ ω : Cfg 2 4, w (Fin.append τ ω) = majumdarGhoshSingletY (ω 0) (ω 1) * t (ω 2) (ω 3)) :
    ‖(openChainTailGroundSpaceES majumdarGhoshTensor K 4).starProjection w‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
  have hsq := tailFiberSubspace_starProjection_norm_sq K 4 (mgGroundES 4) w
  rw [openChainTailGroundSpaceES_eq_tailFiberSubspace, hsq.1, hsq.2, Finset.mul_sum]
  exact Finset.sum_le_sum fun τ _ => norm_starProjection_groundSpace_four_localSymTail4 (hw τ)

end MPSTensor

end
