/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCyclicWordSpan
public import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicGroundSpaceIndependence
import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import QICLean.Algebra.Word.OrderedProduct

/-!
# Pairwise and multi-block periodic word-span separation without LCM blocking

Given a family of \(b\) pairwise gauge-phase-inequivalent periodic blocks \(A_j\) of bond
dimensions \(d_j \le D\), blocking all blocks by \(\operatorname{lcm}(m_1, \dots, m_b)\) loses a
superpolynomial Landau factor. This module avoids common-LCM blocking altogether by proving
simultaneous surjectivity directly into the product of cyclic matrix subspaces
\(\prod_j \mathcal{C}(Q^{(j)}, L)\) at an explicit cubic-in-\(D\) length
\(L_{\mathrm{sep}}(D, b) = 6 D^2 + (b - 1)(18 D^2 + D + 1)\):

1. **Sector-shift propagation:** left-canonical normalization shifts the cyclic sector left by
   one step, while a right inverse \(\sum_i A^i C_i = 1\) of the letters, built from a
   positive-definite eigenvector of the transfer map, shifts the word length down at fixed sector.
2. **Pairwise periodic trace separation:** for \(j \ne k\) and \(S = 18 D^2 + D + 1\), any
   vanishing trace combination \(\operatorname{tr}(X A_j(w)) + \operatorname{tr}(Y A_k(w)) = 0\)
   with \(X \in \mathcal{C}^*(Q^{(j)}, S)\) and \(Y \in \mathcal{C}^*(Q^{(k)}, S)\) forces
   \(X = 0\) and \(Y = 0\). Otherwise sector-shifting and the open-chain intersection property
   include the ground space of \(A_j\) in that of \(A_k\) at every large length, contradicting
   the decay of their overlap. By trace duality,
   length-\(S\) words span \(\mathcal{C}(Q^{(j)}, S) \times \mathcal{C}(Q^{(k)}, S)\).
3. **Multi-block simultaneous periodic span:** multiplying \(b - 1\) pairwise separating words
   by a length-\(\ge 6 D^2\) single-block tail spans \(\prod_j \mathcal{C}(Q^{(j)}, L)\) for
   every \(L \ge L_{\mathrm{sep}}(D, b)\).

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, direct-sum lemma.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, line 2362 (TI W-state bound).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open MPTensor

namespace MPSTensor

/-- Pairwise periodic separation length \(S(D) = 3 L_0(D) + D + 1 = 18 D^2 + D + 1\). -/
def periodicPairSeparationLength (D : ℕ) : ℕ :=
  3 * periodicWordSpanBound D + D + 1

/-- Multi-block simultaneous periodic span length \(L_0(D) + (b - 1) S(D)\). -/
def periodicMultiBlockSpanLength (D b : ℕ) : ℕ :=
  periodicWordSpanBound D + (b - 1) * periodicPairSeparationLength D

private lemma ofFn_comp_finCongr {α : Type*} {n m : ℕ} (h : n = m) (f : Fin m → α) :
    List.ofFn (f ∘ finCongr h) = List.ofFn f := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, Function.comp_apply, finCongr_apply, Fin.cast_mk]

/-! ### Sector ground space and left/right shift propagation -/

/-- The sector-\(u\) open-chain ground space of \(A\) on length \(M\): all vectors
\(w \mapsto \operatorname{tr}((Q_{u+M} Z Q_u) A(w))\). -/
def sectorGroundSpace {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ) (u : ZMod m) (M : ℕ) :
    Submodule ℂ (NSiteSpace α M) :=
  Submodule.span ℂ (Set.range fun Z : Matrix (Fin D) (Fin D) ℂ ↦
    groundSpaceMap A M (Q (u + (M : ZMod m)) * Z * Q u))

private theorem leftShift_sectorGroundSpace {α : Type*} [Fintype α] {D₁ D₂ m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {Q : ZMod m → Matrix (Fin D₁) (Fin D₁) ℂ}
    (hLeft : IsLeftCanonical A)
    (hShift : ∀ u i, Q u * A i = A i * Q (u + 1))
    {u : ZMod m} {M : ℕ}
    (hSub : sectorGroundSpace A Q u (M + 1) ≤ groundSpace B (M + 1)) :
    sectorGroundSpace A Q (u + 1) M ≤ groundSpace B M := by
  rw [sectorGroundSpace, Submodule.span_le]
  rintro _ ⟨Z, rfl⟩
  have hterm : ∀ i : α,
      groundSpaceMap A M (Q (u + 1 + (M : ZMod m)) * (Z * (A i)ᴴ * A i) * Q (u + 1)) ∈
        groundSpace B M := fun i ↦ by
    have hmem : groundSpaceMap A (M + 1)
        (Q (u + ((M + 1 : ℕ) : ZMod m)) * (Z * (A i)ᴴ) * Q u) ∈ groundSpace B (M + 1) :=
      hSub (Submodule.subset_span ⟨Z * (A i)ᴴ, rfl⟩)
    obtain ⟨W, hW⟩ := hmem
    refine ⟨W * B i, ?_⟩
    funext w
    have hw := congrFun hW (Fin.cons i w)
    simp only [groundSpaceMap_apply, List.ofFn_cons, Kraus.evalWord_cons] at hw ⊢
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hw]
    have hadd : u + ((M + 1 : ℕ) : ZMod m) = u + 1 + (M : ZMod m) := by push_cast; ring
    rw [hadd, Matrix.mul_assoc (A i), Matrix.trace_mul_comm (A i),
      Matrix.mul_assoc (Kraus.evalWord A _), Matrix.mul_assoc (Q _ * (Z * (A i)ᴴ)), hShift u i]
    simp only [Matrix.mul_assoc]
  have hsum : groundSpaceMap A M (Q (u + 1 + (M : ZMod m)) * Z * Q (u + 1)) =
      ∑ i : α, groundSpaceMap A M
        (Q (u + 1 + (M : ZMod m)) * (Z * (A i)ᴴ * A i) * Q (u + 1)) := by
    rw [← map_sum]
    congr 1
    calc Q (u + 1 + (M : ZMod m)) * Z * Q (u + 1)
        = Q (u + 1 + (M : ZMod m)) * (Z * ∑ i : α, (A i)ᴴ * A i) * Q (u + 1) := by
          rw [hLeft, Matrix.mul_one]
      _ = ∑ i : α, Q (u + 1 + (M : ZMod m)) * (Z * (A i)ᴴ * A i) * Q (u + 1) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  dsimp only
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ hterm i

private theorem rightShift_sectorGroundSpace {α : Type*} [Fintype α] {D₁ D₂ m : ℕ} [NeZero m]
    [NeZero D₁] {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {Q : ZMod m → Matrix (Fin D₁) (Fin D₁) ℂ}
    (hIrr : Kraus.IsIrreducibleFamily A) (hLeft : IsLeftCanonical A)
    (hShift : ∀ u i, Q u * A i = A i * Q (u + 1))
    {u : ZMod m} {M : ℕ}
    (hSub : sectorGroundSpace A Q u (M + 1) ≤ groundSpace B (M + 1)) :
    sectorGroundSpace A Q u M ≤ groundSpace B M := by
  have hAne : ∃ i : α, A i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (1 : Matrix (Fin D₁) (Fin D₁) ℂ) = 0 := by
      rw [← hLeft]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    exact one_ne_zero (congrFun (congrFun h0 ⟨0, NeZero.pos D₁⟩) ⟨0, NeZero.pos D₁⟩)
  obtain ⟨ρ, r, hρ, hr, hEig⟩ := exists_posDef_transferMap_eigenvector_of_irreducible A hIrr hAne
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hρ_unit : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  -- The letters of `A` have the right inverse `C i = r⁻¹ ρ (A i)ᴴ ρ⁻¹`.
  let C : α → Matrix (Fin D₁) (Fin D₁) ℂ := fun i ↦ (r : ℂ)⁻¹ • (ρ * (A i)ᴴ * ρ⁻¹)
  have hC : ∑ i : α, A i * C i = 1 := by
    calc ∑ i : α, A i * C i = (r : ℂ)⁻¹ • ((∑ i : α, A i * ρ * (A i)ᴴ) * ρ⁻¹) := by
          simp only [C, Matrix.mul_smul, ← Finset.smul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = (r : ℂ)⁻¹ • (((r : ℂ) • ρ) * ρ⁻¹) := by rw [← hEig]; rfl
      _ = 1 := by
          rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr_ne, one_smul,
            Matrix.mul_nonsing_inv _ hρ_unit]
  rw [sectorGroundSpace, Submodule.span_le]
  rintro _ ⟨Z, rfl⟩
  have hsum : groundSpaceMap A M (Q (u + (M : ZMod m)) * Z * Q u) =
      ∑ i : α, groundSpaceMap A M (Q (u + (M : ZMod m)) * (A i * C i) * Z * Q u) := by
    rw [← map_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, hC, Matrix.mul_one]
  dsimp only
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨W, hW⟩ := hSub (Submodule.subset_span ⟨C i * Z, rfl⟩)
  refine ⟨B i * W, ?_⟩
  funext w
  have hw := congrFun hW (Fin.snoc w i)
  have hadd : u + ((M + 1 : ℕ) : ZMod m) = u + (M : ZMod m) + 1 := by push_cast; ring
  simp only [groundSpaceMap_apply, List.ofFn_snoc, Kraus.evalWord_append,
    Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, hadd] at hw ⊢
  rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc (Kraus.evalWord A _), ← Matrix.mul_assoc (A i),
    ← Matrix.mul_assoc (A i), ← hShift]
  simp only [Matrix.mul_assoc]

/-! ### Pairwise periodic trace separation at \(S = 18 D^2 + D + 1\) -/

/-- Step 4 of `periodic_pairwise_trace_vanish`: shifting one sector inclusion across `m₁ ≤ D`
sectors gives the inclusion of the whole ground spaces at length `L₀ + 1`. -/
private theorem groundSpace_succ_le_of_sectorGroundSpace_le {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ : ℕ} [NeZero m₁]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hD₁ : D₁ ≤ D) (hm₁ : m₁ ≤ D₁)
    (CA : PeriodicCyclicSpanData A m₁ (periodicWordSpanBound D)) (u₀ : ZMod m₁)
    (hSec : sectorGroundSpace A CA.Q (u₀ + (periodicWordSpanBound D : ZMod m₁))
        (periodicWordSpanBound D + D + 1) ≤ groundSpace B (periodicWordSpanBound D + D + 1)) :
    groundSpace A (periodicWordSpanBound D + 1) ≤
      groundSpace B (periodicWordSpanBound D + 1) := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  let L₀ := periodicWordSpanBound D
  let L₂ := L₀ + D + 1
  have hshift_all : ∀ k : ℕ, k ≤ D →
      sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁) + (k : ZMod m₁)) (L₀ + 1) ≤
        groundSpace B (L₀ + 1) := by
    have hstep : ∀ s t : ℕ, s + t ≤ D →
        sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁) + (s : ZMod m₁)) (L₂ - (s + t)) ≤
          groundSpace B (L₂ - (s + t)) := by
      intro s
      induction s with
      | zero =>
        intro t ht
        induction t with
        | zero => simpa using hSec
        | succ t iht =>
          have hsub : L₂ - t = (L₂ - (t + 1)) + 1 := by dsimp only [L₂]; omega
          have hprev := iht (by omega)
          rw [Nat.zero_add, hsub] at hprev
          rw [Nat.zero_add]
          exact rightShift_sectorGroundSpace
            hA.irreducible hA.leftCanonical CA.shift hprev
      | succ s ihs =>
        intro t ht
        have hsub : L₂ - (s + t) = (L₂ - (s + 1 + t)) + 1 := by dsimp only [L₂]; omega
        have hprev := ihs t (by omega)
        rw [hsub] at hprev
        have hls := leftShift_sectorGroundSpace hA.leftCanonical CA.shift hprev
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, ge_iff_le] using hls
    intro k hk
    have h := hstep k (D - k) (by omega)
    have hlen : L₂ - (k + (D - k)) = L₀ + 1 := by dsimp only [L₂]; omega
    rwa [hlen] at h
  rintro _ ⟨Z, rfl⟩
  have hZ : groundSpaceMap A (L₀ + 1) Z =
      ∑ u : ZMod m₁, groundSpaceMap A (L₀ + 1)
        (CA.Q (u + ((L₀ + 1 : ℕ) : ZMod m₁)) * Z * CA.Q u) := by
    funext σ
    have hmem_σ : Kraus.evalWord A (List.ofFn σ) ∈ cyclicMatrixSubspace CA.Q (L₀ + 1) := by
      simpa [List.length_ofFn] using evalWord_mem_cyclicMatrixSubspace A CA.Q CA.shift
        (List.ofFn σ)
    rw [Finset.sum_apply, groundSpaceMap_apply, Matrix.trace_mul_comm,
      ← trace_cyclicBoundaryProj_mul CA.mul_eq_ite CA.sum_eq_one Z hmem_σ,
      cyclicBoundaryProj, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [groundSpaceMap_apply, Matrix.trace_mul_comm]
  rw [hZ]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  let k : ℕ := (u - (u₀ + (L₀ : ZMod m₁))).val
  have hk_lt : k < m₁ := ZMod.val_lt _
  have hk_le : k ≤ D := by omega
  have hu_eq : u₀ + (L₀ : ZMod m₁) + (k : ZMod m₁) = u := by
    dsimp only [k]; rw [ZMod.natCast_zmod_val]; ring
  rw [← hu_eq]
  exact hshift_all k hk_le (Submodule.subset_span ⟨Z, rfl⟩)

/-- Step 5 of `periodic_pairwise_trace_vanish`: an inclusion of ground spaces at length
`L₀ + 1` propagates to all longer lengths and contradicts the decay of the overlap between the
ground spaces of inequivalent periodic tensors. -/
private theorem false_of_groundSpace_succ_le {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ m₂ : ℕ} [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (CB : PeriodicCyclicSpanData B m₂ (periodicWordSpanBound D))
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (hBase : groundSpace A (periodicWordSpanBound D + 1) ≤
      groundSpace B (periodicWordSpanBound D + 1)) : False := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  obtain ⟨N, hN, hOverlap⟩ := ((Filter.eventually_ge_atTop (periodicWordSpanBound D + 1)).and
    (hA.eventually_norm_inner_map_groundSpace_le_of_inequivalent hB
      (fun e h ↦ by subst e; exact hNe rfl h.symm) (one_half_pos (α := ℝ)))).exists
  have hle := groundSpace_le_of_groundSpace_le_succ hB.leftCanonical CB hBase N hN
  -- Every ground space vector is orthogonal to itself up to half its squared norm, hence zero.
  have hzero : ∀ ψ ∈ groundSpace A N, ψ = 0 := fun ψ hψ ↦ by
    have h := hOverlap (WithLp.toLp 2 ψ) ⟨ψ, hψ, rfl⟩ (WithLp.toLp 2 ψ) ⟨ψ, hle hψ, rfl⟩
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
    have hnorm : ‖WithLp.toLp 2 ψ‖ = 0 := by nlinarith [norm_nonneg (WithLp.toLp 2 ψ)]
    simpa using hnorm
  have hword : ∀ σ : Fin N → α, Kraus.evalWord A (List.ofFn σ) = 0 := fun σ ↦
    Matrix.ext_iff_trace_mul_right.mpr fun Y ↦ by
      simpa [groundSpaceMap_apply] using congrFun (hzero _ ⟨Y, rfl⟩) σ
  have h := Kraus.sum_evalWord_conjTranspose_mul_evalWord A hA.leftCanonical N
  simp [hword] at h

private theorem periodic_pairwise_trace_vanish {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (hD₁ : D₁ ≤ D) (hm₁ : m₁ ≤ D₁)
    (CA : PeriodicCyclicSpanData A m₁ (periodicWordSpanBound D))
    (CB : PeriodicCyclicSpanData B m₂ (periodicWordSpanBound D))
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hX : X ∈ cyclicBoundarySpace CA.Q (periodicPairSeparationLength D))
    (hzero : ∀ σ : Fin (periodicPairSeparationLength D) → α,
      Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
        Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0) :
    X = 0 := by
  classical
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  let L₀ := periodicWordSpanBound D
  let S := periodicPairSeparationLength D
  let L₂ := L₀ + D + 1
  have hS_split : S = L₀ + L₂ + L₀ := by dsimp only [S, L₂, periodicPairSeparationLength]; omega
  by_contra hXne
  -- Step 1: pick a nonzero sector corner `X₀ = Q(u₀ + S) * X * Q(u₀)`.
  have hX_sum : X = ∑ u : ZMod m₁, CA.Q (u + (S : ZMod m₁)) * X * CA.Q u := by
    calc X = X * (∑ u : ZMod m₁, CA.Q u) := by rw [CA.sum_eq_one, Matrix.mul_one]
      _ = ∑ u : ZMod m₁, X * CA.Q u := Matrix.mul_sum _ _ _
      _ = ∑ u : ZMod m₁, CA.Q (u + (S : ZMod m₁)) * X * CA.Q u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hX u, Matrix.mul_assoc, (CA.proj u).2]
  have hex_u : ∃ u₀ : ZMod m₁, CA.Q (u₀ + (S : ZMod m₁)) * X * CA.Q u₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hXne (hX_sum.trans (Finset.sum_eq_zero fun u _ ↦ hall u))
  obtain ⟨u₀, hu₀⟩ := hex_u
  set X₀ := CA.Q (u₀ + (S : ZMod m₁)) * X * CA.Q u₀
  have hex_pq : ∃ p q : Fin D₁, X₀ p q ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu₀ (by ext p q; exact hall p q)
  obtain ⟨p, q, hpq⟩ := hex_pq
  -- Step 2: `T * X * R` with `T, R ∈ cyclicMatrixSubspace CA.Q L₀` lands in `groundSpace B L₂`.
  have hTR_mem : ∀ R T : Matrix (Fin D₁) (Fin D₁) ℂ,
      R ∈ cyclicMatrixSubspace CA.Q L₀ → T ∈ cyclicMatrixSubspace CA.Q L₀ →
      groundSpaceMap A L₂ (T * X * R) ∈ groundSpace B L₂ := by
    have hword : ∀ (w₁ w₃ : Fin L₀ → α),
        groundSpaceMap A L₂ (Kraus.evalWord A (List.ofFn w₃) * X *
          Kraus.evalWord A (List.ofFn w₁)) ∈ groundSpace B L₂ := fun w₁ w₃ ↦ by
      refine ⟨-(Kraus.evalWord B (List.ofFn w₃) * Y * Kraus.evalWord B (List.ofFn w₁)), ?_⟩
      funext w₂
      let σ : Fin S → α :=
        (Fin.append (Fin.append w₁ w₂) w₃) ∘ finCongr hS_split
      have hσ_list : List.ofFn σ = List.ofFn w₁ ++ List.ofFn w₂ ++ List.ofFn w₃ := by
        rw [ofFn_comp_finCongr hS_split, List.ofFn_fin_append, List.ofFn_fin_append]
      have htot := hzero σ
      rw [hσ_list, Kraus.evalWord_append, Kraus.evalWord_append, Kraus.evalWord_append,
        Kraus.evalWord_append] at htot
      have htrace_split : ∀ {n : ℕ} (C : MPTensor α (Fin n)) (Z : Matrix (Fin n) (Fin n) ℂ),
          Matrix.trace (Z * (Kraus.evalWord C (List.ofFn w₁) *
            Kraus.evalWord C (List.ofFn w₂) * Kraus.evalWord C (List.ofFn w₃))) =
            groundSpaceMap C L₂ (Kraus.evalWord C (List.ofFn w₃) * Z *
              Kraus.evalWord C (List.ofFn w₁)) w₂ := fun C Z ↦ by
        have h := Matrix.trace_mul_comm (Z * Kraus.evalWord C (List.ofFn w₁))
          (Kraus.evalWord C (List.ofFn w₂) * Kraus.evalWord C (List.ofFn w₃))
        simpa only [groundSpaceMap_apply, Matrix.mul_assoc] using h
      rw [htrace_split A X, htrace_split B Y] at htot
      rw [map_neg, Pi.neg_apply]
      exact (eq_neg_of_add_eq_zero_left htot).symm
    intro R T hR hT
    rw [← CA.wordSpan_eq L₀ le_rfl] at hR hT
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
    · rintro _ ⟨w₃, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
      · rintro _ ⟨w₁, rfl⟩; exact hword w₁ w₃
      · simp
      · intro R₁ R₂ _ _ h₁ h₂
        simpa [Matrix.mul_add, map_add] using Submodule.add_mem _ h₁ h₂
      · intro c R₁ _ h₁
        simp only [Matrix.mul_smul, map_smul]
        exact Submodule.smul_mem _ c h₁
    · simp
    · intro T₁ T₂ _ _ h₁ h₂
      simpa [Matrix.add_mul, map_add] using Submodule.add_mem _ h₁ h₂
    · intro c T₁ _ h₁
      simp only [Matrix.smul_mul, map_smul]
      exact Submodule.smul_mem _ c h₁
  -- Step 3: deduce `sectorGroundSpace A CA.Q (u₀ + L₀) L₂ ≤ groundSpace B L₂`.
  have hSec : sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁)) L₂ ≤ groundSpace B L₂ := by
    rw [sectorGroundSpace, Submodule.span_le]
    rintro _ ⟨Z, rfl⟩
    have hunit : ∀ a b : Fin D₁,
        groundSpaceMap A L₂
          (CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a b 1 *
            CA.Q (u₀ + (L₀ : ZMod m₁))) ∈ groundSpace B L₂ := fun a b ↦ by
      let T := CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a p 1 *
        CA.Q (u₀ + (S : ZMod m₁))
      let R := CA.Q u₀ * Matrix.single q b 1 * CA.Q (u₀ + (L₀ : ZMod m₁))
      have hT_cyc : T ∈ cyclicMatrixSubspace CA.Q L₀ := by
        intro v
        have hSmod : u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁) + (L₀ : ZMod m₁) =
            u₀ + (S : ZMod m₁) := by rw [hS_split]; push_cast; ring
        by_cases hv : v = u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)
        · subst hv
          simp only [T, hSmod, Matrix.mul_assoc, (CA.proj _).2]
          rw [← Matrix.mul_assoc (CA.Q _), (CA.proj _).2]
        · have hne : u₀ + (S : ZMod m₁) ≠ v + (L₀ : ZMod m₁) := fun h ↦
            hv (add_right_cancel (hSmod.trans h).symm)
          simp only [T, ← Matrix.mul_assoc, CA.ortho _ _ hv, Matrix.zero_mul]
          rw [Matrix.mul_assoc _ (CA.Q (u₀ + (S : ZMod m₁))), CA.ortho _ _ hne, Matrix.mul_zero]
      have hR_cyc : R ∈ cyclicMatrixSubspace CA.Q L₀ := by
        intro v
        by_cases hv : v = u₀
        · subst hv
          simp only [R, Matrix.mul_assoc, (CA.proj _).2]
          rw [← Matrix.mul_assoc (CA.Q _), (CA.proj _).2]
        · have hne : u₀ + (L₀ : ZMod m₁) ≠ v + (L₀ : ZMod m₁) := fun h ↦
            hv (add_right_cancel h).symm
          simp only [R, ← Matrix.mul_assoc, CA.ortho _ _ hv, Matrix.zero_mul]
          rw [Matrix.mul_assoc _ (CA.Q (u₀ + (L₀ : ZMod m₁))), CA.ortho _ _ hne, Matrix.mul_zero]
      have hprod : T * X * R =
          X₀ p q • (CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a b 1 *
            CA.Q (u₀ + (L₀ : ZMod m₁))) := by
        have hmid : Matrix.single a p (1 : ℂ) * X₀ * Matrix.single q b 1 =
            X₀ p q • Matrix.single a b 1 := by
          ext r c
          by_cases hr : a = r <;> by_cases hc : b = c <;>
            simp [Matrix.mul_apply, Matrix.single_apply, hr, hc]
        calc T * X * R
            = CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) *
                (Matrix.single a p 1 * X₀ * Matrix.single q b 1) *
                CA.Q (u₀ + (L₀ : ZMod m₁)) := by
              simp only [T, R, X₀, Matrix.mul_assoc]
          _ = _ := by rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
      have hmem := hTR_mem R T hR_cyc hT_cyc
      rw [hprod, map_smul] at hmem
      simpa [smul_smul, inv_mul_cancel₀ hpq] using Submodule.smul_mem _ (X₀ p q)⁻¹ hmem
    have hdecomp : CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Z * CA.Q (u₀ + (L₀ : ZMod m₁)) =
        ∑ a : Fin D₁, ∑ b : Fin D₁, Z a b •
          (CA.Q (u₀ + (L₀ : ZMod m₁) + (L₂ : ZMod m₁)) * Matrix.single a b 1 *
            CA.Q (u₀ + (L₀ : ZMod m₁))) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show Matrix.single a b (Z a b) = Z a b • Matrix.single a b 1 by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], Matrix.mul_smul, Matrix.smul_mul]
    dsimp only
    rw [hdecomp, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hunit a b)
  exact false_of_groundSpace_succ_le hA hB CB hNe
    (groundSpace_succ_le_of_sectorGroundSpace_le hA hD₁ hm₁ CA u₀ hSec)

/-- **Pairwise periodic trace separation:**
for two gauge-phase-inequivalent periodic blocks \(A, B\) of bond dimensions at most \(D\) with
cyclic span data at \(L_0 = 6 D^2\), at length \(S = 18 D^2 + D + 1\), the joint word span equals
the full product \(\mathcal{C}(Q_A, S) \times \mathcal{C}(Q_B, S)\). -/
theorem periodic_pairwise_span_of_not_gaugePhaseEquiv {α : Type*} [Fintype α]
    {D D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (hD₁ : D₁ ≤ D) (hm₁ : m₁ ≤ D₁)
    (CA : PeriodicCyclicSpanData A m₁ (periodicWordSpanBound D))
    (CB : PeriodicCyclicSpanData B m₂ (periodicWordSpanBound D))
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    Submodule.span ℂ (Set.range fun σ : Fin (periodicPairSeparationLength D) → α ↦
      (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ))) =
      Submodule.prod (cyclicMatrixSubspace CA.Q (periodicPairSeparationLength D))
        (cyclicMatrixSubspace CB.Q (periodicPairSeparationLength D)) := by
  classical
  let L₀ := periodicWordSpanBound D
  let S := periodicPairSeparationLength D
  have hvanish_symm : ∀ (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ),
      X ∈ cyclicBoundarySpace CA.Q S → Y ∈ cyclicBoundarySpace CB.Q S →
      (∀ σ : Fin S → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
        Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0) → X = 0 ∧ Y = 0 := by
    intro X Y hX hY hzero
    have hX0 := periodic_pairwise_trace_vanish hA hB hD₁ hm₁ CA CB hNe X Y hX hzero
    rw [hX0] at hzero
    refine ⟨hX0, eq_zero_of_trace_mul_evalWord_eq_zero CB
      (by dsimp only [S, L₀, periodicPairSeparationLength]; omega) hY ?_⟩
    intro σ
    simpa only [zero_mul, Matrix.trace_zero, zero_add] using hzero σ
  -- Conclude equality of submodules by finite-dimensional Hilbert/Frobenius orthogonal complement.
  let U := Submodule.span ℂ (Set.range fun σ : Fin S → α ↦
    (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ)))
  let V := Submodule.prod (cyclicMatrixSubspace CA.Q S) (cyclicMatrixSubspace CB.Q S)
  have hUV : U ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    have hAσ : Kraus.evalWord A (List.ofFn σ) ∈ cyclicMatrixSubspace CA.Q S := by
      simpa [List.length_ofFn] using
        evalWord_mem_cyclicMatrixSubspace A CA.Q CA.shift (List.ofFn σ)
    have hBσ : Kraus.evalWord B (List.ofFn σ) ∈ cyclicMatrixSubspace CB.Q S := by
      simpa [List.length_ofFn] using
        evalWord_mem_cyclicMatrixSubspace B CB.Q CB.shift (List.ofFn σ)
    exact ⟨hAσ, hBσ⟩
  apply le_antisymm hUV
  -- Show any linear functional on `V` vanishing on `U` is zero (via trace duality).
  by_contra hnot
  obtain ⟨v, hvV, hvU⟩ : ∃ v ∈ V, v ∉ U := by
    by_contra hall; push Not at hall; exact hnot hall
  have hne : (Submodule.mkQ U) v ≠ 0 := (Submodule.Quotient.mk_eq_zero U).not.mpr hvU
  let bq := Module.Basis.ofVectorSpace ℂ ((Matrix (Fin D₁) (Fin D₁) ℂ ×
    Matrix (Fin D₂) (Fin D₂) ℂ) ⧸ U)
  have hne_repr : bq.repr (Submodule.mkQ U v) ≠ 0 := fun h ↦
    hne (bq.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨idx, hidx⟩ : ∃ idx, bq.repr (Submodule.mkQ U v) idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hne_repr (Finsupp.ext hall)
  let φ : (Matrix (Fin D₁) (Fin D₁) ℂ × Matrix (Fin D₂) (Fin D₂) ℂ) →ₗ[ℂ] ℂ :=
    (bq.coord idx).comp (Submodule.mkQ U)
  let X₀ : Matrix (Fin D₁) (Fin D₁) ℂ := fun p q ↦ φ (Matrix.single q p 1, 0)
  let Y₀ : Matrix (Fin D₂) (Fin D₂) ℂ := fun p q ↦ φ (0, Matrix.single q p 1)
  have hφ_eq : ∀ P Q, φ (P, Q) = Matrix.trace (X₀ * P) + Matrix.trace (Y₀ * Q) := fun P Q ↦ by
    have hP : (P, (0 : Matrix (Fin D₂) (Fin D₂) ℂ)) =
        ∑ p : Fin D₁, ∑ q : Fin D₁, P p q • (Matrix.single p q 1, 0) :=
      Prod.ext (by ext r c; simp only [Prod.smul_mk, Matrix.smul_single, smul_eq_mul, mul_one,
        smul_zero, Prod.fst_sum, Matrix.sum_apply, Matrix.single_apply, ite_and,
        Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero])
        (by simp [Prod.snd_sum])
    have hQ : ((0 : Matrix (Fin D₁) (Fin D₁) ℂ), Q) =
        ∑ p : Fin D₂, ∑ q : Fin D₂, Q p q • (0, Matrix.single p q 1) :=
      Prod.ext (by simp [Prod.fst_sum])
        (by ext r c; simp [Prod.snd_sum, Matrix.sum_apply, Matrix.single_apply, ite_and])
    rw [show (P, Q) = (P, 0) + (0, Q) from by ext <;> simp, map_add, hP, hQ]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, X₀, Y₀]
    congr 1 <;> [rw [Finset.sum_comm]; rw [Finset.sum_comm]] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let X := cyclicBoundaryProj CA.Q S X₀
  let Y := cyclicBoundaryProj CB.Q S Y₀
  have hφ_on_V : ∀ z ∈ V, φ z = Matrix.trace (X * z.1) + Matrix.trace (Y * z.2) := fun z hz ↦ by
    rw [hφ_eq z.1 z.2, trace_cyclicBoundaryProj_mul CA.mul_eq_ite CA.sum_eq_one X₀ hz.1,
      trace_cyclicBoundaryProj_mul CB.mul_eq_ite CB.sum_eq_one Y₀ hz.2]
  have hzero_XY : ∀ σ : Fin S → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
      Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0 := fun σ ↦ by
    have hmemU : (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ)) ∈ U :=
      Submodule.subset_span ⟨σ, rfl⟩
    rw [← hφ_on_V _ (hUV hmemU)]
    change bq.coord idx (Submodule.Quotient.mk _) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hmemU, map_zero]
  obtain ⟨hX0, hY0⟩ := hvanish_symm X Y (cyclicBoundaryProj_mem CA.mul_eq_ite S X₀)
    (cyclicBoundaryProj_mem CB.mul_eq_ite S Y₀) hzero_XY
  exact hidx (by change φ v = 0; rw [hφ_on_V v hvV, hX0, hY0]; simp)

/-! ### Multi-block simultaneous periodic span at \(L_{\mathrm{sep}} = L_0 + (b - 1) S\) -/

/-- **Multi-block simultaneous periodic span:**
for any \(b\) pairwise gauge-phase-inequivalent periodic blocks \(A_j\) of bond dimensions
\(d_j \le D\) with cyclic span data at \(L_0 = 6 D^2\), the tuple word evaluations of length
\(L \ge L_{\mathrm{sep}}(D, b)\) span the full product of cyclic matrix subspaces
\(\prod_j \mathcal{C}(Q^{(j)}, L)\). -/
theorem periodic_multiblock_simultaneous_span {α : Type*} [Fintype α] {D b : ℕ}
    {dim period : Fin b → ℕ} [∀ j, NeZero (period j)]
    (A : (j : Fin b) → MPTensor α (Fin (dim j)))
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (hDim : ∀ j, dim j ≤ D) (hPer_le : ∀ j, period j ≤ dim j)
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (periodicWordSpanBound D))
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    {L : ℕ} (hL : periodicMultiBlockSpanLength D b ≤ L)
    (X : ∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ cyclicMatrixSubspace (C j).Q L) :
    X ∈ Submodule.span ℂ (Set.range fun σ : Fin L → α ↦
      fun j : Fin b ↦ Kraus.evalWord (A j) (List.ofFn σ)) := by
  classical
  let S := periodicPairSeparationLength D
  let spanTuple (n : ℕ) : Submodule ℂ (∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :=
    Submodule.span ℂ (Set.range (wordTuple A n))
  -- Every element of a single cyclic subspace extends to a tuple vanishing on a list of blocks.
  have hchain : ∀ (j : Fin b) (ls : List (Fin b)), (∀ k ∈ ls, k ≠ j) →
      ∀ M : ℕ, periodicWordSpanBound D + ls.length * S ≤ M →
      ∀ Z ∈ Kraus.wordSpan (A j) M, ∃ T ∈ spanTuple M, T j = Z ∧ ∀ k ∈ ls, T k = 0 := by
    intro j ls
    induction ls with
    | nil =>
      intro _ M _ Z hZ
      have hlift : Kraus.wordSpan (A j) M ≤ (spanTuple M).map (LinearMap.proj j) :=
        Submodule.span_le.mpr <| by
          rintro _ ⟨σ, rfl⟩
          exact ⟨_, Submodule.subset_span ⟨σ, rfl⟩, rfl⟩
      obtain ⟨T, hT, hTj⟩ := hlift hZ
      exact ⟨T, hT, hTj, by simp⟩
    | cons k ls ih =>
      intro hls M hM Z hZ
      have hkj : k ≠ j := hls k List.mem_cons_self
      rw [List.length_cons, Nat.add_mul, one_mul] at hM
      obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le (show S ≤ M by omega)
      have hpair := periodic_pairwise_span_of_not_gaugePhaseEquiv
        (hPer j) (hPer k) (hDim j) (hPer_le j) (C j) (C k)
        (fun hdim hGP ↦ hDistinct j k hkj.symm hdim (by simpa [eqRec_eq_cast] using hGP))
      have hlift : Submodule.span ℂ (Set.range fun σ : Fin S → α ↦
          (Kraus.evalWord (A j) (List.ofFn σ), Kraus.evalWord (A k) (List.ofFn σ))) ≤
          (spanTuple S).map ((LinearMap.proj j).prod (LinearMap.proj k)) :=
        Submodule.span_le.mpr <| by
          rintro _ ⟨σ, rfl⟩
          exact ⟨_, Submodule.subset_span ⟨σ, rfl⟩, rfl⟩
      rw [Kraus.wordSpan_add] at hZ
      refine Submodule.mul_induction_on hZ (fun P hP R hR ↦ ?_) ?_
      · rw [(C j).wordSpan_eq S (by dsimp only [S, periodicPairSeparationLength]; omega)] at hP
        obtain ⟨T₁, hT₁, hT₁jk⟩ := hlift (x := (P, 0)) (hpair.ge ⟨hP, Submodule.zero_mem _⟩)
        obtain ⟨hT₁j, hT₁k⟩ := Prod.ext_iff.mp hT₁jk
        obtain ⟨T₂, hT₂, hT₂j, hT₂ls⟩ :=
          ih (fun t ht ↦ hls t (List.mem_cons_of_mem k ht)) M' (by omega) R hR
        refine ⟨_, pointwise_mul_mem_span_wordTuple_add A hT₁ hT₂, congrArg₂ _ hT₁j hT₂j, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact (congrArg (· * T₂ t) hT₁k).trans (Matrix.zero_mul _)
        · exact (congrArg (T₁ t * ·) (hT₂ls t ht)).trans (Matrix.mul_zero _)
      · rintro Z₁ Z₂ ⟨T₁, hT₁, hj₁, hls₁⟩ ⟨T₂, hT₂, hj₂, hls₂⟩
        exact ⟨T₁ + T₂, Submodule.add_mem _ hT₁ hT₂, congrArg₂ (· + ·) hj₁ hj₂,
          fun t ht ↦ by rw [Pi.add_apply, hls₁ t ht, hls₂ t ht, add_zero]⟩
  rw [← Finset.univ_sum_single X]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hlen : (Finset.univ.erase j).toList.length = b - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  obtain ⟨T, hT, hTj, hT0⟩ := hchain j (Finset.univ.erase j).toList (by simp) L
    (by rw [hlen]; exact hL) (X j) (by
      rw [(C j).wordSpan_eq L ((Nat.le_add_right _ _).trans hL)]; exact hX j)
  have hTeq : T = Pi.single j (X j) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simpa using hTj
    · rw [Pi.single_eq_of_ne hkj, hT0 k (by simp [hkj])]
  exact hTeq ▸ hT

end MPSTensor
