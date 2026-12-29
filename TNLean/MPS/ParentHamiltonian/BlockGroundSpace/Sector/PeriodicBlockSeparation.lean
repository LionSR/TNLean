/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCyclicWordSpan
public import TNLean.MPS.CanonicalForm.BNT.Separation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicGroundSpaceIndependence
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.Tensor.Gauge.WordTupleSeparation
import QICLean.Algebra.Matrix.TraceFormDuality
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import QICLean.Algebra.Word.OrderedProduct

/-!
# Pairwise and multi-block periodic word-span separation without LCM blocking

Let \(A_j\) be periodic tensors with total bond dimension at most \(D\), no two
related by a gauge and a scalar. For every \(L\ge 5D^2\) the span of the tuples
of words is exactly the product of the individual cyclic matrix spaces. No common
multiple of the periods is needed.

For a pair with cyclic span thresholds \(L,M\), a trace relation on \(2L+M+m\)
sites would put an entire sector of the first tensor in the local space of the
second. The \(m-1\) shifts needed to reach the other sectors leave \(M+1\) sites.
The open-chain intersection property then contradicts the decay of the overlap.
Here \(m\) is the first tensor's period.

For a family, separate a smallest active block from the other active blocks.
The sum of the individual pair lengths still fits in the single-block bound
applied to the total dimension. With only a common *upper* bound on individual
dimensions the alternative length is \(\max(5D^2,(b-1)(15D^2+D))\).

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, direct-sum lemma.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, line 2362 (TI W-state bound).
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder
open MPTensor

namespace MPSTensor

/-- Pairwise periodic separation length \(S(D) = 3 L_0(D) + D = 15 D^2 + D\). -/
def periodicPairSeparationLength (D : ℕ) : ℕ :=
  3 * periodicWordSpanBound D + D

/-- Multi-block simultaneous periodic span length \(\max(L_0(D), (b - 1) S(D))\). -/
def periodicMultiBlockSpanLength (D b : ℕ) : ℕ :=
  max (periodicWordSpanBound D) ((b - 1) * periodicPairSeparationLength D)

private lemma ofFn_comp_finCongr {α : Type*} {n m : ℕ} (h : n = m) (f : Fin m → α) :
    List.ofFn (f ∘ finCongr h) = List.ofFn f := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, Function.comp_apply, finCongr_apply, Fin.cast_mk]

/-! ### Sector ground space and left/right shift propagation -/

/-- The sector-\(u\) open-chain ground space of \(A\) on length \(M\): all vectors
\(w \mapsto \operatorname{tr}((Q_{u+M} Z Q_u) A(w))\). -/
def sectorGroundSpace {α : Type*} {D m : ℕ}
    (A : MPTensor α (Fin D)) (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ) (u : ZMod m) (M : ℕ) :
    Submodule ℂ (NSiteSpace α M) :=
  Submodule.span ℂ (Set.range fun Z : Matrix (Fin D) (Fin D) ℂ ↦
    groundSpaceMap A M (Q (u + (M : ZMod m)) * Z * Q u))

private theorem leftShift_sectorGroundSpace {α : Type*} [Fintype α] {D₁ D₂ m : ℕ}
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

private theorem rightShift_sectorGroundSpace {α : Type*} [Fintype α] {D₁ D₂ m : ℕ}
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

/-! ### Pairwise periodic trace separation at unequal lengths -/

/-- Starting from one sector, at most `m₁ - 1` shifts suffice to obtain the inclusion
of the whole local spaces at length `M + 1`. -/
private theorem groundSpace_succ_le_of_sectorGroundSpace_le {α : Type*} [Fintype α]
    {L M T D₁ D₂ m₁ : ℕ} [NeZero m₁]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hm₁ : m₁ ≤ T)
    (CA : PeriodicCyclicSpanData A m₁ L) (u₀ : ZMod m₁)
    (hSec : sectorGroundSpace A CA.Q u₀ (M + T) ≤ groundSpace B (M + T)) :
    groundSpace A (M + 1) ≤ groundSpace B (M + 1) := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  have hm := NeZero.pos m₁
  let L₂ := M + T
  have hshift_all : ∀ k : ℕ, k < T →
      sectorGroundSpace A CA.Q (u₀ + (k : ZMod m₁)) (M + 1) ≤
        groundSpace B (M + 1) := by
    have hstep : ∀ s t : ℕ, s + t < T →
        sectorGroundSpace A CA.Q (u₀ + (s : ZMod m₁)) (L₂ - (s + t)) ≤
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
    have h := hstep k (T - 1 - k) (by omega)
    have hlen : L₂ - (k + (T - 1 - k)) = M + 1 := by dsimp only [L₂]; omega
    rwa [hlen] at h
  rintro _ ⟨Z, rfl⟩
  have hZ : groundSpaceMap A (M + 1) Z =
      ∑ u : ZMod m₁, groundSpaceMap A (M + 1)
        (CA.Q (u + ((M + 1 : ℕ) : ZMod m₁)) * Z * CA.Q u) := by
    funext σ
    have hmem_σ : Kraus.evalWord A (List.ofFn σ) ∈ cyclicMatrixSubspace CA.Q (M + 1) := by
      simpa [List.length_ofFn] using evalWord_mem_cyclicMatrixSubspace A CA.Q CA.shift
        (List.ofFn σ)
    rw [Finset.sum_apply, groundSpaceMap_apply, Matrix.trace_mul_comm,
      ← trace_cyclicBoundaryProj_mul CA.mul_eq_ite CA.sum_eq_one Z hmem_σ,
      cyclicBoundaryProj, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [groundSpaceMap_apply, Matrix.trace_mul_comm]
  rw [hZ]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  let k : ℕ := (u - u₀).val
  have hk_lt : k < m₁ := ZMod.val_lt _
  have hk_le : k < T := by omega
  have hu_eq : u₀ + (k : ZMod m₁) = u := by
    dsimp only [k]; rw [ZMod.natCast_zmod_val]; ring
  rw [← hu_eq]
  exact hshift_all k hk_le (Submodule.subset_span ⟨Z, rfl⟩)

/-- An inclusion of ground spaces at length
`L₀ + 1` propagates to all longer lengths and contradicts the decay of the overlap between the
ground spaces of inequivalent periodic tensors. -/
theorem not_groundSpace_le_of_not_gaugePhaseEquiv {α : Type*} [Fintype α]
    {L₀ D₁ D₂ m₁ m₂ : ℕ} [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (CB : PeriodicCyclicSpanData B m₂ L₀)
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (hBase : groundSpace A (L₀ + 1) ≤
      groundSpace B (L₀ + 1)) : False := by
  have : NeZero D₁ := ⟨hA.bondDim_ne_zero⟩
  obtain ⟨N, hN, hOverlap⟩ := ((Filter.eventually_ge_atTop (L₀ + 1)).and
    (hA.eventually_norm_inner_map_groundSpace_le_of_inequivalent hB
      (fun e h ↦ by subst e; exact hNe rfl h.symm) (one_half_pos (α := ℝ)))).exists
  exact not_groundSpace_le_of_forall_norm_inner_le hA.leftCanonical one_half_lt_one hOverlap
    (groundSpace_le_of_groundSpace_le_succ hB.leftCanonical CB hBase N hN)

/-- Compressing between sectors \(u\) and \(u+n\) produces a matrix of cyclic degree \(n\). -/
theorem PeriodicCyclicSpanData.proj_mul_mul_proj_mem {α : Type*} [Fintype α]
    {D m L₀ : ℕ} [NeZero m] {A : MPTensor α (Fin D)} (C : PeriodicCyclicSpanData A m L₀)
    (u : ZMod m) (n : ℕ) (Z : Matrix (Fin D) (Fin D) ℂ) :
    C.Q u * Z * C.Q (u + n) ∈ cyclicMatrixSubspace C.Q n := fun v ↦ by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (C.Q (u + n)), C.mul_eq_ite,
    C.mul_eq_ite]
  by_cases h : v = u
  · simp [h]
  · simp [h, Ne.symm h]

private theorem periodic_pairwise_trace_vanish {α : Type*} [Fintype α]
    {L₀ M T D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (hm₁ : m₁ ≤ T)
    (CA : PeriodicCyclicSpanData A m₁ L₀)
    (CB : PeriodicCyclicSpanData B m₂ M)
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B)
    (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hX : X ∈ cyclicBoundarySpace CA.Q (2 * L₀ + M + T))
    (hzero : ∀ σ : Fin (2 * L₀ + M + T) → α,
      Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
        Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0) :
    X = 0 := by
  classical
  have : NeZero D₂ := ⟨hB.bondDim_ne_zero⟩
  let S := 2 * L₀ + M + T
  let L₂ := M + T
  have hS_split : S = L₀ + L₂ + L₀ := by dsimp only [S, L₂]; omega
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
    have hR' (w₃ : Fin L₀ → α) :
        groundSpaceMap A L₂ (Kraus.evalWord A (List.ofFn w₃) * X * R) ∈ groundSpace B L₂ := by
      refine (Submodule.span_le (p := (groundSpace B L₂).comap (groundSpaceMap A L₂ ∘ₗ
        LinearMap.mulLeft ℂ (Kraus.evalWord A (List.ofFn w₃) * X)))).mpr ?_ hR
      rintro _ ⟨w₁, rfl⟩
      exact hword w₁ w₃
    rw [Matrix.mul_assoc]
    refine (Submodule.span_le (p := (groundSpace B L₂).comap (groundSpaceMap A L₂ ∘ₗ
      LinearMap.mulRight ℂ (X * R)))).mpr ?_ hT
    rintro _ ⟨w₃, rfl⟩
    simpa [Matrix.mul_assoc] using hR' w₃
  -- Step 3: deduce `sectorGroundSpace A CA.Q (u₀ + L₀) L₂ ≤ groundSpace B L₂`.
  have hSec : sectorGroundSpace A CA.Q (u₀ + (L₀ : ZMod m₁)) L₂ ≤ groundSpace B L₂ := by
    rw [sectorGroundSpace, Submodule.span_le]
    rintro _ ⟨Z, rfl⟩
    set a := u₀ + (L₀ : ZMod m₁)
    have hSmod : u₀ + (S : ZMod m₁) = a + (L₂ : ZMod m₁) + (L₀ : ZMod m₁) := by
      rw [hS_split]; push_cast; ring
    -- Rows and columns of `X₀` through `(p, q)` recover each column of `Z`.
    have hcol (b : Fin D₁) : groundSpaceMap A L₂ (CA.Q (a + (L₂ : ZMod m₁)) *
        (Z * Matrix.single b b 1) * CA.Q a) ∈ groundSpace B L₂ := by
      have hmem := hTR_mem _ _ (CA.proj_mul_mul_proj_mem u₀ L₀ (Matrix.single q b 1))
        (CA.proj_mul_mul_proj_mem (a + (L₂ : ZMod m₁)) L₀ (Z * Matrix.single b p 1))
      have hmid : Matrix.single b p (1 : ℂ) * X₀ * Matrix.single q b 1 =
          X₀ p q • Matrix.single b b 1 := by
        rw [Matrix.single_mul_mul_single]; simp
      rw [← hSmod, show CA.Q (a + (L₂ : ZMod m₁)) * (Z * Matrix.single b p 1) *
          CA.Q (u₀ + (S : ZMod m₁)) * X * (CA.Q u₀ * Matrix.single q b 1 * CA.Q a) =
          CA.Q (a + (L₂ : ZMod m₁)) * (Z * (Matrix.single b p 1 * X₀ * Matrix.single q b 1)) *
            CA.Q a by simp only [X₀, Matrix.mul_assoc],
        hmid, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul] at hmem
      simpa [smul_smul, inv_mul_cancel₀ hpq] using Submodule.smul_mem _ (X₀ p q)⁻¹ hmem
    have hZ : ∑ b, Z * Matrix.single b b (1 : ℂ) = Z := by
      rw [← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]
    dsimp only
    rw [← hZ, Matrix.mul_sum, Matrix.sum_mul, map_sum]
    exact sum_mem fun b _ ↦ hcol b
  exact not_groundSpace_le_of_not_gaugePhaseEquiv hA hB CB hNe
    (groundSpace_succ_le_of_sectorGroundSpace_le hA hm₁ CA _ hSec)

/-- **Separation of periodic blocks at unequal lengths.** If the cyclic spans
stabilize at `L₀` and `M`, then `2 * L₀ + M + T` sites suffice for the product
of these spaces whenever `T` bounds the period of the first tensor. -/
theorem periodic_pairwise_span_of_not_gaugePhaseEquiv {α : Type*} [Fintype α]
    {L₀ M T D₁ D₂ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsPeriodic m₁ A) (hB : IsPeriodic m₂ B)
    (hm₁ : m₁ ≤ T)
    (CA : PeriodicCyclicSpanData A m₁ L₀)
    (CB : PeriodicCyclicSpanData B m₂ M)
    (hNe : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    Submodule.span ℂ (Set.range fun σ : Fin (2 * L₀ + M + T) → α ↦
      (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ))) =
      Submodule.prod (cyclicMatrixSubspace CA.Q (2 * L₀ + M + T))
        (cyclicMatrixSubspace CB.Q (2 * L₀ + M + T)) := by
  classical
  let S := 2 * L₀ + M + T
  have hvanish_symm : ∀ (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ),
      X ∈ cyclicBoundarySpace CA.Q S → Y ∈ cyclicBoundarySpace CB.Q S →
      (∀ σ : Fin S → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) +
        Matrix.trace (Y * Kraus.evalWord B (List.ofFn σ)) = 0) → X = 0 ∧ Y = 0 := by
    intro X Y hX hY hzero
    have hX0 := periodic_pairwise_trace_vanish hA hB hm₁ CA CB hNe X Y hX hzero
    rw [hX0] at hzero
    refine ⟨hX0, eq_zero_of_trace_mul_evalWord_eq_zero CB
      (by dsimp only [S]; omega) hY ?_⟩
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
  refine le_antisymm hUV fun v hvV ↦ by_contra fun hvU ↦ ?_
  -- A functional vanishing on `U` but not at `v` is a trace pairing.
  obtain ⟨φ, hφv, hφU⟩ := Submodule.exists_le_ker_of_notMem hvU
  obtain ⟨⟨X₀, Y₀⟩, rfl⟩ := ((Matrix.prodTraceForm _ _).toDual
    Matrix.prodTraceForm_nondegenerate).surjective φ
  let X := cyclicBoundaryProj CA.Q S X₀
  let Y := cyclicBoundaryProj CB.Q S Y₀
  have hφ_on_V : ∀ z ∈ V, Matrix.trace (X₀ * z.1) + Matrix.trace (Y₀ * z.2) =
      Matrix.trace (X * z.1) + Matrix.trace (Y * z.2) := fun z hz ↦ by
    rw [trace_cyclicBoundaryProj_mul CA.mul_eq_ite CA.sum_eq_one X₀ hz.1,
      trace_cyclicBoundaryProj_mul CB.mul_eq_ite CB.sum_eq_one Y₀ hz.2]
  obtain ⟨hX0, hY0⟩ := hvanish_symm X Y (cyclicBoundaryProj_mem CA.mul_eq_ite S X₀)
    (cyclicBoundaryProj_mem CB.mul_eq_ite S Y₀) fun σ ↦
      (hφ_on_V _ (hUV (Submodule.subset_span ⟨σ, rfl⟩))).symm.trans
        (hφU (Submodule.subset_span ⟨σ, rfl⟩))
  refine hφv ((hφ_on_V v hvV).trans ?_)
  rw [hX0, hY0]
  simp

/-! ### Simultaneous span at one length -/

variable {α : Type*} [Fintype α] {b : ℕ} {dim period : Fin b → ℕ}

private theorem mem_span_wordTuple_of_cyclic_lengths [∀ j, NeZero (period j)]
    (A : (j : Fin b) → MPTensor α (Fin (dim j)))
    (hPer : ∀ j, IsPeriodic (period j) (A j)) (hDistinct : BlocksNotGaugePhaseEquiv A)
    (w T : Fin b → ℕ) (hT : ∀ j, period j ≤ T j)
    {q : Fin b → ℕ} (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (q j))
    {L : ℕ} (hL : ∀ i (s : Finset (Fin b)), i ∉ s → (∀ j ∈ s, w i ≤ w j) →
      ∑ j ∈ s, (2 * q i + q j + T i) ≤ L)
    (X : ∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ Kraus.wordSpan (A j) L) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A L)) := by
  refine mem_span_wordTuple_of_pairwise A w (fun i j ↦ 2 * q i + q j + T i) ?_ hL X hX
  intro i j hij _ Z hZ
  rw [(C i).wordSpan_eq _ (by omega)] at hZ
  exact (periodic_pairwise_span_of_not_gaugePhaseEquiv (hPer i) (hPer j) (hT i)
    (C i) (C j) (hDistinct i j hij)).ge ⟨hZ, Submodule.zero_mem _⟩

/-- **Multi-block simultaneous periodic span:**
for any \(b\) pairwise gauge-phase-inequivalent periodic blocks \(A_j\) of bond dimensions
\(d_j \le D\) with cyclic span data at \(L_0 = 5 D^2\), the tuple word evaluations of length
\(L \ge L_{\mathrm{sep}}(D, b)\) span the full product of cyclic matrix subspaces
\(\prod_j \mathcal{C}(Q^{(j)}, L)\). -/
theorem periodic_multiblock_simultaneous_span {D : ℕ} [∀ j, NeZero (period j)]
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
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
  refine mem_span_wordTuple_of_cyclic_lengths A hPer hDistinct dim (fun _ ↦ D)
    (fun j ↦ (hPer_le j).trans (hDim j)) (q := fun _ ↦ periodicWordSpanBound D) C ?_ X ?_
  · intro i s hi _
    have hcard := Finset.card_le_univ (insert i s)
    rw [Finset.card_insert_of_notMem hi, Fintype.card_fin] at hcard
    rw [Finset.sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul (show s.card ≤ b - 1 by omega)
      (show _ ≤ periodicPairSeparationLength D by
        unfold periodicPairSeparationLength; omega)).trans h₂
  · intro j
    rw [(C j).wordSpan_eq _ h₁]
    exact hX j

private lemma sum_periodic_pair_lengths_le {a : ℕ} (ha : 0 < a)
    (s : Finset (Fin b)) (hs : ∀ j ∈ s, a ≤ dim j) :
    ∑ j ∈ s, (2 * periodicWordSpanBound a + periodicWordSpanBound (dim j) + a) ≤
      periodicWordSpanBound (a + ∑ j ∈ s, dim j) := by
  unfold periodicWordSpanBound
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hai := hs i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, a ≤ dim j := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
      nlinarith
    · have hsum : a ≤ ∑ j ∈ s, dim j :=
        (hs' j hj).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
      apply le_trans (Nat.add_le_add_left (ih hs') _)
      generalize (∑ j ∈ s, dim j) = c at hsum ⊢
      nlinarith

/-- **Quadratic simultaneous span for periodic tensors.** For pairwise inequivalent
periodic blocks of total dimension at most `D`, the tuples of words span the product
of their respective word spaces at every length at least `5D²`. There is no dependence
on the number of blocks or on the least common multiple of their periods. -/
theorem mem_span_wordTuple_of_isPeriodic_of_sum_le {D : ℕ}
    (A : (j : Fin b) → MPTensor α (Fin (dim j)))
    (hPer : ∀ j, IsPeriodic (period j) (A j)) (hDistinct : BlocksNotGaugePhaseEquiv A)
    (hsum : ∑ j, dim j ≤ D) {L : ℕ} (hL : periodicWordSpanBound D ≤ L)
    (X : ∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ Kraus.wordSpan (A j) L) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A L)) := by
  have : ∀ j, NeZero (period j) := fun j ↦ ⟨(hPer j).period_pos.ne'⟩
  have hC (j : Fin b) := exists_cyclic_wordSpan_eq_of_isPeriodic (A j) (hPer j) le_rfl
  refine mem_span_wordTuple_of_cyclic_lengths A hPer hDistinct dim dim (fun j ↦ (hC j).1)
    (q := fun j ↦ periodicWordSpanBound (dim j)) (fun j ↦ Classical.choice (hC j).2) ?_ X hX
  intro i s hi hs
  apply (sum_periodic_pair_lengths_le ((hPer i).period_pos.trans_le (hC i).1) s hs).trans
  rw [← Finset.sum_insert hi]
  exact (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left
    ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hsum) 2)).trans hL

end MPSTensor
