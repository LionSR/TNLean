/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
public import TNLean.MPS.Tensor.DirectSum.BlockSum
import TNLean.MPS.Preparation.BlockSum.OrthogonalBlockSum
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import TNLean.MPS.Preparation.BlockSum.BlockSumUnitary
import TNLean.MPS.Preparation.BlockSum.DiagonalPolar
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockStates
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import QICLean.Analysis.Norm.UnitNormalizationDistance

/-!
# Preparation of superpositions of normal sectors at a prescribed accuracy

Let `A_1, …, A_b` be normal tensors in the gauge of arXiv:2307.01696, eq. (5), whose mixed
transfer maps have spectral radius below one, and let `|φ_N⟩ = ∑ⱼ β_j(N) |φ_N(A_j)⟩ ≠ 0`. Cutting
the ring into blocks of at least `q` sites, the state `∑ⱼ α_j (⊗ₖ V_k) ⊗ₖ |ω_j⟩` of the direct sum
of the `A_j` with unit weights, for `α` the normalized vector `β(N)`, has error at most
`K M e^{-r q}` for `M` blocks, with `K` and `r` independent of `β`. A ring treated as one block
gives the normalized `|φ_N⟩` exactly.

Any family of circuits preparing such superpositions of block states in a depth `cost q`, for
blocks between `q` and `2q` sites, therefore prepares the normalized `|φ_N⟩` with error `ε` in a
depth governed by `cost ⌈a log(N/ε) + b⌉`. The circuits enter through a relation `Prep N T ψ`
("`ψ` is prepared in depth `T`"), so that the same statement serves circuits with one measurement
round and trees with several rounds, on the sites of the tensor or on finer sites.

## Main results

* `MPSPreparation.exists_blockIsometryState_eq_smul` — a chain of one block.
* `MPSPreparation.exists_supported_block_approximation` — the block approximation of a
  superposition of normal sectors.
* `MPSPreparation.exists_preparation_of_supported_block_approximation` — the choice of the block
  length.
* `MPSPreparation.exists_preparation_of_normal_sectors` — both combined.

## References

* arXiv:2307.01696, paragraph "Long-range MPS using measurements", and Supplemental Material,
  eqs. (S2)–(S7) and proof of Theorem 1.
-/

@[expose] public section

open MPTensor Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace

namespace MPSPreparation

variable {d : ℕ}

/-! ### A chain of one block -/

/-- The isometries on the blocks act linearly on the vector of bond pairs. -/
private theorem blockIsoVector_sum_smul {D M N : ℕ} {ℓ : Fin M → ℕ} {κ : Type*}
    [Fintype κ]
    (B : ∀ k, MPTensor (Fin (ℓ k) → Fin d) (Fin D)) (hN : ∑ k, ℓ k = N) (c : κ → ℂ)
    (x : κ → MPVSpace (Fin (D * D)) M) :
    blockIsoVector B hN (∑ i, c i • x i) = ∑ i, c i • blockIsoVector B hN (x i) := by
  ext s
  simp only [blockIsoVector_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => by ring

/-- **A chain of one block.** Let the blocked direct sum with unit weights, cut into one block of
`N` sites, be injective on the bond pairs of the blocks, and let `|φ⟩ = ∑ⱼ βⱼ |φ_N(A_j)⟩ ≠ 0`.
Then `|φ⟩/‖φ‖ = V ⊗ |ω⟩` for a unit pair `ω` whose product vanishes on the bond configurations
leaving the pairs of the blocks: `|φ_N(A_j)⟩` is `V` applied to the trace of the tensor
`P K_j K_jᴴ` (`MPSTensor.mpvState_eq_blockIsoVector`), which vanishes outside these pairs. -/
theorem exists_blockIsometryState_eq_smul {D b : ℕ} {Dj : Fin b → ℕ}
    {Aj : (j : Fin b) → MPSTensor d (Dj j)} {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j)) (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    {N : ℕ} [NeZero N] (hN1 : ∑ _ : Fin 1, N = N)
    (hinj : IsInjectiveOn (Kraus.block (blockSum Aj ι fun _ => 1) N)
      (blockPairs ι : Set (Fin D × Fin D)))
    (β : Fin b → ℂ) (φ : MPVSpace (Fin d) N) (hφ : ∀ s, φ s = ∑ j, β j * mpv (Aj j) s)
    (hφ0 : φ ≠ 0) :
    ∃ ω : Fin D × Fin D → ℂ, ∑ p, star (ω p) * ω p = 1 ∧
      (∀ c : Fin 1 → Fin D × Fin D, pairFamilyState (fun _ => ω) c ≠ 0 →
        ∀ k, c k ∈ blockPairs ι) ∧
      blockIsometryState (blockSum Aj ι fun _ => 1) ω hN1 = ((‖φ‖ : ℂ)⁻¹) • φ := by
  classical
  set B := Kraus.block (blockSum Aj ι fun _ => 1) N
  have hN0 : N ≠ 0 := NeZero.ne N
  set y : Fin b → MPVSpace (Fin (D * D)) 1 := fun j =>
    (EuclideanSpace.equiv (ι := Cfg (D * D) 1) (𝕜 := ℂ)).symm fun τ =>
      mpvFamily (n := fun _ => Fin (D * D)) (fun _ => blockPosTensor ι B j) τ
  set Y : MPVSpace (Fin (D * D)) 1 := ∑ j, β j • y j
  have hφY : φ = blockIsoVector (fun _ : Fin 1 => B) hN1 Y := by
    rw [blockIsoVector_sum_smul]
    ext s
    have h := fun j => congrArg (fun v : MPVSpace (Fin d) N => v s)
      (mpvState_eq_blockIsoVector (Aj := Aj) hι hdisj j hN1 hN0 fun _ => hN0)
    simp only [mpvState_apply] at h
    rw [hφ]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h j]
  -- `Y` vanishes outside the pairs of the blocks.
  have hYS : ∀ τ : Cfg (D * D) 1, virtualPairEquiv D (τ 0) ∉ blockPairs ι → Y τ = 0 := by
    intro τ hτ
    have hP := polarPosTensor_eq_zero hinj (x := τ 0) hτ
    have hX : ∀ j, blockPosTensor ι B j (τ 0) = 0 := fun j => by
      ext a c
      have hrow : ∀ r : Fin D × Fin D,
          Matrix.polarPos (physicalMatrix B) (virtualPairEquiv D (τ 0)) r = 0 := fun r => by
        have := congrFun (congrFun hP r.1) r.2
        simpa [polarPosTensor, ofPhysicalMatrix] using this
      change (Matrix.polarPos (physicalMatrix B) *
        (pairEmbedding (ι j) * (pairEmbedding (ι j))ᴴ)) (virtualPairEquiv D (τ 0)) (a, c) = 0
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [hrow r, zero_mul]
    simp only [Y, y, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [EuclideanSpace.equiv, mpvFamily, List.ofFn_succ, Fin.isValue, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.toLp_apply, hX j, trace_zero, mul_zero]
  have hnorm : ‖φ‖ = ‖Y‖ := by
    rw [hφY]
    exact norm_blockIsoVector_of_isInjectiveOn hN1 (S := fun _ => (blockPairs ι : Set _))
      (fun _ => hinj) Y fun τ ⟨k, hk⟩ => hYS τ (by rwa [Subsingleton.elim k 0] at hk)
  have hY0 : ‖Y‖ ≠ 0 := by rw [← hnorm]; exact norm_ne_zero_iff.2 hφ0
  set e : Fin D × Fin D ≃ Cfg (D * D) 1 :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (Equiv.funUnique (Fin 1) _).symm)
  have he : ∀ p, e p = fun _ => finProdFinEquiv (p.2, p.1) := fun p => rfl
  refine ⟨fun p => ((‖Y‖ : ℂ)⁻¹) * Y (e p), ?_, ?_, ?_⟩
  · have hY2 : ∑ τ, star (Y τ) * Y τ = ((‖Y‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, ofReal_sum_norm_sq]
    have hsum : ∑ p, star (Y (e p)) * Y (e p) = ∑ τ, star (Y τ) * Y τ :=
      e.sum_comp fun τ => star (Y τ) * Y τ
    calc ∑ p, star (((‖Y‖ : ℂ)⁻¹) * Y (e p)) * (((‖Y‖ : ℂ)⁻¹) * Y (e p))
        = ((‖Y‖ : ℂ)⁻¹) ^ 2 * ∑ p, star (Y (e p)) * Y (e p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
      _ = 1 := by
          rw [hsum, hY2]
          push_cast
          field_simp
  · intro c hc k
    rw [Subsingleton.elim k 0]
    by_contra hk
    apply hc
    simp only [pairFamilyState, Fin.prod_univ_one]
    have h1 : finRotate 1 0 = 0 := Subsingleton.elim _ _
    rw [h1, hYS, mul_zero]
    simpa [e, virtualPairEquiv] using hk
  · have hpair : pairFamilyVector (fun _ => fun p => ((‖Y‖ : ℂ)⁻¹) * Y (e p)) =
        ((‖Y‖ : ℂ)⁻¹) • Y := by
      ext τ
      rw [pairFamilyVector_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [pairFamilyState, Fin.prod_univ_one]
      have h1 : finRotate 1 0 = 0 := Subsingleton.elim _ _
      have hτ : e ((finProdFinEquiv.symm (τ 0)).2, (finProdFinEquiv.symm (τ 0)).1) = τ := by
        funext k
        rw [Subsingleton.elim k 0, he]
        simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [h1, hτ]
    rw [blockIsometryState_eq_blockIsoVector, hpair, blockIsoVector_smul, ← hφY, hnorm]

lemma one_sub_norm_inner_self_le {N : ℕ} {v : MPVSpace (Fin d) N} {ε : ℝ}
    (hε : 0 < ε) (hv : ‖v‖ = 1) : 1 - ‖⟪v, v⟫_ℂ‖ ≤ ε := by
  rw [inner_self_eq_norm_sq_to_K, hv]
  norm_num [hε.le]

/-! ### The choice of the block length -/

/-- Circuits for superpositions of block states. For the tensor `A` and the bond pairs `S`, the
superposition `∑ⱼ α_j (⊗ₖ V_k) ⊗ₖ |ω_j⟩` of `b` orthonormal pairs supported on `S`, on any ring cut
into blocks of `q ≤ ℓ_k ≤ 2q` sites with `q ≥ L`, is prepared in depth `cost q`. -/
def PreparesBlockStates {D : ℕ} (Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop)
    (A : MPSTensor d D) (S : Finset (Fin D × Fin D)) (L : ℕ) (cost : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ ⦃M N : ℕ⦄ [NeZero M] [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N) (q : ℕ),
    L ≤ q → (∀ k, q ≤ ℓ k) → (∀ k, ℓ k ≤ 2 * q) →
    ∀ ω : Fin b → Fin D × Fin D → ℂ,
      (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
      (∀ j (x : Fin M → Fin D × Fin D), pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S) →
      ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
        Prep N (cost q) (∑ j, α j • blockIsometryState A (ω j) hN)

/-- A family of circuits for block states with rate `f`: for every tensor injective on a set of
bond pairs from some length on, superpositions of `b` block states, and single block states, are
prepared in a depth `cost q` that is at most a multiple of `f x` for `q ≤ a x + b`. -/
def HasBlockStateCircuits (Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop) (f : ℝ → ℝ)
    (b : ℕ) : Prop :=
  ∀ ⦃D : ℕ⦄ (A : MPSTensor d D) (S : Finset (Fin D × Fin D)) (L : ℕ),
    (∀ m, L ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _)) →
    ∃ (Lp : ℕ) (cost : ℕ → ℕ), L ≤ Lp ∧
      (∀ a b : ℝ, 0 < a → 0 ≤ b → ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, Real.log 2 ≤ x →
        ∀ q : ℕ, (q : ℝ) ≤ a * x + b → (cost q : ℝ) ≤ c * f x) ∧
      PreparesBlockStates Prep A S Lp cost b ∧ PreparesBlockStates Prep A S Lp cost 1

/-- Trees of height `h`, for blocks between `2^{h+2} s` and `2^{h+1} (8 s)` sites, in depth
`C (h + 1)`, prepare superpositions of block states in depth `C (⌊log₂ q⌋ + 1)`, for blocks
between `q ≥ 4 s` and `2 q` sites. -/
theorem preparesBlockStates_of_tree {D b s C : ℕ}
    {Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop}
    (hmono : ∀ {N T T'} {ψ : MPVSpace (Fin d) N}, T ≤ T' → Prep N T ψ → Prep N T' ψ)
    (A : MPSTensor d D) (S : Finset (Fin D × Fin D)) (hs : 0 < s)
    (hC : ∀ (h : ℕ) {M N : ℕ} [NeZero M] [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N),
      (∀ k, 2 ^ (h + 2) * s ≤ ℓ k) → (∀ k, ℓ k ≤ 2 ^ (h + 1) * (8 * s)) →
      ∀ ω : Fin b → Fin D × Fin D → ℂ,
        (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
        (∀ j (x : Fin M → Fin D × Fin D), pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S) →
        ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
          Prep N (C * (h + 1)) (∑ j, α j • blockIsometryState A (ω j) hN)) :
    PreparesBlockStates Prep A S (4 * s) (fun q => C * (Nat.log 2 q + 1)) b := by
  intro M N _ _ ℓ hN q hq hℓq hℓ2 ω hω hωS α hα
  obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs hq
  have hh : h ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_right two_pos ?_).trans
      ((Nat.le_mul_of_pos_right (2 ^ (h + 2)) hs).trans hh1))
    omega
  refine hmono (Nat.mul_le_mul_left C (Nat.succ_le_succ hh))
    (hC h ℓ hN (fun k => hh1.trans (hℓq k)) (fun k => (hℓ2 k).trans ?_) ω hω hωS α hα)
  rw [show 2 ^ (h + 1) * (8 * s) = 2 * (2 ^ (h + 1) * (4 * s)) by ring]
  omega

/-- A superposition of block states, evaluated at a configuration. -/
theorem sum_smul_blockIsometryState_apply {D b M N : ℕ} {ℓ : Fin M → ℕ} (A : MPSTensor d D)
    (ω : Fin b → Fin D × Fin D → ℂ) (hN : ∑ k, ℓ k = N) (α : Fin b → ℂ) (x : Fin N → Fin d) :
    (∑ j, α j • blockIsometryState A (ω j) hN) x =
      ∑ j, α j * blockIsometryState A (ω j) hN x := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A unit vector is a nonzero function of the configurations. -/
theorem coe_ne_zero_of_norm_eq_one {N : ℕ} {ψ : MPVSpace (Fin d) N} (hψ : ‖ψ‖ = 1) :
    (fun x => ψ x) ≠ 0 := fun h => by
  rw [show ψ = 0 from by ext x; exact congrFun h x, norm_zero] at hψ
  exact zero_ne_one hψ

/-- **Prescribed accuracy from a block approximation.** Let the normalized targets be approximated
by superpositions of block states with error `K M e^{-r q}` on `M` blocks of at least `q ≥ L`
sites, and be a single block state on rings of `N ≥ L` sites. If superpositions of block states are
prepared in depth `cost q`, and rings below a fixed length in bounded depth, then every accuracy
`0 < ε ≤ 1` is reached in depth at most `c f(log(N/ε))`, where `cost q` is at most a multiple of
`f x` for `q ≤ a x + b`.

arXiv:2307.01696, Supplemental Material, proof of Theorem 1. -/
theorem exists_preparation_of_supported_block_approximation {D b : ℕ} (A : MPSTensor d D)
    (S : Finset (Fin D × Fin D)) (L : ℕ) (ω : Fin b → Fin D × Fin D → ℂ)
    (hω : ∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0)
    (hωS : ∀ j {M : ℕ} (x : Fin M → Fin D × Fin D),
      pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S)
    (target : ∀ N, MPVSpace (Fin d) N) (admissible : ℕ → Prop)
    (htarget : ∀ N, admissible N → ‖target N‖ = 1)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (happrox : ∀ N [NeZero N], admissible N → ∃ α : Fin b → ℂ,
      (∑ j, star (α j) * α j = 1) ∧
      ∀ M [NeZero M] (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N) (q : ℕ),
        L ≤ q → (∀ k, q ≤ ℓ k) →
        ‖∑ j, α j • blockIsometryState A (ω j) hN‖ = 1 ∧
        1 - ‖⟪∑ j, α j • blockIsometryState A (ω j) hN, target N⟫_ℂ‖ ≤
          K * (M * Real.exp (-(r * q))))
    (hexact : ∀ N [NeZero N], admissible N → L ≤ N →
      ∀ hN : ∑ _ : Fin 1, N = N, ∃ ω₁ : Fin D × Fin D → ℂ,
        (∑ p, star (ω₁ p) * ω₁ p = 1) ∧
        (∀ x : Fin 1 → Fin D × Fin D, pairProductState ω₁ x ≠ 0 → ∀ k, x k ∈ S) ∧
        blockIsometryState A ω₁ hN = target N)
    {Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop} {f : ℝ → ℝ}
    (hf0 : 0 < f (Real.log 2)) (hf : MonotoneOn f (Set.Ici (Real.log 2)))
    {Lp Ks : ℕ} (hLp : L ≤ Lp) {cost : ℕ → ℕ}
    (hcost : ∀ a b : ℝ, 0 < a → 0 ≤ b → ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, Real.log 2 ≤ x →
      ∀ q : ℕ, (q : ℝ) ≤ a * x + b → (cost q : ℝ) ≤ c * f x)
    (hprep : PreparesBlockStates Prep A S Lp cost b)
    (hprep₁ : PreparesBlockStates Prep A S Lp cost 1)
    (hshort : ∀ N, 2 ≤ N → N < Lp → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 → Prep N Ks ψ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ, 2 ≤ N → admissible N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (N / ε)) ∧
        Prep N T ψ ∧ 1 - ‖⟪ψ, target N⟫_ℂ‖ ≤ ε := by
  have hself : ∀ N, admissible N → 1 - ‖⟪target N, target N⟫_ℂ‖ ≤ 0 := fun N hN => by
    rw [inner_self_eq_norm_sq_to_K, htarget N hN]
    norm_num
  refine (exists_depth_le_of_block_error (admissible := admissible)
    (G := fun N T δ => ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧ Prep N T ψ ∧
      1 - ‖⟪ψ, target N⟫_ℂ‖ ≤ δ)
    (fun hδ ⟨ψ, h1, h2, h3⟩ => ⟨ψ, h1, h2, h3.trans hδ⟩) hK hr 1 Lp Ks cost f hf0 hf hcost
    (fun N q hN hadm hLq hq0 hqN => ?_) (fun N hN hadm hLN => ?_)
    (fun N hN hadm hNL =>
      ⟨target N, htarget N hadm, hshort N hN hNL _ (htarget N hadm), hself N hadm⟩)).imp
    fun c hc ε hε hε1 N hN hadm => by
      obtain ⟨T, hT, ψ, h1, h2, h3⟩ := hc ε hε hε1 N hN hadm
      exact ⟨ψ, T, h1, hT, h2, h3⟩
  · have : NeZero N := ⟨by omega⟩
    obtain ⟨m, ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqN
    obtain ⟨α, hα, happ⟩ := happrox N hadm
    obtain ⟨hnorm, herr⟩ := happ (m + 1) ℓ hsum q (hLp.trans hLq) hℓq
    refine ⟨_, hnorm, hprep ℓ hsum q hLq hℓq hℓ2 ω hω (fun j x => hωS j x) α hα, herr.trans ?_⟩
    have hMN : ((m + 1 : ℕ) : ℝ) ≤ N := by
      rw [← hm]
      exact_mod_cast Nat.div_le_self N q
    rw [pow_one]
    gcongr
  · have : NeZero N := ⟨by omega⟩
    have hN1 : ∑ _ : Fin 1, N = N := by simp
    obtain ⟨ω₁, hω₁, hω₁S, heq⟩ := hexact N hadm (hLp.trans hLN) hN1
    have h := hprep₁ (fun _ : Fin 1 => N) hN1 N hLN (fun _ => le_rfl) (fun _ => by omega)
      (fun _ => ω₁) (fun j j' => by rw [ite_eq_left (Subsingleton.elim j j')]; exact hω₁)
      (fun _ x => hω₁S x) (fun _ => 1) (by rw [Fin.sum_univ_one, star_one, mul_one])
    rw [Fin.sum_univ_one, one_smul, heq] at h
    exact ⟨target N, htarget N hadm, h, hself N hadm⟩

/-! ### Superpositions of normal sectors -/

/-- **Block approximation of a superposition of normal sectors.** For normal tensors `A_j` in the
gauge of eq. (5) with mixed transfer maps of spectral radius below one, there are a tensor `A`
(their direct sum with unit weights), a set `S` of bond pairs, orthonormal pairs `ω_j` supported on
`S`, a length `L` from which the blocked tensors are injective on `S`, and `K, r > 0` such that, for
every `|φ⟩ = ∑ⱼ β_j |φ_N(A_j)⟩ ≠ 0`,

* some normalized superposition of the block states of the `ω_j` has error at most `K M e^{-r q}`
  against `φ/‖φ‖`, on `M` blocks of at least `q ≥ L` sites;
* on `N ≥ L` sites, `φ/‖φ‖` is the block state of one pair supported on `S`.

arXiv:2307.01696, Supplemental Material, eqs. (S2)–(S7) and Lemma 1'(ii); the direct sum with unit
weights is the correction recorded in `docs/paper-gaps/mswc24_measurement_preparation_scope.tex`,
and the condition on the mixed transfer maps the one recorded in
`docs/paper-gaps/mswc24_block_form_mixed_overlap.tex`. -/
theorem exists_supported_block_approximation {b : ℕ} [NeZero b] {Dj : Fin b → ℕ}
    {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ, Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ →
      ‖μ‖ < 1) :
    ∃ (D : ℕ) (A : MPSTensor d D) (S : Finset (Fin D × Fin D)) (L : ℕ)
      (ω : Fin b → Fin D × Fin D → ℂ) (K r : ℝ), 0 < K ∧ 0 < r ∧
      (∀ m, L ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _)) ∧
      (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) ∧
      (∀ j {M : ℕ} (x : Fin M → Fin D × Fin D),
        pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S) ∧
      ∀ {N : ℕ} [NeZero N] (φ : MPVSpace (Fin d) N) (β : Fin b → ℂ), φ ≠ 0 →
        (∀ x, φ x = ∑ j, β j * mpv (Aj j) x) →
        (∃ α : Fin b → ℂ, (∑ j, star (α j) * α j = 1) ∧
          ∀ M [NeZero M] (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N) (q : ℕ),
            L ≤ q → (∀ k, q ≤ ℓ k) →
            ‖∑ j, α j • blockIsometryState A (ω j) hN‖ = 1 ∧
            1 - ‖⟪∑ j, α j • blockIsometryState A (ω j) hN, (‖φ‖ : ℂ)⁻¹ • φ⟫_ℂ‖ ≤
              K * (M * Real.exp (-(r * q)))) ∧
        (L ≤ N → ∀ hN : ∑ _ : Fin 1, N = N, ∃ ω₁ : Fin D × Fin D → ℂ,
          (∑ p, star (ω₁ p) * ω₁ p = 1) ∧
          (∀ x : Fin 1 → Fin D × Fin D, pairProductState ω₁ x ≠ 0 → ∀ k, x k ∈ S) ∧
          blockIsometryState A ω₁ hN = (‖φ‖ : ℂ)⁻¹ • φ) := by
  classical
  have hDj : ∀ j, NeZero (Dj j) := fun j => Matrix.neZero_of_trace_eq_one (htr j)
  -- The direct sum of the blocks with unit weights, on the bond dimension `∑ⱼ Dⱼ`.
  set ι := flatCoord Dj
  have hι : ∀ j, Function.Injective (ι j) := fun j => flatCoord_injective j
  have hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a' := fun j j' h a a' =>
    flatCoord_ne h a a'
  -- A common rate.
  obtain ⟨t, ht0, ht1, hlam, hmixle⟩ :=
    exists_forall_eigenvalue_norm_le_of_mixed hN hA hDj hmix
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  obtain ⟨L, hL⟩ := exists_isInjectiveOn_block_blockSum hι hdisj hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (by rw [hnorm]; exact ht1) hlam hmixle
  obtain ⟨K, hK, herr⟩ := exists_one_sub_norm_inner_sum_blockIsometryState_le hι hdisj hN hA hσ
    htr hfix hlam hmixle (γ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨∑ j, Dj j, MPSTensor.blockSum Aj ι fun _ => 1, blockPairs ι, L,
    fun j => embedPair (ι j) (fixedPointPair (σ j)), K, -(1 / 4 * Real.log t), hK,
    by linarith only [Real.log_neg ht0 ht1], hL, fun j j' => ?_, fun j M x hx k =>
      mem_blockPairs_of_pairProductState_embedPair_ne_zero j _ hx k,
    fun {N} _ φ β hφ0 hφ => ⟨?_, fun hLN hN1 =>
      exists_blockIsometryState_eq_smul hι hdisj hN1 (hL N hLN) β φ hφ hφ0⟩⟩
  · split_ifs with h
    · subst h
      rw [inner_embedPair_self (hι j), fixedPointPair_norm_sq (hσ j).posSemidef, htr j]
    · exact inner_embedPair_eq_zero_of_disjoint (hdisj j j' h) _ _
  · have hβ : β ≠ 0 := fun h => hφ0 (by ext x; rw [hφ x]; simp [h])
    refine ⟨ghzAmplitude β, ghzAmplitude_norm_sq hβ, fun M _ ℓ hsum q hLq hℓq => ?_⟩
    have hinj := fun k => hL (ℓ k) (hLq.trans (hℓq k))
    refine ⟨norm_sum_smul_blockIsometryState hι hdisj (fun j => (hσ j).posSemidef)
      htr (ghzAmplitude_norm_sq hβ) hsum hinj, ?_⟩
    have hexp : Real.exp (-(1 / 4) * q / correlationLength (t : ℂ)) =
        Real.exp (-(-(1 / 4 * Real.log t) * q)) := by
      congr 1
      rw [mul_div_right_comm, neg_div_correlationLength, hnorm]
      ring
    rw [← hexp]
    exact herr β hβ M ℓ hsum q hℓq hinj φ hφ

/-- **Superpositions of normal sectors at a prescribed accuracy.** Let `φ_N = ∑ⱼ β_j(N) φ_N(A_j)` at
the admissible lengths, where `φ_N ≠ 0`, for normal tensors `A_j` as in
`exists_supported_block_approximation`. Suppose that there are circuits for block states with rate
`f`, and that short rings are prepared in bounded depth. Then there is `c` such that at every
admissible `N ≥ 2` and `0 < ε ≤ 1` a unit vector of error at most `ε` against `φ_N/‖φ_N‖`
is prepared in depth at most `c f(log(N/ε))`.

arXiv:2307.01696, paragraph "Long-range MPS using measurements", and Supplemental Material, proof
of Theorem 1. -/
theorem exists_preparation_of_normal_sectors {b : ℕ} {Dj : Fin b → ℕ}
    {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ, Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ →
      ‖μ‖ < 1)
    (admissible : ℕ → Prop) (φ : ∀ N, MPVSpace (Fin d) N) (β : ℕ → Fin b → ℂ)
    (hφ0 : ∀ N, admissible N → φ N ≠ 0)
    (hφ : ∀ N [NeZero N], admissible N → ∀ x, φ N x = ∑ j, β N j * mpv (Aj j) x)
    {Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop} {f : ℝ → ℝ}
    (hf0 : 0 < f (Real.log 2)) (hf : MonotoneOn f (Set.Ici (Real.log 2)))
    (hprep : HasBlockStateCircuits Prep f b)
    (hshort : ∀ L, ∃ Ks, ∀ N, 2 ≤ N → N < L → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 → Prep N Ks ψ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ, 2 ≤ N → admissible N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (N / ε)) ∧
        Prep N T ψ ∧ 1 - ‖⟪ψ, (‖φ N‖ : ℂ)⁻¹ • φ N⟫_ℂ‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- Without sectors the target vanishes.
    refine ⟨0, fun ε _ _ N hN2 hadm => absurd ?_ (hφ0 N hadm)⟩
    have : NeZero N := ⟨by omega⟩
    ext x
    simp [hφ N hadm x]
  have : NeZero b := ⟨hb.ne'⟩
  obtain ⟨D, A, S, L, ω, K, r, hK, hr, hinj, hω, hωS, happ⟩ :=
    exists_supported_block_approximation hN hA hσ htr hfix hmix
  obtain ⟨Lp, cost, hLp, hcost, hprepb, hprep₁⟩ := hprep A S L hinj
  obtain ⟨Ks, hKs⟩ := hshort Lp
  exact exists_preparation_of_supported_block_approximation A S L ω hω hωS
    (fun N => (‖φ N‖ : ℂ)⁻¹ • φ N) admissible
    (fun N hadm => by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hφ0 N hadm))]) hK hr
    (fun N _ hadm => (happ (φ N) (β N) (hφ0 N hadm) (hφ N hadm)).1)
    (fun N _ hadm => (happ (φ N) (β N) (hφ0 N hadm) (hφ N hadm)).2) hf0 hf hLp hcost
    hprepb hprep₁ hKs

end MPSPreparation
