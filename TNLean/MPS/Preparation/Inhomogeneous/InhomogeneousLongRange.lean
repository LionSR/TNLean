/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.Measurement
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import TNLean.MPS.Preparation.Circuit.GHZSeedCircuit
import TNLean.MPS.Preparation.Inhomogeneous.PartialIsometryPreparation
import QICLean.Circuit.Compile.ChainUniversality

/-!
# Inhomogeneous coherent sums of pair products

The last sentence of arXiv:2307.01696, "Long-range MPS using measurements", extends the
construction to inhomogeneous long-range correlated states. The explicit input used here is
`Ω' = ∑ j, α j • pairFamilyVector (ω j)`, with orthonormal pairs `ω j k` at each window `k`.
Both the pairs and the tensors of the chain may vary along the ring. Isometric extensions
of the blocked polar factors implement this input without an injectivity assumption and
preserve its overlap with the normalized positive-part state exactly.

**Scope restriction (specified coherent-pair approximation):** the result assumes the
orthonormal pairs explicitly and bounds depth by the largest block length. An explicit
intrinsic sector-mixing class and local finite-window criterion discharging these hypotheses
are established in `InhomogeneousLongRangeClass` and `InhomogeneousLongRangeWindow`; the
source's concluding remark does not itself state a formal definition of that class.
See `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

variable {d D M N : ℕ} {ℓ : Fin M → ℕ}

/-- A coherent sum of locally orthonormal, site-dependent pair products is a unit vector
when its amplitudes have squared moduli summing to one and there is at least one window.
Source: arXiv:2307.01696, eq. (19) and its concluding inhomogeneous remark. -/
theorem norm_sum_pairFamilyVector [NeZero M] {b : ℕ}
    (ω : Fin b → Fin M → Fin D × Fin D → ℂ)
    (hω : ∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0)
    (α : Fin b → ℂ) (hα : ∑ j, star (α j) * α j = 1) :
    ‖∑ j, α j • pairFamilyVector (ω j)‖ = 1 := by
  classical
  have hinner : ∀ i j, ⟪pairFamilyVector (ω i), pairFamilyVector (ω j)⟫_ℂ =
      if i = j then 1 else 0 := by
    intro i j
    calc
      _ = ∑ c : Fin M → Fin D × Fin D,
          star (pairFamilyState (ω i) c) * pairFamilyState (ω j) c := by
        rw [PiLp.inner_apply]
        exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => finProdFinEquiv.symm)
          _ _ fun τ => by
            simp only [RCLike.inner_apply, pairFamilyVector_apply, starRingEnd_apply]
            exact mul_comm _ _
      _ = ∏ k, ∑ p, star (ω i k p) * ω j k p := pairFamilyState_inner _ _
      _ = _ := by
        simp_rw [hω]
        split_ifs <;> simp [NeZero.ne M]
  have hself : ⟪∑ j, α j • pairFamilyVector (ω j),
      ∑ j, α j • pairFamilyVector (ω j)⟫_ℂ = 1 := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner,
      mul_ite, mul_one, mul_zero]
    rw [← hα]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; simp [mul_comm]
  rw [inner_self_eq_norm_sq_to_K] at hself
  have hsq : ((‖∑ j, α j • pairFamilyVector (ω j)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    exact hself
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_eq_one.1 hsq)

/-- Isometric extensions preserve the normalized overlap for every input vector, including
coherent sums of site-dependent pair products. Source: arXiv:2307.01696, eqs. (18), (19),
and the concluding inhomogeneous remark in "Long-range MPS using measurements". -/
theorem inner_blockMatVector_normalizedChainState (A : MPSChainTensor (Fin d) (Fin D) N)
    (hN : ∑ k, ℓ k = N)
    {X : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hX : ∀ k, (X k).IsIsometry)
    (hXE : ∀ k, X k * polarSupportMatrix (chainBlockTensor A hN k) =
      polarIsoMatrix (chainBlockTensor A hN k)) (Ω : MPVSpace (Fin (D * D)) M) :
    ⟪blockMatVector X hN Ω, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ =
      ⟪Ω, (‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN⟫_ℂ := by
  rw [norm_chainState_eq A hN, chainState_eq_blockMatVector hN hXE,
    ← blockMatVector_smul, inner_blockMatVector hN hX]

private theorem exists_inhomogeneousLongRange_of_encoding [NeZero d] {b r₁ : ℕ}
    (hr₁ : 2 ≤ r₁) {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig)
    {dig₀ : Fin b → Cfg d r₁} (hdig₀ : Function.Injective dig₀) (hD : 0 < D) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ),
      (∀ k, 3 * r₁ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
      ∃ X : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
        (∀ k, (X k).IsIsometry) ∧
        (∀ k, X k * polarSupportMatrix (chainBlockTensor A hN k) =
          polarIsoMatrix (chainBlockTensor A hN k)) ∧
        ∀ (ω : Fin b → Fin M → Fin D × Fin D → ℂ),
          (∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0) →
          ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
          ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
            IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
              (fun s => blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)) s) := by
  classical
  obtain ⟨Cb, hCb⟩ := exists_blockUnitary_isometricExtension_of_encoding
    (NeZero.pos d) (by omega) hdig hD
  have : NeZero (r₁ + r₁) := ⟨by omega⟩
  obtain ⟨Kw, hKw⟩ : ∃ Kw, ∀ X : Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ,
      X ∈ unitary (Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ) →
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (r₁ + r₁))) Kw X :=
    ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
  obtain ⟨Cg, hCg⟩ := exists_isOneRoundConversion_windowGHZState (d := d) hr₁
  refine ⟨Cg + Kw + Cb, fun {M} _ ℓ N _ hN A L hℓ hL => ?_⟩
  have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k => by have := hℓ k; omega
  have hL1 : 1 ≤ L := by have := hℓ 0; have := hL 0; omega
  choose U X hUpp hX hXE hUX using fun k =>
    hCb (ℓ k) (hℓ k) fun i => A (blockSite hN k i)
  refine ⟨X, hX, hXE, fun ω hω α hα => ?_⟩
  choose W hWu hW using fun k => exists_pairFamilyUnitary hdig hdig₀
    (fun j => ω j k) (hω k)
  have hcirc : IsUnitaryCircuitOn (Geometry.ring N) Finset.univ (Cb * L + Kw)
      (blockLayerOp hN U * pairLayerOp hN hr W) :=
    (isUnitaryCircuitOn_blockLayerOp hN (K := Cb * L) fun k =>
        (hUpp k).mono (Nat.mul_le_mul_left Cb (hL k))).mul
      (isUnitaryCircuitOn_pairLayerOp hN hr fun k => hKw (W k) (hWu k))
  have hj : ∀ j, (blockLayerOp hN U * pairLayerOp hN hr W) *ᵥ
      Pi.single (registerCfg hN hr (dig₀ j)) 1 =
        fun s => blockMatVector X hN (pairFamilyVector (ω j)) s := by
    intro j
    choose W₀ _ hW₀ using fun k => exists_pairUnitary (NeZero.pos d) hdig (ω j k)
      (by simpa using hω k j j)
    funext s
    rw [blockMatVector_pairFamilyVector_eq_mulVec (NeZero.pos d) hN hr hdig X (ω j)
      (fun c _ k τ => hUX k _ _ τ) hW₀ s, ← mulVec_mulVec, ← mulVec_mulVec,
      pairLayerOp_mulVec_registerCfg_eq hN hr dig (dig₀ j) (ω j)
        (fun k u => hW k u j) hW₀]
  let α' : Cfg d r₁ → ℂ := Function.extend dig₀ α 0
  have hα' : ∑ u, star (α' u) * α' u = 1 := by
    rw [sum_extend_zero hdig₀ α (fun _ a => star a * a) (by simp)]
    exact hα
  obtain ⟨v, hv⟩ := hCg ℓ hN hr L hℓ hL α' hα'
  have hconv := hv.mulVec hcirc.isUnitaryCircuit
  rw [zero_add] at hconv
  have hvec : (blockLayerOp hN U * pairLayerOp hN hr W) *ᵥ windowGHZState hN hr α' =
      fun s => blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)) s := by
    rw [blockMatVector_sum]
    simp_rw [blockMatVector_smul]
    funext s
    have h := congrFun (mulVec_windowGHZState_of_registerCfg hdig₀ hj α) s
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h
  rw [hvec] at hconv
  exact ⟨Cg * L, Cb * L + Kw, by nlinarith only [hL1], v, hconv⟩

/-- Preparation of a coherent sum of site-dependent pair products followed by the blocked
isometries of an arbitrary inhomogeneous chain. For `d ≥ 2`, `D ≥ 1` and `b` labels, the
constants depend only on `d`, `D`, `b`. There is no injectivity assumption. The isometries
are chosen before the pairs and amplitudes, and the normalized overlap is preserved exactly.

Source: arXiv:2307.01696, eq. (19) and the concluding inhomogeneous remark in "Long-range
MPS using measurements". The input assumption is explicit; the theorem does not assert
an accuracy-dependent scale or the existence of such approximating pairs. -/
theorem exists_isOneRoundConversion_inhomogeneousLongRange
    (d D b : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ C L₀ : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ),
      (∀ k, L₀ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
      ∃ X : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
        (∀ k, (X k).IsIsometry) ∧
        (∀ k, X k * polarSupportMatrix (chainBlockTensor A hN k) =
          polarIsoMatrix (chainBlockTensor A hN k)) ∧
        ∀ (ω : Fin b → Fin M → Fin D × Fin D → ℂ),
          (∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0) →
          ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
          (∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
            IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
              (fun s => blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)) s)) ∧
          ‖blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j))‖ = 1 ∧
          ⟪blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)),
              (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ =
            ⟪∑ j, α j • pairFamilyVector (ω j),
              (‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN⟫_ℂ := by
  classical
  have : NeZero d := ⟨by omega⟩
  let r₁ := b + D + 2
  have hpow : r₁ < d ^ r₁ :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd r₁)
  obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg d r₁) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨dig₀⟩ : Nonempty (Fin b ↪ Cfg d r₁) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨C, hC⟩ := exists_inhomogeneousLongRange_of_encoding
    (by dsimp [r₁]; omega) dig.injective dig₀.injective hD
  refine ⟨C, 3 * r₁, fun {M} _ ℓ N _ hN A L hℓ hL => ?_⟩
  obtain ⟨X, hX, hXE, hprep⟩ := hC ℓ hN A L hℓ hL
  refine ⟨X, hX, hXE, fun ω hω α hα => ⟨hprep ω hω α hα, ?_,
    inner_blockMatVector_normalizedChainState A hN hX hXE _⟩⟩
  rw [norm_blockMatVector hN hX, norm_sum_pairFamilyVector ω hω α hα]

end MPSPreparation
