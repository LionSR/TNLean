/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Circuit.UnequalRegisterTreeState
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeRate
public import TNLean.MPS.Preparation.Polar.MixedSequentialFactorization
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.Preparation.Circuit.GHZSeedCircuit
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.SparseWindowGHZ
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRange
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPolarTree
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence
import QICLean.Circuit.Compile.ChainUniversality
import TNLean.MPS.Preparation.Inhomogeneous.PartialIsometryPreparation
import TNLean.MPS.Preparation.Polar.IsometricPolarMerge

/-!
# Double-logarithmic measurement preparation for inhomogeneous long-range MPS

Fitting the interval-dependent polar tree of `InhomogeneousPolarTree` onto an arbitrary
register tree layout (`IsTreeLayout`) identifies the placed product of position-dependent
node and leaf unitaries (`intervalTreeOp_apply`) with an exact isometric extension `X` of
the blocked polar factor (`X Π = V`), with no injectivity or common coordinate support
assumption. Combining this geometric tree identification with constant-depth sparse GHZ
preparation (`exists_isMeasurementConversion_windowGHZState`) and site-dependent pair
unitaries prepares `(⊗_k X_k) Ω'` in measurement depth `C (h + 1)` on blocks of lengths
`2^{h+2} s ≤ ℓ_k ≤ 2^{h+1} c`.

Under an explicit uniform polynomial-exponential coherent-pair approximation rate
`K N^k exp(-r q)` (with possibly varying label count `b(N, M)`, automatically bounded by
`D²`), this yields measurement preparation in double-logarithmic depth
`O(log(log(N / ε) + 1))` for every ring length `N ≥ 1` and accuracy `0 < ε ≤ 1`.

**Scope restriction (specified class and uniform rate):** the double-logarithmic depth
bound here is conditional on `IsCoherentPairApproximable` with a uniform exponential rate
`K N^k exp(-r q)` across scales `1 ≤ q ≤ N`. An explicit intrinsic sector-mixing class and
local finite-window criterion discharging this uniform rate are formalized in
`InhomogeneousLongRangeClass` and `InhomogeneousLongRangeWindow`; the source's concluding
remark does not itself state a formal definition of that class.
See `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.
-/

@[expose] public section

open Matrix MPSTensor MPSChainTensor QuantumCircuit
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

/-! ### Fitting an inhomogeneous polar tree onto a binary register layout -/

section LayoutPolarTree

variable {d D h s n : ℕ} {w : ℕ → ℕ}

/-- The contiguous subchain of `A` supported on node `(j, p)` of a binary tree layout `hT`. -/
def layoutSubChain [NeZero s] (hT : IsTreeLayout h s n w)
    (A : MPSChainTensor (Fin d) (Fin D) n) (j p : ℕ) :
    MPSChainTensor (Fin d) (Fin D) (nodeLen h n w j p) :=
  fun i => A ⟨(nodeStart h w j p + i.val) % n, Nat.mod_lt _ hT.pos⟩

private theorem nodeLen_zero_zero : nodeLen h n w 0 0 = n := by
  simp [nodeLen, nodeStart, leafOffset]

private theorem nodeStart_add_nodeLen_left (hT : IsTreeLayout h s n w) {j p : ℕ}
    (hj : j ≤ h) (hp : p < 2 ^ j) :
    nodeStart h w j p + nodeLen h n w (j + 1) (2 * p) = nodeStart h w (j + 1) (2 * p + 1) := by
  have hp1 : 2 * p < 2 ^ (j + 1) := by rw [pow_succ]; omega
  have e1 := nodeStart_two_mul (w := w) hj p
  have e3 := nodeStop_two_mul (h := h) (w := w) j p
  have c1 := nodeStart_add_le hT (by omega : j + 1 ≤ h + 1) hp1
  simp only [nodeLen, show ¬ (2 * p + 1 = 2 ^ (j + 1)) by rw [pow_succ]; omega,
    ↓reduceIte, e1, e3]
  omega

private def reindexCfg {χ m m' : ℕ} (hL : m = m')
    (X : Matrix (Cfg d m) (Fin χ) ℂ) : Matrix (Cfg d m') (Fin χ) ℂ :=
  X.submatrix (fun σ i => σ (Fin.cast hL i)) id

private theorem reindexCfg_isIsometry {χ m m' : ℕ} (hL : m = m')
    {X : Matrix (Cfg d m) (Fin χ) ℂ} (hX : X.IsIsometry) :
    (reindexCfg hL X).IsIsometry := by
  subst hL
  exact hX

private theorem chainPairMatrix_cast {m m' : ℕ} (hL : m = m')
    (A : MPSChainTensor (Fin d) (Fin D) m) (B : MPSChainTensor (Fin d) (Fin D) m')
    (hAB : ∀ i, A i = B (Fin.cast hL i)) :
    chainPairMatrix B = reindexCfg hL (chainPairMatrix A) := by
  subst hL
  have hEq : B = A := funext fun i => (hAB i).symm
  subst hEq
  rfl

private theorem polarPos_reindexCfg {χ m m' : ℕ} (hL : m = m')
    (M : Matrix (Cfg d m) (Fin χ) ℂ) :
    polarPos (reindexCfg hL M) = polarPos M := by
  subst hL
  rfl

private theorem reindexCfg_mul {χ m m' : ℕ} (hL : m = m')
    (X : Matrix (Cfg d m) (Fin χ) ℂ) (P : Matrix (Fin χ) (Fin χ) ℂ) :
    reindexCfg hL X * P = reindexCfg hL (X * P) := by
  subst hL
  rfl

private theorem layoutSubChain_append [NeZero s] (hT : IsTreeLayout h s n w)
    (A : MPSChainTensor (Fin d) (Fin D) n) {j p : ℕ} (hj : j ≤ h) (hp : p < 2 ^ j) :
    ∀ i, Fin.append (layoutSubChain hT A (j + 1) (2 * p))
        (layoutSubChain hT A (j + 1) (2 * p + 1)) i =
      layoutSubChain hT A j p (Fin.cast (nodeLen_two_mul_add hT hj hp) i) := by
  intro i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp only [Fin.append_left, layoutSubChain, Fin.val_cast, Fin.val_castAdd,
      nodeStart_two_mul hj p]
  · simp only [Fin.append_right, layoutSubChain, Fin.val_cast, Fin.val_natAdd]
    congr 1
    exact Fin.ext (by
      simp only [← Nat.add_assoc, nodeStart_add_nodeLen_left hT hj hp])

private theorem segCfg_leaf [NeZero s] (hT : IsTreeLayout h s n w)
    (p : Fin (2 ^ (h + 1))) (τ : Cfg d n) :
    segCfg hT (h + 1) p τ = τ ∘ leafWindow hT p := by
  funext i
  simp only [segCfg]
  congr 1
  refine Fin.ext ?_
  simp only [nodeStart, nodeLeaves, Nat.sub_self, pow_zero, mul_one]
  rfl

private theorem segCfg_cast_castAdd [NeZero s] (hT : IsTreeLayout h s n w) {j p : ℕ}
    (hj : j ≤ h) (hp : p < 2 ^ j) (τ : Cfg d n) :
    (fun i => segCfg hT j p τ (Fin.cast (nodeLen_two_mul_add hT hj hp) (Fin.castAdd _ i))) =
      segCfg hT (j + 1) (2 * p) τ := by
  funext i
  simp only [segCfg, Fin.val_cast, Fin.val_castAdd, nodeStart_two_mul hj p]

private theorem segCfg_cast_natAdd [NeZero s] (hT : IsTreeLayout h s n w) {j p : ℕ}
    (hj : j ≤ h) (hp : p < 2 ^ j) (τ : Cfg d n) :
    (fun i => segCfg hT j p τ (Fin.cast (nodeLen_two_mul_add hT hj hp) (Fin.natAdd _ i))) =
      segCfg hT (j + 1) (2 * p + 1) τ := by
  funext i
  simp only [segCfg, Fin.val_cast, Fin.val_natAdd]
  congr 1
  exact Fin.ext (by simp only [← Nat.add_assoc, nodeStart_add_nodeLen_left hT hj hp])

private theorem exists_layout_polar_layers [NeZero d] [NeZero s]
    (hT : IsTreeLayout h s n w) (hD : 0 < D) (hdim : D * D ≤ d ^ s)
    (A : MPSChainTensor (Fin d) (Fin D) n) :
    ∀ k j, j + k = h + 1 →
      ∃ (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin (D * D)) ℂ)
        (Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin (D * D)) (Fin (D * D)) ℂ)
        (X : ∀ j' p, Matrix (Cfg d (nodeLen h n w j' p)) (Fin (D * D)) ℂ),
        (∀ p, (Vleaf p).IsIsometry) ∧
        (∀ j', j ≤ j' → j' ≤ h → ∀ p : Fin (2 ^ j'), (Wnode j' p).IsIsometry) ∧
        (∀ j', j ≤ j' → j' ≤ h + 1 → ∀ p : Fin (2 ^ j'), (X j' p).IsIsometry ∧
          X j' p * polarPos (chainPairMatrix (layoutSubChain hT A j' p)) =
            chainPairMatrix (layoutSubChain hT A j' p)) ∧
        (∀ (p : Fin (2 ^ (h + 1))) τ x,
          X (h + 1) p (segCfg hT (h + 1) p τ) x = Vleaf p (τ ∘ leafWindow hT p) x) ∧
        (∀ j', j ≤ j' → j' ≤ h → ∀ (p : Fin (2 ^ j')) τ x,
          X j' p (segCfg hT j' p τ) x = ∑ e : Fin 2 → Fin (D * D),
            X (j' + 1) (2 * p) (segCfg hT (j' + 1) (2 * p) τ) (e 0) *
            X (j' + 1) (2 * p + 1) (segCfg hT (j' + 1) (2 * p + 1) τ) (e 1) *
            Wnode j' p e x)
  | 0, j, hj => by
    classical
    obtain rfl : j = h + 1 := by omega
    have hcard : ∀ p : Fin (2 ^ (h + 1)),
        Fintype.card (Fin (D * D)) ≤ Fintype.card (Cfg d (leafLen h n w p)) := fun p => by
      simp only [Fintype.card_fun, Fintype.card_fin]
      have hle : s ≤ leafLen h n w p := by have := two_mul_le_leafLen hT p.isLt; omega
      exact hdim.trans (Nat.pow_le_pow_right (NeZero.pos d) hle)
    choose Vleaf hVleaf hVP using fun p : Fin (2 ^ (h + 1)) =>
      Matrix.exists_isometry_mul_polarPos_eq
        (chainPairMatrix (layoutSubChain hT A (h + 1) p)) (hcard p)
    let X : ∀ j' p, Matrix (Cfg d (nodeLen h n w j' p)) (Fin (D * D)) ℂ := fun j' p =>
      if hj' : j' = h + 1 then
        if hp : p < 2 ^ (h + 1) then hj' ▸ Vleaf ⟨p, hp⟩ else 0
      else 0
    refine ⟨Vleaf, fun _ _ => 0, X, hVleaf, fun j' h1 h2 => by omega, ?_, ?_,
      fun j' h1 h2 => by omega⟩
    · intro j' h1 h2 p
      obtain rfl : j' = h + 1 := by omega
      simp only [X, ↓reduceDIte, p.isLt]
      exact ⟨hVleaf p, hVP p⟩
    · intro p τ x
      simp only [X, ↓reduceDIte, p.isLt, segCfg_leaf]
  | k + 1, j, hj => by
    classical
    have hjh : j ≤ h := by omega
    obtain ⟨Vleaf, Wnode₀, X₀, hVleaf, hW₀, hX₀, hleaf₀, hsplit₀⟩ :=
      exists_layout_polar_layers hT hD hdim A k (j + 1) (by omega)
    have hmerge : ∀ p : Fin (2 ^ j),
        ∃ W : Matrix (Fin 2 → Fin (D * D)) (Fin (D * D)) ℂ,
          W.IsIsometry ∧
          (IsometryTree.joinMatrix (X₀ (j + 1) (2 * p)) (X₀ (j + 1) (2 * p + 1)) * W) *
            polarPos (chainPairMatrix (Fin.append (layoutSubChain hT A (j + 1) (2 * p))
              (layoutSubChain hT A (j + 1) (2 * p + 1)))) =
            chainPairMatrix (Fin.append (layoutSubChain hT A (j + 1) (2 * p))
              (layoutSubChain hT A (j + 1) (2 * p + 1))) := by
      intro p
      have hpL : 2 * p.val < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
      have hpR : 2 * p.val + 1 < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
      obtain ⟨hXL, hXLP⟩ := hX₀ (j + 1) le_rfl (by omega) ⟨2 * p.val, hpL⟩
      obtain ⟨hXR, hXRP⟩ := hX₀ (j + 1) le_rfl (by omega) ⟨2 * p.val + 1, hpR⟩
      exact exists_isometry_chainPairMatrix_append hD
        (layoutSubChain hT A (j + 1) (2 * p)) (layoutSubChain hT A (j + 1) (2 * p + 1))
        (X₀ (j + 1) (2 * p)) (X₀ (j + 1) (2 * p + 1)) hXL hXR hXLP hXRP
    choose Wcur hWcur hWcurP using hmerge
    let Xcur : ∀ p : Fin (2 ^ j), Matrix (Cfg d (nodeLen h n w j p)) (Fin (D * D)) ℂ := fun p =>
      reindexCfg (nodeLen_two_mul_add hT hjh p.isLt)
        (IsometryTree.joinMatrix (X₀ (j + 1) (2 * p)) (X₀ (j + 1) (2 * p + 1)) * Wcur p)
    let Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin (D * D)) (Fin (D * D)) ℂ := fun j' q =>
      if j' = j then if hq : q < 2 ^ j then Wcur ⟨q, hq⟩ else 0 else Wnode₀ j' q
    let X : ∀ j' q, Matrix (Cfg d (nodeLen h n w j' q)) (Fin (D * D)) ℂ := fun j' q =>
      if hj' : j' = j then
        if hq : q < 2 ^ j then hj' ▸ Xcur ⟨q, hq⟩ else 0
      else X₀ j' q
    have hX_gt : ∀ j', j < j' → ∀ q, X j' q = X₀ j' q := fun j' hgt q => by
      simp only [X, show j' ≠ j by omega, ↓reduceDIte]
    have hW_gt : ∀ j', j < j' → ∀ q, Wnode j' q = Wnode₀ j' q := fun j' hgt q => by
      simp only [Wnode, show j' ≠ j by omega, ↓reduceIte]
    refine ⟨Vleaf, Wnode, X, hVleaf, ?_, ?_, ?_, ?_⟩
    · intro j' h1 h2 p
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · simp only [Wnode, ↓reduceIte, p.isLt]
        exact hWcur p
      · rw [hW_gt j' hlt p]
        exact hW₀ j' hlt h2 p
    · intro j' h1 h2 p
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · simp only [X, ↓reduceDIte, p.isLt]
        have hpL : 2 * p.val < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
        have hpR : 2 * p.val + 1 < 2 ^ (j + 1) := by have := p.isLt; rw [pow_succ]; omega
        have hXL := (hX₀ (j + 1) le_rfl (by omega) ⟨2 * p.val, hpL⟩).1
        have hXR := (hX₀ (j + 1) le_rfl (by omega) ⟨2 * p.val + 1, hpR⟩).1
        refine ⟨reindexCfg_isIsometry _ (Matrix.IsIsometry.mul _ _
          (IsometryTree.isIsometry_joinMatrix hXL hXR) (hWcur p)), ?_⟩
        rw [chainPairMatrix_cast (nodeLen_two_mul_add hT hjh p.isLt) _ _
          (layoutSubChain_append hT A hjh p.isLt), polarPos_reindexCfg]
        dsimp only [Xcur]
        rw [reindexCfg_mul, hWcurP p]
      · rw [hX_gt j' hlt p]
        exact hX₀ j' hlt h2 p
    · intro p τ x
      rw [hX_gt (h + 1) (by omega) p]
      exact hleaf₀ p τ x
    · intro j' h1 h2 p τ x
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · simp only [X, Wnode, ↓reduceDIte, ↓reduceIte, p.isLt,
          show j + 1 ≠ j by omega]
        dsimp only [Xcur, reindexCfg]
        simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
          IsometryTree.joinMatrix_apply, segCfg_cast_castAdd hT hjh p.isLt τ,
          segCfg_cast_natAdd hT hjh p.isLt τ]
      · rw [hX_gt j' hlt p, hX_gt (j' + 1) (by omega) (2 * p),
          hX_gt (j' + 1) (by omega) (2 * p + 1), hW_gt j' hlt p]
        exact hsplit₀ j' hlt h2 p τ x

/-- **Geometric polar tree identification on an arbitrary binary register layout.**
Given any binary tree layout `hT : IsTreeLayout h s n w` with `d^s ≥ D²` and any
site-dependent chain `A` of length `n` and bond dimension `D`, there exist leaf isometries
`Vleaf`, vertex merge isometries `Wnode`, and a root isometry `Xroot` satisfying
`Xroot Π = V` for the blocked polar factor of `A` such that the placed unitary tree product
evaluates to `Xroot` on every encoded root input. No injectivity or common coordinate
support is assumed.

Source: the interval-dependent tree of arXiv:2307.01696, eq. (16), fitted to a disjoint
register layout. -/
theorem exists_intervalTree_polarExtension [NeZero d] [NeZero s]
    (hT : IsTreeLayout h s n w) (hD : 0 < D) (hdim : D * D ≤ d ^ s)
    (A : MPSChainTensor (Fin d) (Fin D) n) :
    ∃ (Vleaf : ∀ p : Fin (2 ^ (h + 1)), Matrix (Cfg d (leafLen h n w p)) (Fin (D * D)) ℂ)
      (Wnode : ℕ → ℕ → Matrix (Fin 2 → Fin (D * D)) (Fin (D * D)) ℂ)
      (Xroot : Matrix (Cfg d n) (Fin (D * D)) ℂ),
      (∀ p, (Vleaf p).IsIsometry) ∧
      (∀ j, j ≤ h → ∀ p : Fin (2 ^ j), (Wnode j p).IsIsometry) ∧
      Xroot.IsIsometry ∧
      Xroot * polarPos (chainPairMatrix A) = chainPairMatrix A ∧
      Xroot * polarSupportMatrix (MPSChainTensor.eval A) =
        polarIsoMatrix (MPSChainTensor.eval A) ∧
      ∀ (ι₀ : Fin (D * D) → Cfg d (s + s)) (enc : Fin (D * D) → Cfg d s),
        Function.Injective ι₀ → Function.Injective enc →
        ∀ x τ,
          (treeLeafOp hT (intervalTreeLeafGate hT Vleaf ι₀ enc) *
            treeLevelsOp hT (intervalTreeNodeGate Wnode ι₀ enc) 0 (h + 1)) τ
              (placeCfg (fun p : Fin (2 ^ 0) => nodeWindow hT 0 p) fun _ => ι₀ x) =
            Xroot τ x := by
  obtain ⟨Vleaf, Wnode, X, hVleaf, hWnode, hX, hleaf, hsplit⟩ :=
    exists_layout_polar_layers hT hD hdim A (h + 1) 0 (by omega)
  have hlen : nodeLen h n w 0 0 = n := nodeLen_zero_zero
  obtain ⟨hX0, hX0P⟩ := hX 0 le_rfl (Nat.zero_le _) (0 : Fin (2 ^ 0))
  simp only [Fin.val_zero] at hX0 hX0P
  let Xroot : Matrix (Cfg d n) (Fin (D * D)) ℂ := reindexCfg hlen (X 0 0)
  have hsub0 : ∀ i, layoutSubChain hT A 0 0 i = A (Fin.cast hlen i) := fun i => by
    simp only [layoutSubChain, nodeStart, leafOffset]
    congr 1
    exact Fin.ext (by
      simp only [zero_mul, Finset.range_zero, Finset.sum_empty, zero_add, Fin.val_cast]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega))
  have hXrootP : Xroot * polarPos (chainPairMatrix A) = chainPairMatrix A := by
    rw [chainPairMatrix_cast hlen (layoutSubChain hT A 0 0) A hsub0, polarPos_reindexCfg]
    dsimp only [Xroot]
    rw [reindexCfg_mul, hX0P]
  have hXrootE : Xroot * polarSupportMatrix (MPSChainTensor.eval A) =
      polarIsoMatrix (MPSChainTensor.eval A) := by
    rw [← polarSupport_chainPairMatrix, ← polarIso_chainPairMatrix]
    exact Matrix.mul_polarSupport_eq_polarIso_of_mul_polarPos_eq hXrootP
  refine ⟨Vleaf, Wnode, Xroot, hVleaf, fun j hj p => hWnode j (Nat.zero_le _) hj p,
    reindexCfg_isIsometry hlen hX0, hXrootP, hXrootE,
    fun ι₀ enc hι₀ henc x τ => ?_⟩
  have happ := intervalTreeOp_apply hT Vleaf Wnode
    (fun j p σ y => X j p (segCfg hT j p σ) y) hVleaf
    (fun j hj p => hWnode j (Nat.zero_le _) hj p) hleaf
    (fun j hj p σ y => hsplit j (Nat.zero_le _) hj p σ y) hι₀ henc x τ
  rw [happ]
  dsimp only [Xroot, reindexCfg]
  simp only [Matrix.submatrix_apply, id_eq]
  congr 1
  funext i
  simp only [segCfg, nodeStart, leafOffset]
  congr 1
  exact Fin.ext (by
    simp only [zero_mul, Finset.range_zero, Finset.sum_empty, zero_add, Fin.val_cast]
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega))

end LayoutPolarTree

/-! ### Coherent measurement rounds for inhomogeneous polar trees -/

section TreePreparation

/-- Site-dependent pair-window unitaries on an encoded GHZ seed leave the interiors of all
physical blocks at zero. -/
private theorem isZeroOn_pairLayerOp_windowGHZState_site {d D b M N s : ℕ}
    [NeZero d] [NeZero M] [NeZero N] {ℓ : Fin M → ℕ} (hN : ∑ k, ℓ k = N)
    (hr : ∀ k, s + s ≤ ℓ k) {dig : Fin D → Cfg d s} (hdig : Function.Injective dig)
    {dig₀ : Fin b → Cfg d s} (hdig₀ : Function.Injective dig₀)
    (ω : Fin b → Fin M → Fin D × Fin D → ℂ)
    (hω : ∀ k j, ∑ p, star (ω j k p) * ω j k p = 1)
    {W : Fin M → Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ}
    (hW : ∀ k u j, W k u (windowInput (dig₀ j)) =
      Function.extend (fun p : Fin D × Fin D => twoCfg dig p.1 p.2) (ω j k) 0 u)
    (α : Fin b → ℂ) :
    IsZeroOn {x | ∃ k y, s ≤ y.val ∧ y.val + s < ℓ k ∧ x = blockSite hN k y}
      (pairLayerOp hN hr W *ᵥ
        windowGHZState hN hr (Function.extend dig₀ α 0)) := by
  classical
  have hseed : windowGHZState hN hr (Function.extend dig₀ α 0) =
      ∑ j, α j • Pi.single (registerCfg hN hr (dig₀ j)) 1 := by
    ext x
    rw [windowGHZState_extend hN hr hdig₀]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul]
  change pairLayerOp hN hr W *ᵥ _ ∈ zeroOnSubmodule _
  rw [hseed, Matrix.mulVec_sum]
  apply Submodule.sum_mem
  intro j _
  rw [Matrix.mulVec_smul]
  apply Submodule.smul_mem
  choose W₀ _ hW₀ using fun k => exists_pairUnitary (NeZero.pos d) hdig (ω j k) (hω k j)
  rw [pairLayerOp_mulVec_registerCfg_eq hN hr dig (dig₀ j) (ω j)
    (fun k u => hW k u j) hW₀]
  exact isZeroOn_pairLayerOp_mulVec_productVector hN hr W₀

/-- Disjoint inhomogeneous polar trees across all blocks of a ring are implemented by a
measurement circuit of depth `C (h + 1)`, with `C` depending only on `d`, `s`, and the
leaf bound `c`. The branch scalar is independent of the admissible input, and every block
unitary evaluates to an isometric extension `X k` of the blocked polar factor on its root
inputs. Source: arXiv:2307.01696, eq. (16) and "Tree-RG circuit with measurements". -/
theorem exists_rounds_blockLayerOp_inhomogeneousPolarTree (d s c : ℕ) [NeZero d] [NeZero s] :
    ∃ C : ℕ, ∀ {D : ℕ}, 0 < D → D * D ≤ d ^ s →
      ∀ (h : ℕ) {M N : ℕ} [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ b, ℓ b = N)
      (w : Fin M → ℕ → ℕ) (hT : ∀ b, IsTreeLayout h s (ℓ b) (w b)),
      (∀ b (p : Fin (2 ^ (h + 1))), leafLen h (ℓ b) (w b) p ≤ c) →
      ∀ (A : MPSChainTensor (Fin d) (Fin D) N)
        (ι₀ : Fin M → Fin (D * D) → Cfg d (s + s)) (enc : Fin (D * D) → Cfg d s),
        (∀ b, Function.Injective (ι₀ b)) → Function.Injective enc →
        ∃ (X : ∀ b, Matrix (Fin (ℓ b) → Fin d) (Fin (D * D)) ℂ)
          (U : ∀ b, Matrix (Cfg d (ℓ b)) (Cfg d (ℓ b)) ℂ)
          (R : Circuit (Geometry.ring N) KrausGate (ManyBody.Qudits (Fin N) d)
            (ManyBody.Qudits (Fin N) d)),
          R.Forall KrausGate.ev KrausFamily.IsUnitaryOrMeasurement ∧ R.depth ≤ C * (h + 1) ∧
          R.IsImplementationOn KrausGate.ev
            {v | IsZeroOn (treeCentralSites h s hN w) v} (blockLayerOp hN U) ∧
          (∀ m : R.Index, ∃ a : ℂ,
            ∀ v, IsZeroOn (treeCentralSites h s hN w) v →
              R.kraus KrausGate.ev m *ᵥ v = a • ((blockLayerOp hN U) *ᵥ v)) ∧
          (∀ b, (X b).IsIsometry) ∧
          (∀ b, X b * polarSupportMatrix (chainBlockTensor A hN b) =
            polarIsoMatrix (chainBlockTensor A hN b)) ∧
          ∀ b x τ, U b τ
            (placeCfg (fun p : Fin (2 ^ 0) => nodeWindow (hT b) 0 p) fun _ => ι₀ b x) =
              X b τ x := by
  classical
  obtain ⟨C, hC⟩ := exists_rounds_blockLayerOp_treeUnitaryOp d s c
  refine ⟨C, fun {D} hD hdim h {M N} _ ℓ hN w hT hbound A ι₀ enc hι₀ henc => ?_⟩
  choose Vleaf Wnode X hVleaf hWnode hX hXP hXE hUapp using fun b =>
    exists_intervalTree_polarExtension (hT b) hD hdim (fun i => A (blockSite hN b i))
  set Xg := fun b => intervalTreeNodeGate (Wnode b) (ι₀ b) enc
  set Ug := fun b => intervalTreeLeafGate (hT b) (Vleaf b) (ι₀ b) enc
  obtain ⟨R, hRf, hRd, himpl, hscalar⟩ := hC h ℓ hN w hT hbound Xg Ug
    (fun b j p => intervalTreeNodeGate_mem_unitary (Wnode b) (ι₀ b) enc j p)
    (fun b p => intervalTreeLeafGate_mem_unitary (hT b) (Vleaf b) (ι₀ b) enc p)
  exact ⟨X, fun b => treeLeafOp (hT b) (Ug b) * treeLevelsOp (hT b) (Xg b) 0 (h + 1),
    R, hRf, hRd, himpl, hscalar, hX, hXE,
    fun b x τ => hUapp b (ι₀ b) enc (hι₀ b) henc x τ⟩

/-- **Fixed-height coherent measurement tree preparation for inhomogeneous long-range states.**
Fix `d ≥ 1`, register width `s ≥ 2`, and leaf constant `c`. There is `C`, depending only on
`d`, `s`, and `c`, such that for every bond dimension `D ≥ 1` with `D² ≤ d^s`, every label
count `b ≤ d^s`, every tree height `h`, every ring cut into `M ≥ 1` blocks of lengths
`2^{h+2} s ≤ ℓ_k ≤ 2^{h+1} c`, and every site-dependent chain `A`, there are isometric
extensions `X_k` (`X_k Π_k = V_k`), chosen independently of the pairs and amplitudes, such
that every site-dependent coherent-pair input `Ω' = ∑_j α_j ⊗_k ω_j^k` is mapped to the
unit state `(⊗_k X_k) Ω'`, prepared with measurements in depth at most `C (h + 1)` and with
exact normalized overlap equal to `⟨Ω', φ_pos / ‖φ_pos‖⟩`. No injectivity or coordinate
support is assumed.

Source: arXiv:2307.01696, eqs. (16), (19), "Tree-RG circuit with measurements", and the
concluding inhomogeneous remark in "Long-range MPS using measurements". -/
theorem exists_isMeasurementConversion_inhomogeneousLongRange_tree
    (d s c : ℕ) [NeZero d] (hs : 2 ≤ s) :
    ∃ C : ℕ, ∀ {D b : ℕ}, 0 < D → D * D ≤ d ^ s → b ≤ d ^ s →
      ∀ (h : ℕ) {M N : ℕ} [NeZero M] [NeZero N] (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N),
      (∀ k, 2 ^ (h + 2) * s ≤ ℓ k) → (∀ k, ℓ k ≤ 2 ^ (h + 1) * c) →
      ∀ (A : MPSChainTensor (Fin d) (Fin D) N),
      ∃ X : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
        (∀ k, (X k).IsIsometry) ∧
        (∀ k, X k * polarSupportMatrix (chainBlockTensor A hN k) =
          polarIsoMatrix (chainBlockTensor A hN k)) ∧
        ∀ (ω : Fin b → Fin M → Fin D × Fin D → ℂ),
          (∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0) →
          ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
          (∃ v : Fin N → Fin d → ℂ,
            IsMeasurementConversion (Geometry.ring N) (C * (h + 1))
              (fun σ ↦ ∏ i, v i (σ i))
              (fun x => blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)) x)) ∧
          ‖blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j))‖ = 1 ∧
          ⟪blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)),
              (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ =
            ⟪∑ j, α j • pairFamilyVector (ω j),
              (‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN⟫_ℂ := by
  classical
  have hd : 0 < d := NeZero.pos d
  have : NeZero s := ⟨by omega⟩
  have : NeZero (s + s) := ⟨by omega⟩
  obtain ⟨CG, hCG⟩ := exists_isMeasurementConversion_windowGHZState (d := d) hs
  obtain ⟨K, hK⟩ : ∃ K, ∀ X : Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ,
      X ∈ unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) →
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (s + s))) K X :=
    ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
  obtain ⟨CT, hCT⟩ := exists_rounds_blockLayerOp_inhomogeneousPolarTree d s (c + 3)
  refine ⟨CG + K + CT, fun {D b} hD hdim hb h {M N} _ _ ℓ hN hℓ₁ hℓ₂ A => ?_⟩
  obtain ⟨dig'⟩ : Nonempty (Fin D ↪ Cfg d (s - 1)) :=
    Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
         Finset.card_univ] using le_pow_sub_one_of_mul_self_le hs hdim)
  obtain ⟨enc⟩ : Nonempty (Fin (D * D) ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ] using hdim)
  obtain ⟨dig₀⟩ : Nonempty (Fin b ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ] using hb)
  let dig : Fin D → Cfg d s := fun l i => if hi : i.val < s - 1 then dig' l ⟨i.val, hi⟩ else 0
  have hdig : Function.Injective dig := fun l l' he => dig'.injective (funext fun i => by
    have := congrFun he ⟨i.val, by omega⟩
    simpa [dig, show i.val < s - 1 from i.isLt] using this)
  have hdig0 : ∀ l, dig l ⟨s - 1, by omega⟩ = 0 := fun l => by simp [dig]
  have hT : ∀ k, IsTreeLayout h s (ℓ k) (balancedWidths (2 ^ (h + 1)) (ℓ k)) :=
    fun k => isTreeLayout_balancedWidths (hℓ₁ k)
  have hℓ : ∀ k, 3 * s ≤ ℓ k := fun k => by
    have hk := hℓ₁ k
    have hpow : 4 ≤ 2 ^ (h + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right two_pos (by omega)
    nlinarith only [hk, hpow]
  have hr : ∀ k, s + s ≤ ℓ k := fun k => by have := hℓ k; omega
  set ι₀ : ∀ k, Fin (D * D) → Cfg d (s + s) := fun k x =>
    blockInputCfg hd (ℓ k) dig (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 ∘
      nodeWindow (hT k) 0 0 with hι₀def
  have hroot : ∀ k l r, blockInputCfg hd (ℓ k) dig l r =
      placeCfg (fun p : Fin (2 ^ 0) => nodeWindow (hT k) 0 p)
        fun _ => ι₀ k (finProdFinEquiv (l, r)) := fun k l r => by
    rw [blockInputCfg_eq_placeCfg (hT k) (le_leafOffset_balancedWidths_add_one h (ℓ k)) hdig0]
    simp only [hι₀def, Equiv.symm_apply_apply]
  have hι₀ : ∀ k, Function.Injective (ι₀ k) := fun k x x' he => by
    obtain ⟨⟨l, r⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨l', r'⟩, rfl⟩ := finProdFinEquiv.surjective x'
    have := blockInputCfg_injective hd (hr k) hdig (l := l) (r := r) (l' := l') (r' := r')
      (by rw [hroot k l r, hroot k l' r', he])
    rw [this.1, this.2]
  obtain ⟨X, U, R, hRf, hRd, himpl, -, hX, hXE, hU⟩ :=
    hCT hD hdim h ℓ hN (fun k => balancedWidths (2 ^ (h + 1)) (ℓ k)) hT
      (fun k p => leafLen_balancedWidths_le (hℓ₂ k) p) A ι₀ enc hι₀ enc.injective
  have hUX : ∀ k l r τ, U k τ (blockInputCfg hd (ℓ k) dig l r) =
      X k τ (finProdFinEquiv (l, r)) := fun k l r τ => by
    rw [hroot k l r]
    exact hU k (finProdFinEquiv (l, r)) τ
  refine ⟨X, hX, hXE, fun ω hω α hα => ?_⟩
  choose W hWu hW using fun k => exists_pairFamilyUnitary hdig dig₀.injective
    (fun j => ω j k) (hω k)
  obtain ⟨u, -, hud, huop⟩ := isUnitaryCircuitOn_pairLayerOp hN hr fun k => hK (W k) (hWu k)
  set seed := windowGHZState hN hr (Function.extend dig₀ α 0)
  have hpair : u.toCircuit.IsImplementationOn KrausGate.ev {seed} (pairLayerOp hN hr W) := by
    rw [← huop]
    exact u.isImplementationOn _
  have hall := hpair.comp himpl fun v hv => by
    rw [Set.mem_singleton_iff] at hv
    subst v
    refine (isZeroOn_pairLayerOp_windowGHZState_site hN hr hdig dig₀.injective ω
      (fun k j => by simpa only [RCLike.star_def, ↓reduceIte] using hω k j j) hW α).mono ?_
    intro x hx
    obtain ⟨k, y, hy₁, hy₂, rfl⟩ := mem_treeCentralSites.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, k, y, hy₁, by have := (hT k).le; omega, rfl⟩
  obtain ⟨v, hseed⟩ := hCG ℓ hN hr hℓ (Function.extend dig₀ α 0) (by
    rw [sum_extend_zero dig₀.injective α (fun _ a => star a * a) (by simp)]
    exact hα)
  have hdepth : (u.toCircuit.comp R).depth ≤ K + CT * (h + 1) :=
    (Circuit.depth_comp _ _).trans (Nat.add_le_add hud hRd)
  have hprep := hseed.trans (hall.isMeasurementConversion
    ((u.forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _ hRf) hdepth hseed.ne_zero rfl)
  have hj : ∀ j, (blockLayerOp hN U * pairLayerOp hN hr W) *ᵥ
      Pi.single (registerCfg hN hr (dig₀ j)) 1 =
        fun s => blockMatVector X hN (pairFamilyVector (ω j)) s := by
    intro j
    choose W₀ _ hW₀ using fun k => exists_pairUnitary hd hdig (ω j k)
      (by simpa only [RCLike.star_def, ↓reduceIte] using hω k j j)
    funext s
    rw [blockMatVector_pairFamilyVector_eq_mulVec hd hN hr hdig X (ω j)
      (fun c _ k τ => hUX k _ _ τ) hW₀ s, ← mulVec_mulVec, ← mulVec_mulVec,
      pairLayerOp_mulVec_registerCfg_eq hN hr dig (dig₀ j) (ω j)
        (fun k u => hW k u j) hW₀]
  have hvec : (blockLayerOp hN U * pairLayerOp hN hr W) *ᵥ seed =
      fun s => blockMatVector X hN (∑ j, α j • pairFamilyVector (ω j)) s := by
    rw [blockMatVector_sum]
    simp_rw [blockMatVector_smul]
    funext s
    have hmul := congrFun (mulVec_windowGHZState_of_registerCfg dig₀.injective hj α) s
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hmul
  rw [hvec] at hprep
  refine ⟨⟨v, hprep.mono (by nlinarith only [])⟩, ?_,
    inner_blockMatVector_normalizedChainState A hN hX hXE _⟩
  rw [norm_blockMatVector hN hX, norm_sum_pairFamilyVector ω hω α hα]

end TreePreparation

/-! ### Double-logarithmic preparation from a uniform exponential coherent-pair rate -/

section LogLogDepth

/-- **Double-logarithmic measurement preparation for inhomogeneous long-range states under
a uniform exponential coherent-pair rate (with varying label counts).**
For `d ≥ 2`, `D ≥ 1`, and a family of inhomogeneous chains `A N` satisfying
`IsCoherentPairApproximable` with error `K N^k exp(-r q)` on partitions of block lengths
`q ≤ ℓ_j ≤ 2q` at every scale `1 ≤ q ≤ N`, there is a constant `c ≥ 0` independent of `N`
and `ε` such that for every `N ≥ 1` and `0 < ε ≤ 1`, a unit vector within overlap error `ε`
of the normalized target is prepared by a measurement circuit of depth at most
`c log(log(N / ε) + 1)`.

Source: conditional double-logarithmic compilation of arXiv:2307.01696, eqs. (16), (19),
"Tree-RG circuit with measurements", and the concluding inhomogeneous remark in
"Long-range MPS using measurements". -/
theorem exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate_varying_labels
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    (K r : ℝ) (k : ℕ) (hK : 0 < K) (hr : 0 < r)
    (hrate : ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        ∃ b : ℕ, IsCoherentPairApproximable b (A N) hN
          (K * ((N : ℝ) ^ k * Real.exp (-(r * q))))) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ •
          chainState (A N)⟫_ℂ‖ ≤ ε := by
  classical
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  set s := D * D + 2 with hsdef
  have hs : 2 ≤ s := by omega
  have hs0 : 0 < s := by omega
  have hdim : D * D ≤ d ^ s := by
    have hpow : s < d ^ s := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd s)
    omega
  obtain ⟨C, hC⟩ := exists_isMeasurementConversion_inhomogeneousLongRange_tree d s (8 * s) hs
  obtain ⟨Ks, hKs⟩ := exists_isPreparedInDepth_of_norm_eq_one hd0 (4 * s)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := max (k : ℝ) 1 / r with ha
  set bq : ℝ := max (Real.log K) 0 / r + 4 * s + 1 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ bq := by positivity
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith only [hl2])
  set c₀ : ℝ := (C : ℝ) * ((1 + Real.logb 2 (a + bq + 1)) / Real.log (1 + Real.log 2) +
    1 / Real.log 2)
  have hc₀ : 0 ≤ c₀ := by
    have : 0 ≤ Real.logb 2 (a + bq + 1) := Real.logb_nonneg one_lt_two (by linarith only [ha0,
        hb0])
    positivity
  set c : ℝ := c₀ + Ks / Real.log (1 + Real.log 2)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, hc0, fun N _ ε hε hε1 => ?_⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hA : chainState (A N) ≠ 0 := by
    obtain ⟨M, _, ℓ, hsum, _, _, _, h⟩ := hrate N N hN0 le_rfl
    exact h.1
  have hunit : ‖(‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]
  have hself : 1 - ‖⟪(‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N),
      (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)⟫_ℂ‖ ≤ ε := by
    rw [inner_self_eq_norm_sq_to_K, hunit]
    simpa using hε.le
  have hne_fun : (fun s => ((‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)) s) ≠ 0 := by
    intro h0
    have hvec : (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N) = 0 := by
      ext s; exact congrFun h0 s
    rw [hvec, norm_zero] at hunit
    exact zero_ne_one hunit
  by_cases hN1 : N = 1
  · subst hN1
    have hlog0 : 0 ≤ Real.log (((1 : ℕ) : ℝ) / ε) :=
      Real.log_nonneg ((one_le_div hε).2 (by simpa using hε1))
    have hloglog0 : 0 ≤ Real.log (Real.log (((1 : ℕ) : ℝ) / ε) + 1) :=
      Real.log_nonneg (by linarith only [hlog0])
    refine ⟨(‖chainState (A 1)‖ : ℂ)⁻¹ • chainState (A 1), 0, hunit, by
      simp only [Nat.cast_zero]
      exact mul_nonneg hc0 hloglog0,
      (isPreparedInDepth_zero_one_site (d := d) _).exists_isMeasurementConversion hne_fun, hself⟩
  have hN2_nat : 2 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2_nat
  have hN1_real : (1 : ℝ) ≤ N := by linarith only [hN2]
  have hlog : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2.trans (le_div_self (by positivity) hε hε1))
  have hLX : Real.log (1 + Real.log 2) ≤ Real.log (Real.log (N / ε) + 1) :=
    Real.log_le_log (by positivity) (by linarith only [hlog])
  have hbound_c : ∀ T : ℕ,
      ((T : ℝ) ≤ c₀ * Real.log (Real.log (N / ε) + 1) ∨ T ≤ Ks) →
      (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) := by
    intro T hT
    have h1 : 0 ≤ c₀ * Real.log (Real.log (N / ε) + 1) := by
      have : 0 ≤ Real.log (Real.log (N / ε) + 1) := hμ.le.trans hLX
      positivity
    have h2 : (Ks : ℝ) ≤ Ks / Real.log (1 + Real.log 2) * Real.log (Real.log (N / ε) + 1) := by
      calc (Ks : ℝ) = Ks / Real.log (1 + Real.log 2) * Real.log (1 + Real.log 2) := by field_simp
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ Ks / Real.log (1 + Real.log 2) * Real.log (Real.log (N / ε) + 1) := by
      have : 0 ≤ Real.log (Real.log (N / ε) + 1) := hμ.le.trans hLX
      positivity
    dsimp only [c]
    rw [add_mul]
    rcases hT with h | h
    · linarith only [h3, h]
    · have : (T : ℝ) ≤ Ks := by exact_mod_cast h
      linarith only [h1, h2, this]
  set Q := a * Real.log (N / ε) + bq with hQ
  set q := ⌈Q⌉₊ with hqdef
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by
    have : 0 ≤ Real.log (N / ε) := hl2.le.trans hlog; positivity)
  have h4s : 4 * s ≤ q := by
    have : ((4 * s : ℕ) : ℝ) ≤ q := by
      push_cast
      have hlog0 : 0 ≤ Real.log (N / ε) := hl2.le.trans hlog
      have : (0 : ℝ) ≤ a * Real.log (N / ε) + max (Real.log K) 0 / r + 1 := by positivity
      linarith only [hQq, this]
    exact_mod_cast this
  by_cases hqN : q ≤ N
  · have hq0 : 0 < q := by omega
    obtain ⟨M, hM, ℓ, hsum, hℓq, hℓ2q, b, happ⟩ := hrate N q hq0 hqN
    let : NeZero M := ⟨hM.ne'⟩
    have hb_le : b ≤ d ^ s := happ.label_le.trans hdim
    obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs0 h4s
    obtain ⟨_, ω, hω, α, hα, herr⟩ := happ
    obtain ⟨X, -, -, hX⟩ := hC hD hdim hb_le h ℓ hsum
      (fun j => hh1.trans (hℓq j)) (fun j => (hℓ2q j).trans (by linarith only [hh2])) (A N)
    obtain ⟨hconv, hnorm, hinner⟩ := hX ω hω α hα
    refine ⟨_, C * (h + 1), hnorm, hbound_c _ (Or.inl ?_), hconv, ?_⟩
    · refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
      have : (2 : ℝ) ^ h ≤ q := by
        have : 2 ^ h ≤ q := by
          calc 2 ^ h ≤ 2 ^ (h + 2) * s := by
                rw [pow_add]; nlinarith only [hs0, Nat.one_le_two_pow (n := h)]
            _ ≤ q := hh1
        exact_mod_cast this
      linarith only [hqQ, this]
    · rw [hinner]
      refine herr.trans ?_
      have h4s0 : (0 : ℝ) ≤ 4 * s := by positivity
      exact mul_pow_mul_exp_neg_le_of_le hK hr hN1_real hε hε1 (le_refl a)
        (by dsimp [bq]; linarith only []) hQq
  · have hNQ : (N : ℝ) < Q := Nat.lt_ceil.mp (not_le.mp hqN)
    by_cases hN4 : 4 * s ≤ N
    · have hsum : ∑ _ : Fin 1, N = N := by simp
      let Y : MPVSpace (Fin (D * D)) 1 :=
        (‖chainState (A N)‖ : ℂ)⁻¹ • chainPosState (A N) hsum
      have hY : ‖Y‖ = 1 := by
        dsimp only [Y]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          ← norm_chainState_eq (A N) hsum, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]
      let e : Fin D × Fin D ≃ Cfg (D * D) 1 :=
        (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (Equiv.funUnique (Fin 1) _).symm)
      let ω₁ : Fin D × Fin D → ℂ := fun p => Y (e p)
      have hω₁ : ∑ p, star (ω₁ p) * ω₁ p = 1 := by
        change ∑ p, star (Y (e p)) * Y (e p) = 1
        rw [e.sum_comp (fun τ => star (Y τ) * Y τ), sum_star_mul_self_eq_norm_sq, hY]
        norm_num
      have hpair : pairFamilyVector (fun _ : Fin 1 => ω₁) = Y := by
        ext τ
        rw [pairFamilyVector_apply]
        simp only [pairFamilyState, Fin.prod_univ_one]
        have h1 : finRotate 1 0 = 0 := Subsingleton.elim _ _
        have he : e ((finProdFinEquiv.symm (τ 0)).2, (finProdFinEquiv.symm (τ 0)).1) = τ := by
          funext j
          rw [Subsingleton.elim j 0]
          change finProdFinEquiv (finProdFinEquiv.symm (τ 0)) = τ 0
          exact Equiv.apply_symm_apply _ _
        rw [h1]
        exact congrArg Y he
      obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs0 hN4
      have hb1 : 1 ≤ d ^ s := (Nat.mul_pos hD hD).trans_le hdim
      obtain ⟨X, -, hXE, hX⟩ := hC (b := 1) hD hdim hb1 h (fun _ : Fin 1 => N) hsum
        (fun _ => hh1) (fun _ => by linarith only [hh2]) (A N)
      obtain ⟨hconv, -, -⟩ := hX (fun _ _ => ω₁)
        (fun _ j j' => by simpa only [RCLike.star_def, Subsingleton.elim j j',
           ↓reduceIte] using hω₁) (fun _ => 1) (by simp only [
           Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, star_one, mul_one,
           Finset.sum_const, Finset.card_singleton, one_smul])
      have heq : blockMatVector X hsum
          (∑ _ : Fin 1, (1 : ℂ) • pairFamilyVector (fun _ : Fin 1 => ω₁)) =
          (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N) := by
        simp only [Fin.sum_univ_one, one_smul, hpair, Y]
        rw [blockMatVector_smul, ← chainState_eq_blockMatVector hsum hXE]
      rw [heq] at hconv
      refine ⟨(‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N), C * (h + 1), hunit,
        hbound_c _ (Or.inl ?_), hconv, hself⟩
      refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
      have : (2 : ℝ) ^ h ≤ N := by
        have : 2 ^ h ≤ N := by
          calc 2 ^ h ≤ 2 ^ (h + 2) * s := by
                rw [pow_add]; nlinarith only [hs0, Nat.one_le_two_pow (n := h)]
            _ ≤ N := hh1
        exact_mod_cast this
      linarith only [hNQ, this]
    · refine ⟨(‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N), Ks, hunit,
        hbound_c _ (Or.inr le_rfl),
        (hKs N hN2_nat (by omega) _ hunit).exists_isMeasurementConversion hne_fun, hself⟩

/-- The fixed-label specialization of the double-logarithmic uniform-rate theorem. -/
theorem exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate
    (d D b : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    (K r : ℝ) (k : ℕ) (hK : 0 < K) (hr : 0 < r)
    (hrate : ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        IsCoherentPairApproximable b (A N) hN
          (K * ((N : ℝ) ^ k * Real.exp (-(r * q))))) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T
            (fun σ ↦ ∏ i, v i (σ i)) (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ •
          chainState (A N)⟫_ℂ‖ ≤ ε := by
  apply exists_inhomogeneousLongRange_depth_le_log_log_of_uniform_rate_varying_labels
    d D hd hD A K r k hK hr
  intro N _ q hq hqN
  obtain ⟨M, hM, ℓ, hN, hlo, hhi, happ⟩ := hrate N q hq hqN
  exact ⟨M, hM, ℓ, hN, hlo, hhi, b, happ⟩

end LogLogDepth

end MPSPreparation
