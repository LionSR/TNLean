/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
public import TNLean.MPS.Tensor.VaryingBond.BlockUnitary
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence
import TNLean.MPS.Preparation.Inhomogeneous.PartialIsometryPreparation
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Circuit.Compile.ChainUniversality
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Polar.BlockGateUnitary
import TNLean.MPS.Preparation.Polar.SequentialFactorization
import TNLean.MPS.Tensor.VaryingBond.Staircase
import QICLean.Circuit.Compile.SwapRouting
import QICLean.Circuit.Model.UnitaryPlacement

/-!
# Optimal block-length threshold for inhomogeneous MPS preparation

In the sequential-RG preparation circuit of arXiv:2307.01696 (eq. (10), Fig. 1, and the paragraphs
"Preparing the approximate state", "The sequential-RG circuit", and "Inhomogeneous short-range
correlated MPS"), each block of `q` sites holds its left bond index on the first `r₁` sites, its
right bond index on the last `r₁` sites, and `|0⟩` on the central `q - 2 r₁` sites. Each bond
index of dimension `D` requires `d^{r₁} ≥ D`, so for `d ≥ 2` the sharp register width is
`r₁ = ⌈log_d D⌉` (`Nat.clog d D`), giving the exact minimum block length `2 ⌈log_d D⌉` needed for
disjoint left and right registers.

The earlier routing permutation `MPSPreparation.routePerm` in
`TNLean.MPS.Tensor.VaryingBond.BlockUnitary` directly swapped `[0, r₁)` with
`[q - 2 r₁, q - r₁)`, which required `3 r₁ ≤ q` so that those two intervals remain disjoint, and
used the coarser register width `r₁ = D`. Here we replace that transposition product with
`MPSPreparation.slideLeftRegisterPerm`, the cyclic shift of `[0, q - r₁)` right by `q - 2 r₁`
that fixes `[q - r₁, q)` pointwise. It maps `[0, r₁)` onto `[q - 2 r₁, q - r₁)` for every
`2 r₁ ≤ q` and factors directly into `r₁ (q - 2 r₁) ≤ r₁ q` adjacent SWAPs on the path graph.

Combined with the optimal width `r₁ = Nat.clog d D` for `d ≥ 2`, `D ≥ 2`, the depth-0 product-state
construction for `D = 1`, and the depth-0 one-dimensional construction for `d ≤ 1`, this lowers
the single-ring block-length threshold from `3 D` (and drops the redundant `D² ≤ d^{3 D}`
assumption) to the exact `2 ⌈log_d D⌉`, and eliminates the explicit positive lower-growth
hypothesis `c log N ≤ ℓ_{N,k}` from the qualitative sequence log-depth theorem. This resolves the
remaining open block-length restrictions in `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

## Main results

* `MPSPreparation.slideLeftRegisterPerm`,
  `MPSPreparation.isGateProduct_sitePermOp_slideLeftRegisterPerm`,
  `MPSPreparation.inputCfg_comp_slideLeftRegisterPerm` — adjacent-SWAP routing of the left register
  onto `[q - 2 r₁, q - r₁)` for every `2 r₁ ≤ q` in `r₁ (q - 2 r₁)` gates.
* `MPSPreparation.exists_blockUnitary_of_equiv_mul_of_two_mul`,
  `MPSPreparation.exists_blockUnitary_isometricExtension_of_two_mul` — block unitaries and
  isometric extensions for every block length `q ≥ 2 r₁`.
* `MPSPreparation.exists_isPreparedInDepth_blockMatVector_of_bondDim_one` — depth-0 product-state
  isometric extensions when `D = 1` and `d ≥ 1`.
* `MPSPreparation.exists_isPreparedInDepth_blockMatVector_of_two_clog`,
  `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_isometricExtension_of_two_clog`,
  `MPSPreparation.exists_isPreparedInDepth_of_isPairApproximable_of_two_clog` — single-ring
  preparation in depth `O(L)` at the optimal threshold `2 ⌈log_d D⌉ ≤ ℓ_k ≤ L`.
* `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_of_two_clog`,
  `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_sequence_le_log_of_two_clog` — all-length
  and sequence-level logarithmic-depth preparation for blocks of eventual length at least
  `2 ⌈log_d D⌉`, using exact preparation on the finitely many remaining rings.

## References

* arXiv:2307.01696, eq. (10), Fig. 1, and paragraphs "Approximation through the fixed-point state"
  (with its footnote), "Preparing the approximate state", "The sequential-RG circuit" (with its
  footnote), and "Inhomogeneous short-range correlated MPS".
* `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.
-/

@[expose] public section

open Matrix MPSTensor
open MPSChainTensor (eval)
open scoped BigOperators InnerProductSpace
open QuantumCircuit ManyBody

namespace MPSPreparation

variable {d D : ℕ}

/-! ### Sliding the left register by adjacent swaps -/

/-- The cyclic permutation moving site `i` right by `s` steps to `i + s` and shifting
`i + 1, …, i + s` left by one step, built as a product of `s` adjacent transpositions. -/
def slideOne (q i : ℕ) : (s : ℕ) → i + s < q → Equiv.Perm (Fin q)
  | 0, _ => 1
  | s + 1, h =>
      Equiv.swap ⟨i + s, by omega⟩ ⟨i + s + 1, h⟩ * slideOne q i s (by omega)

private theorem slideOne_apply {q i : ℕ} :
    ∀ (s : ℕ) (h : i + s < q) (p : Fin q),
      (slideOne q i s h p).val =
        if p.val = i then i + s
        else if i < p.val ∧ p.val ≤ i + s then p.val - 1
        else p.val
  | 0, _, p => by
      simp only [slideOne, Equiv.Perm.coe_one, id_eq]
      split_ifs <;> omega
  | s + 1, h, p => by
      have ih := slideOne_apply (q := q) (i := i) s (by omega) p
      rw [slideOne, Equiv.Perm.coe_mul, Function.comp_apply]
      set t := slideOne q i s (by omega) p
      by_cases hp1 : p.val = i
      · have ht : t = ⟨i + s, by omega⟩ := Fin.ext (by rw [ih, ite_eq_left hp1])
        rw [ht, Equiv.swap_apply_left]
        simp only [ite_eq_left hp1]
        omega
      by_cases hp2 : p.val = i + s + 1
      · have ht : t = ⟨i + s + 1, h⟩ := Fin.ext (by
          rw [ih, ite_eq_right hp1, ite_eq_right (by omega), hp2])
        rw [ht, Equiv.swap_apply_right]
        rw [ite_eq_right hp1, ite_eq_left (by omega)]
        simp [hp2]
      · have ht1 : t ≠ ⟨i + s, by omega⟩ := by
          intro hEq
          have hval : t.val = i + s := congrArg Fin.val hEq
          rw [ih, ite_eq_right hp1] at hval
          split_ifs at hval <;> omega
        have ht2 : t ≠ ⟨i + s + 1, h⟩ := by
          intro hEq
          have hval : t.val = i + s + 1 := congrArg Fin.val hEq
          rw [ih, ite_eq_right hp1] at hval
          split_ifs at hval <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2, ih, ite_eq_right hp1, ite_eq_right hp1]
        split_ifs <;> omega

private theorem isGateProduct_sitePermOp_slideOne {q i : ℕ} :
    ∀ (s : ℕ) (h : i + s < q),
      IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) s
        (sitePermOp (α := Fin d) (slideOne q i s h))
  | 0, _ => by
      simpa [slideOne, sitePermOp_one] using
        IsGateProduct.one (Geometry.graph (SimpleGraph.pathGraph q)) (fun _ : Fin q ↦ Fin d) 0
  | s + 1, h => by
      rw [slideOne, ← sitePermOp_mul]
      have hswap := isGateProduct_sitePermOp_swap_of_succ (α := Fin d)
        (p := (⟨i + s, by omega⟩ : Fin q)) (p' := (⟨i + s + 1, h⟩ : Fin q)) rfl
      exact (hswap.mul (isGateProduct_sitePermOp_slideOne s (by omega))).mono (by omega)

/-- The cyclic shift moving `[0, k)` right by `m` steps onto `[m, k + m)` and `[k, k + m)` left
by `k` steps onto `[0, m)`, fixing `[k + m, q)` pointwise. -/
def slideLeftAux (q m : ℕ) : (k : ℕ) → k + m ≤ q → Equiv.Perm (Fin q)
  | 0, _ => 1
  | k + 1, h => slideLeftAux q m k (by omega) * slideOne q k m (by omega)

private theorem slideLeftAux_apply {q m : ℕ} :
    ∀ (k : ℕ) (h : k + m ≤ q) (p : Fin q),
      (slideLeftAux q m k h p).val =
        if p.val < k then p.val + m
        else if p.val < k + m then p.val - k
        else p.val
  | 0, _, p => by
      simp only [slideLeftAux, Equiv.Perm.coe_one, id_eq]
      split_ifs <;> omega
  | k + 1, h, p => by
      rw [slideLeftAux, Equiv.Perm.coe_mul, Function.comp_apply]
      have h1 := slideOne_apply (q := q) (i := k) m (by omega) p
      have h2 := slideLeftAux_apply (q := q) (m := m) k (by omega) (slideOne q k m (by omega) p)
      rw [h2, h1]
      split_ifs <;> omega

private theorem isGateProduct_sitePermOp_slideLeftAux {q m : ℕ} :
    ∀ (k : ℕ) (h : k + m ≤ q),
      IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) (k * m)
        (sitePermOp (α := Fin d) (slideLeftAux q m k h))
  | 0, _ => by
      simpa [slideLeftAux, sitePermOp_one] using
        IsGateProduct.one (Geometry.graph (SimpleGraph.pathGraph q)) (fun _ : Fin q ↦ Fin d) 0
  | k + 1, h => by
      rw [slideLeftAux, ← sitePermOp_mul, Nat.succ_mul]
      exact (isGateProduct_sitePermOp_slideLeftAux k (by omega)).mul
        (isGateProduct_sitePermOp_slideOne m (by omega))

/-- **Adjacent-SWAP routing of the left register.** For every block length `q ≥ 2 r₁`, the cyclic
shift of `[0, q - r₁)` right by `q - 2 r₁` fixing `[q - r₁, q)` pointwise moves the left register
`[0, r₁)` directly onto `[q - 2 r₁, q - r₁)` next to the right register `[q - r₁, q)`.

arXiv:2307.01696, eq. (10) and paragraph "The sequential-RG circuit": SWAP gates bring the two
inputs of a block unitary together on the last `2 r₁` sites without requiring a separate third
buffer of `r₁` sites. -/
def slideLeftRegisterPerm (q r₁ : ℕ) (h : 2 * r₁ ≤ q) : Equiv.Perm (Fin q) :=
  slideLeftAux q (q - 2 * r₁) r₁ (by omega)

/-- Pointwise formula for `slideLeftRegisterPerm`: `[0, r₁)` shifts right by `q - 2 r₁`,
`[r₁, q - r₁)` shifts left by `r₁`, and `[q - r₁, q)` is fixed. -/
theorem slideLeftRegisterPerm_apply (q r₁ : ℕ) (h : 2 * r₁ ≤ q) (p : Fin q) :
    (slideLeftRegisterPerm q r₁ h p).val =
      if p.val < r₁ then (q - 2 * r₁) + p.val
      else if p.val < q - r₁ then p.val - r₁
      else p.val := by
  have hval := slideLeftAux_apply (q := q) (m := q - 2 * r₁) r₁ (by omega) p
  rw [slideLeftRegisterPerm, hval]
  split_ifs <;> omega

/-- **Gate count of the left-register slide.** `slideLeftRegisterPerm` decomposes into
`r₁ * (q - 2 * r₁) ≤ r₁ * q` nearest-neighbour SWAP gates on `pathGraph q`. -/
theorem isGateProduct_sitePermOp_slideLeftRegisterPerm (q r₁ : ℕ) (h : 2 * r₁ ≤ q) :
    IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) (r₁ * (q - 2 * r₁))
      (sitePermOp (α := Fin d) (slideLeftRegisterPerm q r₁ h)) :=
  isGateProduct_sitePermOp_slideLeftAux r₁ (by omega)

/-- Moving the left register next to the right one for every `q ≥ 2 r₁`: reading
`|0 ⋯ 0, l, r⟩` through `slideLeftRegisterPerm` yields `|l, 0 ⋯ 0, r⟩`.

arXiv:2307.01696, eq. (10) and paragraph "The sequential-RG circuit". -/
theorem inputCfg_comp_slideLeftRegisterPerm (hd : 0 < d) {r₁ q : ℕ} (hq : 2 * r₁ ≤ q)
    (dig : Fin D → Cfg d r₁) (l r : Fin D) :
    inputCfg hd q (twoCfg dig l r) ∘ slideLeftRegisterPerm q r₁ hq =
      blockInputCfg hd q dig l r := by
  funext p
  have hτ := slideLeftRegisterPerm_apply q r₁ hq p
  simp only [Function.comp_apply, inputCfg, blockInputCfg, twoCfg]
  set t := slideLeftRegisterPerm q r₁ hq p
  by_cases h1 : p.val < r₁
  · rw [ite_eq_left h1] at hτ
    rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left h1]
    congr 1; ext; simp; omega
  by_cases h2 : p.val < q - r₁
  · rw [ite_eq_right h1, ite_eq_left h2] at hτ
    rw [dite_eq_right (by omega), dite_eq_right h1, dite_eq_right (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h2] at hτ
    rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right h1,
      dite_eq_left (by omega)]
    congr 1; ext; simp; omega

/-! ### Block unitary and isometric extension for `q ≥ 2 r₁` -/

/-- **Block unitary after an input-pair gate at the exact `2 r₁` threshold.** For `D ≥ 1`, an
injective encoding `dig : Fin D → Cfg d r₁` with `r₁ ≥ 1`, and an enumeration `π` of bond pairs,
there is `C` such that for every `q ≥ 2 r₁`, every isometric chain `Q` with `b 0 = 1`, and every
unitary `G` on `ℂ^{D²}`, there is a nearest-neighbour circuit `U` of at most `C q` gates whose
action on `|l, 0 ⋯ 0, r⟩` implements `G` followed by the staircase of `Q`.

arXiv:2307.01696, eq. (10) and paragraph "The sequential-RG circuit" (with its footnote). -/
theorem exists_blockUnitary_of_equiv_mul_of_two_mul (hd : 0 < d) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig) (hD : 0 < D)
    (π : Fin (D * D) ≃ Fin D × Fin D) :
    ∃ C : ℕ, ∀ q, 2 * r₁ ≤ q →
      ∀ (b : Fin (q + 1) → ℕ) (Q : MPSChainTensor (Fin d) (Fin (D * D)) q),
        b 0 = 1 → (∀ p i, IsRowSupportedBelow (b p.castSucc) (Q p i)) →
        (∀ p, IsIsometryOn (b p.succ) (Q p)) →
        ∀ G ∈ unitary (Matrix (Fin (D * D)) (Fin (D * D)) ℂ),
        ∃ (U : Matrix (Cfg d q) (Cfg d q) ℂ) (Z : Cfg d q → Fin (D * D) → ℂ),
          IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) (C * q) U ∧
          (∀ y : Fin (D * D), y.val < b (Fin.last q) → ∀ σ,
            Z σ y = eval Q σ ⟨0, Nat.mul_pos hD hD⟩ y) ∧
          ∀ x σ, U σ (blockInputCfg hd q dig (π x).1 (π x).2) = ∑ y, Z σ y * G y x := by
  classical
  set enc : Fin (D * D) → Cfg d (r₁ + r₁) := fun x => twoCfg dig (π x).1 (π x).2
  have hencinj : Function.Injective enc := fun x x' h => by
    obtain ⟨h1, h2⟩ := twoCfg_injective hdig h
    exact π.injective (Prod.ext h1 h2)
  obtain ⟨K₀, K₁, hK⟩ := exists_staircase hd (r := r₁ + r₁) (by omega) (Nat.mul_pos hD hD) hencinj
  have : NeZero (r₁ + r₁) := ⟨by omega⟩
  obtain ⟨Kg, hKg⟩ : ∃ Kg, ∀ X : Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ,
      X ∈ unitary (Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ) →
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (r₁ + r₁))) Kg X :=
    ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
  refine ⟨K₀ + K₁ + r₁ + Kg, fun q hq b Q hb0 hrow hiso G hG => ?_⟩
  obtain ⟨U, hU, hUQ⟩ := hK q (by omega) b Q hb0 hrow hiso
  obtain ⟨X, hX, hXG⟩ := exists_unitary_apply_encode hencinj hG
  let e : Fin (r₁ + r₁) → Fin q := fun i => ⟨q - (r₁ + r₁) + i.val, by omega⟩
  have he : Function.Injective e := fun i j h => Fin.ext (by simpa [e] using congrArg Fin.val h)
  have hXe : IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) Kg
      (placeAlong (X := fun _ : Fin q ↦ Fin d) ⟨e, he⟩ X) :=
    IsGateProduct.place_pathGraph (X := fun _ : Fin q ↦ Fin d) (windowEquiv ⟨e, he⟩)
      (fun p p' h ↦ by
        simp only [coe_windowEquiv, Function.Embedding.coeFn_mk, e, Fin.val_mk]
        omega)
      (hKg X hX)
  have hτpp := isGateProduct_sitePermOp_slideLeftRegisterPerm (d := d) q r₁ hq
  have hin := inputCfg_comp_slideLeftRegisterPerm hd hq dig
  generalize slideLeftRegisterPerm q r₁ hq = τ at hτpp hin
  refine ⟨U * placeAlong (X := fun _ : Fin q ↦ Fin d) ⟨e, he⟩ X * sitePermOp τ,
    fun σ y => U σ (inputCfg hd q (enc y)), ?_, fun y hy σ => hUQ y hy σ, fun x σ => ?_⟩
  · refine ((hU.mul hXe).mul hτpp).mono ?_
    have h1 : (q - (r₁ + r₁)) * K₁ ≤ q * K₁ := Nat.mul_le_mul_right _ (by omega)
    have h2 : K₀ ≤ q * K₀ := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : r₁ * (q - 2 * r₁) ≤ q * r₁ :=
      (Nat.mul_le_mul_left r₁ (Nat.sub_le q (2 * r₁))).trans (le_of_eq (mul_comm r₁ q))
    have h4 : Kg ≤ q * Kg := Nat.le_mul_of_pos_left _ (by omega)
    calc K₀ + (q - (r₁ + r₁)) * K₁ + Kg + r₁ * (q - 2 * r₁)
        ≤ q * K₀ + q * K₁ + q * Kg + q * r₁ :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h1) h4) h3
      _ = (K₀ + K₁ + r₁ + Kg) * q := by ring
  · have hin := hin (π x).1 (π x).2
    rw [Matrix.mul_apply, Finset.sum_eq_single (inputCfg hd q (enc x))]
    · rw [sitePermOp_apply, ite_eq_left hin.symm, mul_one, mul_placeAlong_apply]
      have hce : inputCfg hd q (enc x) ∘ e = enc x := funext fun i => by
        simp only [Function.comp_apply, inputCfg, e,
          show q - (r₁ + r₁) ≤ q - (r₁ + r₁) + i.val by omega, dite_true]
        congr 1; ext; simp
      have hext : ∀ u, Function.extend e u (inputCfg hd q (enc x)) = inputCfg hd q u :=
        extend_inputCfg hd (show r₁ + r₁ ≤ q by omega) _
      simp only [Function.Embedding.coeFn_mk, hce, hext, hXG, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, one_mul]
    · intro z _ hz
      rw [sitePermOp_apply, ite_eq_right, mul_zero]
      intro h
      apply hz
      funext p
      have := congrFun (h.symm.trans hin.symm) (τ.symm p)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact this
    · simp

/-- **Block unitary implementing an isometric extension at the exact `2 r₁` threshold.** For
`D ≥ 1` and an injective encoding `dig : Fin D → Cfg d r₁` with `r₁ ≥ 1`, there is `C` such that
every chain of `q ≥ 2 r₁` sites admits a unitary `U` of at most `C q` nearest-neighbour gates and
an isometry `W : ℂ^{D²} → ℂ^{d^q}` with `W Π = V` and `U |l, 0 ⋯ 0, r⟩ = W |l, r⟩`. No injectivity
of the blocked tensor is assumed.

arXiv:2307.01696, paragraph "The sequential-RG circuit" (with its footnote) and Supplemental
Material, "Proof of Lemma 1 and extension to non-normal tensors". -/
theorem exists_blockUnitary_isometricExtension_of_two_mul (hd : 0 < d) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig) (hD : 0 < D) :
    ∃ C : ℕ, ∀ q, 2 * r₁ ≤ q → ∀ A : MPSChainTensor (Fin d) (Fin D) q,
      ∃ (U : Matrix (Cfg d q) (Cfg d q) ℂ)
        (W : Matrix (Fin q → Fin d) (Fin (D * D)) ℂ),
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) (C * q) U ∧ W.IsIsometry ∧
        W * polarSupportMatrix (MPSChainTensor.eval A) =
          polarIsoMatrix (MPSChainTensor.eval A) ∧
        ∀ (l r : Fin D) τ, U τ (blockInputCfg hd q dig l r) =
          W τ (finProdFinEquiv (l, r)) := by
  classical
  obtain ⟨C, hC⟩ := exists_blockUnitary_of_equiv_mul_of_two_mul hd hr₁ hdig hD (virtualPairEquiv D)
  refine ⟨C, fun q hq A => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  set B := MPSChainTensor.eval A
  set V := polarIsoMatrix B
  set E := polarSupportMatrix B
  obtain ⟨r, T, hr, hT, hET⟩ := Matrix.exists_unitary_mul_diagonal_of_isHermitian
    (isHermitian_polarSupportMatrix B) (polarSupportMatrix_mul_self B)
  set Λ : Matrix (Fin (D * D)) (Fin (D * D)) ℂ := diagonal fun y => if y.val < r then 1 else 0
  obtain ⟨b, Q, hb0, hbl, -, hrow, -, hiso, hVQ, -⟩ :=
    exists_isometric_chain_polarIsoMatrix_mul_unitary A (Nat.succ_pos n) hr hT hET
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := hC (n + 1) hq b Q hb0 hrow hiso (star T) (Unitary.star_mem hT)
  let W : Matrix (Fin (n + 1) → Fin d) (Fin (D * D)) ℂ := of fun i x =>
    U i (blockInputCfg hd (n + 1) dig (virtualPairEquiv D x).1 (virtualPairEquiv D x).2)
  have hWZ : W = (of fun i y => Z i y) * star T := by
    ext i x
    simp only [W, of_apply, Matrix.mul_apply]
    exact hUZ x i
  refine ⟨U, W, hU, ?_, ?_, fun l r' τ => ?_⟩
  · have hUu := Unitary.star_mul_self_of_mem hU.mem_unitaryGroup
    ext x x'
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hUu
      (blockInputCfg hd (n + 1) dig (virtualPairEquiv D x).1 (virtualPairEquiv D x).2))
      (blockInputCfg hd (n + 1) dig (virtualPairEquiv D x').1 (virtualPairEquiv D x').2)
    rw [Matrix.mul_apply] at h
    simp only [W, conjTranspose_apply, of_apply]
    simp only [star_apply] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun hxx => ?_, fun hxx => by rw [hxx]⟩ rfl rfl
    obtain ⟨h1, h2⟩ := blockInputCfg_injective hd (by omega) hdig hxx
    exact (virtualPairEquiv D).injective (Prod.ext h1 h2)
  · have hTE : star T * E = Λ * star T := by
      have h := congrArg conjTranspose hET
      rwa [conjTranspose_mul, conjTranspose_mul, isHermitian_polarSupportMatrix B,
        diagonal_conjTranspose, ← star_eq_conjTranspose,
        show (star fun y : Fin (D * D) => if y.val < r then (1 : ℂ) else 0) =
          fun y => if y.val < r then 1 else 0 from funext fun y => by
            simp only [Pi.star_apply]; split_ifs <;> simp] at h
    have hZΛ : (of fun i y => Z i y) * Λ = V * T := by
      have hVTΛ : V * T * Λ = V * T := by
        rw [Matrix.mul_assoc, ← hET, ← Matrix.mul_assoc, polarIsoMatrix_mul_polarSupportMatrix]
      rw [← hVTΛ]
      ext i y
      rw [mul_diagonal, mul_diagonal, of_apply]
      split_ifs with hy
      · rw [hZ y (by rw [hbl]; exact hy), ← hVQ i y hy]
      · simp
    rw [hWZ, Matrix.mul_assoc, hTE, ← Matrix.mul_assoc, hZΛ, Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hT, Matrix.mul_one]
  · simp only [W, of_apply, virtualPairEquiv, Equiv.symm_apply_apply]

/-! ### Bond-dimension-one product-state isometric extensions -/

/-- A chain of `1 × 1` matrices evaluates to the scalar product of its site entries. -/
private theorem eval_bondDim_one {q : ℕ} (A : MPSChainTensor (Fin d) (Fin 1) q)
    (s : Fin q → Fin d) :
    eval A s 0 0 = ∏ j : Fin q, A j (s j) 0 0 := by
  induction q with
  | zero =>
      simp [eval, Kraus.Chain.eval]
  | succ q ih =>
      rw [MPSChainTensor.eval_succ', Matrix.mul_apply, Fin.sum_univ_one, ih, Fin.prod_univ_castSucc]

/-- For bond dimension `D = 1` and `d ≥ 1`, every block admits an isometric extension of its polar
partial isometry whose single column is a scalar multiple of a product vector across the block. -/
private theorem exists_product_isometricExtension_of_bondDim_one (hd : 0 < d) {q : ℕ}
    (A : MPSChainTensor (Fin d) (Fin 1) q) :
    ∃ (W : Matrix (Fin q → Fin d) (Fin (1 * 1)) ℂ) (c : ℂ) (f : Fin q → Fin d → ℂ),
      W.IsIsometry ∧
      W * polarSupportMatrix (eval A) = polarIsoMatrix (eval A) ∧
      ∀ s, W s 0 = c * ∏ j : Fin q, f j (s j) := by
  classical
  have h1 : ∀ x : Fin (1 * 1), x = 0 := fun x => Fin.ext (by omega)
  set B := eval A
  set E := polarSupportMatrix B with hEdef
  have hEE : E 0 0 * E 0 0 = E 0 0 := by
    have h := congrFun (congrFun (polarSupportMatrix_mul_self B) 0) 0
    rw [← hEdef, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (1 * 1))] at h
    · exact h
    · intro j _ hj; exact absurd (h1 j) hj
    · simp
  have h01 : E 0 0 = 0 ∨ E 0 0 = 1 := by
    have hfac : E 0 0 * (E 0 0 - 1) = 0 := by linear_combination hEE
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h01 with hE0 | hE1
  · have hEzero : E = 0 := by
      ext i j
      rw [h1 i, h1 j]
      exact hE0
    let W : Matrix (Fin q → Fin d) (Fin (1 * 1)) ℂ :=
      Matrix.of fun s _ => ∏ j : Fin q, (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℂ) : Fin d → ℂ) (s j)
    refine ⟨W, 1, fun _ => Pi.single ⟨0, hd⟩ 1, ?_, ?_, fun s => by simp [W]⟩
    · ext i j
      rw [h1 i, h1 j, Matrix.mul_apply, Matrix.one_apply_eq]
      simp only [W, conjTranspose_apply, of_apply, prod_single_zero_apply hd]
      simp [Finset.sum_ite_eq']
    · rw [hEzero, Matrix.mul_zero, ← polarIsoMatrix_mul_polarSupportMatrix B, ← hEdef,
        hEzero, Matrix.mul_zero]
  · have hEone : E = 1 := by
      ext i j
      rw [h1 i, h1 j, Matrix.one_apply_eq]
      exact hE1
    set M := physicalMatrix B
    have hMsupp : Matrix.polarSupport M (0, 0) (0, 0) = 1 := by
      have hv : virtualPairEquiv 1 (0 : Fin (1 * 1)) = (0, 0) := Subsingleton.elim _ _
      simpa [hEdef, polarSupportMatrix, M, hv] using hE1
    have hmem : (fun _ : Fin 1 × Fin 1 => (1 : ℂ)) ∈
        LinearMap.range (Matrix.polarPos M).mulVecLin := by
      rw [← Matrix.range_polarSupport M]
      refine ⟨fun _ => 1, funext fun p => ?_⟩
      rw [Subsingleton.elim p (0, 0)]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hMsupp]
    obtain ⟨x, hx⟩ := hmem
    have hpx : Matrix.polarPos M (0, 0) (0, 0) * x (0, 0) = 1 := by
      have h0 := congrFun hx (0, 0)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] using h0
    refine ⟨polarIsoMatrix B, x (0, 0), fun j a => A j a 0 0, ?_, ?_, fun s => ?_⟩
    · rw [IsIsometry, conjTranspose_polarIsoMatrix_mul_polarIsoMatrix, ← hEdef, hEone]
    · rw [hEone, Matrix.mul_one]
    · have hvp : Matrix.polarIso M s (0, 0) * Matrix.polarPos M (0, 0) (0, 0) = eval A s 0 0 := by
        have h := congrFun (congrFun (Matrix.polarIso_mul_polarPos M) s) (0, 0)
        simpa [B, M, physicalMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
          using h
      have hv : virtualPairEquiv 1 (0 : Fin (1 * 1)) = (0, 0) := Subsingleton.elim _ _
      have hiso : polarIsoMatrix B s 0 = Matrix.polarIso M s (0, 0) := by
        simp [polarIsoMatrix, M, hv]
      calc polarIsoMatrix B s 0
          = Matrix.polarIso M s (0, 0) * (Matrix.polarPos M (0, 0) (0, 0) * x (0, 0)) := by
            rw [hiso, hpx, mul_one]
        _ = (Matrix.polarIso M s (0, 0) * Matrix.polarPos M (0, 0) (0, 0)) * x (0, 0) := by
            ring
        _ = x (0, 0) * ∏ j : Fin q, A j (s j) 0 0 := by
            rw [hvp, eval_bondDim_one A s, mul_comm]

/-- **Depth-0 product-state isometric extensions for `D = 1`.** For every physical dimension
`d ≥ 1` and every partition of a positive ring into blocks of arbitrary lengths, a bond-dimension-1
chain admits isometric extensions `W_k` with `W_k Π_k = V_k` such that `(⊗_k W_k) |Ω⟩` is a
product vector prepared in depth `0`.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS": bond dimension `D = 1`
yields `2 ⌈log_d 1⌉ = 0` and requires no entangling gates. -/
theorem exists_isPreparedInDepth_blockMatVector_of_bondDim_one (hd : 0 < d)
    {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
    (A : MPSChainTensor (Fin d) (Fin 1) N) (ω : Fin M → Fin 1 × Fin 1 → ℂ) :
    ∃ W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (1 * 1)) ℂ,
      (∀ k, (W k).IsIsometry) ∧
      (∀ k, W k * polarSupportMatrix (chainBlockTensor A hN k) =
        polarIsoMatrix (chainBlockTensor A hN k)) ∧
      IsPreparedInDepth (Geometry.ring N) 0
        fun s => blockMatVector W hN (pairFamilyVector ω) s := by
  classical
  choose W c f hWi hWE hWf using fun k =>
    exists_product_isometricExtension_of_bondDim_one hd (fun j => A (blockSite hN k j))
  refine ⟨W, hWi, hWE, 1, IsUnitaryCircuit.one _ _ 0, ?_⟩
  let e := blockSigmaEquiv hN
  let α : ℂ := (∏ k, c k) * pairFamilyVector ω (fun _ => 0)
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let v : Fin N → Fin d → ℂ := fun i a =>
    (if i = i₀ then α else 1) * f (e.symm i).1 (e.symm i).2 a
  refine ⟨v, funext fun s => ?_⟩
  rw [Matrix.one_mulVec, blockMatVector_apply]
  have hsum :
      ∑ τ : Cfg (1 * 1) M,
          (∏ k, W k (blockCfgEquiv d hN s k) (τ k)) * pairFamilyVector ω τ =
        (∏ k, W k (blockCfgEquiv d hN s k) 0) * pairFamilyVector ω (fun _ => 0) := by
    rw [Finset.sum_eq_single (fun _ => (0 : Fin (1 * 1)))]
    · intro τ _ hτ
      exact absurd (funext fun k => Fin.ext (by omega)) hτ
    · simp
  rw [hsum]
  have hprod :
      ∏ i : Fin N, v i (s i) =
        α * ∏ k : Fin M, ∏ j : Fin (ℓ k), f k j (s (blockSite hN k j)) := by
    calc ∏ i : Fin N, v i (s i)
        = (∏ i : Fin N, if i = i₀ then α else 1) *
            ∏ i : Fin N, f (e.symm i).1 (e.symm i).2 (s i) := by
          simp only [v, Finset.prod_mul_distrib]
      _ = α * ∏ p : Σ k, Fin (ℓ k), f p.1 p.2 (s (blockSite hN p.1 p.2)) := by
          rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => α), ite_eq_left (Finset.mem_univ i₀)]
          congr 1
          rw [← e.prod_comp (fun i => f (e.symm i).1 (e.symm i).2 (s i))]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [e.symm_apply_apply]
          rfl
      _ = α * ∏ k : Fin M, ∏ j : Fin (ℓ k), f k j (s (blockSite hN k j)) := by
          rw [Fintype.prod_sigma]
  rw [hprod]
  have hWprod :
      ∏ k : Fin M, W k (blockCfgEquiv d hN s k) 0 =
        (∏ k : Fin M, c k) * ∏ k : Fin M, ∏ j : Fin (ℓ k), f k j (s (blockSite hN k j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simpa [blockCfgEquiv_apply] using hWf k (s ∘ blockSite hN k)
  rw [hWprod]
  dsimp only [α]
  ring

/-! ### Optimal block-length preparation at `2 ⌈log_d D⌉` -/

/-- **Single-ring preparation with isometric extensions at the optimal threshold `2 ⌈log_d D⌉`.**
For `d ≥ 2` and any bond dimension `D`, there is `C` depending only on `d` and `D` such that
cutting a positive ring into blocks of lengths `2 ⌈log_d D⌉ ≤ ℓ k ≤ L` yields isometric extensions
`W_k` with `W_k Π_k = V_k` preparing `(⊗_k W_k) |Ω⟩` in depth at most `C L`. No injectivity of the
blocked tensors and no auxiliary `D² ≤ d^{3 D}` condition are assumed.

arXiv:2307.01696, eq. (10), paragraphs "Preparing the approximate state", "The sequential-RG
circuit" (with its footnote), and "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_blockMatVector_of_two_clog (d D : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
      (A : MPSChainTensor (Fin d) (Fin D) N) (ω : Fin M → Fin D × Fin D → ℂ),
      (∀ k, ∑ p, star (ω k p) * ω k p = 1) → ∀ L : ℕ,
        (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        ∃ W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
          (∀ k, (W k).IsIsometry) ∧
          (∀ k, W k * polarSupportMatrix (chainBlockTensor A hN k) =
            polarIsoMatrix (chainBlockTensor A hN k)) ∧
          IsPreparedInDepth (Geometry.ring N) (C * L)
            fun s => blockMatVector W hN (pairFamilyVector ω) s := by
  classical
  have hd0 : 0 < d := by omega
  rcases D with _ | _ | D'
  · refine ⟨0, fun {M} _ ℓ N _ hN A ω hω L _ _ =>
      absurd (hω ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩) ?_⟩
    simp
  · refine ⟨0, fun {M} _ ℓ N _ hN A ω _ L _ _ => ?_⟩
    rw [zero_mul]
    exact exists_isPreparedInDepth_blockMatVector_of_bondDim_one hd0 ℓ hN A ω
  · set D := D' + 2
    set r₁ := Nat.clog d D
    have hr₁ : 1 ≤ r₁ := Nat.clog_pos (by omega) (by omega)
    have hDd : D ≤ d ^ r₁ := Nat.le_pow_clog (by omega) D
    obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg d r₁) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hDd)
    have hdig : Function.Injective dig := dig.injective
    obtain ⟨Cb, hCb⟩ :=
      exists_blockUnitary_isometricExtension_of_two_mul hd0 hr₁ hdig (by omega : 0 < D)
    have : NeZero (r₁ + r₁) := ⟨by omega⟩
    obtain ⟨Kw, hKw⟩ : ∃ Kw, ∀ X : Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ,
        X ∈ unitary (Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ) →
          IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (r₁ + r₁))) Kw X :=
      ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
    refine ⟨Cb + Kw, fun {M} _ ℓ N _ hN A ω hω L hℓ hL => ?_⟩
    choose Wp hWu hWp using fun k => exists_pairUnitary hd0 hdig (ω k) (hω k)
    have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k => by have := hℓ k; omega
    choose U X hUpp hX hXE hUX using fun k => hCb (ℓ k) (hℓ k) fun j => A (blockSite hN k j)
    have hL1 : 1 ≤ L := by
      have := hℓ ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      have := hL ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      omega
    refine ⟨X, hX, hXE, blockLayerOp hN U * pairLayerOp hN hr Wp, ?_,
      fun _ => Pi.single ⟨0, hd0⟩ 1, funext fun s => ?_⟩
    · have hc := (isUnitaryCircuitOn_blockLayerOp hN fun k =>
            (hUpp k).mono (Nat.mul_le_mul_left Cb (hL k))).mul
          (isUnitaryCircuitOn_pairLayerOp hN hr fun k => hKw (Wp k) (hWu k))
      refine (hc.mono ?_).isUnitaryCircuit
      have : Kw ≤ Kw * L := Nat.le_mul_of_pos_right _ hL1
      linarith
    · exact blockMatVector_pairFamilyVector_eq_mulVec hd0 hN hr hdig X ω
        (fun c _ k τ => hUX k _ _ τ) hWp s

open VaryingBondChain in
/-- **Inhomogeneous preparation with exact error at the optimal threshold `2 ⌈log_d D⌉`.** For
`d ≥ 2` and any bond bound `D`, there is `C` depending only on `d` and `D` such that on any ring
cut into blocks of lengths `2 ⌈log_d D⌉ ≤ ℓ k ≤ L`, any chain with bond dimensions at most `D`
and unit pairs `ω^k` admits isometric extensions `W_k` with `W_k Π_k = V_k` such that
`|ψ⟩ = (⊗_k W_k) |Ω⟩` is a unit vector prepared in depth at most `C L` with exact error
`ε(ψ, φ_N) = ε(Ω, φ_pos)`.

arXiv:2307.01696, eq. (10) and paragraph "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_inhomogeneous_isometricExtension_of_two_clog (d D : ℕ)
    (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
      (A : VaryingBondChain d D N)
      (ω : ∀ k, Fin (rightBond A ℓ k) × Fin (rightBond A ℓ k) → ℂ),
      (∀ k, ∑ p, star (ω k p) * ω k p = 1) → ∀ L : ℕ,
        (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        ∃ W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
          (∀ k, (W k).IsIsometry) ∧
          (∀ k, W k * polarSupportMatrix (chainBlockTensor (zeroPad A) hN k) =
            polarIsoMatrix (chainBlockTensor (zeroPad A) hN k)) ∧
          ‖blockMatVector W hN (pairFamilyVector (padPairs A ℓ ω))‖ = 1 ∧
          IsPreparedInDepth (Geometry.ring N) (C * L)
            (fun s => blockMatVector W hN (pairFamilyVector (padPairs A ℓ ω)) s) ∧
          1 - ‖⟪blockMatVector W hN (pairFamilyVector (padPairs A ℓ ω)),
              (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ =
            1 - ‖⟪pairFamilyVector (padPairs A ℓ ω),
              (‖chainPosState (zeroPad A) hN‖ : ℂ)⁻¹ • chainPosState (zeroPad A) hN⟫_ℂ‖ := by
  obtain ⟨C, hC⟩ := exists_isPreparedInDepth_blockMatVector_of_two_clog d D hd
  refine ⟨C, fun {M} _ ℓ N _ hN A ω hω L hℓ hL => ?_⟩
  obtain ⟨W, hWi, hW, hprep⟩ := hC ℓ hN (zeroPad A) (padPairs A ℓ ω)
    (sum_star_padPairs_mul_self A ℓ hω) L hℓ hL
  refine ⟨W, hWi, hW, ?_, hprep, ?_⟩
  · rw [norm_blockMatVector hN hWi, norm_pairFamilyVector (sum_star_padPairs_mul_self A ℓ hω)]
  · rw [state_eq_chainState, inner_blockMatVector_chainState_normalize hN hWi hW]

open VaryingBondChain in
/-- From pair approximability with error `δ`, the normalized state of the chain has unit norm and
zero self-error at most `δ`. -/
private theorem normalizedState_of_isPairApproximable {M N : ℕ} [NeZero N] {ℓ : Fin M → ℕ}
    {hN : ∑ k, ℓ k = N} {A : VaryingBondChain d D N} {δ : ℝ} (hA : IsPairApproximable A hN δ) :
    ‖(‖state A‖ : ℂ)⁻¹ • state A‖ = 1 ∧
      1 - ‖⟪(‖state A‖ : ℂ)⁻¹ • state A, (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ ≤ δ := by
  obtain ⟨hne, ω, hω, hδ⟩ := hA
  have hn : ‖state A‖ ≠ 0 := by
    rw [state_eq_chainState, norm_chainState_eq _ hN]
    exact norm_ne_zero_iff.mpr hne
  have hunit : ‖(‖state A‖ : ℂ)⁻¹ • state A‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn]
  refine ⟨hunit, ?_⟩
  have hu : ‖(‖chainPosState (zeroPad A) hN‖ : ℂ)⁻¹ • chainPosState (zeroPad A) hN‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hle := norm_inner_le_norm (𝕜 := ℂ) (pairFamilyVector (padPairs A ℓ ω))
    ((‖chainPosState (zeroPad A) hN‖ : ℂ)⁻¹ • chainPosState (zeroPad A) hN)
  rw [hu, norm_pairFamilyVector (sum_star_padPairs_mul_self A ℓ hω), mul_one] at hle
  rw [inner_self_eq_norm_sq_to_K, hunit]
  norm_num
  linarith

open VaryingBondChain in
/-- **Single-ring preparation under pair approximation at the optimal threshold `2 ⌈log_d D⌉`.**
For every physical dimension `d` and bond bound `D`, there is `C` depending only on `d` and `D`
such that on any positive ring cut into blocks of lengths `2 ⌈log_d D⌉ ≤ ℓ k ≤ L`, pair
approximability with error `δ` gives a unit state prepared in depth at most `C L` with error at
most `δ`. Handles `d ≤ 1` (depth `0`), `D = 1` (product state, depth `0`), and `d, D ≥ 2`
(optimal register width `⌈log_d D⌉`) uniformly.

arXiv:2307.01696, eq. (10) and paragraph "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_of_isPairApproximable_of_two_clog (d D : ℕ) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
      (A : VaryingBondChain d D N) (L : ℕ) (δ : ℝ),
        (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) → IsPairApproximable A hN δ →
          ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
            IsPreparedInDepth (Geometry.ring N) (C * L) (fun s => ψ s) ∧
            1 - ‖⟪ψ, (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ ≤ δ := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · refine ⟨0, fun ℓ N _ hN A L δ _ _ hA => ?_⟩
    obtain ⟨hunit, herr⟩ := normalizedState_of_isPairApproximable hA
    exact ⟨(‖state A‖ : ℂ)⁻¹ • state A, hunit,
      by rw [zero_mul]; exact isPreparedInDepth_zero_of_le_one (by omega) _, herr⟩
  · obtain ⟨C, hC⟩ := exists_isPreparedInDepth_inhomogeneous_isometricExtension_of_two_clog d D hd2
    refine ⟨C, fun ℓ N _ hN A L δ hℓ hL ⟨_, ω, hω, hδ⟩ => ?_⟩
    obtain ⟨W, -, -, hn, hprep, herr⟩ := hC ℓ hN A ω hω L hℓ hL
    exact ⟨_, hn, hprep, herr ▸ hδ⟩

/-! ### All-length and sequence preparation without lower-growth hypotheses -/

open VaryingBondChain in
/-- **All positive ring lengths at the optimal threshold `2 ⌈log_d D⌉`.** For every `d` and `D`,
there is `C` depending only on `d` and `D` such that on every positive ring of `N` sites cut into
blocks of lengths at most `L`—with every block having length at least `2 ⌈log_d D⌉` whenever
`N ≥ 2 ⌈log_d D⌉`—pair approximability with error `δ` gives a unit state prepared in depth
`T ≤ C L` with error at most `δ`. On the finitely many rings `N < 2 ⌈log_d D⌉`, the normalized
target state is prepared exactly.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS"; eliminates the `3 D`
threshold and the positive logarithmic lower-growth hypothesis recorded in
`docs/paper-gaps/mswc24_inhomogeneous_scope.tex`. -/
theorem exists_isPreparedInDepth_inhomogeneous_of_two_clog (d D : ℕ) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : VaryingBondChain d D N) (L : ℕ) (δ : ℝ),
      (2 * Nat.clog d D ≤ N → ∀ k, 2 * Nat.clog d D ≤ ℓ k) →
      (∀ k, ℓ k ≤ L) → IsPairApproximable A hN δ →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ T ≤ C * L ∧
        IsPreparedInDepth (Geometry.ring N) T (fun s => ψ s) ∧
        1 - ‖⟪ψ, (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ ≤ δ ∧
        (N < 2 * Nat.clog d D → ψ = (‖state A‖ : ℂ)⁻¹ • state A) := by
  classical
  obtain ⟨Cb, hCb⟩ := exists_isPreparedInDepth_of_isPairApproximable_of_two_clog d D
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Cb, fun ℓ N _ hN A L δ hlower hL hA => ?_⟩
    have hclog : Nat.clog 0 D = 0 := Nat.clog_of_left_le_one (by omega) D
    obtain ⟨ψ, hψ, hprep, herr⟩ := hCb ℓ hN A L δ (hlower (by omega)) hL hA
    exact ⟨ψ, Cb * L, hψ, le_rfl, hprep, herr, fun h => by omega⟩
  · obtain ⟨K, hK⟩ := exists_isPreparedInDepth_of_norm_eq_one hd (2 * Nat.clog d D)
    refine ⟨max Cb K, fun ℓ N _ hN A L δ hlower hL hA => ?_⟩
    have hLpos : 0 < L := by
      by_contra h
      have hzero : ∀ k, ℓ k = 0 := fun k => Nat.eq_zero_of_le_zero (by have := hL k; omega)
      simp only [hzero, Finset.sum_const_zero] at hN
      exact NeZero.ne N hN.symm
    by_cases hshort : N < 2 * Nat.clog d D
    · obtain ⟨hunit, herr⟩ := normalizedState_of_isPairApproximable hA
      by_cases hN1 : N = 1
      · subst hN1
        refine ⟨_, 0, hunit, Nat.zero_le _, ?_, herr, fun _ => rfl⟩
        exact isPreparedInDepth_zero_one_site (d := d)
          (fun s => ((‖state A‖ : ℂ)⁻¹ • state A) s)
      · refine ⟨_, K, hunit, ?_, hK N (by have := NeZero.ne N; omega) hshort.le _ hunit,
          herr, fun _ => rfl⟩
        exact (le_max_right Cb K).trans (Nat.le_mul_of_pos_right _ hLpos)
    · obtain ⟨ψ, hψ, hprep, herr⟩ := hCb ℓ hN A L δ (hlower (by omega)) hL hA
      exact ⟨ψ, Cb * L, hψ, Nat.mul_le_mul_right L (le_max_left Cb K), hprep, herr,
        fun h => (hshort h).elim⟩

open VaryingBondChain in
/-- **Qualitative approximation suffices for logarithmic depth.** For every physical dimension
`d` and bond bound `D`, let `A n` be inhomogeneous chains on `N = n + 1` sites cut into blocks of
lengths `ℓ n k ≤ L n` with `L n = O(log N)`, eventually at least `2 ⌈log_d D⌉`. If the
positive-part states are approximable by unit pairs with error `δ n → 0`, then there are unit
states `ψ n` prepared on the ring in depths `T n ≤ C L n = O(log N)` with error at most `δ n`.
Rings with `N < 2 ⌈log_d D⌉` are prepared exactly, and so are the finitely many other rings with
shorter blocks. Blocks of logarithmic length `c log N ≤ ℓ n k`, `c > 0`, satisfy the lower bound.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS"; see
`docs/paper-gaps/mswc24_inhomogeneous_scope.tex`. -/
theorem exists_isPreparedInDepth_inhomogeneous_sequence_le_log_of_two_clog (d D : ℕ)
    (M L : ℕ → ℕ) [∀ n, NeZero (M n)]
    (ℓ : ∀ n, Fin (M n) → ℕ) (hN : ∀ n, ∑ k, ℓ n k = n + 1)
    (A : ∀ n, VaryingBondChain d D (n + 1)) (δ : ℕ → ℝ)
    (hlower : ∀ᶠ n in Filter.atTop, ∀ k, 2 * Nat.clog d D ≤ ℓ n k)
    (hupper : ∀ n k, ℓ n k ≤ L n)
    (happrox : ∀ n, IsPairApproximable (A n) (hN n) (δ n))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hL : Asymptotics.IsBigO Filter.atTop (fun n => (L n : ℝ))
      (fun n => Real.log (n + 1 : ℕ))) :
    ∃ (C : ℕ) (ψ : ∀ n, MPVSpace (Fin d) (n + 1)) (T : ℕ → ℕ),
      (∀ n, ‖ψ n‖ = 1 ∧ T n ≤ C * L n ∧
        IsPreparedInDepth (Geometry.ring (n + 1)) (T n) (fun s => ψ n s) ∧
        1 - ‖⟪ψ n, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖ ≤ δ n ∧
        (n + 1 < 2 * Nat.clog d D → ψ n = (‖state (A n)‖ : ℂ)⁻¹ • state (A n))) ∧
      Filter.Tendsto
        (fun n => 1 - ‖⟪ψ n, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖)
        Filter.atTop (nhds 0) ∧
      Asymptotics.IsBigO Filter.atTop (fun n => (T n : ℝ))
        (fun n => Real.log (n + 1 : ℕ)) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_isPreparedInDepth_inhomogeneous_of_two_clog d D
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hlower
  have hring : ∀ n, ∃ (ψ : MPVSpace (Fin d) (n + 1)) (T : ℕ), ‖ψ‖ = 1 ∧
      (n₀ ≤ n → T ≤ C₀ * L n) ∧
      IsPreparedInDepth (Geometry.ring (n + 1)) T (fun s => ψ s) ∧
      1 - ‖⟪ψ, (‖state (A n)‖ : ℂ)⁻¹ • state (A n)⟫_ℂ‖ ≤ δ n ∧
      (n + 1 < 2 * Nat.clog d D → ψ = (‖state (A n)‖ : ℂ)⁻¹ • state (A n)) := by
    intro n
    by_cases h : 2 * Nat.clog d D ≤ n + 1 → ∀ k, 2 * Nat.clog d D ≤ ℓ n k
    · obtain ⟨ψ, T, hψ, hT, hprep, herr, hexact⟩ :=
        hC₀ (ℓ n) (hN n) (A n) (L n) (δ n) h (hupper n) (happrox n)
      exact ⟨ψ, T, hψ, fun _ => hT, hprep, herr, hexact⟩
    · obtain ⟨hu, hself⟩ := normalizedState_of_isPairApproximable (happrox n)
      obtain ⟨T, hprep⟩ : ∃ T, IsPreparedInDepth (Geometry.ring (n + 1)) T
          (fun s => ((‖state (A n)‖ : ℂ)⁻¹ • state (A n)) s) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact ⟨0, isPreparedInDepth_zero_of_le_one (by omega) _⟩
        · obtain ⟨_, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D hd
          have hne : state (A n) ≠ 0 := fun h0 => by simp [h0] at hu
          rw [state_eq_chainState] at hne ⊢
          obtain ⟨T, _, hT⟩ := hCe (n + 1) _ hne
          exact ⟨T, hT⟩
      exact ⟨_, T, hu, fun hn => (h fun _ => hn₀ n hn).elim, hprep, hself, fun _ => rfl⟩
  choose ψ T hψ using hring
  -- Finitely many rings are exceptional, and every block length bound is positive.
  let C := C₀ + ∑ n ∈ Finset.range n₀, T n
  have hT : ∀ n, T n ≤ C * L n := by
    intro n
    have hL1 : 1 ≤ L n := by
      by_contra h
      have hzero : ∀ k, ℓ n k = 0 := fun k => by have := hupper n k; omega
      have := hN n
      simp [hzero] at this
    rcases le_or_gt n₀ n with hn | hn
    · exact ((hψ n).2.1 hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · exact ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)).trans
        (Nat.le_add_left _ C₀)).trans (Nat.le_mul_of_pos_right _ hL1)
  have hdepth : Asymptotics.IsBigO Filter.atTop (fun n => (T n : ℝ))
      (fun n => (L n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n => ?_)
    simp only [Real.norm_natCast]
    exact_mod_cast hT n
  refine ⟨C, ψ, T, fun n => ⟨(hψ n).1, hT n, (hψ n).2.2⟩, ?_, hdepth.trans hL⟩
  refine squeeze_zero (fun n => ?_) (fun n => (hψ n).2.2.2.1) hδ
  have hu := (normalizedState_of_isPairApproximable (happrox n)).1
  have hle := norm_inner_le_norm (𝕜 := ℂ) (ψ n) ((‖state (A n)‖ : ℂ)⁻¹ • state (A n))
  rw [(hψ n).1, hu, mul_one] at hle
  exact sub_nonneg.mpr hle

end MPSPreparation
