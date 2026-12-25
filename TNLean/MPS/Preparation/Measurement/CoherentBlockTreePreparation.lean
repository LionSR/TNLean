/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.Measurement
public import TNLean.MPS.Preparation.Measurement.SupportedBlockApproximation
public import QICLean.Circuit.Geometry.Ring
import TNLean.MPS.Preparation.Circuit.GHZSeedCircuit
import TNLean.MPS.Preparation.Circuit.SparseWindowGHZ
import TNLean.MPS.Preparation.Circuit.UnequalRegisterTreeState
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import QICLean.Circuit.Compile.ChainUniversality

/-!
# Coherent block-state preparation by supported trees

The sparse GHZ seed, the simultaneous pair isometry, and the supported polar trees combine
in depth proportional to the tree height. Pair-product support is required only at the actual
ring size. The physical bond encodings end in a zero site, so their full block configurations
agree with the even-cutoff tree-root windows also when a block length is odd. The state
`(⊗ₖ V_k) ⊗ₖ |ω⟩` of one pair `ω`
(`MPSPreparation.exists_isMeasurementConversion_blockIsometryState`) is the case of one label and
full support.

## References

* arXiv:2307.01696, eqs. (11), (16), and "Long-range MPS using measurements".

## Double-logarithmic compilation of supported block approximations

An exponentially accurate coherent block approximation, together with eventual support
injectivity, yields measurement-assisted preparation in double-logarithmic depth at every
admissible length. The exact whole-ring branch uses a supported pair only at `M = 1`.
Small rings below the fixed support scale use bounded exact synthesis.

### References

* arXiv:2307.01696, "Tree-RG circuit with measurements", "Long-range MPS using measurements",
  and Supplemental Material, proof of Theorem 1.
-/

@[expose] public section

section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators

namespace MPSPreparation

/-- A pair layer on the encoded GHZ seed leaves the interiors of the physical blocks at zero. -/
private theorem isZeroOn_pairLayerOp_windowGHZState {d D b M N s : ℕ}
    [NeZero d] [NeZero M] {ℓ : Fin M → ℕ} (hN : ∑ k, ℓ k = N)
    (hr : ∀ k, s + s ≤ ℓ k) {dig : Fin D → Cfg d s} (hdig : Function.Injective dig)
    {dig₀ : Fin b → Cfg d s} (hdig₀ : Function.Injective dig₀)
    (ω : Fin b → Fin D × Fin D → ℂ)
    (hω : ∀ j, ∑ p, star (ω j p) * ω j p = 1)
    {W : Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ}
    (hW : ∀ u j, W u (windowInput (dig₀ j)) =
      Function.extend (fun p : Fin D × Fin D => twoCfg dig p.1 p.2) (ω j) 0 u)
    (α : Fin b → ℂ) :
    IsZeroOn {x | ∃ k y, s ≤ y.val ∧ y.val + s < ℓ k ∧ x = blockSite hN k y}
      (pairLayerOp hN hr (fun _ => W) *ᵥ
        windowGHZState hN hr (Function.extend dig₀ α 0)) := by
  classical
  have hseed : windowGHZState hN hr (Function.extend dig₀ α 0) =
      ∑ j, α j • Pi.single (registerCfg hN hr (dig₀ j)) 1 := by
    ext x
    rw [windowGHZState_extend hN hr hdig₀]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  change pairLayerOp hN hr (fun _ => W) *ᵥ _ ∈ zeroOnSubmodule _
  rw [hseed, Matrix.mulVec_sum]
  apply Submodule.sum_mem
  intro j _
  rw [Matrix.mulVec_smul]
  apply Submodule.smul_mem
  obtain ⟨W₀, -, hW₀⟩ := exists_pairUnitary (NeZero.pos d) hdig (ω j) (hω j)
  rw [pairLayerOp_mulVec_registerCfg_eq hN hr dig (dig₀ j) (fun _ => ω j)
    (fun _ u => hW u j) (fun _ => hW₀)]
  exact isZeroOn_pairLayerOp_mulVec_productVector hN hr (fun _ => W₀)

/-- A coherent family of supported block states is prepared in depth `C(h+1)`.
The support condition concerns the actual number of blocks `M`, which permits the arbitrary
supported one-block pair needed for whole-ring exact preparation. -/
theorem exists_isMeasurementConversion_sum_blockIsometryState
    (d s c : ℕ) [NeZero d] (hs : 2 ≤ s) :
    ∃ C : ℕ, ∀ {D b χ : ℕ} (A : MPSTensor d D) (S : Finset (Fin D × Fin D))
      (e : Fin χ ↪ Fin (D * D)), Set.range (virtualPairEquiv D ∘ e) = (S : Set _) →
      (∀ m, s ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _)) →
      ∀ (dig : Fin D → Cfg d s), Function.Injective dig →
      (∀ l, dig l ⟨s - 1, by omega⟩ = 0) →
      ∀ (dig₀ : Fin b → Cfg d s), Function.Injective dig₀ →
      ∀ (enc : Fin χ → Cfg d s), Function.Injective enc →
      ∀ (h : ℕ) {M N : ℕ} [NeZero M] [NeZero N]
        (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N),
        (∀ k, 2 ^ (h + 2) * s ≤ ℓ k) → (∀ k, ℓ k ≤ 2 ^ (h + 1) * c) →
        ∀ (ω : Fin b → Fin D × Fin D → ℂ),
        (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
        (∀ j (x : Fin M → Fin D × Fin D), pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S) →
        ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
        ∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) (C * (h + 1))
          (fun σ ↦ ∏ i, v i (σ i)) (fun x => ∑ j, α j * blockIsometryState A (ω j) hN x) := by
  classical
  have : NeZero s := ⟨by omega⟩
  obtain ⟨CG, hCG⟩ := exists_isMeasurementConversion_windowGHZState (d := d) hs
  have : NeZero (s + s) := ⟨by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ X : Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ,
      X ∈ unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) →
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (s + s))) K X :=
    ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
  obtain ⟨CT, hCT⟩ := exists_rounds_blockLayerOp_supportedPolarTree d s (c + 3)
  refine ⟨CG + K + CT, fun {D b χ} A S e he hinj dig hdig hdig0 dig₀ hdig₀
    enc henc h {M N} _ _ ℓ hN hℓ₁ hℓ₂ ω hω hωS α hα => ?_⟩
  have hT : ∀ k, IsTreeLayout h s (ℓ k) (balancedWidths (2 ^ (h + 1)) (ℓ k)) :=
    fun k => isTreeLayout_balancedWidths (hℓ₁ k)
  have hℓ : ∀ k, 3 * s ≤ ℓ k := by
    intro k
    have hk := hℓ₁ k
    have hpow : 4 ≤ 2 ^ (h + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right two_pos (by omega)
    nlinarith only [hk, hpow]
  have hr : ∀ k, s + s ≤ ℓ k := fun k => by have := hℓ k; omega
  set ι₀ : ∀ k, Fin χ → Cfg d (s + s) := fun k x =>
    blockInputCfg (NeZero.pos d) (ℓ k) dig (virtualPairEquiv D (e x)).1
      (virtualPairEquiv D (e x)).2 ∘ nodeWindow (hT k) 0 0 with hι₀def
  have hroot : ∀ k x, blockInputCfg (NeZero.pos d) (ℓ k) dig
      (virtualPairEquiv D (e x)).1 (virtualPairEquiv D (e x)).2 =
      placeCfg (fun p : Fin (2 ^ 0) => nodeWindow (hT k) 0 p) fun _ => ι₀ k x := by
    intro k x
    exact blockInputCfg_eq_placeCfg (hT k)
      (le_leafOffset_balancedWidths_add_one h (ℓ k)) hdig0 _ _
  have hι₀ : ∀ k, Function.Injective (ι₀ k) := by
    intro k x y hxy
    apply e.injective
    apply (virtualPairEquiv D).injective
    have hcfg := blockInputCfg_injective (NeZero.pos d) (hr k) hdig
      (l := (virtualPairEquiv D (e x)).1) (r := (virtualPairEquiv D (e x)).2)
      (l' := (virtualPairEquiv D (e y)).1) (r' := (virtualPairEquiv D (e y)).2)
      (by rw [hroot k x, hroot k y, hxy])
    exact Prod.ext hcfg.1 hcfg.2
  obtain ⟨U, R, hRf, hRd, himpl, -, hU⟩ := hCT A e (fun m hm => by rw [he]; exact hinj m hm)
    h ℓ hN (fun k => balancedWidths (2 ^ (h + 1)) (ℓ k)) hT
    (fun k p => leafLen_balancedWidths_le (hℓ₂ k) p) ι₀ enc hι₀ henc
  have hUS : ∀ k l r τ, (l, r) ∈ S →
      U k τ (blockInputCfg (NeZero.pos d) (ℓ k) dig l r) =
        polarIsoMatrix (Kraus.block A (ℓ k)) (τ)
          (finProdFinEquiv (l, r)) := by
    intro k l r τ hp
    obtain ⟨x, hx⟩ : ∃ x, virtualPairEquiv D (e x) = (l, r) := by
      have hp' : (l, r) ∈ Set.range (virtualPairEquiv D ∘ e) := by rw [he]; exact hp
      simpa only [Set.mem_range, Function.comp_apply] using hp'
    have hu := hU k x τ
    rw [← hroot k x] at hu
    have hex : e x = finProdFinEquiv (l, r) := by
      apply (virtualPairEquiv D).injective
      simpa [virtualPairEquiv] using hx
    simpa only [hex, virtualPairEquiv, Equiv.symm_apply_apply] using hu
  obtain ⟨W, hWu, hW⟩ := exists_pairFamilyUnitary hdig hdig₀ ω hω
  obtain ⟨u, -, hud, huop⟩ := isUnitaryCircuitOn_pairLayerOp hN hr fun _ => hK W hWu
  set seed := windowGHZState hN hr (Function.extend dig₀ α 0)
  have hpair : u.toCircuit.IsImplementationOn KrausGate.ev {seed}
      (pairLayerOp hN hr fun _ => W) := by
    rw [← huop]
    exact u.isImplementationOn _
  have hall := hpair.comp himpl fun v hv => by
    rw [Set.mem_singleton_iff] at hv
    subst v
    refine (isZeroOn_pairLayerOp_windowGHZState hN hr hdig hdig₀ ω
      (fun j => by simpa using hω j j) hW α).mono ?_
    intro x hx
    obtain ⟨k, y, hy₁, hy₂, rfl⟩ := mem_treeCentralSites.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, y, hy₁, by have := (hT k).le; omega, rfl⟩
  obtain ⟨v, hseed⟩ := hCG ℓ hN hr hℓ (Function.extend dig₀ α 0) (by
    rw [sum_extend_zero hdig₀ α (fun _ a => star a * a) (by simp)]
    exact hα)
  have hdepth : (u.toCircuit.comp R).depth ≤ K + CT * (h + 1) :=
    (Circuit.depth_comp _ _).trans (Nat.add_le_add hud hRd)
  have hprep := hseed.trans (hall.isMeasurementConversion
    ((u.forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _ hRf) hdepth hseed.ne_zero rfl)
  have hj := fun j => blockLayerOp_pairLayerOp_mulVec_registerCfg hN hr hdig A S (ω j)
    (by simpa using hω j j) (hωS j) (dig₀ j) hUS (fun u => hW u j)
  rw [mulVec_windowGHZState_of_registerCfg hdig₀ hj α] at hprep
  exact ⟨v, hprep.mono (by nlinarith only [])⟩

/-- **The state of blocks of unequal lengths with measurements in depth `O(h)`**
(arXiv:2307.01696, paragraph "Tree-RG circuit with measurements", with eqs. (10)–(12) and (16),
for the blocks of unequal lengths of the Supplemental Material, proof of Theorem 1). For every
`d ≥ 1`, `s ≥ 2` and `c` there is `C`, depending only on `d`, `s` and `c`, with the following
property. Let `A` be a tensor whose blocked tensors over `m ≥ s` sites are injective, and `ω` a
unit vector on the pair space. For every `h` and every cutting of a ring of `N` sites into
`M ≥ 1` blocks of lengths `2^{h+2} s ≤ ℓ_k ≤ 2^{h+1} c`, the state `(⊗ₖ V_k) ⊗ₖ |ω⟩` is prepared
with measurements in depth at most `C (h + 1)`: the pairs and the leaves of the trees by
local circuits, and the depths `0, …, h` of the trees one at a time with measurements. No outcome
is post-selected. -/
theorem exists_isMeasurementConversion_blockIsometryState (d s c : ℕ) [NeZero d]
    (hs : 2 ≤ s) :
    ∃ C : ℕ, ∀ {D : ℕ} (A : MPSTensor d D), (∀ m, s ≤ m → Kraus.IsInjective (Kraus.block A m)) →
      ∀ (ω : Fin D × Fin D → ℂ), ∑ p, star (ω p) * ω p = 1 →
      ∀ (h : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ b, ℓ b = N),
        (∀ b, 2 ^ (h + 2) * s ≤ ℓ b) → (∀ b, ℓ b ≤ 2 ^ (h + 1) * c) →
          ∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) (C * (h + 1))
            (fun x ↦ ∏ i, v i (x i)) fun x => blockIsometryState A ω hN x := by
  obtain ⟨C, hC⟩ := exists_isMeasurementConversion_sum_blockIsometryState d s c hs
  refine ⟨C, fun {D} A hinj ω hω h M _ ℓ N _ hN hℓ₁ hℓ₂ => ?_⟩
  have hDD := mul_self_le_pow_of_isInjective_block (hinj s le_rfl)
  obtain ⟨dig, hdig, hdig0⟩ := exists_injective_cfg_last_eq_zero (d := d) (by omega : 0 < s)
    (le_pow_sub_one_of_mul_self_le hs hDD)
  obtain ⟨enc⟩ : Nonempty (Fin (D * D) ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hDD)
  obtain ⟨v, hv⟩ := hC A Finset.univ (.refl _)
    (by rw [Finset.coe_univ]; exact (virtualPairEquiv D).range_eq_univ)
    (fun m hm => by simpa using isInjectiveOn_univ_iff.2 (hinj m hm)) dig hdig hdig0
    (fun _ : Fin 1 => 0) (Function.injective_of_subsingleton _) enc enc.injective h ℓ hN hℓ₁ hℓ₂
    (fun _ => ω) (fun j j' => by rw [ite_eq_left (Subsingleton.elim j j')]; exact hω)
    (fun _ _ _ _ => Finset.mem_univ _) (fun _ => 1) (by simp)
  exact ⟨v, by simpa using hv⟩

/-- Choose all physical encodings once from the dimensions and a support-injectivity cutoff.
The same constants apply to every number of labels at most `B`, so a canonical family and
the one-label exact whole-ring pair use the same tree scale. -/
theorem exists_supported_block_preparation_constants {d D : ℕ} (hd : 2 ≤ d)
    (A : MPSTensor d D) (S : Finset (Fin D × Fin D)) (B L : ℕ)
    (hinj : ∀ m, L ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _)) :
    ∃ s C : ℕ, 2 ≤ s ∧ L ≤ s ∧ ∀ {b : ℕ}, b ≤ B →
      ∀ (h : ℕ) {M N : ℕ} [NeZero M] [NeZero N]
        (ℓ : Fin M → ℕ) (hN : ∑ k, ℓ k = N),
        (∀ k, 2 ^ (h + 2) * s ≤ ℓ k) → (∀ k, ℓ k ≤ 2 ^ (h + 1) * (8 * s)) →
        ∀ (ω : Fin b → Fin D × Fin D → ℂ),
        (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
        (∀ j (x : Fin M → Fin D × Fin D), pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S) →
        ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
        ∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) (C * (h + 1))
          (fun σ ↦ ∏ i, v i (σ i)) (fun x => ∑ j, α j * blockIsometryState A (ω j) hN x) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set s := L + B + D * D + D + 2 with hsdef
  have hs : 2 ≤ s := by omega
  have hLs : L ≤ s := by omega
  have hpow : s < d ^ s := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd s)
  have hpow' : s - 1 < d ^ (s - 1) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd (s - 1))
  have hcard : S.card ≤ D * D := by simpa using (Finset.card_le_univ (s := S))
  let t : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let e : Fin S.card ↪ Fin (D * D) :=
    ⟨fun x => (virtualPairEquiv D).symm (t x).val, fun x y hxy =>
      t.injective (Subtype.ext ((virtualPairEquiv D).symm.injective hxy))⟩
  have he : Set.range (virtualPairEquiv D ∘ e) = (S : Set _) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      change (virtualPairEquiv D) ((virtualPairEquiv D).symm (t x).val) ∈ S
      rw [Equiv.apply_symm_apply]
      exact (t x).property
    · intro hp
      refine ⟨t.symm ⟨p, hp⟩, ?_⟩
      change (virtualPairEquiv D) ((virtualPairEquiv D).symm (t (t.symm ⟨p, hp⟩)).val) = p
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨enc⟩ : Nonempty (Fin S.card ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨dig, hdig, hdig0⟩ := exists_injective_cfg_last_eq_zero (d := d) (by omega : 0 < s)
    (by omega : D ≤ d ^ (s - 1))
  obtain ⟨C, hC⟩ := exists_isMeasurementConversion_sum_blockIsometryState
    d s (8 * s) hs
  refine ⟨s, C, hs, hLs, fun {b} hb => ?_⟩
  obtain ⟨dig₀⟩ : Nonempty (Fin b ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  exact hC A S e he (fun m hm => hinj m (hLs.trans hm)) dig hdig hdig0
    dig₀ dig₀.injective enc enc.injective

end MPSPreparation

end

section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

/-- Rings of bounded length are prepared with measurement rounds in bounded depth. -/
theorem exists_isMeasurementConversion_of_norm_eq_one {d : ℕ} (hd : 0 < d) (L : ℕ) :
    ∃ K : ℕ, ∀ N, 2 ≤ N → N < L → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 →
      ∃ v : Fin N → Fin d → ℂ,
        IsMeasurementConversion (Geometry.ring N) K (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x) := by
  obtain ⟨K, hK⟩ := exists_isPreparedInDepth_of_norm_eq_one hd L
  refine ⟨K, fun N hN hNL ψ hψ => ?_⟩
  have : NeZero N := ⟨by omega⟩
  exact (hK N hN hNL.le ψ hψ).exists_isMeasurementConversion (coe_ne_zero_of_norm_eq_one hψ)

/-- The supported polar trees are circuits for block states, with the rate `log(x + 1)`. -/
theorem hasBlockStateCircuits_isMeasurementConversion {d : ℕ} (hd : 2 ≤ d) (b : ℕ) :
    HasBlockStateCircuits (d := d) (fun N T ψ => ∃ v : Fin N → Fin d → ℂ,
      IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x))
      (fun x => Real.log (x + 1)) b := by
  intro D A S L hinj
  obtain ⟨s, C, hs, hLs, hC⟩ :=
    exists_supported_block_preparation_constants hd A S (b + 1) L hinj
  have key (b' : ℕ) (hb' : b' ≤ b + 1) := preparesBlockStates_of_tree (d := d) (s := s) (C := C)
    (Prep := fun N T ψ => ∃ v : Fin N → Fin d → ℂ,
        IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x))
    (fun hT ⟨v, hv⟩ => ⟨v, hv.mono hT⟩) A S (by omega)
    fun h M N _ _ ℓ hN h1 h2 (ω : Fin b' → _) hω hωS α hα => by
      simpa only [sum_smul_blockIsometryState_apply] using hC hb' h ℓ hN h1 h2 ω hω hωS α hα
  exact ⟨4 * s, _, by omega, exists_tree_cost_le C, key b (by omega), key 1 (by omega)⟩

/-- Compile a coherent supported block approximation with error `K M exp(-r q)` to
all-length double-logarithmic measurement depth. Constants precede the length and accuracy;
the exact one-block hypothesis imposes no support condition at unused ring sizes. -/
theorem exists_log_log_preparation_of_supported_block_approximation
    {d D b : ℕ} (hd : 2 ≤ d) (A : MPSTensor d D) (S : Finset (Fin D × Fin D))
    (L : ℕ) (hinj : ∀ m, L ≤ m → IsInjectiveOn (Kraus.block A m) (S : Set _))
    (ω : Fin b → Fin D × Fin D → ℂ)
    (hω : ∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0)
    (hωS : ∀ j {M : ℕ} (x : Fin M → Fin D × Fin D),
      pairProductState (ω j) x ≠ 0 → ∀ k, x k ∈ S)
    (target : ∀ N, MPVSpace (Fin d) N) (admissible : ℕ → Prop)
    (htarget : ∀ N, admissible N → ‖target N‖ = 1)
    (K r : ℝ) (hK : 0 < K) (hr : 0 < r)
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
        blockIsometryState A ω₁ hN = target N) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → admissible N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x)) ∧
        1 - ‖⟪ψ, target N⟫_ℂ‖ ≤ ε := by
  obtain ⟨Lp, cost, hLp, hcost, hb, h1⟩ :=
    hasBlockStateCircuits_isMeasurementConversion hd b A S L hinj
  obtain ⟨Ks, hKs⟩ := exists_isMeasurementConversion_of_norm_eq_one (d := d) (by omega) Lp
  obtain ⟨c, hc⟩ := exists_preparation_of_supported_block_approximation A S L ω hω hωS target
    (Prep := fun N T ψ => ∃ v : Fin N → Fin d → ℂ,
      IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x))
    admissible htarget hK hr happrox hexact log_log_two_add_one_pos monotoneOn_log_add_one hLp
    hcost hb h1 hKs
  exact ⟨c, fun ε hε hε1 N _ hN hadm => hc ε hε hε1 N hN hadm⟩

end MPSPreparation

end
