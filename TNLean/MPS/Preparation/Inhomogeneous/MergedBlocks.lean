/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.PairChain
public import QICLean.Circuit.Model.Measurement
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRange
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence
import TNLean.MPS.Preparation.Inhomogeneous.PartialIsometryPreparation
import TNLean.MPS.Preparation.Inhomogeneous.OptimalBlockThreshold
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation

/-!
# Coherent sums of pair products on blocks of `2 ⌈log_d D⌉` sites

One round of measurements prepares a coherent sum of locally orthonormal pair products
(arXiv:2307.01696, eq. (19)) in depth linear in the largest block length. The construction of
`InhomogeneousLongRange` measures free sites between the pair windows and therefore needs long
blocks. On blocks of `2 r₁` sites, `r₁ = ⌈log_d D⌉`, the two registers fill the block and no site
is free.

The blocks are merged instead. Within a merged block the pairs on the inner cuts depend only on
the label, so the placed pairs are the image of an isometry whose inputs are the two outer bond
indices together with the label. This isometry is the blocked tensor of a chain of bond dimension
`D b`, for `b` labels, and the merged blocks carry a coherent sum of locally orthonormal pairs of
that bond dimension. Merging a constant number of blocks reaches the length which the long-block
theorem needs, and multiplies the depth by a constant. The block unitaries, which exist from
`2 r₁` sites on, are applied last.

* `MPSPreparation.exists_isOneRoundConversion_inhomogeneousLongRange`: the preparation theorem on
  blocks of at least `2 ⌈log_d D⌉` sites.

## References

* arXiv:2307.01696, eq. (19) and "Long-range MPS using measurements";
  `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open MPSChainTensor (eval)
open scoped BigOperators InnerProductSpace ComplexOrder

namespace MPSPreparation

variable {d D M N : ℕ}

section Labels

variable {b : ℕ}

/-- The matrices of a family indexed by labels, as the diagonal blocks of one matrix whose bond
index consists of a bond index of the family and a label. -/
private noncomputable def labelled :
    (Fin b → Matrix (Fin D) (Fin D) ℂ) →+* Matrix (Fin (D * b)) (Fin (D * b)) ℂ :=
  (reindexAlgEquiv ℂ ℂ finProdFinEquiv).toRingEquiv.toRingHom.comp
    (blockDiagonalRingHom (Fin D) (Fin b) ℂ)

private theorem labelled_apply (Y : Fin b → Matrix (Fin D) (Fin D) ℂ) (x y : Fin D × Fin b) :
    labelled Y (finProdFinEquiv x) (finProdFinEquiv y) =
      if x.2 = y.2 then Y x.2 x.1 y.1 else 0 := by
  change blockDiagonal Y (finProdFinEquiv.symm (finProdFinEquiv x))
    (finProdFinEquiv.symm (finProdFinEquiv y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockDiagonal_apply]

private theorem trace_labelled (Y : Fin b → Matrix (Fin D) (Fin D) ℂ) :
    (labelled Y).trace = ∑ j, (Y j).trace := by
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [labelled_apply, Matrix.trace]

private theorem sum_star_labelled_mul (Y Y' : Fin b → Matrix (Fin D) (Fin D) ℂ) :
    ∑ p : Fin (D * b) × Fin (D * b), star (labelled Y p.1 p.2) * labelled Y' p.1 p.2 =
      ∑ i, ∑ x, ∑ y, star (Y i x y) * Y' i x y := by
  classical
  rw [← (finProdFinEquiv.prodCongr finProdFinEquiv).sum_comp]
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, labelled_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  simp

private theorem eval_labelled {n : ℕ} (A : Fin b → MPSChainTensor (Fin d) (Fin D) n)
    (σ : Cfg d n) :
    eval (fun i s => labelled fun j => A j i s) σ = labelled fun j => eval (A j) σ := by
  induction n with
  | zero =>
    simp only [MPSChainTensor.eval_zero]
    exact (map_one labelled).symm
  | succ n ih =>
    simp only [MPSChainTensor.eval_succ]
    rw [ih (fun j i => A j i.succ), ← map_mul]
    rfl

private theorem trace_prod_labelled_mul_single {n : ℕ} [NeZero n]
    (Y : Fin n → Fin b → Matrix (Fin D) (Fin D) ℂ) (Z : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (j : Fin b) :
    (List.ofFn fun k => labelled (Y k) * labelled (Pi.single j (Z k))).prod.trace =
      (List.ofFn fun k => Y k j * Z k).prod.trace := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have h : (List.ofFn fun k => labelled (Y k) * labelled (Pi.single j (Z k))).prod =
      labelled (List.ofFn fun k => Y k * Pi.single j (Z k)).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 1
    exact List.ofFn_inj.mpr (funext fun k => (map_mul _ _ _).symm)
  have hi : ∀ i, (List.ofFn fun k => Y k *
      (Pi.single j (Z k) : Fin b → Matrix (Fin D) (Fin D) ℂ)).prod i =
      (List.ofFn fun k => Y k i * (Pi.single j (Z k) : Fin b → Matrix _ _ ℂ) i).prod := by
    intro i
    rw [Pi.list_prod_apply, List.map_ofFn]
    rfl
  rw [h, trace_labelled, Finset.sum_eq_single j]
  · rw [hi]; simp
  · intro i _ hij
    rw [hi, List.ofFn_succ]
    simp [Pi.single_eq_of_ne hij]
  · simp

end Labels

/-- If the entries of a tensor are orthonormal on a set of bond pairs and vanish off it, then any
matrix `X` extending the isometric factor of its polar decomposition has the columns of the
tensor on that set.

arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors": `V†V = Π`. -/
private theorem apply_eq_of_mul_polarSupportMatrix {α : Type*} [Fintype α]
    {B : MPTensor α (Fin D)} (p : Fin D × Fin D → Prop) [DecidablePred p]
    (hB : ∀ x y : Fin D × Fin D, ∑ σ, star (B σ x.1 x.2) * B σ y.1 y.2 =
      if x = y ∧ p x then 1 else 0)
    {X : Matrix α (Fin (D * D)) ℂ} (hX : X * polarSupportMatrix B = polarIsoMatrix B)
    (σ : α) (x : Fin D × Fin D) (hx : p x) : X σ (finProdFinEquiv x) = B σ x.1 x.2 := by
  classical
  set P := physicalMatrix B
  set E : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := diagonal fun x => if p x then 1 else 0
  have hW : Pᴴ * P = E := by
    ext x y
    rw [Matrix.mul_apply]
    refine (hB x y).trans ?_
    change _ = diagonal _ x y
    rw [diagonal_apply]
    split_ifs <;> simp_all
  have hEE : E * E = E := by
    rw [diagonal_mul_diagonal]
    congr 1; funext x; split_ifs <;> simp
  have hEpos : E.PosSemidef := PosSemidef.diagonal fun x => by
    change (0 : ℂ) ≤ if p x then 1 else 0
    split_ifs <;> simp
  have hM : P = P * E := (mul_eq_self_of_conjTranspose_mul_self_eq hW hEpos.isHermitian hEE).symm
  have hiso : polarIso P = P := polarIso_eq_of_eq_mul hM hEpos hW hEpos.isHermitian hEE rfl
  have hsupp : polarSupport P = E :=
    polarSupport_eq_of_eq_mul hM hEpos hW hEpos.isHermitian hEE rfl
  have h := congrFun (congrFun hX σ) (finProdFinEquiv x)
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp] at h
  simp only [polarSupportMatrix, polarIsoMatrix, submatrix_apply, virtualPairEquiv,
    Equiv.symm_apply_apply, id_eq] at h
  change ∑ y, X σ (finProdFinEquiv y) * polarSupport P y x = polarIso P σ x at h
  rw [hsupp, hiso] at h
  simpa [E, diagonal_apply, hx, P, physicalMatrix] using h

/-! ### Placed pairs as traces, for every partition -/

section Placed

variable {b r₁ : ℕ} {ℓ : Fin M → ℕ}

/-- The amplitude of a placed pair product. -/
private theorem placed_pairFamilyVector_eq_coeff [NeZero M] (hd : 0 < d) (hN : ∑ k, ℓ k = N)
    (dig : Fin D → Cfg d r₁) (ω : Fin M → Fin D × Fin D → ℂ)
    {A : MPSChainTensor (Fin d) (Fin D) N}
    (hA : ∀ k σ, chainBlockTensor A hN k σ =
      placementTensor hd (ℓ k) dig σ * of fun r l => ω k (r, l)) (s : Cfg d N) :
    blockMatVector (fun k => placementMatrix hd (ℓ k) dig) hN (pairFamilyVector ω) s =
      MPSChainTensor.coeff A s := by
  rw [blockMatVector_pairFamilyVector_eq_trace, coeff_eq_mpvFamily_chainBlockTensor A hN,
    mpvFamily]
  congr 2
  refine List.ofFn_inj.mpr (funext fun k => ?_)
  rw [hA]
  congr 1
  ext l r
  simp only [placementMatrix, of_apply, Equiv.symm_apply_apply, blockCfgEquiv_apply]

private theorem prod_ofFn_mul_eq {R : Type*} [Monoid R] {m : ℕ} (hm : 0 < m) (f g : Fin m → R)
    (z : R) (hfg : ∀ a : Fin m, a.val + 1 < m → f a = g a)
    (hlast : ∀ a : Fin m, a.val + 1 = m → f a * z = g a) :
    (List.ofFn f).prod * z = (List.ofFn g).prod := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat, mul_assoc,
    hlast _ (by simp)]
  congr 2
  exact List.ofFn_inj.mpr (funext fun a => hfg _ (by simp))

/-- **Merging blocks.** Cut a ring into `M` blocks of lengths at least `2 r₁` and merge them into
`M'` blocks of at least two each. The coherent sum of placed pair products is then the state of
the long-block construction for the merged partition, for some chain of bond dimension `D b` and
orthonormal pairs on the merged partition.

arXiv:2307.01696, "Long-range MPS using measurements", eq. (19). -/
private theorem exists_merged_chain [NeZero M] {M' : ℕ} [NeZero M'] {m : Fin M' → ℕ}
    (hd : 0 < d) (hr₁ : 1 ≤ r₁) (hN : ∑ k, ℓ k = N) (hℓ : ∀ k, 2 * r₁ ≤ ℓ k)
    (hM : ∑ K, m K = M) (hm : ∀ K, 2 ≤ m K)
    {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig)
    (ω : Fin b → Fin M → Fin D × Fin D → ℂ)
    (hω : ∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0) :
    ∃ (A : MPSChainTensor (Fin d) (Fin (D * b)) N)
      (ω' : Fin b → Fin M' → Fin (D * b) × Fin (D * b) → ℂ),
      (∀ K j j', ∑ p, star (ω' j K p) * ω' j' K p = if j = j' then 1 else 0) ∧
      ∀ X : ∀ K, Matrix (Fin (∑ a, ℓ (blockSite hM K a)) → Fin d) (Fin (D * b * (D * b))) ℂ,
        (∀ K, X K * polarSupportMatrix (chainBlockTensor A (sum_mergedLength hN hM) K) =
          polarIsoMatrix (chainBlockTensor A (sum_mergedLength hN hM) K)) →
        ∀ j s, blockMatVector X (sum_mergedLength hN hM) (pairFamilyVector (ω' j)) s =
          blockMatVector (fun k => placementMatrix hd (ℓ k) dig) hN (pairFamilyVector (ω j)) s := by
  classical
  have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k => by have := hℓ k; omega
  -- The last block of each merged block.
  let last : ∀ K, Fin (m K) := fun K => ⟨m K - 1, by have := hm K; omega⟩
  let Ω : Fin b → Fin M → Matrix (Fin D) (Fin D) ℂ := fun j k => of fun r l => ω j k (r, l)
  let Z : Fin b → Fin M → Matrix (Fin D) (Fin D) ℂ := fun j k =>
    if ∃ K, k = blockSite hM K (last K) then 1 else Ω j k
  have hZlast : ∀ j K (a : Fin (m K)), a.val + 1 = m K → Z j (blockSite hM K a) = 1 := by
    intro j K a ha
    refine ite_eq_left ⟨K, congrArg _ (Fin.ext ?_)⟩
    simp only [last]; omega
  have hZne : ∀ j K (a : Fin (m K)), a.val + 1 < m K →
      Z j (blockSite hM K a) = Ω j (blockSite hM K a) := by
    rintro j K a ha
    refine ite_eq_right ?_
    rintro ⟨K', h⟩
    obtain ⟨rfl, h⟩ := (blockSite_eq_iff hM).mp h
    simp only [last] at h; omega
  choose F hF using fun j => exists_chain_placementTensor hd hr₁ hN hℓ dig (Ω j)
  choose C hC using fun j => exists_chain_placementTensor hd hr₁ hN hℓ dig (Z j)
  let ω' : Fin b → Fin M' → Fin (D * b) × Fin (D * b) → ℂ := fun j K p =>
    labelled (Pi.single j (Ω j (blockSite hM K (last K)))) p.1 p.2
  let A : MPSChainTensor (Fin d) (Fin (D * b)) N := fun i s => labelled fun j => C j i s
  have hA : ∀ K σ, chainBlockTensor A (sum_mergedLength hN hM) K σ =
      labelled fun j => chainBlockTensor (C j) (sum_mergedLength hN hM) K σ :=
    fun K σ => eval_labelled _ σ
  have hΩ : ∀ k j j', ∑ x, ∑ y, star (Ω j k x y) * Ω j' k x y = if j = j' then 1 else 0 :=
    fun k j j' => by rw [← hω k j j', Fintype.sum_prod_type]; rfl
  refine ⟨A, ω', fun K j j' => ?_, fun X hX j s => ?_⟩
  · rw [sum_star_labelled_mul, ← hΩ (blockSite hM K (last K)) j j']
    by_cases hj : j = j'
    · subst hj
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij]) (by simp)]
      simp
    · rw [hΩ, ite_eq_right hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = j
      · subst hi
        simp [Pi.single_eq_of_ne hj]
      · simp [Pi.single_eq_of_ne hi]
  · have horth : ∀ K (x y : Fin (D * b) × Fin (D * b)),
        ∑ σ, star (chainBlockTensor A (sum_mergedLength hN hM) K σ x.1 x.2) *
          chainBlockTensor A (sum_mergedLength hN hM) K σ y.1 y.2 =
        if x = y ∧ (finProdFinEquiv.symm x.1).2 = (finProdFinEquiv.symm x.2).2 then 1 else 0 := by
      intro K x y
      obtain ⟨⟨l, i⟩, hl⟩ := finProdFinEquiv.surjective x.1
      obtain ⟨⟨r, i'⟩, hr'⟩ := finProdFinEquiv.surjective x.2
      obtain ⟨⟨l₂, i₂⟩, hl₂⟩ := finProdFinEquiv.surjective y.1
      obtain ⟨⟨r₂, i₂'⟩, hr₂⟩ := finProdFinEquiv.surjective y.2
      have hsum := sum_star_prod_mul_prod (hm K)
        (E := fun a => placementTensor hd (ℓ (blockSite hM K a)) dig)
        (fun a => sum_star_placementTensor_mul hd (hr _) hdig)
        (fun j a => Z j (blockSite hM K a))
        (fun j j' a ha => by simp only [hZne _ K a ha]; exact hΩ _ j j')
        (fun j a ha => hZlast j K a ha) i i₂ l r l₂ r₂
      rw [← (blockCfgEquiv d (ℓ := fun a => ℓ (blockSite hM K a)) rfl).sum_comp] at hsum
      simp only [hA, ← hl, ← hr', ← hl₂, ← hr₂, labelled_apply, Equiv.symm_apply_apply,
        chainBlockTensor_merged _ hN hM, hC, Prod.ext_iff, finProdFinEquiv.injective.eq_iff]
      by_cases h1 : i = i'
      · by_cases h2 : i₂ = i₂'
        · subst h1 h2
          simp only [ite_true, and_true]
          refine hsum.trans (if_congr ?_ rfl rfl)
          tauto
        · simp only [h2, ite_false, mul_zero, Finset.sum_const_zero]
          rw [ite_eq_right]
          rintro ⟨⟨⟨-, h⟩, -, h'⟩, h''⟩
          exact h2 (h ▸ h' ▸ h'')
      · simp [h1]
    -- On labelled pairs the matrices `X` are the merged tensors.
    let W : ∀ K, Matrix (Fin (∑ a, ℓ (blockSite hM K a)) → Fin d) (Fin (D * b * (D * b))) ℂ :=
      fun K => of fun σ x => chainBlockTensor A (sum_mergedLength hN hM) K σ
        (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    have hXW : blockMatVector X (sum_mergedLength hN hM) (pairFamilyVector (ω' j)) s =
        blockMatVector W (sum_mergedLength hN hM) (pairFamilyVector (ω' j)) s := by
      rw [blockMatVector_apply, blockMatVector_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h0 : pairFamilyVector (ω' j) τ = 0
      · rw [h0, mul_zero, mul_zero]
      congr 1
      rw [pairFamilyVector_apply, pairFamilyState, ← ne_eq, Finset.prod_ne_zero_iff] at h0
      have hlab : ∀ K, (finProdFinEquiv.symm (finProdFinEquiv.symm (τ K)).2).2 = j ∧
          (finProdFinEquiv.symm (finProdFinEquiv.symm (τ (finRotate M' K))).1).2 = j := by
        intro K
        have h := h0 K (Finset.mem_univ K)
        simp only [ω'] at h
        rw [← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm (τ K)).2,
          ← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm (τ (finRotate M' K))).1,
          labelled_apply] at h
        obtain ⟨h1, h2⟩ := ite_ne_right_iff.mp h
        have h3 : (finProdFinEquiv.symm (finProdFinEquiv.symm (τ K)).2).2 = j := by
          by_contra hne
          exact h2 (by rw [Pi.single_eq_of_ne hne]; rfl)
        exact ⟨h3, h1 ▸ h3⟩
      refine Finset.prod_congr rfl fun K _ => ?_
      have hK := apply_eq_of_mul_polarSupportMatrix _ (horth K) (hX K)
        (blockCfgEquiv d (sum_mergedLength hN hM) s K) (finProdFinEquiv.symm (τ K)) (by
          rw [(hlab K).1]
          simpa using (hlab ((finRotate M').symm K)).2)
      rw [Equiv.apply_symm_apply] at hK
      exact hK
    rw [hXW, blockMatVector_pairFamilyVector_eq_trace,
      placed_pairFamilyVector_eq_coeff hd hN dig (ω j) (hF j),
      coeff_eq_mpvFamily_chainBlockTensor (F j) (sum_mergedLength hN hM), mpvFamily]
    have hfac : ∀ K, ((of fun l r => W K (blockCfgEquiv d (sum_mergedLength hN hM) s K)
          (finProdFinEquiv (l, r))) * of fun r l => ω' j K (r, l)) =
        labelled (fun j => chainBlockTensor (C j) (sum_mergedLength hN hM) K
            (blockCfgEquiv d (sum_mergedLength hN hM) s K)) *
          labelled (Pi.single j (Ω j (blockSite hM K (last K)))) := by
      intro K
      rw [← hA]
      congr 1
      ext x y
      simp only [W, of_apply, Equiv.symm_apply_apply]
    simp only [hfac]
    rw [trace_prod_labelled_mul_single]
    congr 2
    refine List.ofFn_inj.mpr (funext fun K => ?_)
    rw [chainBlockTensor_merged _ hN hM, chainBlockTensor_merged _ hN hM]
    refine prod_ofFn_mul_eq (by have := hm K; omega) _ _ _ (fun a ha => ?_) fun a ha => ?_
    · rw [hC, hF, hZne j K a ha]
    · rw [hC, hF, hZlast j K a ha, Matrix.mul_one]
      obtain rfl : a = last K := Fin.ext (by simp only [last]; omega)
      rfl

/-- A coherent sum of placed pair products is a chain state of bond dimension `D b`. -/
private theorem exists_chainState_eq_placed [NeZero M] (hd : 0 < d) (hr₁ : 1 ≤ r₁)
    (hN : ∑ k, ℓ k = N) (hℓ : ∀ k, 2 * r₁ ≤ ℓ k) (dig : Fin D → Cfg d r₁)
    (ω : Fin b → Fin M → Fin D × Fin D → ℂ) (α : Fin b → ℂ) :
    ∃ A : MPSChainTensor (Fin d) (Fin (D * b)) N, chainState A =
      blockMatVector (fun k => placementMatrix hd (ℓ k) dig) hN
        (∑ j, α j • pairFamilyVector (ω j)) := by
  classical
  let ω₁ : Fin b → Fin M → Fin D × Fin D → ℂ := fun j k p =>
    (if k = 0 then α j else 1) * ω j k p
  have hω₁ : ∀ j, pairFamilyVector (ω₁ j) = α j • pairFamilyVector (ω j) := by
    intro j
    ext τ
    simp only [ω₁, pairFamilyVector_apply, pairFamilyState, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true, PiLp.smul_apply, smul_eq_mul]
  choose F hF using fun j => exists_chain_placementTensor hd hr₁ hN hℓ dig
    fun k => of fun r l => ω₁ j k (r, l)
  refine ⟨fun i s => labelled fun j => F j i s, ?_⟩
  ext s
  rw [chainState_apply, MPSChainTensor.coeff, eval_labelled, trace_labelled, blockMatVector_sum]
  simp_rw [← hω₁]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ =>
    (placed_pairFamilyVector_eq_coeff hd hN dig (ω₁ j) (hF j) s).symm

/-- **Coherent sums of placed pairs in depth `O(L)`.** For blocks of lengths between `2 r₁` and
`L`, the state `∑ⱼ αⱼ ⊗ₖ |ω^{j,k}⟩_{R_k L_{k+1}} |0⟩_{C_k}` is prepared with one round of
measurements in depth `O(L)`. The registers `L_k`, `R_k` have `r₁` sites each and may fill the
block. A bounded number of blocks is merged into one long block, to which the long-block theorem
applies; rings with few blocks are prepared as chains of bond dimension `D b`.

arXiv:2307.01696, "Long-range MPS using measurements", eq. (19). -/
private theorem exists_isOneRoundConversion_placed (hd : 2 ≤ d) (hD : 0 < D) (hb : 0 < b)
    (hr₁ : 1 ≤ r₁) {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N) (L : ℕ),
      (∀ k, 2 * r₁ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
      ∀ ω : Fin b → Fin M → Fin D × Fin D → ℂ,
        (∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0) →
        ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
        ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => blockMatVector (fun k => placementMatrix (by omega) (ℓ k) dig) hN
              (∑ j, α j • pairFamilyVector (ω j)) s) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨C, L₀, hC⟩ :=
    exists_isOneRoundConversion_inhomogeneousLongRange_of_long_blocks d (D * b) b hd
      (Nat.mul_pos hD hb)
  obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d (D * b) hd0
  let m₀ := L₀ + 2
  refine ⟨C * (2 * m₀) + Ce * m₀, fun {M} _ ℓ N _ hN L hℓ hL ω hω α hα => ?_⟩
  rcases Nat.lt_or_ge M m₀ with hM | hM
  · -- Few blocks: the state is a chain state on `O(L)` sites.
    obtain ⟨A, hA⟩ := exists_chainState_eq_placed hd0 hr₁ hN hℓ dig ω α
    have hnorm : ‖chainState A‖ = 1 := by
      rw [hA, norm_blockMatVector hN fun k => isIsometry_placementMatrix hd0
        (by have := hℓ k; omega) hdig, norm_sum_pairFamilyVector ω hω α hα]
    have hne : chainState A ≠ 0 := fun h => by simp [h] at hnorm
    obtain ⟨T, hT, hprep⟩ := hCe N A hne
    rw [hnorm, Complex.ofReal_one, inv_one, one_smul, hA] at hprep
    obtain ⟨T₁, T₂, hT', v, hv⟩ := exists_isOneRoundConversion_of_isPreparedInDepth hprep
      fun h => hne (by rw [hA]; ext s; exact congrFun h s)
    refine ⟨T₁, T₂, (hT'.trans hT).trans ?_, v, hv⟩
    have hNL : N ≤ m₀ * L := by
      rw [← hN]
      calc ∑ k, ℓ k ≤ ∑ _ : Fin M, L := Finset.sum_le_sum fun k _ => hL k
        _ = M * L := by simp
        _ ≤ m₀ * L := Nat.mul_le_mul_right L hM.le
    calc Ce * N ≤ Ce * (m₀ * L) := Nat.mul_le_mul_left Ce hNL
      _ ≤ _ := by rw [← Nat.mul_assoc, Nat.add_mul]; exact Nat.le_add_left _ _
  · -- Many blocks: merge at least `m₀` and at most `2 m₀` consecutive ones.
    obtain ⟨n, m, -, hsum, hm₁, hm₂⟩ := exists_remainderBlocks (by omega : 0 < m₀) hM
    obtain ⟨A, ω', hω', hX⟩ := exists_merged_chain hd0 hr₁ hN hℓ hsum
      (fun K => by have := hm₁ K; omega) hdig ω hω
    obtain ⟨X, -, hXE, hprep⟩ := hC _ (sum_mergedLength hN hsum) A (2 * m₀ * L)
      (fun K => by
        calc L₀ ≤ m K * 1 := by have := hm₁ K; omega
          _ = ∑ _ : Fin (m K), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun a _ => by have := hℓ (blockSite hsum K a); omega)
      (fun K => by
        calc _ ≤ ∑ _ : Fin (m K), L := Finset.sum_le_sum fun a _ => hL _
          _ = m K * L := by simp
          _ ≤ _ := Nat.mul_le_mul_right L (hm₂ K))
    obtain ⟨T₁, T₂, hT, v, hv⟩ := hprep ω' hω' α hα
    refine ⟨T₁, T₂, hT.trans ?_, v, ?_⟩
    · rw [Nat.add_mul, Nat.mul_assoc C]
      exact Nat.le_add_right _ _
    · convert hv using 1
      funext s
      rw [blockMatVector_sum, blockMatVector_sum]
      simp only [blockMatVector_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, hX X hXE]

/-- The layer of block matrices composes with matrices on the blocks. -/
private theorem blockLayerOp_mulVec_blockMatVector (hN : ∑ k, ℓ k = N)
    (U : ∀ k, Matrix (Cfg d (ℓ k)) (Cfg d (ℓ k)) ℂ)
    (W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ) (x : MPVSpace (Fin (D * D)) M) :
    blockLayerOp hN U *ᵥ (fun s => blockMatVector W hN x s) =
      fun s => blockMatVector (fun k => U k * W k) hN x s := by
  classical
  funext s
  simp only [mulVec, dotProduct, blockMatVector_apply, blockLayerOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.sum_mul, Matrix.mul_apply,
    blockCfgEquiv_apply]
  congr 1
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (blockCfgEquiv d hN).sum_comp]
  simp only [blockCfgEquiv_apply]

end Placed

private theorem exists_inhomogeneousLongRange_of_two_clog (d D b : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ),
      (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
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
  have hd0 : 0 < d := by omega
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨0, fun {M} _ ℓ N _ hN A L hℓ hL => ?_⟩
    obtain ⟨X, hX, hXE⟩ : ∃ X : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
        (∀ k, (X k).IsIsometry) ∧ ∀ k, X k * polarSupportMatrix (chainBlockTensor A hN k) =
          polarIsoMatrix (chainBlockTensor A hN k) := by
      obtain ⟨C, hC⟩ := exists_isPreparedInDepth_blockMatVector_of_two_clog d D hd
      have : NeZero D := ⟨hD.ne'⟩
      obtain ⟨X, hX, hXE, -⟩ := hC ℓ hN A (fun _ => Pi.single (0, 0) 1)
        (fun _ => by simp [Pi.single_apply]) L hℓ hL
      exact ⟨X, hX, hXE⟩
    exact ⟨X, hX, hXE, fun _ _ α hα => by simp at hα⟩
  rcases Nat.lt_or_ge 1 D with hD1 | hD1
  · -- Bond dimension at least two: place the pairs and apply the block unitaries.
    have hr₁ : 1 ≤ Nat.clog d D := Nat.clog_pos (by omega) hD1
    obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg d (Nat.clog d D)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_pow_clog (by omega) D)
    obtain ⟨Cb, hCb⟩ :=
      exists_blockUnitary_isometricExtension_of_two_mul hd0 hr₁ dig.injective hD
    obtain ⟨Cp, hCp⟩ := exists_isOneRoundConversion_placed hd hD hb hr₁ dig.injective
    refine ⟨Cp + Cb, fun {M} _ ℓ N _ hN A L hℓ hL => ?_⟩
    choose U X hU hX hXE hUX using fun k => hCb (ℓ k) (hℓ k) fun i => A (blockSite hN k i)
    refine ⟨X, hX, hXE, fun ω hω α hα => ?_⟩
    obtain ⟨T₁, T₂, hT, v, hv⟩ := hCp ℓ hN L hℓ hL ω hω α hα
    have hconv := hv.mulVec (isUnitaryCircuitOn_blockLayerOp hN (K := Cb * L) fun k =>
      (hU k).mono (Nat.mul_le_mul_left Cb (hL k))).isUnitaryCircuit
    have hUP : (fun k => U k * placementMatrix hd0 (ℓ k) dig) = X := by
      funext k
      ext σ x
      simp only [Matrix.mul_apply, placementMatrix, placementTensor, of_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hUX]
      exact congrArg _ (finProdFinEquiv.apply_symm_apply x)
    rw [blockLayerOp_mulVec_blockMatVector, hUP] at hconv
    exact ⟨T₁, T₂ + Cb * L, by rw [Nat.add_mul]; omega, v, hconv⟩
  · -- Bond dimension one: every state of the pairs is a multiple of one product.
    obtain rfl : D = 1 := by omega
    refine ⟨0, fun {M} _ ℓ N _ hN A L hℓ hL => ?_⟩
    obtain ⟨X, hX, hXE, hprep⟩ :=
      exists_isPreparedInDepth_blockMatVector_of_bondDim_one hd0 ℓ hN A fun _ _ => 1
    refine ⟨X, hX, hXE, fun ω hω α hα => ?_⟩
    set Ω := ∑ j, α j • pairFamilyVector (ω j)
    have hΩ : Ω = Ω (fun _ => 0) • pairFamilyVector fun (_ : Fin M) (_ : Fin 1 × Fin 1) => 1 := by
      ext τ
      obtain rfl : τ = fun _ => 0 := funext fun k => Subsingleton.elim (α := Fin 1) _ _
      simp [pairFamilyState]
    have hc : Ω (fun _ => 0) ≠ 0 := fun h => by
      have h1 := norm_sum_pairFamilyVector ω hω α hα
      rw [show ∑ j, α j • pairFamilyVector (ω j) = Ω from rfl, hΩ, h] at h1
      simp at h1
    obtain ⟨T₁, T₂, hT, v, hφ, U, U', S, V, hU, hU', hV, hψ⟩ :=
      exists_isOneRoundConversion_of_isPreparedInDepth hprep fun h => by
        have h1 := norm_blockMatVector hN hX (pairFamilyVector fun _ _ => 1)
        rw [show blockMatVector X hN (pairFamilyVector fun _ _ => 1) = 0 from
          by ext s; exact congrFun h s, norm_pairFamilyVector (by simp)] at h1
        simp at h1
    refine ⟨T₁, T₂, by omega, v, hφ, U, U', S, V, hU, hU', hV, fun m => ?_⟩
    obtain ⟨z, hz⟩ := hψ m
    refine ⟨z * (Ω fun _ => 0)⁻¹, hz.trans ?_⟩
    funext s
    change z * _ = z * (Ω fun _ => 0)⁻¹ * blockMatVector X hN Ω s
    rw [show blockMatVector X hN Ω s = (Ω fun _ => 0) *
        blockMatVector X hN (pairFamilyVector fun _ _ => 1) s by
      conv_lhs => rw [hΩ, blockMatVector_smul]
      rfl, mul_assoc, inv_mul_cancel_left₀ hc]

/-- Preparation of a coherent sum of site-dependent pair products followed by the blocked
isometries of an arbitrary inhomogeneous chain, on blocks of lengths at least `2 ⌈log_d D⌉`. The
constant depends only on `d`, `D` and the number `b` of labels. There is no injectivity
assumption. The isometries are chosen before the pairs and amplitudes, and the normalized overlap
is preserved exactly.

Source: arXiv:2307.01696, eq. (19) and the concluding inhomogeneous remark in "Long-range
MPS using measurements". The input assumption is explicit; the theorem does not assert
an accuracy-dependent scale or the existence of such approximating pairs. -/
theorem exists_isOneRoundConversion_inhomogeneousLongRange
    (d D b : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ),
      (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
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
  obtain ⟨C, hC⟩ := exists_inhomogeneousLongRange_of_two_clog d D b hd hD
  refine ⟨C, fun {M} _ ℓ N _ hN A L hℓ hL => ?_⟩
  obtain ⟨X, hX, hXE, hprep⟩ := hC ℓ hN A L hℓ hL
  refine ⟨X, hX, hXE, fun ω hω α hα => ⟨hprep ω hω α hα, ?_,
    inner_blockMatVector_normalizedChainState A hN hX hXE _⟩⟩
  rw [norm_blockMatVector hN hX, norm_sum_pairFamilyVector ω hω α hα]

end MPSPreparation
