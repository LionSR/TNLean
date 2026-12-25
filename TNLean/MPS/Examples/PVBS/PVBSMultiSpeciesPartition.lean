/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies

/-!
# Multi-species PVBS partition functions and boundary-insertion bounds

Develops the exact block-splitting identities and elementary partition-function inequalities for
the open-chain `n`-species PVBS boundary states (`pvbsMultiOpenGroundState q η L S`):

* `MPSTensor.pvbsCrossPhase` and `MPSTensor.pvbsSplitCoeff`: exchange-phase and geometric factors
  across an internal cut.
* `MPSTensor.pvbsPartitionFn`: exact squared norm `Z_L(T) = ‖ψ_L(T)‖²`, independent of `η`.
* `MPSTensor.pvbsMultiOpenGroundState_append_decomp`,
  `MPSTensor.pvbsMultiOpenGroundState_snoc_decomp`, `MPSTensor.pvbsPartitionFn_add`, and
  `MPSTensor.pvbsPartitionFn_succ`: exact factorizations across cuts and single-site extensions.
* `MPSTensor.pvbsPartitionFn_insert_le`, `MPSTensor.pvbsPartitionFn_insert_ge_right`, and
  `MPSTensor.pvbsPartitionFn_insert_ge_left`: deletion and boundary-insertion bounds.

## References

* Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (1)–(8).
* Bachmann and Nachtergaele, arXiv:1212.3718 (CMP 2014), Theorem 3.1.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ComplexOrder
open ManyBody
open Finset (univ)

namespace MPSTensor

variable {n : ℕ}

open scoped PVBS

/-! ### Section 1: Cross phases, append/snoc vector identities, and block-splitting identities -/

/-- Cross exchange phase factor `∏_{i ∈ A} ∏_{j ∈ B} (if j < i then η j i else 1)` arising when
splitting a duplicate-free multi-species PVBS configuration across a cut. -/
def pvbsCrossPhase (η : Fin n → Fin n → ℂ) (A B : Finset (Fin n)) : ℂ :=
  ∏ i ∈ A, ∏ j ∈ B, if j < i then η j i else 1

/-- Complex splitting coefficient `χ_η(A, B) * (∏_{j ∈ B} q j)^K` of `ψ_K(A) ⊗ ψ_L(B)` inside
`ψ_{K+L}(A ∪ B)`. -/
def pvbsSplitCoeff (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (K : ℕ)
    (A B : Finset (Fin n)) : ℂ :=
  pvbsCrossPhase η A B * (∏ j ∈ B, q j) ^ K

open Classical in
/-- Squared norm `Z_L(T) = ‖ψ_L(T)‖²` of the `L`-site open-chain multi-species PVBS ground state
with species set `T : Finset (Fin n)`. -/
noncomputable def pvbsPartitionFn (q : Fin n → ℂ) (L : ℕ) (T : Finset (Fin n)) : ℝ :=
  ∑ σ : Cfg (n + 1) L,
    if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = T then
      ∏ x : Fin L, (‖extP q (σ x)‖ ^ 2) ^ x.val
    else 0

/-- Tensor-product vector `f ⊗ g` on `K + L` sites. -/
noncomputable def pvbsMultiAppendVec {K L : ℕ} (f : MSpace n K) (g : MSpace n L) :
    MSpace n (K + L) :=
  WithLp.toLp 2 fun σ => f (fun k => σ (Fin.castAdd L k)) * g (fun j => σ (Fin.natAdd K j))

/-- Single-site right-extension vector `u ⊗ |c⟩` on `M + 1` sites. -/
noncomputable def pvbsMultiSnocVec {M : ℕ} (u : MSpace n M) (c : Fin (n + 1)) :
    MSpace n (M + 1) :=
  WithLp.toLp 2 fun σ => if σ (Fin.last M) = c then u (Fin.init σ) else 0

theorem pvbsMultiAppendVec_append {K L : ℕ} (f : MSpace n K) (g : MSpace n L)
    (u : Cfg (n + 1) K) (τ : Cfg (n + 1) L) :
    pvbsMultiAppendVec f g (Fin.append u τ) = f u * g τ := by
  change f (fun k => Fin.append u τ (Fin.castAdd L k)) *
      g (fun j => Fin.append u τ (Fin.natAdd K j)) = f u * g τ
  simp only [Fin.append_left, Fin.append_right]

theorem pvbsMultiSnocVec_snoc {M : ℕ} (u : MSpace n M) (c d : Fin (n + 1)) (τ : Cfg (n + 1) M) :
    pvbsMultiSnocVec u c (Fin.snoc τ d) = if d = c then u τ else 0 := by
  simp [pvbsMultiSnocVec]

theorem inner_pvbsMultiAppendVec {K L : ℕ} (f₁ f₂ : MSpace n K) (g₁ g₂ : MSpace n L) :
    ⟪pvbsMultiAppendVec f₁ g₁, pvbsMultiAppendVec f₂ g₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.appendEquiv K L).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change pvbsMultiAppendVec f₂ g₂ (Fin.append u τ) *
      (starRingEnd ℂ) (pvbsMultiAppendVec f₁ g₁ (Fin.append u τ)) = _
  rw [pvbsMultiAppendVec_append, pvbsMultiAppendVec_append, map_mul]; ring

/-- The norm is multiplicative under juxtaposition of two blocks. -/
theorem norm_pvbsMultiAppendVec {K L : ℕ} (f : MSpace n K) (g : MSpace n L) :
    ‖pvbsMultiAppendVec f g‖ = ‖f‖ * ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  apply RCLike.ofReal_injective (K := ℂ)
  push_cast
  simpa only [inner_self_eq_norm_sq_to_K] using inner_pvbsMultiAppendVec f f g g

theorem inner_pvbsMultiSnocVec {M : ℕ} (u₁ u₂ : MSpace n M) (c₁ c₂ : Fin (n + 1)) :
    ⟪pvbsMultiSnocVec u₁ c₁, pvbsMultiSnocVec u₂ c₂⟫_ℂ = if c₁ = c₂ then ⟪u₁, u₂⟫_ℂ else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.snocEquiv fun _ : Fin (M + 1) => Fin (n + 1)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, pvbsMultiSnocVec_snoc]
  by_cases h : c₁ = c₂
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single c₁ (fun d _ hd => by simp [hd]) (by simp)]; simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro d _; by_cases hd : d = c₁
    · subst hd; simp [h]
    · simp [hd]

/-- Appending a site in a basis state preserves the norm. -/
theorem norm_pvbsMultiSnocVec {M : ℕ} (u : MSpace n M) (c : Fin (n + 1)) :
    ‖pvbsMultiSnocVec u c‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  apply RCLike.ofReal_injective (K := ℂ)
  push_cast
  simpa only [inner_self_eq_norm_sq_to_K, ite_eq_left] using inner_pvbsMultiSnocVec u u c c

theorem pvbsMultiSnocVec_append_eq {K L : ℕ} (f : MSpace n K) (g : MSpace n L) (c : Fin (n + 1)) :
    pvbsMultiSnocVec (pvbsMultiAppendVec f g) c =
      pvbsMultiAppendVec f (pvbsMultiSnocVec g c) := by
  ext σ
  obtain ⟨⟨u, τ⟩, rfl⟩ := (Fin.appendEquiv K (L + 1)).surjective σ
  have hsn : Fin.append (m := K) (n := L + 1) u τ =
      Fin.snoc (Fin.append u (Fin.init τ)) (τ (Fin.last L)) := by
    funext k; refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.snoc_last]
      have hl : (Fin.last (K + L) : Fin (K + (L + 1))) = Fin.natAdd K (Fin.last L) :=
        Fin.ext (by simp)
      change Fin.append (m := K) (n := L + 1) u τ (Fin.last (K + L)) = τ (Fin.last L)
      rw [hl, Fin.append_right]
    · rw [Fin.snoc_castSucc]; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · have h1 : (Fin.castAdd L i).castSucc = Fin.castAdd (L + 1) i := Fin.ext rfl
        change Fin.append (m := K) (n := L + 1) u τ (Fin.castAdd L i).castSucc =
          Fin.append (m := K) (n := L) u (Fin.init τ) (Fin.castAdd L i)
        rw [h1, Fin.append_left, Fin.append_left]
      · have h2 : (Fin.natAdd K i).castSucc = Fin.natAdd K i.castSucc := Fin.ext (by simp)
        change Fin.append (m := K) (n := L + 1) u τ (Fin.natAdd K i).castSucc =
          Fin.append (m := K) (n := L) u (Fin.init τ) (Fin.natAdd K i)
        rw [h2, Fin.append_right, Fin.append_right]; rfl
  change pvbsMultiSnocVec (pvbsMultiAppendVec f g) c (Fin.append (m := K) (n := L + 1) u τ) =
    pvbsMultiAppendVec f (pvbsMultiSnocVec g c) (Fin.append (m := K) (n := L + 1) u τ)
  rw [pvbsMultiAppendVec_append, hsn, pvbsMultiSnocVec_snoc, pvbsMultiAppendVec_append]
  simp only [pvbsMultiSnocVec, WithLp.ofLp_toLp, mul_ite, mul_zero]

theorem norm_sq_sum_of_inner_eq_zero {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Finset ι} {f : ι → E} (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h0 : ⟪f i, ∑ j ∈ s, f j⟫_ℂ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j hj =>
        hf i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f i) (∑ j ∈ s, f j) h0
    rw [← sq, ← sq, ← sq] at hpy
    rw [hpy, ih fun a ha b hb => hf a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb)]

theorem norm_pvbsCrossPhase {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η)
    (A B : Finset (Fin n)) : ‖pvbsCrossPhase η A B‖ = 1 := by
  unfold pvbsCrossPhase; rw [norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_; rw [norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_; split_ifs
  · exact hη.norm_eq_one j i
  · exact norm_one

theorem norm_pvbsSplitCoeff {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (K : ℕ) (A B : Finset (Fin n)) :
    ‖pvbsSplitCoeff q η K A B‖ ^ 2 = ∏ j ∈ B, (‖q j‖ ^ 2) ^ K := by
  unfold pvbsSplitCoeff
  rw [norm_mul, norm_pvbsCrossPhase hη, one_mul, norm_pow, norm_prod, ← pow_mul, mul_comm K 2,
    pow_mul, Finset.prod_pow, Finset.prod_pow]

theorem pvbsSplitCoeff_mul_snoc (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (K l : ℕ)
    {A B : Finset (Fin n)} {a : Fin n} (hdisj : Disjoint A B) (haB : a ∈ B) :
    pvbsSplitCoeff q η K A (B.erase a) * pvbsSplitCoeff q η (K + l) (A ∪ B.erase a) {a} =
      pvbsSplitCoeff q η K A B * pvbsSplitCoeff q η l (B.erase a) {a} := by
  have haE : a ∉ B.erase a := Finset.notMem_erase a B
  have hdisjAE : Disjoint A (B.erase a) := hdisj.mono_right (Finset.erase_subset a B)
  have hdisjEa : Disjoint (B.erase a) {a} := Finset.disjoint_singleton_right.mpr haE
  have hB : B = B.erase a ∪ {a} := by rw [Finset.union_singleton, Finset.insert_erase haB]
  have hUL : pvbsCrossPhase η (A ∪ B.erase a) {a} =
      pvbsCrossPhase η A {a} * pvbsCrossPhase η (B.erase a) {a} := Finset.prod_union hdisjAE
  have hUR : pvbsCrossPhase η A B =
      pvbsCrossPhase η A (B.erase a) * pvbsCrossPhase η A {a} := by
    unfold pvbsCrossPhase; conv_lhs => rw [hB]
    simp_rw [Finset.prod_union hdisjEa, Finset.prod_mul_distrib]
  have hProd : ∏ j ∈ B, q j = (∏ j ∈ B.erase a, q j) * q a := by
    conv_lhs => rw [hB]
    rw [Finset.prod_union hdisjEa, Finset.prod_singleton]
  unfold pvbsSplitCoeff
  rw [hUL, hUR, hProd, Finset.prod_singleton, mul_pow, pow_add]; ring

private theorem noDup_append_iff {K L : ℕ} (u : Cfg (n + 1) K) (τ : Cfg (n + 1) L) :
    NoDuplicateSpecies (Fin.append u τ) ↔
      NoDuplicateSpecies u ∧ NoDuplicateSpecies τ ∧
        Disjoint (pvbsSpeciesSet u) (pvbsSpeciesSet τ) := by
  constructor
  · intro h
    refine ⟨fun x y hx hxy => Fin.castAdd_injective K L (h (Fin.castAdd L x) (Fin.castAdd L y)
        (by simpa using hx) (by simpa using hxy)),
      fun x y hx hxy => Fin.natAdd_injective L K (h (Fin.natAdd K x) (Fin.natAdd K y)
        (by simpa using hx) (by simpa using hxy)),
      Finset.disjoint_left.mpr fun i hi1 hi2 => ?_⟩
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi1).2
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hi2).2
    have hxy := h (Fin.castAdd L x) (Fin.natAdd K y) (by simp [hx]) (by simp [hx, hy])
    have hv := congrArg Fin.val hxy
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  · rintro ⟨hu, hτ, hdisj⟩ x y hx hxy
    revert hx hxy
    refine Fin.addCases (fun x' => Fin.addCases (fun y' hx hxy => ?_) (fun y' hx hxy => ?_) y)
      (fun x' => Fin.addCases (fun y' hx hxy => ?_) (fun y' hx hxy => ?_) y) x
    · simp only [Fin.append_left] at hx hxy; exact congrArg (Fin.castAdd L) (hu x' y' hx hxy)
    · simp only [Fin.append_left, Fin.append_right] at hx hxy
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
      exfalso; exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hi.symm⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y', hxy.symm.trans hi.symm⟩)
    · simp only [Fin.append_left, Fin.append_right] at hx hxy
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
      exfalso; exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y', hxy.symm.trans hi.symm⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hi.symm⟩)
    · simp only [Fin.append_right] at hx hxy; exact congrArg (Fin.natAdd K) (hτ x' y' hx hxy)

private theorem pvbsSpeciesSet_append {K L : ℕ} (u : Cfg (n + 1) K) (τ : Cfg (n + 1) L) :
    pvbsSpeciesSet (Fin.append u τ) = pvbsSpeciesSet u ∪ pvbsSpeciesSet τ := by
  ext i
  simp only [pvbsSpeciesSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩; revert hx
    exact Fin.addCases (fun x' hx => Or.inl ⟨x', by simpa using hx⟩)
      (fun y' hx => Or.inr ⟨y', by simpa using hx⟩) x
  · rintro (⟨x', hx'⟩ | ⟨y', hy'⟩)
    · exact ⟨Fin.castAdd L x', by simpa using hx'⟩
    · exact ⟨Fin.natAdd K y', by simpa using hy'⟩

/-- A product over the sites of a configuration without duplicate species, with trivial factor at
the empty sites, is the product over its species. -/
private theorem prod_site_eq_prod_species {L : ℕ} {τ : Cfg (n + 1) L} (hτ : NoDuplicateSpecies τ)
    (F : Fin (n + 1) → ℂ) (hF : F 0 = 1) :
    ∏ y : Fin L, F (τ y) = ∏ j ∈ pvbsSpeciesSet τ, F j.succ := by
  classical
  symm
  refine Finset.prod_bij_ne_one (fun j hj _ => (Finset.mem_filter.mp hj).2.choose)
    (fun _ _ _ => Finset.mem_univ _) (fun i hi _ j hj _ h => ?_) (fun y _ hy => ?_)
    (fun j hj _ => by rw [(Finset.mem_filter.mp hj).2.choose_spec])
  · have hi' := (Finset.mem_filter.mp hi).2.choose_spec
    have hj' := (Finset.mem_filter.mp hj).2.choose_spec
    exact Fin.succ_injective n (hi'.symm.trans ((congrArg τ h).trans hj'))
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr fun h : τ y = 0 => hy (by rw [h, hF])
    have hmem : j ∈ pvbsSpeciesSet τ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hj.symm⟩
    have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
    exact ⟨j, hmem, by rwa [hj], hτ _ _ (by rw [hspec]; exact Fin.succ_ne_zero j)
      (hspec.trans hj)⟩

private theorem wt_append_of_noDup {K L : ℕ} (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {u : Cfg (n + 1) K} {τ : Cfg (n + 1) L} (hu : NoDuplicateSpecies u)
    (hτ : NoDuplicateSpecies τ) :
    wt q η (Fin.append u τ) =
      pvbsSplitCoeff q η K (pvbsSpeciesSet u) (pvbsSpeciesSet τ) * wt q η u * wt q η τ := by
  classical
  have hgeom : (∏ x : Fin (K + L), extP q (Fin.append u τ x) ^ x.val) =
      (∏ j ∈ pvbsSpeciesSet τ, q j) ^ K * (∏ x : Fin K, extP q (u x) ^ x.val) *
        (∏ y : Fin L, extP q (τ y) ^ y.val) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add,
      Finset.prod_mul_distrib]
    have hpow : (∏ y : Fin L, extP q (τ y) ^ K) = (∏ j ∈ pvbsSpeciesSet τ, q j) ^ K := by
      rw [← Finset.prod_pow]; exact prod_site_eq_prod_species hτ (fun s => extP q s ^ K) (one_pow K)
    rw [hpow]; ring
  let invF {N : ℕ} (ρ : Cfg (n + 1) N) (p : Fin N × Fin N) : ℂ :=
    if p.1 < p.2 ∧ ρ p.2 < ρ p.1 then extE η (ρ p.2) (ρ p.1) else 1
  have hinv : (∏ p : Fin (K + L) × Fin (K + L), invF (Fin.append u τ) p) =
      pvbsCrossPhase η (pvbsSpeciesSet u) (pvbsSpeciesSet τ) *
        (∏ p : Fin K × Fin K, invF u p) * (∏ p : Fin L × Fin L, invF τ p) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_add]
    simp_rw [Fin.prod_univ_add]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hRL : (∏ x : Fin L, ∏ y : Fin K, invF (Fin.append u τ) (Fin.natAdd K x, Fin.castAdd L y)) =
        1 := Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => by
      simp only [invF, ite_eq_right_iff]; intro h; have hlt : K + x.val < y.val := h.1; omega
    have hLL : (∏ x : Fin K, ∏ y : Fin K,
          invF (Fin.append u τ) (Fin.castAdd L x, Fin.castAdd L y)) =
        ∏ p : Fin K × Fin K, invF u p := by
      rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun x _ =>
        Finset.prod_congr rfl fun y _ => by
          have hlt : (Fin.castAdd L x < Fin.castAdd L y) ↔ x < y := Iff.rfl
          simp only [invF, Fin.append_left, hlt]
    have hRR : (∏ x : Fin L, ∏ y : Fin L, invF (Fin.append u τ) (Fin.natAdd K x, Fin.natAdd K y)) =
        ∏ p : Fin L × Fin L, invF τ p := by
      rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun x _ =>
        Finset.prod_congr rfl fun y _ => by
          have hlt : (Fin.natAdd K x < Fin.natAdd K y) ↔ x < y :=
            show K + x.val < K + y.val ↔ x.val < y.val from Nat.add_lt_add_iff_left
          simp only [invF, Fin.append_right, hlt]
    have hLR : (∏ x : Fin K, ∏ y : Fin L, invF (Fin.append u τ) (Fin.castAdd L x, Fin.natAdd K y)) =
        pvbsCrossPhase η (pvbsSpeciesSet u) (pvbsSpeciesSet τ) := by
      have hsimpl (x : Fin K) (y : Fin L) :
          invF (Fin.append u τ) (Fin.castAdd L x, Fin.natAdd K y) =
            if τ y < u x then extE η (τ y) (u x) else 1 := by
        have hlt : Fin.castAdd L x < Fin.natAdd K y := by
          change x.val < K + y.val; omega
        simp only [invF, Fin.append_left, Fin.append_right, hlt, true_and]
      simp_rw [hsimpl]
      have h0 (s : Fin (n + 1)) :
          (if (0 : Fin (n + 1)) < s then extE η 0 s else 1) = 1 := by
        simp [pvbsMultiExtPhase]
      simp_rw [fun x : Fin K => prod_site_eq_prod_species hτ
        (fun s => if s < u x then extE η s (u x) else 1) (h0 (u x))]
      rw [prod_site_eq_prod_species hu
        (fun s => ∏ j ∈ pvbsSpeciesSet τ, if j.succ < s then extE η j.succ s else 1) (by simp)]
      simp [pvbsCrossPhase, pvbsMultiExtPhase, Fin.succ_lt_succ_iff]
    rw [hLL, hLR, hRL, hRR]; ring
  change (∏ x : Fin (K + L), extP q (Fin.append u τ x) ^ x.val) *
      (∏ p : Fin (K + L) × Fin (K + L), invF (Fin.append u τ) p) = _
  rw [hgeom, hinv]; unfold pvbsSplitCoeff pvbsMultiWeight; ring

/-- Exact block-splitting identity for open-chain multi-species PVBS ground states across `K + L`
sites. -/
theorem pvbsMultiOpenGroundState_append_decomp (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (K L : ℕ) (S : Finset (Fin n)) :
    ψOpen q η (K + L) S = ∑ B ∈ S.powerset, pvbsSplitCoeff q η K (S \ B) B •
      pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η L B) := by
  classical
  ext σ
  obtain ⟨⟨u, τ⟩, rfl⟩ := (Fin.appendEquiv K L).surjective σ
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  change ψOpen q η (K + L) S (Fin.append u τ) = ∑ B ∈ S.powerset,
    pvbsSplitCoeff q η K (S \ B) B *
      pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η L B) (Fin.append u τ)
  simp_rw [pvbsMultiAppendVec_append]
  change (if NoDuplicateSpecies (Fin.append u τ) ∧ pvbsSpeciesSet (Fin.append u τ) = S then
      wt q η (Fin.append u τ) else 0) =
    ∑ B ∈ S.powerset, pvbsSplitCoeff q η K (S \ B) B *
      ((if NoDuplicateSpecies u ∧ pvbsSpeciesSet u = S \ B then wt q η u else 0) *
        (if NoDuplicateSpecies τ ∧ pvbsSpeciesSet τ = B then wt q η τ else 0))
  by_cases h : NoDuplicateSpecies (Fin.append u τ) ∧ pvbsSpeciesSet (Fin.append u τ) = S
  · rw [ite_eq_left h]
    obtain ⟨hnd, hset⟩ := h; obtain ⟨hu, hτ, hdisj⟩ := (noDup_append_iff u τ).mp hnd
    rw [pvbsSpeciesSet_append] at hset
    have hBmem : pvbsSpeciesSet τ ∈ S.powerset :=
      Finset.mem_powerset.mpr (hset ▸ Finset.subset_union_right)
    have hAeq : pvbsSpeciesSet u = S \ pvbsSpeciesSet τ := by
      rw [← hset, Finset.union_sdiff_cancel_right hdisj]
    rw [Finset.sum_eq_single (pvbsSpeciesSet τ) (fun _ _ hB => by simp [hB.symm])
      (fun hnot => absurd hBmem hnot)]
    simp only [hu, hτ, hAeq, and_self, ↓reduceIte]
    rw [wt_append_of_noDup q η hu hτ, hAeq]; ring
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro B hB; by_cases h1 : NoDuplicateSpecies u ∧ pvbsSpeciesSet u = S \ B
    · by_cases h2 : NoDuplicateSpecies τ ∧ pvbsSpeciesSet τ = B
      · exfalso; exact h ⟨(noDup_append_iff u τ).mpr ⟨h1.1, h2.1,
          by rw [h1.2, h2.2]; exact Finset.sdiff_disjoint⟩,
          by rw [pvbsSpeciesSet_append, h1.2, h2.2,
            Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hB)]⟩
      · simp [h2]
    · simp [h1]

/-- Exact one-site right-extension formula for `ψ_{M+1}(S)`. -/
theorem pvbsMultiOpenGroundState_snoc_decomp (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    (M : ℕ) (S : Finset (Fin n)) :
    ψOpen q η (M + 1) S = pvbsMultiSnocVec (ψOpen q η M S) 0 +
      ∑ a ∈ S, pvbsSplitCoeff q η M (S.erase a) {a} •
        pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ := by
  classical
  have h1empty : ψOpen q η 1 ∅ =
      EuclideanSpace.single (fun _ : Fin 1 => (0 : Fin (n + 1))) (1 : ℂ) := by
    ext σ; by_cases h0 : σ 0 = 0
    · have hσ : σ = fun _ => 0 := funext fun x => by fin_cases x; exact h0
      subst hσ
      have hnd : NoDuplicateSpecies (fun _ : Fin 1 => (0 : Fin (n + 1))) :=
        fun _ _ hx => absurd rfl hx
      have hset : pvbsSpeciesSet (fun _ : Fin 1 => (0 : Fin (n + 1))) = ∅ := by
        ext i; simp [pvbsSpeciesSet, (Fin.succ_ne_zero i).symm]
      simp [pvbsMultiOpenGroundState, hnd, hset, pvbsMultiWeight, pvbsMultiExtParam]
    · have hne : σ ≠ fun _ => 0 := fun h => h0 (congrFun h 0)
      have hset : pvbsSpeciesSet σ ≠ ∅ := by
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr h0; intro he
        have : i ∈ pvbsSpeciesSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hi.symm⟩
        simp [he] at this
      simp [pvbsMultiOpenGroundState, hset, hne]
  have h1sing (a : Fin n) : ψOpen q η 1 {a} =
      EuclideanSpace.single (fun _ : Fin 1 => a.succ) (1 : ℂ) := by
    ext σ; by_cases ha : σ 0 = a.succ
    · have hσ : σ = fun _ => a.succ := funext fun x => by fin_cases x; exact ha
      subst hσ
      have hnd : NoDuplicateSpecies (fun _ : Fin 1 => a.succ) :=
        fun x y _ _ => Subsingleton.elim x y
      have hset : pvbsSpeciesSet (fun _ : Fin 1 => a.succ) = {a} := by
        ext i; simp [pvbsSpeciesSet, Fin.succ_inj, eq_comm]
      simp [pvbsMultiOpenGroundState, hnd, hset, pvbsMultiWeight, pvbsMultiExtParam]
    · have hne : σ ≠ fun _ => a.succ := fun h => ha (congrFun h 0)
      have hset : pvbsSpeciesSet σ ≠ {a} := by
        intro he; have : a ∈ pvbsSpeciesSet σ := he ▸ Finset.mem_singleton_self a
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp this).2
        rw [Subsingleton.elim x 0] at hx; exact ha hx
      simp [pvbsMultiOpenGroundState, hset, hne]
  have h1gt {B : Finset (Fin n)} (hB : 1 < B.card) : ψOpen q η 1 B = 0 := by
    ext σ; simp only [pvbsMultiOpenGroundState, WithLp.ofLp_toLp, PiLp.zero_apply, ite_eq_right_iff]
    rintro ⟨_, hset⟩
    have hle : (pvbsSpeciesSet σ).card ≤ 1 :=
      (Finset.card_le_card_of_injOn Fin.succ (fun i hi => by
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
        (fun _ _ _ _ h => Fin.succ_injective n h)).trans
        (by simp)
    rw [hset] at hle; omega
  have hmSnoc (u : MSpace n M) (c : Fin (n + 1)) :
      pvbsMultiAppendVec u (EuclideanSpace.single (fun _ : Fin 1 => c) (1 : ℂ)) =
        pvbsMultiSnocVec u c := by
    ext σ; obtain ⟨⟨d, τ⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (M + 1) => Fin (n + 1)).surjective σ
    have h1 : Fin.snoc τ d = Fin.append τ (fun _ : Fin 1 => d) :=
      (Fin.append_right_eq_snoc τ (fun _ : Fin 1 => d)).symm
    change pvbsMultiAppendVec u _ (Fin.snoc τ d) = pvbsMultiSnocVec u c (Fin.snoc τ d)
    rw [h1, pvbsMultiAppendVec_append, ← h1, pvbsMultiSnocVec_snoc]
    have heq : (fun _ : Fin 1 => d) = (fun _ : Fin 1 => c) ↔ d = c :=
      ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩
    simp [heq]
  rw [pvbsMultiOpenGroundState_append_decomp q η M 1 S]
  have hfilt : (∑ B ∈ S.powerset, pvbsSplitCoeff q η M (S \ B) B •
        pvbsMultiAppendVec (ψOpen q η M (S \ B)) (ψOpen q η 1 B)) =
      ∑ B ∈ S.powerset.filter (fun B => B.card ≤ 1), pvbsSplitCoeff q η M (S \ B) B •
        pvbsMultiAppendVec (ψOpen q η M (S \ B)) (ψOpen q η 1 B) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hnot => ?_
    have hgt : 1 < B.card := by
      simp only [Finset.mem_filter, hB, true_and, not_le] at hnot; exact hnot
    rw [h1gt hgt]; ext σ; simp [pvbsMultiAppendVec]
  have hpart : S.powerset.filter (fun B => B.card ≤ 1) =
      insert ∅ (S.image fun a => ({a} : Finset (Fin n))) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hBS, hcard⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨a, Finset.singleton_subset_iff.mp hBS, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · simp
      · exact ⟨Finset.singleton_subset_iff.mpr ha, by simp⟩
  rw [hfilt, hpart, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h), Finset.sdiff_empty,
    show pvbsSplitCoeff q η M S ∅ = 1 by simp [pvbsSplitCoeff, pvbsCrossPhase], one_smul, h1empty,
    hmSnoc]
  congr 1; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sdiff_singleton_eq_erase, h1sing, hmSnoc]

/-- Exact self-inner-product identity `⟪ψ_L(T), ψ_L(T)⟫ = Z_L(T)`. -/
theorem inner_pvbsMultiOpenGroundState_self (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (L : ℕ) (T : Finset (Fin n)) :
    ⟪ψOpen q η L T, ψOpen q η L T⟫_ℂ = (pvbsPartitionFn q L T : ℂ) := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, pvbsMultiOpenGroundState, pvbsPartitionFn,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_; split_ifs with h
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pvbsMultiWeight, norm_mul, mul_pow,
      show ‖∏ p : Fin L × Fin L,
        if p.1 < p.2 ∧ σ p.2 < σ p.1 then extE η (σ p.2) (σ p.1) else 1‖ = 1 by
      rw [norm_prod]; refine Finset.prod_eq_one fun p _ => ?_; split_ifs
      · exact Fin.cases (by simp [pvbsMultiExtPhase])
          (fun i => Fin.cases (by simp [pvbsMultiExtPhase]) (hη.norm_eq_one i) (σ p.1)) (σ p.2)
      · exact norm_one, one_pow, mul_one, norm_prod, ← Finset.prod_pow]
    push_cast; refine Finset.prod_congr rfl fun x _ => ?_
    rw [norm_pow, Complex.ofReal_pow, ← pow_mul, ← pow_mul, mul_comm x.val 2]
  · simp

theorem norm_sq_pvbsMultiOpenGroundState (q : Fin n → ℂ) {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (L : ℕ) (T : Finset (Fin n)) :
    ‖ψOpen q η L T‖ ^ 2 = pvbsPartitionFn q L T :=
  Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ψOpen q η L T)).symm.trans
      (inner_pvbsMultiOpenGroundState_self q hη L T)

theorem pvbsPartitionFn_nonneg (q : Fin n → ℂ) (L : ℕ) (T : Finset (Fin n)) :
    0 ≤ pvbsPartitionFn q L T :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem pvbsPartitionFn_pos {q : Fin n → ℂ} (hq : ∀ i, q i ≠ 0) {L : ℕ}
    {T : Finset (Fin n)} (hT : T.card ≤ L) : 0 < pvbsPartitionFn q L T := by
  rw [← norm_sq_pvbsMultiOpenGroundState q (isPVBSExchangePhase_one n) L T]
  exact sq_pos_of_pos (norm_pos_iff.mpr (pvbsMultiOpenGroundState_ne_zero hq
    (isPVBSExchangePhase_one n) hT))

theorem pvbsPartitionFn_empty (q : Fin n → ℂ) (L : ℕ) : pvbsPartitionFn q L ∅ = 1 := by
  classical
  have h1 : ∀ σ : Cfg (n + 1) L, (NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = ∅) ↔ σ = 0 := fun σ =>
    ⟨fun h => funext fun x => by
        by_contra hx; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
        have : i ∈ pvbsSpeciesSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
        simp [h.2] at this,
     fun h => h ▸ ⟨fun _ _ hx => absurd rfl hx, by
        ext i; simp [pvbsSpeciesSet, (Fin.succ_ne_zero i).symm]⟩⟩
  unfold pvbsPartitionFn; simp_rw [h1]
  rw [Finset.sum_eq_single (0 : Cfg (n + 1) L) (fun σ _ hσ => by simp [hσ]) (by simp)]
  simp [pvbsMultiExtParam]

/-- Exact block-splitting identity for the partition function `Z_{K+L}(S)`. -/
theorem pvbsPartitionFn_add (q : Fin n → ℂ) (K L : ℕ) (S : Finset (Fin n)) :
    pvbsPartitionFn q (K + L) S = ∑ B ∈ S.powerset,
      (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q L B := by
  have hη := isPVBSExchangePhase_one n
  have h := norm_sq_pvbsMultiOpenGroundState q hη (K + L) S
  rw [pvbsMultiOpenGroundState_append_decomp q _ K L S] at h
  rw [← h, norm_sq_sum_of_inner_eq_zero fun B₁ _ B₂ _ hne => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiAppendVec,
        inner_pvbsMultiOpenGroundState_eq_zero q _ L hne, mul_zero, mul_zero, mul_zero]]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [norm_smul, mul_pow, norm_pvbsSplitCoeff hη, norm_pvbsMultiAppendVec, mul_pow,
    norm_sq_pvbsMultiOpenGroundState q hη, norm_sq_pvbsMultiOpenGroundState q hη, mul_assoc]

/-- Exact one-site recursion `Z_{M+1}(S) = Z_M(S) + ∑_{a ∈ S} ‖q a‖^{2M} Z_M(S \ {a})`. -/
theorem pvbsPartitionFn_succ (q : Fin n → ℂ) (M : ℕ) (S : Finset (Fin n)) :
    pvbsPartitionFn q (M + 1) S = pvbsPartitionFn q M S +
      ∑ a ∈ S, (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) := by
  have hη := isPVBSExchangePhase_one n
  have h := norm_sq_pvbsMultiOpenGroundState q hη (M + 1) S
  rw [pvbsMultiOpenGroundState_snoc_decomp q _ M S] at h
  have h0 : ⟪pvbsMultiSnocVec (ψOpen q (fun _ _ => 1) M S) 0,
      ∑ a ∈ S, pvbsSplitCoeff q (fun _ _ => 1) M (S.erase a) {a} •
        pvbsMultiSnocVec (ψOpen q (fun _ _ => 1) M (S.erase a)) a.succ⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_right, inner_pvbsMultiSnocVec, ite_eq_right (Fin.succ_ne_zero a).symm,
        mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← sq, ← sq, ← sq] at hpy; rw [← h, hpy]
  rw [norm_pvbsMultiSnocVec, norm_sq_pvbsMultiOpenGroundState q hη]; congr 1
  rw [norm_sq_sum_of_inner_eq_zero fun a _ b _ hab => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (fun h => hab (Fin.succ_injective n h)), mul_zero, mul_zero]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_smul, mul_pow, norm_pvbsSplitCoeff hη, Finset.prod_singleton, norm_pvbsMultiSnocVec,
    norm_sq_pvbsMultiOpenGroundState q hη]

theorem pvbsPartitionFn_le_succ (q : Fin n → ℂ) (M : ℕ) (S : Finset (Fin n)) :
    pvbsPartitionFn q M S ≤ pvbsPartitionFn q (M + 1) S := by
  rw [pvbsPartitionFn_succ]
  have hnn : 0 ≤ ∑ a ∈ S, (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q M _)
  linarith

/-! ### Section 2: Deletion and boundary-insertion bounds -/

private theorem wtSq_update_zero {L : ℕ} (q : Fin n → ℂ) (σ : Cfg (n + 1) L) {x : Fin L}
    {a : Fin n} (hx : σ x = a.succ) :
    (∏ y : Fin L, (‖extP q (σ y)‖ ^ 2) ^ y.val) =
      (‖q a‖ ^ 2) ^ x.val * ∏ y : Fin L, (‖extP q (Function.update σ x 0 y)‖ ^ 2) ^ y.val := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase univ (fun y : Fin L =>
      (‖extP q (Function.update σ x 0 y)‖ ^ 2) ^ y.val) (Finset.mem_univ x)]
  simp only [Function.update_self, pvbsMultiExtParam, Fin.cases_zero, norm_one, one_pow, one_mul,
    hx, Fin.cases_succ]
  congr 1; refine Finset.prod_congr rfl fun y hy => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]

private theorem noDup_and_set_update_zero {L : ℕ} {σ : Cfg (n + 1) L} {x : Fin L} {a : Fin n}
    (hnd : NoDuplicateSpecies σ) (hx : σ x = a.succ) :
    NoDuplicateSpecies (Function.update σ x 0) ∧
      pvbsSpeciesSet (Function.update σ x 0) = (pvbsSpeciesSet σ).erase a := by
  refine ⟨fun u v hu huv => ?_, ?_⟩
  · have hux : u ≠ x := fun h => hu (by simp [h])
    have hvx : v ≠ x := fun h => hu (by rw [huv, h, Function.update_self])
    rw [Function.update_of_ne hux] at hu huv; rw [Function.update_of_ne hvx] at huv
    exact hnd u v hu huv
  · ext i; simp only [pvbsSpeciesSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨y, hy⟩
      have hyx : y ≠ x := fun h => (Fin.succ_ne_zero i).symm (by simpa [h] using hy)
      rw [Function.update_of_ne hyx] at hy
      exact ⟨fun hia => hyx (hnd y x (hy ▸ Fin.succ_ne_zero i) (hy.trans (hia ▸ hx.symm))), y, hy⟩
    · rintro ⟨hia, y, hy⟩
      have hyx : y ≠ x := fun h => hia (Fin.succ_injective n (hy.symm.trans (h ▸ hx)))
      exact ⟨y, by rw [Function.update_of_ne hyx, hy]⟩

open Classical in
/-- Pointwise upper bound on the partition-function contribution of configurations placing species
`a` at site `x`. -/
theorem sum_wtSq_at_site_le (q : Fin n → ℂ) (L : ℕ) (S : Finset (Fin n)) {a : Fin n}
    (x : Fin L) :
    (∑ σ : Cfg (n + 1) L,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = a.succ then
        ∏ y : Fin L, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0) ≤
      (‖q a‖ ^ 2) ^ x.val * pvbsPartitionFn q L (S.erase a) := by
  let wtSq (σ : Cfg (n + 1) L) : ℝ := ∏ y : Fin L, (‖extP q (σ y)‖ ^ 2) ^ y.val
  let f : Cfg (n + 1) L → Cfg (n + 1) L := fun σ => Function.update σ x 0
  let sA : Finset (Cfg (n + 1) L) :=
    univ.filter fun σ => NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = a.succ
  let sB : Finset (Cfg (n + 1) L) :=
    univ.filter fun τ => NoDuplicateSpecies τ ∧ pvbsSpeciesSet τ = S.erase a
  have hLHS : (∑ σ : Cfg (n + 1) L,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = a.succ then wtSq σ else 0) =
      ∑ σ ∈ sA, wtSq σ := by rw [Finset.sum_filter]
  have hRHS : (‖q a‖ ^ 2) ^ x.val * pvbsPartitionFn q L (S.erase a) =
      ∑ τ ∈ sB, (‖q a‖ ^ 2) ^ x.val * wtSq τ := by
    rw [pvbsPartitionFn, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [show (∑ σ : Cfg (n + 1) L,
      if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S ∧ σ x = a.succ then
        ∏ y : Fin L, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0) = ∑ σ ∈ sA, wtSq σ from hLHS, hRHS]
  have hinj : Set.InjOn f sA := fun σ₁ h1 σ₂ h2 heq => by
    have hx1 := (Finset.mem_filter.mp h1).2.2.2; have hx2 := (Finset.mem_filter.mp h2).2.2.2
    funext y; by_cases hy : y = x
    · rw [hy, hx1, hx2]
    · simpa only [f, Function.update_of_ne hy] using congrFun heq y
  calc ∑ σ ∈ sA, wtSq σ
      = ∑ σ ∈ sA, (‖q a‖ ^ 2) ^ x.val * wtSq (f σ) :=
        Finset.sum_congr rfl fun σ hσ => wtSq_update_zero q σ (Finset.mem_filter.mp hσ).2.2.2
    _ = ∑ τ ∈ sA.image f, (‖q a‖ ^ 2) ^ x.val * wtSq τ :=
        (Finset.sum_image (f := fun τ => (‖q a‖ ^ 2) ^ x.val * wtSq τ)
          fun σ₁ h1 σ₂ h2 h => hinj h1 h2 h).symm
    _ ≤ ∑ τ ∈ sB, (‖q a‖ ^ 2) ^ x.val * wtSq τ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) (fun _ _ _ => by
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
        have hσ' := (Finset.mem_filter.mp hσ).2
        obtain ⟨hnd, hset⟩ := noDup_and_set_update_zero hσ'.1 hσ'.2.2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hnd, hset.trans (congrArg (·.erase a) hσ'.2.1)⟩

/-- On zero sites only the empty species set contributes. -/
private theorem pvbsPartitionFn_zero (q : Fin n → ℂ) (S : Finset (Fin n)) :
    pvbsPartitionFn q 0 S = if S = ∅ then 1 else 0 := by
  have h (σ : Cfg (n + 1) 0) : (NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = S) ↔ S = ∅ := by
    simp [NoDuplicateSpecies, pvbsSpeciesSet, eq_comm]
  simp [pvbsPartitionFn, h]

/-- The one-site recursion for a set with a distinguished species. -/
private theorem pvbsPartitionFn_insert_succ (q : Fin n → ℂ) (L : ℕ) {A : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ A) :
    pvbsPartitionFn q (L + 1) (insert a A) = pvbsPartitionFn q L (insert a A) +
      ((‖q a‖ ^ 2) ^ L * pvbsPartitionFn q L A +
        ∑ b ∈ A, (‖q b‖ ^ 2) ^ L * pvbsPartitionFn q L (insert a (A.erase b))) := by
  rw [pvbsPartitionFn_succ, Finset.sum_insert ha, Finset.erase_insert ha]
  congr 2
  exact Finset.sum_congr rfl fun b hb => by
    rw [Finset.erase_insert_of_ne (show a ≠ b from fun h => ha (h ▸ hb))]

/-- Deletion upper bound on the partition function:
`Z_L(insert a A) ≤ (∑_{x < L} ‖q a‖^{2x}) * Z_L(A)`. -/
theorem pvbsPartitionFn_insert_le (q : Fin n → ℂ) (L : ℕ) {A : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ A) :
    pvbsPartitionFn q L (insert a A) ≤
      (∑ x : Fin L, (‖q a‖ ^ 2) ^ x.val) * pvbsPartitionFn q L A := by
  induction L generalizing A with
  | zero => simp [pvbsPartitionFn_zero]
  | succ L ih =>
    set g := ∑ x : Fin L, (‖q a‖ ^ 2) ^ x.val with hg
    have hsum : ∑ b ∈ A, (‖q b‖ ^ 2) ^ L * pvbsPartitionFn q L (insert a (A.erase b)) ≤
        g * ∑ b ∈ A, (‖q b‖ ^ 2) ^ L * pvbsPartitionFn q L (A.erase b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih fun h => ha (Finset.mem_of_mem_erase h)) (by positivity)
    have hnn : 0 ≤ ∑ b ∈ A, (‖q b‖ ^ 2) ^ L * pvbsPartitionFn q L (A.erase b) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q L _)
    rw [pvbsPartitionFn_insert_succ q L ha, pvbsPartitionFn_succ q L A, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← hg]
    nlinarith [ih ha, mul_nonneg (pow_nonneg (sq_nonneg ‖q a‖) L) hnn]

/-- Inserting a species `a` with `1 ≤ ‖q a‖` into a set `B` with fewer than `L` elements gains
the factor `‖q a‖ ^ (2 (L - 1 - |B|))`. -/
private theorem pow_mul_pvbsPartitionFn_le_insert_of_one_le {q : Fin n → ℂ} {a : Fin n}
    (hqa : 1 ≤ ‖q a‖) {L : ℕ} {B : Finset (Fin n)} (ha : a ∉ B) (hB : B.card < L) :
    (‖q a‖ ^ 2) ^ (L - 1 - B.card) * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  induction L generalizing B with
  | zero => omega
  | succ L ih =>
    rw [pvbsPartitionFn_insert_succ q L ha, pvbsPartitionFn_succ q L B, mul_add, Finset.mul_sum]
    refine le_add_of_nonneg_of_le (pvbsPartitionFn_nonneg q L _) (add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hqa) (by omega))
        (pvbsPartitionFn_nonneg q L _)) (Finset.sum_le_sum fun b hb => ?_))
    have hc := Finset.card_erase_of_mem hb
    have hpos := Finset.card_pos.mpr ⟨b, hb⟩
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    convert ih (B := B.erase b) (fun h => ha (Finset.mem_of_mem_erase h)) (by omega) using 3
    omega

/-- Inserting a species `a` with `‖q a‖ ≤ 1` into a set `B` with fewer than `L` elements costs at
most the factor `‖q a‖ ^ (2 |B|)`. -/
private theorem pow_mul_pvbsPartitionFn_le_insert_of_le_one {q : Fin n → ℂ} {a : Fin n}
    (hqa : ‖q a‖ ≤ 1) {L : ℕ} {B : Finset (Fin n)} (ha : a ∉ B) (hB : B.card < L) :
    (‖q a‖ ^ 2) ^ B.card * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  induction L generalizing B with
  | zero => omega
  | succ L ih =>
    rw [pvbsPartitionFn_insert_succ q L ha, pvbsPartitionFn_succ q L B, mul_add, Finset.mul_sum,
      ← add_assoc]
    refine add_le_add ?_ (Finset.sum_le_sum fun b hb => ?_)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hB with h | h
      · exact (ih ha h).trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q L _)))
      · rw [h]
        exact le_add_of_nonneg_left (pvbsPartitionFn_nonneg q L _)
    · have hc := Finset.card_erase_of_mem hb
      have hpos := Finset.card_pos.mpr ⟨b, hb⟩
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hqa) (by omega))
        (pvbsPartitionFn_nonneg q L _)).trans
          (ih (fun h => ha (Finset.mem_of_mem_erase h)) (by omega))) (by positivity)

private theorem card_lt_of_notMem {B : Finset (Fin n)} {a : Fin n} (ha : a ∉ B) : B.card < n := by
  simpa using Finset.card_lt_univ_of_notMem ha

/-- Right-insertion lower bound for right-localized species (`1 < ‖q a‖`, `n ≤ L`):
`‖q a‖^{2(L - n)} * Z_L(B) ≤ Z_L(insert a B)`. -/
theorem pvbsPartitionFn_insert_ge_right {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ B) (hqa : 1 < ‖q a‖) (hL : n ≤ L) :
    (‖q a‖ ^ 2) ^ (L - n) * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  have hB := card_lt_of_notMem ha
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hqa.le) (by omega))
    (pvbsPartitionFn_nonneg q L B)).trans
      (pow_mul_pvbsPartitionFn_le_insert_of_one_le hqa.le ha (hB.trans_le hL))

/-- Left-insertion lower bound for left-localized species (`‖q a‖ < 1`, `n ≤ L`):
`‖q a‖^{2n} * Z_L(B) ≤ Z_L(insert a B)`. -/
theorem pvbsPartitionFn_insert_ge_left {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ B) (hqa : ‖q a‖ < 1) (hL : n ≤ L) :
    (‖q a‖ ^ 2) ^ n * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  have hB := card_lt_of_notMem ha
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hqa.le) hB.le) (pvbsPartitionFn_nonneg q L B)).trans
      (pow_mul_pvbsPartitionFn_le_insert_of_le_one hqa.le ha (hB.trans_le hL))

/-- Right-localized species: `Z_L(B) ≤ ‖q a‖^{2n} ‖q a‖^{-2L} Z_L(insert a B)`. -/
theorem pvbsPartitionFn_le_mul_insert_right {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)}
    {a : Fin n} (ha : a ∉ B) (hqa : 1 < ‖q a‖) (hL : n ≤ L) :
    pvbsPartitionFn q L B ≤
      ‖q a‖ ^ (2 * n) * ‖q a‖⁻¹ ^ (2 * L) * pvbsPartitionFn q L (insert a B) := by
  have h0 : 0 < ‖q a‖ := zero_lt_one.trans hqa
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    show 2 * L = 2 * (L - n) + 2 * n by omega, pow_add, pow_mul _ 2 (L - n), mul_comm, mul_assoc,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pvbsPartitionFn_insert_ge_right ha hqa hL) (by positivity)

/-- Left-localized species: `Z_L(B) ≤ ‖q a‖^{-2n} Z_L(insert a B)`. -/
theorem pvbsPartitionFn_le_mul_insert_left {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)}
    {a : Fin n} (ha : a ∉ B) (hq0 : q a ≠ 0) (hqa : ‖q a‖ < 1) (hL : n ≤ L) :
    pvbsPartitionFn q L B ≤ ‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q L (insert a B) := by
  have h0 : 0 < ‖q a‖ := norm_pos_iff.mpr hq0
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm, pow_mul]
  exact pvbsPartitionFn_insert_ge_left ha hqa hL

/-- For disjoint species sets, `Z_L(A) Z_L(C) - Z_L(A ∪ C)` is nonnegative and at most the sum over
`i ∈ A`, `j ∈ C` and sites `x` of the weights with both species at `x`. -/
theorem pvbsPartitionFn_mul_sub_union_le (q : Fin n → ℂ) (L : ℕ) {A C : Finset (Fin n)}
    (hAC : Disjoint A C) :
    pvbsPartitionFn q L (A ∪ C) ≤ pvbsPartitionFn q L A * pvbsPartitionFn q L C ∧
    pvbsPartitionFn q L A * pvbsPartitionFn q L C - pvbsPartitionFn q L (A ∪ C) ≤
      ∑ i ∈ A, ∑ j ∈ C, (∑ x : Fin L, (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val) *
        (pvbsPartitionFn q L (A.erase i) * pvbsPartitionFn q L (C.erase j)) := by
  induction L generalizing A C with
  | zero =>
    simp only [pvbsPartitionFn_zero, Finset.union_eq_empty]
    by_cases hA : A = ∅ <;> by_cases hC : C = ∅ <;> simp [hA, hC]
  | succ L ih =>
    let Z := pvbsPartitionFn q L
    let t (i : Fin n) : ℝ := (‖q i‖ ^ 2) ^ L
    let s (T : Finset (Fin n)) : ℝ := ∑ i ∈ T, t i * Z (T.erase i)
    let g (i j : Fin n) : ℝ := ∑ x : Fin L, (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val
    have hZ (T) : 0 ≤ Z T := pvbsPartitionFn_nonneg q L T
    have ht (i) : 0 ≤ t i := by positivity
    have hs (T) : 0 ≤ s T := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hZ _)
    have hg (i j) : 0 ≤ g i j := by positivity
    have hsucc (T : Finset (Fin n)) : pvbsPartitionFn q (L + 1) T = Z T + s T :=
      pvbsPartitionFn_succ q L T
    have hA (i) (hi : i ∈ A) : (A ∪ C).erase i = A.erase i ∪ C := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hAC hi)]
    have hC (j) (hj : j ∈ C) : (A ∪ C).erase j = A ∪ C.erase j := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hAC hj)]
    have hsU : s (A ∪ C) = ∑ i ∈ A, t i * Z (A.erase i ∪ C) + ∑ j ∈ C, t j * Z (A ∪ C.erase j) := by
      simp only [s]
      rw [Finset.sum_union hAC]
      exact congrArg₂ _ (Finset.sum_congr rfl fun i hi => by rw [hA i hi])
        (Finset.sum_congr rfl fun j hj => by rw [hC j hj])
    have ihA (i) := ih (hAC.mono_left (Finset.erase_subset i A))
    have ihC (j) := ih (hAC.mono_right (Finset.erase_subset j C))
    simp only [hsucc, hsU]
    constructor
    · have h1 : ∑ i ∈ A, t i * Z (A.erase i ∪ C) ≤ s A * Z C := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ihA i).1 (ht i)
      have h2 : ∑ j ∈ C, t j * Z (A ∪ C.erase j) ≤ Z A * s C := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ihC j).1 (ht j)
      nlinarith [(ih hAC).1, mul_nonneg (hs A) (hs C)]
    · have h1 : s A * Z C - ∑ i ∈ A, t i * Z (A.erase i ∪ C) ≤
          ∑ i ∈ A, ∑ j ∈ C, g i j * (s (A.erase i) * Z (C.erase j)) := by
        calc s A * Z C - ∑ i ∈ A, t i * Z (A.erase i ∪ C)
            = ∑ a ∈ A, t a * (Z (A.erase a) * Z C - Z (A.erase a ∪ C)) := by
              simp only [s, Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ a ∈ A, ∑ i ∈ A.erase a, ∑ j ∈ C,
                t a * (g i j * (Z ((A.erase a).erase i) * Z (C.erase j))) :=
              Finset.sum_le_sum fun a _ => by
                simp only [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (ihA a).2 (ht a)
          _ = _ := by
              rw [Finset.sum_comm' (t' := A) (s' := fun i => A.erase i)
                (by simp only [Finset.mem_erase]; tauto)]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [s, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by rw [Finset.erase_right_comm]; ring
      have h2 : Z A * s C - ∑ j ∈ C, t j * Z (A ∪ C.erase j) ≤
          ∑ i ∈ A, ∑ j ∈ C, g i j * (Z (A.erase i) * s (C.erase j)) := by
        calc Z A * s C - ∑ j ∈ C, t j * Z (A ∪ C.erase j)
            = ∑ c ∈ C, t c * (Z A * Z (C.erase c) - Z (A ∪ C.erase c)) := by
              simp only [s, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ c ∈ C, ∑ i ∈ A, ∑ j ∈ C.erase c,
                t c * (g i j * (Z (A.erase i) * Z ((C.erase c).erase j))) :=
              Finset.sum_le_sum fun c _ => by
                simp only [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (ihC c).2 (ht c)
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm' (t' := C) (s' := fun j => C.erase j)
                (by simp only [Finset.mem_erase]; tauto)]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [s, Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by rw [Finset.erase_right_comm]; ring
      have h3 : s A * s C =
          ∑ i ∈ A, ∑ j ∈ C, t i * t j * (Z (A.erase i) * Z (C.erase j)) := by
        simp only [s, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      calc (Z A + s A) * (Z C + s C) - (Z (A ∪ C) + (∑ i ∈ A, t i * Z (A.erase i ∪ C) +
              ∑ j ∈ C, t j * Z (A ∪ C.erase j)))
          = (Z A * Z C - Z (A ∪ C)) + (s A * Z C - ∑ i ∈ A, t i * Z (A.erase i ∪ C)) +
              (Z A * s C - ∑ j ∈ C, t j * Z (A ∪ C.erase j)) + s A * s C := by ring
        _ ≤ _ := add_le_add (add_le_add (add_le_add (ih hAC).2 h1) h2) h3.le
        _ ≤ _ := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            change g i j * (Z (A.erase i) * Z (C.erase j)) + _ + _ + _ ≤ (g i j + t i * t j) * _
            have := mul_nonneg (mul_nonneg (ht i) (ht j))
              (mul_nonneg (hZ (A.erase i)) (hs (C.erase j)))
            have := mul_nonneg (mul_nonneg (ht i) (ht j))
              (mul_nonneg (hs (A.erase i)) (hZ (C.erase j)))
            have := mul_nonneg (add_nonneg (hg i j) (mul_nonneg (ht i) (ht j)))
              (mul_nonneg (hs (A.erase i)) (hs (C.erase j)))
            nlinarith

end MPSTensor
