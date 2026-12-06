/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies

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

open scoped BigOperators InnerProductSpace ComplexOrder
open ManyBody
open Finset (univ)

namespace MPSTensor

variable {n : ℕ}

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase
local notation "wt" => pvbsMultiWeight
local notation "ψOpen" => pvbsMultiOpenGroundState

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

private theorem prod_extP_of_noDup {L : ℕ} {f : ℂ → ℂ} (hf0 : f 1 = 1) (q : Fin n → ℂ)
    {τ : Cfg (n + 1) L} (hτ : NoDuplicateSpecies τ) :
    ∏ y : Fin L, f (extP q (τ y)) = ∏ j ∈ pvbsSpeciesSet τ, f (q j) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun y : Fin L => τ y ≠ 0)]
  have hzero : ∏ y ∈ univ.filter (fun y : Fin L => ¬ τ y ≠ 0), f (extP q (τ y)) = 1 :=
    Finset.prod_eq_one fun y hy => by
      have h0 : τ y = 0 := not_not.mp (Finset.mem_filter.mp hy).2
      simp [h0, pvbsMultiExtParam, hf0]
  rw [hzero, mul_one]
  refine Finset.prod_bij (fun y hy => (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y,
      (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose_spec.symm⟩)
    (fun y₁ hy₁ y₂ hy₂ heq => hτ y₁ y₂ (Finset.mem_filter.mp hy₁).2
      ((Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy₁).2).choose_spec.symm.trans
        (congrArg Fin.succ heq |>.trans
          (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy₂).2).choose_spec)))
    (fun j hj => by
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ Fin.succ_ne_zero j⟩,
        Fin.succ_injective n
          ((Fin.exists_succ_eq.mpr (hy ▸ Fin.succ_ne_zero j)).choose_spec.trans hy)⟩)
    (fun y hy => by
      set j := (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose
      have hj : j.succ = τ y := (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose_spec
      rw [← hj]; rfl)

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
      rw [← Finset.prod_pow]; exact prod_extP_of_noDup (f := fun z => z ^ K) (one_pow K) q hτ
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
      have hinner (x : Fin K) :
          (∏ y : Fin L, if τ y < u x then extE η (τ y) (u x) else 1) =
            if hx : u x ≠ 0 then
              ∏ j ∈ pvbsSpeciesSet τ,
                if j < (Fin.exists_succ_eq.mpr hx).choose then
                  η j (Fin.exists_succ_eq.mpr hx).choose else 1
            else 1 := by
        split_ifs with hx
        · set i := (Fin.exists_succ_eq.mpr hx).choose
          have hi : i.succ = u x := (Fin.exists_succ_eq.mpr hx).choose_spec
          rw [← Finset.prod_filter_mul_prod_filter_not univ (fun y : Fin L => τ y ≠ 0)]
          have h0 : (∏ y ∈ univ.filter (fun y : Fin L => ¬ τ y ≠ 0),
              if τ y < u x then extE η (τ y) (u x) else 1) = 1 :=
            Finset.prod_eq_one fun y hy => by
              have hty : τ y = 0 := not_not.mp (Finset.mem_filter.mp hy).2
              simp [hty, pvbsMultiExtPhase]
          rw [h0, mul_one]
          refine Finset.prod_bij
            (fun y hy => (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose)
            (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y,
              (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose_spec.symm⟩)
            (fun y₁ hy₁ y₂ hy₂ heq => hτ y₁ y₂ (Finset.mem_filter.mp hy₁).2
              ((Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy₁).2).choose_spec.symm.trans
                (congrArg Fin.succ heq |>.trans
                  (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy₂).2).choose_spec)))
            (fun j hj => by
              obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hj).2
              exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ Fin.succ_ne_zero j⟩,
                Fin.succ_injective n
                  ((Fin.exists_succ_eq.mpr (hy ▸ Fin.succ_ne_zero j)).choose_spec.trans hy)⟩)
            (fun y hy => by
              set j := (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose
              have hj : j.succ = τ y :=
                (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hy).2).choose_spec
              rw [← hj, ← hi]; simp [pvbsMultiExtPhase, Fin.succ_lt_succ_iff])
        · push Not at hx; exact Finset.prod_eq_one fun y _ => by simp [hx]
      simp_rw [hinner]
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun x : Fin K => u x ≠ 0)]
      have h0 : (∏ x ∈ univ.filter (fun x : Fin K => ¬ u x ≠ 0),
          if hx : u x ≠ 0 then
            ∏ j ∈ pvbsSpeciesSet τ,
              if j < (Fin.exists_succ_eq.mpr hx).choose then
                η j (Fin.exists_succ_eq.mpr hx).choose else 1
          else 1) = 1 :=
        Finset.prod_eq_one fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [h0, mul_one]; unfold pvbsCrossPhase
      refine Finset.prod_bij
        (fun x hx => (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx).2).choose)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,
          (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx).2).choose_spec.symm⟩)
        (fun x₁ hx₁ x₂ hx₂ heq => hu x₁ x₂ (Finset.mem_filter.mp hx₁).2
          ((Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx₁).2).choose_spec.symm.trans
            (congrArg Fin.succ heq |>.trans
              (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx₂).2).choose_spec)))
        (fun i hi => by
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ Fin.succ_ne_zero i⟩,
            Fin.succ_injective n
              ((Fin.exists_succ_eq.mpr (hx ▸ Fin.succ_ne_zero i)).choose_spec.trans hx)⟩)
        (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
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
  have hsq : ‖pvbsMultiAppendVec (ψOpen q (fun _ _ => 1) K (S \ B))
        (ψOpen q (fun _ _ => 1) L B)‖ ^ 2 =
      pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q L B := Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (pvbsMultiAppendVec (ψOpen q (fun _ _ => 1) K (S \ B))
        (ψOpen q (fun _ _ => 1) L B))).symm.trans ?_
    rw [inner_pvbsMultiAppendVec, inner_pvbsMultiOpenGroundState_self q hη,
      inner_pvbsMultiOpenGroundState_self q hη]; push_cast; rfl
  rw [norm_smul, mul_pow, norm_pvbsSplitCoeff hη, hsq, mul_assoc]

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
  have hn0 : ‖pvbsMultiSnocVec (ψOpen q (fun _ _ => 1) M S) 0‖ ^ 2 = pvbsPartitionFn q M S :=
    Complex.ofReal_injective <| by
      rw [Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (pvbsMultiSnocVec (ψOpen q (fun _ _ => 1) M S) 0)).symm.trans ?_
      rw [inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη]
  rw [hn0]; congr 1
  rw [norm_sq_sum_of_inner_eq_zero fun a _ b _ hab => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (fun h => hab (Fin.succ_injective n h)), mul_zero, mul_zero]]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hna : ‖pvbsMultiSnocVec (ψOpen q (fun _ _ => 1) M (S.erase a)) a.succ‖ ^ 2 =
      pvbsPartitionFn q M (S.erase a) := Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (pvbsMultiSnocVec (ψOpen q (fun _ _ => 1) M (S.erase a)) a.succ)).symm.trans ?_
    rw [inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη]
  rw [norm_smul, mul_pow, norm_pvbsSplitCoeff hη, Finset.prod_singleton, hna]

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

private theorem noDup_and_set_update_succ {L : ℕ} {τ : Cfg (n + 1) L} {x : Fin L} {a : Fin n}
    (hnd : NoDuplicateSpecies τ) (ha : a ∉ pvbsSpeciesSet τ) (hx : τ x = 0) :
    NoDuplicateSpecies (Function.update τ x a.succ) ∧
      pvbsSpeciesSet (Function.update τ x a.succ) = insert a (pvbsSpeciesSet τ) := by
  have hnot (y : Fin L) : τ y ≠ a.succ := fun hy =>
    ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy⟩)
  refine ⟨fun u v hu huv => ?_, ?_⟩
  · by_cases hux : u = x <;> by_cases hvx : v = x
    · exact hux.trans hvx.symm
    · exfalso; rw [hux, Function.update_self, Function.update_of_ne hvx] at huv
      exact hnot v huv.symm
    · exfalso; rw [hvx, Function.update_self, Function.update_of_ne hux] at huv
      exact hnot u huv
    · rw [Function.update_of_ne hux] at hu huv; rw [Function.update_of_ne hvx] at huv
      exact hnd u v hu huv
  · ext i; simp only [pvbsSpeciesSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨y, hy⟩; by_cases hyx : y = x
      · left; rw [hyx, Function.update_self] at hy; exact (Fin.succ_injective n hy).symm
      · right; rw [Function.update_of_ne hyx] at hy; exact ⟨y, hy⟩
    · rintro (rfl | ⟨y, hy⟩)
      · exact ⟨x, Function.update_self x i.succ τ⟩
      · have hyx : y ≠ x := fun h => Fin.succ_ne_zero i (hy.symm.trans (h ▸ hx))
        exact ⟨y, by rw [Function.update_of_ne hyx, hy]⟩

open Classical in
/-- Pointwise upper bound on the partition-function contribution of configurations placing species
`a` at site `x`. -/
theorem sum_wtSq_at_site_le (q : Fin n → ℂ) (L : ℕ) (S : Finset (Fin n)) {a : Fin n}
    (_ha : a ∈ S) (x : Fin L) :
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

/-- Deletion upper bound on the partition function:
`Z_L(insert a A) ≤ (∑_{x < L} ‖q a‖^{2x}) * Z_L(A)`. -/
theorem pvbsPartitionFn_insert_le (q : Fin n → ℂ) (L : ℕ) {A : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ A) :
    pvbsPartitionFn q L (insert a A) ≤
      (∑ x : Fin L, (‖q a‖ ^ 2) ^ x.val) * pvbsPartitionFn q L A := by
  classical
  have heq : pvbsPartitionFn q L (insert a A) =
      ∑ x : Fin L, ∑ σ : Cfg (n + 1) L,
        if NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = insert a A ∧ σ x = a.succ then
          ∏ y : Fin L, (‖extP q (σ y)‖ ^ 2) ^ y.val else 0 := by
    rw [Finset.sum_comm]; unfold pvbsPartitionFn
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = insert a A
    · rw [ite_eq_left h]
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp (h.2 ▸ Finset.mem_insert_self a A)).2
      rw [Finset.sum_eq_single x₀ (fun x _ hne => ite_eq_right
          (fun (h' : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = insert a A ∧ σ x = a.succ) =>
            hne (h.1 x x₀ (h'.2.2 ▸ Fin.succ_ne_zero a) (h'.2.2.trans hx₀.symm))))
          (fun hnot => absurd (Finset.mem_univ x₀) hnot),
        ite_eq_left ⟨h.1, h.2, hx₀⟩]
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      exact fun x _ => ite_eq_right
        (fun (h' : NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = insert a A ∧ σ x = a.succ) =>
          h ⟨h'.1, h'.2.1⟩)
  rw [heq, Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => by
    simpa only [Finset.erase_insert ha] using
      sum_wtSq_at_site_le q L (insert a A) (Finset.mem_insert_self a A) x

private theorem card_nonzero_eq_speciesSet_card {L : ℕ} {τ : Cfg (n + 1) L}
    (hnd : NoDuplicateSpecies τ) :
    (univ.filter fun x : Fin L => τ x ≠ 0).card = (pvbsSpeciesSet τ).card := by
  classical
  refine Finset.card_bij (fun x hx => (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx).2).choose)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,
      (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx).2).choose_spec.symm⟩)
    (fun x₁ hx₁ x₂ hx₂ heq => hnd x₁ x₂ (Finset.mem_filter.mp hx₁).2
      ((Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx₁).2).choose_spec.symm.trans
        (congrArg Fin.succ heq |>.trans
          (Fin.exists_succ_eq.mpr (Finset.mem_filter.mp hx₂).2).choose_spec)))
    (fun i hi => by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ Fin.succ_ne_zero i⟩,
        Fin.succ_injective n
          ((Fin.exists_succ_eq.mpr (hx ▸ Fin.succ_ne_zero i)).choose_spec.trans hx)⟩)

private theorem exists_zero_site_of_notMem {L : ℕ} {B : Finset (Fin n)} {a : Fin n} (ha : a ∉ B)
    (hL : n ≤ L) {τ : Cfg (n + 1) L} (hnd : NoDuplicateSpecies τ) (hset : pvbsSpeciesSet τ = B) :
    (univ.filter fun x : Fin L => τ x = 0).Nonempty := by
  classical
  have hlt : B.card < n := by
    have hss : B ⊂ (univ : Finset (Fin n)) :=
      Finset.ssubset_univ_iff.mpr fun h => ha (by rw [h]; exact Finset.mem_univ a)
    simpa using Finset.card_lt_card hss
  have hdisj : Disjoint (univ.filter fun x : Fin L => τ x = 0)
      (univ.filter fun x : Fin L => τ x ≠ 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : (univ.filter fun x : Fin L => τ x = 0) ∪
      (univ.filter fun x : Fin L => τ x ≠ 0) = univ := by
    ext x; simp [em]
  have hcompl := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcompl
  rw [card_nonzero_eq_speciesSet_card hnd, hset] at hcompl
  exact Finset.card_pos.mp (by omega)

open Classical in
private theorem pvbsPartitionFn_insert_ge_of_choice {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)}
    {a : Fin n} (ha : a ∉ B) {c : ℝ} (y : Cfg (n + 1) L → Fin L)
    (hy : ∀ τ : Cfg (n + 1) L, NoDuplicateSpecies τ → pvbsSpeciesSet τ = B →
      τ (y τ) = 0 ∧ c ≤ (‖q a‖ ^ 2) ^ (y τ).val) :
    c * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  let wtSq (σ : Cfg (n + 1) L) : ℝ := ∏ x : Fin L, (‖extP q (σ x)‖ ^ 2) ^ x.val
  let sB : Finset (Cfg (n + 1) L) :=
    univ.filter fun τ => NoDuplicateSpecies τ ∧ pvbsSpeciesSet τ = B
  let sI : Finset (Cfg (n + 1) L) :=
    univ.filter fun σ => NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = insert a B
  let φ (τ : Cfg (n + 1) L) : Cfg (n + 1) L := Function.update τ (y τ) a.succ
  have hmem (τ : Cfg (n + 1) L) (hτ : τ ∈ sB) : φ τ ∈ sI := by
    obtain ⟨hnd, hset⟩ := (Finset.mem_filter.mp hτ).2
    obtain ⟨hnd', hset'⟩ := noDup_and_set_update_succ hnd (hset.symm ▸ ha) (hy τ hnd hset).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd', hset'.trans (by rw [hset])⟩
  have hinj : Set.InjOn φ sB := fun τ₁ h₁ τ₂ h₂ heq => by
    obtain ⟨hnd₁, hset₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hnd₂, hset₂⟩ := (Finset.mem_filter.mp h₂).2
    have hyEq : y τ₁ = y τ₂ := by
      by_contra hne
      have hval := congrFun heq (y τ₁)
      simp only [φ, Function.update_self, Function.update_of_ne hne] at hval
      exact ha (hset₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y τ₁, hval.symm⟩)
    funext z; by_cases hz : z = y τ₁
    · rw [hz, (hy τ₁ hnd₁ hset₁).1, hyEq, (hy τ₂ hnd₂ hset₂).1]
    · simpa only [φ, Function.update_of_ne hz, Function.update_of_ne (hyEq ▸ hz)] using
        congrFun heq z
  have hL : c * pvbsPartitionFn q L B = ∑ τ ∈ sB, c * wtSq τ := by
    rw [pvbsPartitionFn, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  have hR : pvbsPartitionFn q L (insert a B) = ∑ σ ∈ sI, wtSq σ := by
    rw [pvbsPartitionFn, Finset.sum_filter]
  rw [hL, hR]
  calc ∑ τ ∈ sB, c * wtSq τ
      ≤ ∑ τ ∈ sB, wtSq (φ τ) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        obtain ⟨hnd, hset⟩ := (Finset.mem_filter.mp hτ).2
        obtain ⟨hy0, hcle⟩ := hy τ hnd hset
        have hwt : wtSq (φ τ) = (‖q a‖ ^ 2) ^ (y τ).val * wtSq τ := by
          have h1 := wtSq_update_zero q (φ τ) (Function.update_self (y τ) a.succ τ)
          rwa [show Function.update (φ τ) (y τ) 0 = τ by
            simp [φ, Function.update_idem, hy0]] at h1
        rw [hwt]
        exact mul_le_mul_of_nonneg_right hcle (Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∑ σ ∈ sB.image φ, wtSq σ :=
        (Finset.sum_image (f := wtSq) fun τ₁ h₁ τ₂ h₂ h => hinj h₁ h₂ h).symm
    _ ≤ ∑ σ ∈ sI, wtSq σ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun σ hσ => by obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hσ; exact hmem τ hτ)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)

/-- Right-insertion lower bound for right-localized species (`1 < ‖q a‖`, `n ≤ L`):
`‖q a‖^{2(L - n)} * Z_L(B) ≤ Z_L(insert a B)`. -/
theorem pvbsPartitionFn_insert_ge_right {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ B) (hqa : 1 < ‖q a‖) (hL : n ≤ L) :
    (‖q a‖ ^ 2) ^ (L - n) * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  classical
  refine pvbsPartitionFn_insert_ge_of_choice ha
    (fun τ => if h : (univ.filter fun x : Fin L => τ x = 0).Nonempty then
      (univ.filter fun x : Fin L => τ x = 0).max' h else ⟨0, by have := Fin.pos a; omega⟩)
    fun τ hnd hset => ?_
  have hne := exists_zero_site_of_notMem ha hL hnd hset
  set y := (univ.filter fun x : Fin L => τ x = 0).max' hne
  simp only [dite_eq_left hne]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, pow_le_pow_right₀ (by nlinarith) ?_⟩
  have hsub : (univ.filter fun z : Fin L => y < z) ⊆ (univ.filter fun z : Fin L => τ z ≠ 0) :=
    fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => not_lt_of_ge
      (Finset.le_max' _ z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
      (Finset.mem_filter.mp hz).2⟩
  have hcard : (univ.filter fun z : Fin L => y < z).card = L - y.val - 1 := by
    rw [← Nat.card_Ioo y.val L]
    exact Finset.card_bij (fun z _ => z.val)
      (fun z hz => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hz).2, z.isLt⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_Ioo.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hk).1⟩, rfl⟩)
  have hltB : B.card < n := by
    have hss : B ⊂ (univ : Finset (Fin n)) :=
      Finset.ssubset_univ_iff.mpr fun h => ha (by rw [h]; exact Finset.mem_univ a)
    simpa using Finset.card_lt_card hss
  have hle := (Finset.card_le_card hsub).trans_eq (card_nonzero_eq_speciesSet_card hnd)
  rw [hcard, hset] at hle; omega

/-- Left-insertion lower bound for left-localized species (`‖q a‖ < 1`, `n ≤ L`):
`‖q a‖^{2n} * Z_L(B) ≤ Z_L(insert a B)`. -/
theorem pvbsPartitionFn_insert_ge_left {q : Fin n → ℂ} {L : ℕ} {B : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ B) (hqa : ‖q a‖ < 1) (hL : n ≤ L) :
    (‖q a‖ ^ 2) ^ n * pvbsPartitionFn q L B ≤ pvbsPartitionFn q L (insert a B) := by
  classical
  refine pvbsPartitionFn_insert_ge_of_choice ha
    (fun τ => if h : (univ.filter fun x : Fin L => τ x = 0).Nonempty then
      (univ.filter fun x : Fin L => τ x = 0).min' h else ⟨0, by have := Fin.pos a; omega⟩)
    fun τ hnd hset => ?_
  have hne := exists_zero_site_of_notMem ha hL hnd hset
  set y := (univ.filter fun x : Fin L => τ x = 0).min' hne
  simp only [dite_eq_left hne]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
    pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith [norm_nonneg (q a)]) ?_⟩
  have hsub : (univ.filter fun z : Fin L => z < y) ⊆ (univ.filter fun z : Fin L => τ z ≠ 0) :=
    fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => not_lt_of_ge
      (Finset.min'_le _ z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
      (Finset.mem_filter.mp hz).2⟩
  have hcard : (univ.filter fun z : Fin L => z < y).card = y.val := by
    rw [← Finset.card_range y.val]
    exact Finset.card_bij (fun z _ => z.val)
      (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) y.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  have hle := (Finset.card_le_card hsub).trans_eq (card_nonzero_eq_speciesSet_card hnd)
  rw [hcard, hset] at hle; exact hle.trans (by simpa using B.card_le_univ)

end MPSTensor
