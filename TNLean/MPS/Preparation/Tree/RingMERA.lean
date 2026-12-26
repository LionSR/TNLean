/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

import QICLean.Circuit.Gate.PartialIsometryDilation
public import TNLean.Algebra.CutRank
public import TNLean.MPS.Preparation.Tree.IsometryTree
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The entropy of an interval in a MERA

A MERA on a ring starts from a state on `N₀` sites. Each layer doubles the number of sites: an
isometry maps every site to two neighbouring sites, and unitaries, the disentanglers, act on the
pairs of neighbouring sites that belong to different isometries. The matrices may all differ. We
prove that the state is normalized and that the entropy of `L ≥ 1` consecutive sites is at most
`(4 ⌈log₂ L⌉ + N₀) log χ` for local dimension `χ`, whatever the number of sites.

Going back by one layer halves the interval, and at each of its two ends it changes the set of sites
by at most one site before the disentanglers and by at most one site after them. This costs a factor
`χ^4` in the rank across the cut. After `⌈log₂ L⌉` layers one site is left. An interval that
contains the last and the first site of the labelling is treated through its complement, for which
the number of sites outside halves in the same way.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, lines 525 and 720]
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace MPSPreparation

/-- The matrices of one layer of a MERA act on pairs of neighbouring sites. This is the
configuration of `2N` sites on a ring as a configuration of the pairs `(2i, 2i + 1)`. -/
def evenPairs (χ N : ℕ) : (Fin (N * 2) → Fin χ) ≃ (Fin N → Fin 2 → Fin χ) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- The configuration of `2N` sites on a ring as a configuration of the pairs
`(2i + 1, 2i + 2)`. -/
def oddPairs (χ N : ℕ) : (Fin (N * 2) → Fin χ) ≃ (Fin N → Fin 2 → Fin χ) :=
  (Equiv.arrowCongr (finRotate (N * 2)).symm (Equiv.refl _)).trans (evenPairs χ N)

/-- A MERA on a ring: a unit vector on `N₀` sites, followed by layers that double the number of
sites. Each layer consists of an isometry from one site to two at every site and of a unitary at
every second pair of neighbouring sites, the disentanglers, which act across the isometries. All
matrices may differ. -/
inductive MERA (χ N₀ : ℕ) : ℕ → Type
  | top (ψ : (Fin N₀ → Fin χ) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : MERA χ N₀ N₀
  | layer {N : ℕ} (M : MERA χ N₀ N) (w : Fin N → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
      (hw : ∀ i, (w i).IsIsometry) (u : Fin N → Matrix (Fin 2 → Fin χ) (Fin 2 → Fin χ) ℂ)
      (hu : ∀ i, (u i).IsIsometry) : MERA χ N₀ (N * 2)

namespace MERA

variable {χ N₀ N : ℕ}

/-- The state after the isometries of a layer. -/
noncomputable def isometryLayer (w : Fin N → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (ψ : (Fin N → Fin χ) → ℂ) : (Fin (N * 2) → Fin χ) → ℂ :=
  fun x ↦ ∑ z : Fin N → Fin χ, (∏ i, w i (evenPairs χ N x i) (z i)) * ψ z

/-- The state after the disentanglers of a layer. -/
noncomputable def disentanglerLayer (u : Fin N → Matrix (Fin 2 → Fin χ) (Fin 2 → Fin χ) ℂ)
    (ψ : (Fin (N * 2) → Fin χ) → ℂ) : (Fin (N * 2) → Fin χ) → ℂ :=
  fun x ↦ ∑ z : Fin (N * 2) → Fin χ, (∏ i, u i (oddPairs χ N x i) (oddPairs χ N z i)) * ψ z

/-- The state of a MERA. -/
noncomputable def state : {N : ℕ} → MERA χ N₀ N → (Fin N → Fin χ) → ℂ
  | _, .top ψ _ => ψ
  | _, .layer M w _ u _ => disentanglerLayer u (isometryLayer w M.state)

/-- A product of isometries preserves the norm. -/
private lemma norm_productLayer {ι m n X Y : Type*} [Fintype ι] [Fintype m]
    [Finite n] [DecidableEq n] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → m)) (f : Y ≃ (ι → n)) (w : ι → Matrix m n ℂ) (hw : ∀ i, (w i).IsIsometry)
    (ψ : Y → ℂ) :
    star (fun x ↦ ∑ z, (∏ i, w i (e x i) (f z i)) * ψ z) ⬝ᵥ
      (fun x ↦ ∑ z, (∏ i, w i (e x i) (f z i)) * ψ z) = star ψ ⬝ᵥ ψ := by
  classical
  have := Fintype.ofFinite n
  have h (z z' : Y) : ∑ x, star (∏ i, w i (e x i) (f z i)) * ∏ i, w i (e x i) (f z' i) =
      if z = z' then 1 else 0 := by
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun i a ↦ star (w i a (f z i)) * w i a (f z' i)]
    have h1 (i : ι) : ∑ a, star (w i a (f z i)) * w i a (f z' i) =
        if f z i = f z' i then 1 else 0 := by
      have h0 := congrFun (congrFun (hw i) (f z i)) (f z' i)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h0
    simp only [h1, Finset.prod_ite_zero, Finset.mem_univ, true_implies, Finset.prod_const_one]
    exact if_congr (funext_iff.symm.trans f.injective.eq_iff) rfl rfl
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  have h2 (z' : Y) : ∑ x, star (∏ i, w i (e x i) (f z i)) * star (ψ z) *
      ((∏ i, w i (e x i) (f z' i)) * ψ z') = (if z = z' then 1 else 0) * (star (ψ z) * ψ z') := by
    rw [← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [h2]
  simp

/-- The state of a MERA is a unit vector. -/
theorem star_state_dotProduct_state (M : MERA χ N₀ N) : star M.state ⬝ᵥ M.state = 1 := by
  induction M with
  | top ψ hψ => exact hψ
  | layer M w hw u hu ih =>
    exact (norm_productLayer (oddPairs χ _) (oddPairs χ _) u hu _).trans
      ((norm_productLayer (evenPairs χ _) (Equiv.refl _) w hw _).trans ih)

/-- The state `ψ ⊗ |0…0⟩` on `2N` sites: the site `i` of `ψ` is the site `2i`, and the new sites
`2i + 1` are in the state `|0⟩`. -/
def insertZeros [NeZero χ] (ψ : (Fin N → Fin χ) → ℂ) : (Fin (N * 2) → Fin χ) → ℂ :=
  fun x ↦ if ∀ i, evenPairs χ N x i 1 = 0 then ψ fun i ↦ evenPairs χ N x i 0 else 0

/-- **The isometries of a MERA are unitaries on new sites.** The layer of isometries is a layer of
unitaries on the pairs `(2i, 2i + 1)`, applied after new sites in the state `|0⟩` have been
inserted. Together with `exists_unitary_eq_mulVec_single` for the state at the top this
generates the state of the MERA out of a product state by unitaries, of which all but the first act
on two sites. Source: arXiv:2011.12127, line 1007. -/
theorem exists_unitary_isometryLayer_eq [NeZero χ] {w : Fin N → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ}
    (hw : ∀ i, (w i).IsIsometry) :
    ∃ W : Fin N → Matrix (Fin 2 → Fin χ) (Fin 2 → Fin χ) ℂ,
      (∀ i, W i ∈ unitaryGroup (Fin 2 → Fin χ) ℂ) ∧ ∀ ψ : (Fin N → Fin χ) → ℂ,
        isometryLayer w ψ = fun x ↦ ∑ z : Fin (N * 2) → Fin χ,
          (∏ i, W i (evenPairs χ N x i) (evenPairs χ N z i)) * insertZeros ψ z := by
  obtain ⟨e, he0, he1⟩ : ∃ e : Fin χ ↪ (Fin 2 → Fin χ), (∀ a, e a 0 = a) ∧ ∀ a, e a 1 = 0 :=
    ⟨⟨fun a ↦ ![a, 0], fun a b h ↦ congrFun h 0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  choose W hW hWe using fun i ↦ exists_mem_unitaryGroup_apply_embedding_eq (hw i) e
  refine ⟨W, hW, fun ψ ↦ funext fun x ↦ ?_⟩
  refine Fintype.sum_of_injective (fun z ↦ (evenPairs χ N).symm fun i ↦ e (z i)) ?_ _ _ ?_ ?_
  · exact (evenPairs χ N).symm.injective.comp fun z z' h ↦ funext fun i ↦ e.injective (congrFun h i)
  · intro z hz
    refine mul_eq_zero_of_right _ (ite_eq_right fun h ↦ hz ⟨fun i ↦ evenPairs χ N z i 0, ?_⟩)
    refine (evenPairs χ N).symm_apply_eq.mpr (funext fun i ↦ funext fun b ↦ ?_)
    fin_cases b
    · exact he0 _
    · exact (he1 _).trans (h i).symm
  · intro z
    simp [insertZeros, hWe, he0, he1]

/-- Every normalized state is the image of `|0…0⟩` under a unitary. -/
theorem exists_unitary_eq_mulVec_single [NeZero χ] {ψ : (Fin N → Fin χ) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ U ∈ unitaryGroup (Fin N → Fin χ) ℂ, ψ = U *ᵥ Pi.single 0 1 := by
  have hV : (of fun x (_ : Unit) ↦ ψ x).IsIsometry := by
    ext a b
    simpa [Matrix.mul_apply, dotProduct] using hψ
  obtain ⟨U, hU, h⟩ := exists_mem_unitaryGroup_apply_embedding_eq hV
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨U, hU, funext fun x ↦ by rw [mulVec_single_one]; exact (h x ()).symm⟩

private lemma evenPairs_congr {x x' : Fin (N * 2) → Fin χ} {i : Fin N}
    (h : ∀ v : Fin (N * 2), v.val / 2 = i.val → x v = x' v) :
    evenPairs χ N x i = evenPairs χ N x' i := by
  funext b
  refine h _ ?_
  simp [finProdFinEquiv]
  omega

private lemma oddPairs_congr {x x' : Fin (N * 2) → Fin χ} {i : Fin N}
    (h : ∀ v : Fin (N * 2), ((finRotate (N * 2)).symm v).val / 2 = i.val → x v = x' v) :
    oddPairs χ N x i = oddPairs χ N x' i := by
  refine evenPairs_congr fun v hv ↦ h (finRotate _ v) ?_
  rwa [Equiv.symm_apply_apply]

private lemma finRotate_symm_val {n : ℕ} (v : Fin n) :
    ((finRotate n).symm v).val = if v.val = 0 then n - 1 else v.val - 1 := by
  obtain ⟨k, rfl⟩ := (finRotate n).surjective v
  rw [Equiv.symm_apply_apply]
  cases n with
  | zero => exact k.elim0
  | succ n =>
    have h1 := k.isLt
    rw [coe_finRotate]
    split_ifs with h2 h3 h3
    · simp [h2]
    · exact absurd rfl h3
    · exact h3.elim
    · exact (Nat.add_sub_cancel _ 1).symm

/-- One layer multiplies the cut rank of an interval by at most `χ ^ 4`, and halves the
interval. -/
private lemma cutRank_layer_le (ψ : (Fin N → Fin χ) → ℂ) {a b : ℕ} (hb : b ≤ N * 2)
    (hab : a / 2 < b / 2) (w : Fin N → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (u : Fin N → Matrix (Fin 2 → Fin χ) (Fin 2 → Fin χ) ℂ) :
    ManyBody.cutRank (X := fun _ ↦ Fin χ) {v : Fin (N * 2) | a ≤ v.val ∧ v.val < b}
        (disentanglerLayer u (isometryLayer w ψ)) ≤
      χ ^ 4 * ManyBody.cutRank (X := fun _ ↦ Fin χ)
        {v : Fin N | a / 2 ≤ v.val ∧ v.val < b / 2} ψ := by
  have hN : 0 < N * 2 := by omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin (N * 2) → ℕ, ρ = fun v ↦ ((finRotate (N * 2)).symm v).val :=
    ⟨_, rfl⟩
  have hρv (v : Fin (N * 2)) : ρ v = if v.val = 0 then N * 2 - 1 else v.val - 1 := by
    rw [hρ]
    exact finRotate_symm_val v
  have hρlt (v : Fin (N * 2)) : ρ v / 2 < N := by
    have := v.isLt
    rw [hρv]
    split_ifs <;> omega
  -- the two sites at the ends of the interval
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin (N * 2), v₁.val = 2 * (a / 2) := ⟨⟨2 * (a / 2), by omega⟩, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin (N * 2),
      v₂.val = if 2 * (b / 2) = N * 2 then 0 else 2 * (b / 2) :=
    ⟨⟨if 2 * (b / 2) = N * 2 then 0 else 2 * (b / 2), by split_ifs <;> omega⟩, rfl⟩
  have hne {v v' : Fin (N * 2)} (h : v ≠ v') : v.val ≠ v'.val := Fin.val_ne_of_ne h
  -- a change of the region at these two sites
  have hmove (φ : (Fin (N * 2) → Fin χ) → ℂ) (P Q : Fin (N * 2) → Prop) [DecidablePred P]
      [DecidablePred Q] (h : ∀ v, v ≠ v₁ → v ≠ v₂ → (P v ↔ Q v)) :
      ManyBody.cutRank (X := fun _ ↦ Fin χ) {v | P v} φ ≤
        χ ^ 2 * ManyBody.cutRank (X := fun _ ↦ Fin χ) {v | Q v} φ := by
    have h1 := ManyBody.cutRank_le_card_mul_of_forall_ne (D := {v | if v = v₁ then P v else Q v})
      (D' := {v | P v}) φ v₂ fun v hv ↦ by
        by_cases hv' : v = v₁
        · simp [hv']
        · simpa [hv'] using h v hv' hv
    have h2 := ManyBody.cutRank_le_card_mul_of_forall_ne (D := {v | Q v})
      (D' := {v | if v = v₁ then P v else Q v}) φ v₁ fun v hv ↦ by simp [hv]
    rw [Fintype.card_fin] at h1 h2
    exact h1.trans ((Nat.mul_le_mul_left χ h2).trans_eq (by ring))
  calc ManyBody.cutRank (X := fun _ ↦ Fin χ) {v : Fin (N * 2) | a ≤ v.val ∧ v.val < b}
        (disentanglerLayer u (isometryLayer w ψ))
      ≤ χ ^ 2 * ManyBody.cutRank (X := fun _ ↦ Fin χ)
          {v : Fin (N * 2) | a / 2 ≤ ρ v / 2 ∧ ρ v / 2 < b / 2}
          (disentanglerLayer u (isometryLayer w ψ)) := by
        refine hmove _ _ _ fun v h₁ h₂ ↦ ?_
        have h₁ := hne h₁
        have h₂ := hne h₂
        have := v.isLt
        rw [hv₁] at h₁
        rw [hv₂] at h₂
        rw [hρv]
        split_ifs at h₂ ⊢ <;> omega
    _ ≤ χ ^ 2 * ManyBody.cutRank (X := fun _ ↦ Fin χ)
          {v : Fin (N * 2) | a / 2 ≤ ρ v / 2 ∧ ρ v / 2 < b / 2} (isometryLayer w ψ) := by
        refine Nat.mul_le_mul_left _ (ManyBody.cutRank_layer_le
          {i : Fin N | a / 2 ≤ i.val ∧ i.val < b / 2} (fun v ↦ ⟨ρ v / 2, hρlt v⟩)
          (fun v ↦ ⟨ρ v / 2, hρlt v⟩) (fun v ↦ by simp) (fun v ↦ by simp)
          (fun i x z ↦ u i (oddPairs χ N x i) (oddPairs χ N z i)) fun i x x' z z' hx hz ↦ ?_)
        subst hρ
        rw [oddPairs_congr fun v hv ↦ hx v (Fin.ext hv),
          oddPairs_congr fun v hv ↦ hz v (Fin.ext hv)]
    _ ≤ χ ^ 2 * (χ ^ 2 * ManyBody.cutRank (X := fun _ ↦ Fin χ)
          {v : Fin (N * 2) | a / 2 ≤ v.val / 2 ∧ v.val / 2 < b / 2} (isometryLayer w ψ)) := by
        refine Nat.mul_le_mul_left _ (hmove _ _ _ fun v h₁ h₂ ↦ ?_)
        have h₁ := hne h₁
        have h₂ := hne h₂
        have := v.isLt
        rw [hv₁] at h₁
        rw [hv₂] at h₂
        rw [hρv]
        split_ifs at h₂ ⊢ <;> omega
    _ ≤ χ ^ 2 * (χ ^ 2 * ManyBody.cutRank (X := fun _ ↦ Fin χ)
          {v : Fin N | a / 2 ≤ v.val ∧ v.val < b / 2} ψ) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ManyBody.cutRank_layer_le
          {i : Fin N | a / 2 ≤ i.val ∧ i.val < b / 2} (fun v ↦ (⟨v.val / 2, by omega⟩ : Fin N)) id
          (fun v ↦ by simp) (fun v ↦ Iff.rfl) (fun i x z ↦ w i (evenPairs χ N x i) (z i))
          fun i x x' z z' hx hz ↦ ?_))
        rw [evenPairs_congr fun v hv ↦ hx v (Fin.ext hv), hz i rfl]
    _ = _ := by ring

private lemma top_pos (M : MERA χ N₀ N) (hN : 0 < N) : 0 < N₀ := by
  induction M with
  | top => exact hN
  | layer M _ _ _ _ ih => exact ih (by omega)

/-- The cut rank of the sites `a, …, b - 1`, by the number `L` of sites inside or outside. -/
private lemma cutRank_le_of_length (M : MERA χ N₀ N) {a b L : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (hL : 1 ≤ L) (h : L = b - a ∨ L = a + (N - b)) :
    ManyBody.cutRank (X := fun _ ↦ Fin χ) {v : Fin N | a ≤ v.val ∧ v.val < b} M.state ≤
      χ ^ (4 * Nat.clog 2 L + N₀) := by
  have hN₀ : 0 < N₀ := M.top_pos (by omega)
  have hpow {k l : ℕ} (hk : k ≠ 0) (hkl : k ≤ l) : χ ^ k ≤ χ ^ l := by
    rcases Nat.eq_zero_or_pos χ with rfl | hχ
    · simp [hk]
    · exact Nat.pow_le_pow_right hχ hkl
  -- a region that differs in one site from one of cut rank at most one
  have hone {N : ℕ} (φ : (Fin N → Fin χ) → ℂ) (D D' : Finset (Fin N)) (v : Fin N) (l : ℕ)
      (h1 : ManyBody.cutRank (X := fun _ ↦ Fin χ) D φ ≤ 1)
      (hD : ∀ v', v' ≠ v → (v' ∈ D' ↔ v' ∈ D)) :
      ManyBody.cutRank (X := fun _ ↦ Fin χ) D' φ ≤ χ ^ (l + N₀) :=
    (ManyBody.cutRank_le_card_mul_of_forall_ne φ v hD).trans <| by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_left χ h1).trans (by simpa using hpow one_ne_zero (by omega))
  induction M generalizing a b L with
  | top ψ hψ =>
    have h1 := Finset.card_le_univ ({v : Fin N₀ | a ≤ v.val ∧ v.val < b} : Finset (Fin N₀))
    rw [Fintype.card_fin] at h1
    rcases Nat.eq_zero_or_pos χ with rfl | hχ
    · have : IsEmpty (Fin N₀ → Fin 0) := ⟨fun x ↦ (x ⟨0, hN₀⟩).elim0⟩
      rw [ManyBody.cutRank_eq_zero_iff.mpr (funext fun x ↦ isEmptyElim x)]
      exact Nat.zero_le _
    · exact (ManyBody.cutRank_le_pow_card ψ).trans (Nat.pow_le_pow_right hχ (by omega))
  | @layer N M w hw u hu ih =>
    rcases Nat.lt_or_ge (a + 1) b with hab' | hab'
    swap
    · -- at most one site inside
      refine hone _ ∅ _ ⟨min a (N * 2 - 1), by omega⟩ _ (ManyBody.cutRank_empty_le_one _)
        fun v hv ↦ ?_
      have := Fin.val_ne_of_ne hv
      have := v.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      simp only at *
      omega
    rcases hL.eq_or_lt with rfl | hL2
    · -- one site outside
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (N * 2), v₀.val = if b = N * 2 then 0 else b :=
        ⟨⟨if b = N * 2 then 0 else b, by split_ifs <;> omega⟩, rfl⟩
      refine hone _ Finset.univ _ v₀ _ (ManyBody.cutRank_univ_le_one _) fun v hv ↦ ?_
      have hv := Fin.val_ne_of_ne hv
      have := v.isLt
      rw [hv₀] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      split_ifs at hv <;> omega
    · obtain ⟨L', hL', hLL, h'⟩ : ∃ L', 1 ≤ L' ∧ L' ≤ (L + 2 - 1) / 2 ∧
          (L' = b / 2 - a / 2 ∨ L' = a / 2 + (N - b / 2)) := by
        rcases h with h | h
        · exact ⟨b / 2 - a / 2, by omega, by omega, Or.inl rfl⟩
        · exact ⟨a / 2 + (N - b / 2), by omega, by omega, Or.inr rfl⟩
      have hlog : Nat.clog 2 L' + 1 ≤ Nat.clog 2 L := by
        rw [Nat.clog_of_two_le one_lt_two hL2]
        exact Nat.succ_le_succ (Nat.clog_mono_right 2 hLL)
      refine (cutRank_layer_le M.state hb (by omega) w u).trans
        ((Nat.mul_le_mul_left _ (ih (by omega) (by omega) hL' h')).trans ?_)
      rw [← pow_add]
      exact hpow (by omega) (by omega)

/-- The cut rank of the `L ≥ 1` consecutive sites `a, a + 1, …` of the ring. -/
theorem cutRank_interval_le (M : MERA χ N₀ N) (a : Fin N) {L : ℕ} (hL : 1 ≤ L) :
    ManyBody.cutRank (X := fun _ ↦ Fin χ) {v : Fin N | (v - a).val < L} M.state ≤
      χ ^ (4 * Nat.clog 2 L + N₀) := by
  have ha := a.isLt
  have hsub (v : Fin N) :
      (v - a).val = if a.val ≤ v.val then v.val - a.val else N - a.val + v.val := by
    have := v.isLt
    rw [Fin.sub_def]
    simp only
    split_ifs with h
    · rw [show N - a.val + v.val = (v.val - a.val) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rcases Nat.lt_or_ge N (a.val + L) with h | h
  · rcases Nat.lt_or_ge L N with hLN | hLN
    · -- the complement does not contain the last site
      rw [← ManyBody.cutRank_compl]
      convert M.cutRank_le_of_length (a := a.val + L - N) (b := a.val) (L := L) (by omega) ha.le hL
        (Or.inr (by omega)) using 2
      ext v
      have := v.isLt
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, hsub]
      split_ifs <;> omega
    · have h1 : ({v : Fin N | (v - a).val < L} : Finset (Fin N)) = Finset.univ :=
        Finset.filter_true_of_mem fun v _ ↦ (v - a).isLt.trans_le hLN
      rw [h1]
      refine (ManyBody.cutRank_univ_le_one _).trans (Nat.one_le_pow _ _ ?_)
      rcases Nat.eq_zero_or_pos χ with rfl | hχ
      · have h2 := M.star_state_dotProduct_state
        have : IsEmpty (Fin N → Fin 0) := ⟨fun x ↦ (x a).elim0⟩
        simp [dotProduct] at h2
      · exact hχ
  · convert M.cutRank_le_of_length (a := a.val) (b := a.val + L) (L := L) (by omega) h hL
      (Or.inl (by omega)) using 2
    ext v
    have := v.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub]
    split_ifs <;> omega

/-- **The entropy of an interval in a MERA grows at most logarithmically with its length.** In a
MERA with `N₀` sites at the top and local dimension `χ`, the von Neumann entropy of `L ≥ 1`
consecutive sites of the ring is at most `(4 ⌈log₂ L⌉ + N₀) log χ`, whatever the number of sites.
Source: CPGSV21, line 720. -/
theorem vonNeumannEntropy_interval_le (M : MERA χ N₀ N) (a : Fin N) {L : ℕ} (hL : 1 ≤ L) :
    vonNeumannEntropy (ManyBody.regionMatrix (β := fun _ ↦ Fin χ)
        (vecMulVec M.state (star M.state)) {v : Fin N | (v - a).val < L})
      (ManyBody.regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star _) _).isHermitian ≤
      (4 * Nat.clog 2 L + N₀ : ℕ) * Real.log χ := by
  refine (ManyBody.vonNeumannEntropy_regionMatrix_le_log_cutRank _
    M.star_state_dotProduct_state).trans ?_
  rw [← Real.log_pow, ← Nat.cast_pow]
  refine Real.log_le_log (Nat.cast_pos.mpr (ManyBody.cutRank_pos ?_))
    (Nat.cast_le.mpr (M.cutRank_interval_le a hL))
  intro h
  simpa [h] using M.star_state_dotProduct_state

end MERA

end MPSPreparation
