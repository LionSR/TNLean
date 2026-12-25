/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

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
`χ^4` in the rank across the cut. After `⌈log₂ L⌉` layers one site is left.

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

/-- One layer multiplies the rank across the cut around an interval by at most `χ ^ 4`, and halves
the interval. -/
private lemma hasCutRankLE_layer {ψ : (Fin N → Fin χ) → ℂ} {a b r : ℕ} (hb : b ≤ N * 2)
    (hab : a / 2 < b / 2) (w : Fin N → Matrix (Fin 2 → Fin χ) (Fin χ) ℂ)
    (u : Fin N → Matrix (Fin 2 → Fin χ) (Fin 2 → Fin χ) ℂ)
    (h : ManyBody.HasCutRankLE ψ (fun v : Fin N ↦ a / 2 ≤ v.val ∧ v.val < b / 2) r) :
    ManyBody.HasCutRankLE (disentanglerLayer u (isometryLayer w ψ))
      (fun v : Fin (N * 2) ↦ a ≤ v.val ∧ v.val < b) (χ * (χ * (χ * (χ * r)))) := by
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
  have h1 : ManyBody.HasCutRankLE (isometryLayer w ψ)
      (fun v : Fin (N * 2) ↦ a / 2 ≤ v.val / 2 ∧ v.val / 2 < b / 2) r :=
    (ManyBody.HasCutRankLE.layer (S := fun i : Fin N ↦ a / 2 ≤ i.val ∧ i.val < b / 2)
      (fun v ↦ (⟨v.val / 2, by omega⟩ : Fin N)) id
      (fun i x z ↦ w i (evenPairs χ N x i) (z i))
      (fun i x x' z z' hx hz ↦ by
        rw [evenPairs_congr fun v hv ↦ hx v (Fin.ext hv), hz i rfl])
      (h.congr fun _ ↦ Iff.rfl)).congr fun _ ↦ Iff.rfl
  have h2 : ManyBody.HasCutRankLE (isometryLayer w ψ)
      (fun v : Fin (N * 2) ↦ if v.val = v₁.val then a / 2 ≤ ρ v / 2 ∧ ρ v / 2 < b / 2
        else a / 2 ≤ v.val / 2 ∧ v.val / 2 < b / 2) (χ * r) := by
    simpa only [Fintype.card_fin] using h1.move v₁ fun v hv ↦ by simp only [hne hv, ite_false]
  have h3 : ManyBody.HasCutRankLE (isometryLayer w ψ)
      (fun v : Fin (N * 2) ↦ a / 2 ≤ ρ v / 2 ∧ ρ v / 2 < b / 2) (χ * (χ * r)) := by
    refine (h2.move v₂ fun v hv ↦ ?_).mono (by rw [Fintype.card_fin])
    have h4 := hne hv
    have h5 := v.isLt
    rw [hv₂] at h4
    rw [hv₁, hρv]
    split_ifs at h4 ⊢ <;> omega
  have h4 : ManyBody.HasCutRankLE (disentanglerLayer u (isometryLayer w ψ))
      (fun v : Fin (N * 2) ↦ a / 2 ≤ ρ v / 2 ∧ ρ v / 2 < b / 2) (χ * (χ * r)) :=
    (ManyBody.HasCutRankLE.layer (S := fun i : Fin N ↦ a / 2 ≤ i.val ∧ i.val < b / 2)
      (fun v ↦ (⟨ρ v / 2, hρlt v⟩ : Fin N)) (fun v ↦ (⟨ρ v / 2, hρlt v⟩ : Fin N))
      (fun i x z ↦ u i (oddPairs χ N x i) (oddPairs χ N z i))
      (fun i x x' z z' hx hz ↦ by
        subst hρ
        rw [oddPairs_congr fun v hv ↦ hx v (Fin.ext hv),
          oddPairs_congr fun v hv ↦ hz v (Fin.ext hv)])
      (h3.congr fun _ ↦ Iff.rfl)).congr fun _ ↦ Iff.rfl
  have h5 : ManyBody.HasCutRankLE (disentanglerLayer u (isometryLayer w ψ))
      (fun v : Fin (N * 2) ↦ if v.val = v₁.val then a ≤ v.val ∧ v.val < b
        else a / 2 ≤ ρ v / 2 ∧ ρ v / 2 < b / 2) (χ * (χ * (χ * r))) := by
    simpa only [Fintype.card_fin] using h4.move v₁ fun v hv ↦ by simp only [hne hv, ite_false]
  refine (h5.move v₂ fun v hv ↦ ?_).mono (by rw [Fintype.card_fin])
  have h6 := hne hv
  have h7 := v.isLt
  rw [hv₂] at h6
  rw [hv₁, hρv]
  split_ifs at h6 ⊢ <;> omega

private lemma top_pos (M : MERA χ N₀ N) (hN : 0 < N) : 0 < N₀ := by
  induction M with
  | top => exact hN
  | layer M _ _ _ _ ih => exact ih (by omega)

/-- The rank across the cut around an interval of `L ≥ 1` sites. -/
theorem hasCutRankLE_interval (M : MERA χ N₀ N) {a L : ℕ} (hL : 1 ≤ L) (haL : a + L ≤ N) :
    ManyBody.HasCutRankLE M.state (fun v ↦ a ≤ v.val ∧ v.val < a + L)
      (χ ^ (4 * Nat.clog 2 L + N₀)) := by
  have hN₀ : 0 < N₀ := M.top_pos (by omega)
  have hpow {k l : ℕ} (hk : k ≠ 0) (hkl : k ≤ l) : χ ^ k ≤ χ ^ l := by
    rcases Nat.eq_zero_or_pos χ with rfl | hχ
    · simp [hk]
    · exact Nat.pow_le_pow_right hχ hkl
  induction M generalizing a L with
  | top ψ hψ =>
    refine (ManyBody.HasCutRankLE.of_card ψ _).mono ?_
    simpa only [Fintype.card_fin] using hpow hN₀.ne' (Nat.le_add_left _ _)
  | @layer N M w hw u hu ih =>
    rcases hL.eq_or_lt with rfl | hL2
    · refine ((ManyBody.HasCutRankLE.of_forall_not (S := fun _ ↦ False) _ fun _ ↦ id).move
        ⟨a, by omega⟩ fun v hv ↦ ?_).mono ?_
      · have := Fin.val_ne_of_ne hv
        simp only [false_iff]
        simp only at this
        omega
      · simpa using hpow one_ne_zero hN₀
    · obtain ⟨L', hL'⟩ : ∃ L', (a + L) / 2 = a / 2 + L' := Nat.exists_eq_add_of_le (by omega)
      have hlog : Nat.clog 2 L' + 1 ≤ Nat.clog 2 L := by
        rw [Nat.clog_of_two_le one_lt_two hL2]
        exact Nat.succ_le_succ (Nat.clog_mono_right 2 (by omega))
      have h := ih (a := a / 2) (L := L') (by omega) (by omega)
      rw [← hL'] at h
      refine (hasCutRankLE_layer haL (by omega) w u h).mono ?_
      calc χ * (χ * (χ * (χ * χ ^ (4 * Nat.clog 2 L' + N₀))))
          = χ ^ (4 * (Nat.clog 2 L' + 1) + N₀) := by ring
        _ ≤ _ := hpow (by omega) (by omega)

/-- **The entropy of an interval in a MERA grows at most logarithmically with its length.** In a
MERA with `N₀` sites at the top and local dimension `χ`, the von Neumann entropy of `L ≥ 1`
consecutive sites is at most `(4 ⌈log₂ L⌉ + N₀) log χ`, whatever the number of sites. Source:
CPGSV21, line 720. -/
theorem vonNeumannEntropy_interval_le (M : MERA χ N₀ N) {a L : ℕ} (hL : 1 ≤ L)
    (haL : a + L ≤ N) :
    vonNeumannEntropy (ManyBody.regionMatrix (β := fun _ ↦ Fin χ)
        (vecMulVec M.state (star M.state)) {v : Fin N | a ≤ v.val ∧ v.val < a + L})
      (ManyBody.regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star _) _).isHermitian ≤
      (4 * Nat.clog 2 L + N₀ : ℕ) * Real.log χ := by
  have h := ((M.hasCutRankLE_interval hL haL).congr (S' := (· ∈ ({v | a ≤ v.val ∧
    v.val < a + L} : Finset (Fin N)))) fun v ↦ by simp).vonNeumannEntropy_le
      M.star_state_dotProduct_state
  rwa [Nat.cast_pow, Real.log_pow] at h

end MERA

end MPSPreparation
