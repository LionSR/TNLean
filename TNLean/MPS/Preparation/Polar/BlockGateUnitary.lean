/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.BlockUnitary
import QICLean.Circuit.Compile.ChainUniversality
import QICLean.Circuit.Compile.SwapRouting
import QICLean.Circuit.Model.UnitaryPlacement
import TNLean.MPS.Tensor.VaryingBond.Staircase
import QICLean.Circuit.Gate.PartialIsometryDilation

/-!
# The unitary of one block after a change of basis of its input

The unitary of a block (`MPSPreparation.exists_blockUnitary_of_equiv`) implements an isometric
chain on the inputs `|l, 0 ⋯ 0, r⟩` whose index `x` with `π x = (l, r)` lies below the last
bond `b_q` of the chain. When the isometric factor `V` of a blocked tensor that is not injective
is a partial isometry, `V†V = Π`, the inputs on which `V` is isometric form the range of `Π`,
which need not be spanned by inputs of the form `|l, r⟩`. A unitary `G` on the pair space with
first columns spanning that range turns it into such a span.

This file puts a gate implementing `G` on the input pair before the staircase. The left input is
moved next to the right one by a cyclic shift of the first `q - r₁` sites, a product of
`r₁ (q - 2 r₁)` SWAP gates on neighbouring sites (`MPSPreparation.slideLeftRegisterPerm`), which
is defined as soon as the two inputs occupy disjoint sites, `q ≥ 2 r₁`. Then `G` acts on the
`2 r₁` sites holding them (`MPSPreparation.exists_unitary_apply_encode`), and the result is a
unitary `U` on the block, a product of at most `C q` gates on neighbouring sites, with
`⟨σ| U |l, 0 ⋯ 0, r⟩ = ∑_y Z(σ, y) G_{y x}` for `π x = (l, r)`, where
`Z(σ, y) = (Q₀(σ₀) ⋯ Q_{q-1}(σ_{q-1}))_{0y}` for `y < b_q`
(`MPSPreparation.exists_blockUnitary_of_equiv_mul`).

## Main results

* `MPSPreparation.exists_unitary_apply_encode` — a unitary on the encoded levels of a window
  extends to a unitary on the window.
* `MPSPreparation.slideLeftRegisterPerm`,
  `MPSPreparation.isGateProduct_sitePermOp_slideLeftRegisterPerm`,
  `MPSPreparation.inputCfg_comp_slideLeftRegisterPerm` — the shift bringing the left input next to
  the right one, for every `q ≥ 2 r₁`.
* `MPSPreparation.exists_blockUnitary_of_equiv_mul` — the unitary of a block of `q ≥ 2 r₁` sites
  preceded by a unitary on its input pair.

## References

* arXiv:2307.01696, paragraph "The sequential-RG circuit" and its footnote ("The subsequent
  derivation remains valid also for non-injective tensors `B`. In that case `P⁻¹` is understood
  as pseudo-inverse."), and Fig. 1.
-/

@[expose] public section

open Matrix MPSTensor
open MPSChainTensor (eval)
open scoped BigOperators
open QuantumCircuit ManyBody

namespace MPSPreparation

variable {d D : ℕ}

/-- **A unitary on encoded levels.** If `enc` places the `m` levels of `ℂ^m` injectively among
the configurations of `r` sites, every unitary `G` on `ℂ^m` extends to a unitary `X` on the `r`
sites with `X |enc x⟩ = ∑_y G_{yx} |enc y⟩`. -/
theorem exists_unitary_apply_encode {r m : ℕ} {enc : Fin m → Cfg d r}
    (henc : Function.Injective enc) {G : Matrix (Fin m) (Fin m) ℂ}
    (hG : G ∈ unitary (Matrix (Fin m) (Fin m) ℂ)) :
    ∃ X ∈ unitary (Matrix (Cfg d r) (Cfg d r) ℂ), ∀ u x,
      X u (enc x) = ∑ y, (if u = enc y then 1 else 0) * G y x := by
  classical
  let P : Matrix (Cfg d r) (Fin m) ℂ := of fun u y => if u = enc y then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext y y'
    simp only [P, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (enc y) (fun u _ hu => by simp [hu]) (by simp)]
    simp [henc.eq_iff]
  have hV : (P * G).IsIsometry := by
    rw [IsIsometry, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP,
      Matrix.one_mul]
    exact Unitary.star_mul_self_of_mem hG
  obtain ⟨X, hX, hXV⟩ := exists_mem_unitaryGroup_apply_embedding_eq hV ⟨enc, henc⟩
  exact ⟨X, hX, fun u x => (hXV u x).trans (by simp [P, Matrix.mul_apply])⟩

/-- Placing the configurations of the last `n'` sites of a chain of `n` sites, with the others
taken from `inputCfg`, gives `inputCfg`. -/
theorem extend_inputCfg (hd : 0 < d) {n' n : ℕ} (hn : n' ≤ n) (w u : Cfg d n') :
    Function.extend (fun i : Fin n' => (⟨n - n' + i.val, by omega⟩ : Fin n)) u
        (inputCfg hd n w) = inputCfg hd n u := by
  have hinj : Function.Injective (fun i : Fin n' => (⟨n - n' + i.val, by omega⟩ : Fin n)) :=
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)
  funext p
  by_cases hp : n - n' ≤ p.val
  · have hp' : (⟨n - n' + (p.val - (n - n')), by omega⟩ : Fin n) = p := Fin.ext (by simp; omega)
    conv_lhs => rw [← hp']
    rw [hinj.extend_apply u (inputCfg hd n w) ⟨p.val - (n - n'), by omega⟩, inputCfg,
      dite_eq_left hp]
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hp (by rw [← hi]; simp), inputCfg,
      inputCfg, dite_eq_right hp, dite_eq_right hp]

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

/-! ### The block unitary -/

/-- **The unitary of a block after a unitary on its input pair.** For `D ≥ 1`, an
injective encoding `dig : Fin D → Cfg d r₁` with `r₁ ≥ 1`, and an enumeration `π` of bond pairs,
there is `C` such that for every `q ≥ 2 r₁`, every isometric chain `Q` with `b 0 = 1`, and every
unitary `G` on `ℂ^{D²}`, there is a nearest-neighbour circuit `U` of at most `C q` gates whose
action on `|l, 0 ⋯ 0, r⟩` implements `G` followed by the staircase of `Q`.

arXiv:2307.01696, eq. (10) and paragraph "The sequential-RG circuit" (with its footnote). -/
theorem exists_blockUnitary_of_equiv_mul (hd : 0 < d) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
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

end MPSPreparation
