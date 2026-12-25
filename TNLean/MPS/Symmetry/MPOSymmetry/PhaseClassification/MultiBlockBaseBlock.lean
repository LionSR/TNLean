/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockCoupledPentagon

/-!
# Solutions of the coupled pentagon equation are determined at one block

The coupled pentagon equation fixes the action `L`-symbols of a module by their entries on the
transitions that start at one block `x₀`, as soon as every block is reached from `x₀`. Uniqueness
up to a change of basis of the multiplicity spaces is therefore a question about `x₀` alone, and
the labels that fix `x₀` decide it. Nothing is assumed on the `F`-symbols.

* `eq_of_agree_at_block`: two solutions that agree on the transitions from `x₀` are equal. The
  equation with initial block `x₀` exhibits an inverse of every matrix `L a b y t` whose entries
  involve only transitions from `x₀`.
* `gaugeEquiv_of_agree_at_block`: a gauge transformation given at `x₀` extends to all blocks.
* `gaugeEquiv_of_trivialStabilizer`: uniqueness when only the unit fixes `x₀`.
  `multiBlockLSymbolGaugeEquiv_regular` is the regular module of a fusion ring.
* `IsOrderTwoBaseBlock.gaugeEquiv`: uniqueness when the unit and a label `g` with `g × g = 1` fix
  `x₀`. The label `g` acts on the blocks reached by a label `b₀ = b₀ × g` by two characters. They
  are opposite, because the matrix `L d b₀ x₀ x₀` is invertible. The scalars of two solutions can
  therefore be matched at `x₀`, and the remaining changes of basis do not mix blocks.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 554–605).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {F : FusionFSymbols Nf}

/-! ### Determination by one block -/

/-- **A solution is determined at one block.** Two invertible solutions of the coupled pentagon
equation with the same `F`-symbols that agree on every transition starting at the block `x₀` are
equal, if every block is reached from `x₀`. The coupled pentagon with initial block `x₀` exhibits
an inverse of `L a b y t` whose entries involve only transitions from `x₀`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562). -/
theorem eq_of_agree_at_block {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F)
    (x₀ : Fin s) (hreach : ∀ y, ∃ c, 0 < M c x₀ y)
    (hag : ∀ a b t, L a b x₀ t = L' a b x₀ t) : L = L' := by
  funext a b y t
  obtain ⟨c, hc⟩ := hreach y
  let k₀ : Fin (M c x₀ y) := ⟨0, hc⟩
  choose K hLK _ using hL.1
  let T : Matrix (FusionActionMultiplicity Nf M a b y t)
      ((f : Fin r) × (Fin (Nf b c f) × FusionActionMultiplicity Nf M a f x₀ t)) ℂ := fun q g ↦
    ∑ χ' : Fin (Nf q.1 c g.2.2.1), L q.1 c x₀ t ⟨y, q.2.1, k₀⟩ ⟨g.2.2.1, g.2.2.2.1, χ'⟩ *
      F a b c g.2.2.1 ⟨q.1, q.2.2, χ'⟩ ⟨g.1, g.2.1, g.2.2.2.2⟩
  let W : Matrix ((f : Fin r) × (Fin (Nf b c f) × FusionActionMultiplicity Nf M a f x₀ t))
      (SequentialActionMultiplicity M a b y t) ℂ := fun g p ↦
    ∑ l : Fin (M g.1 x₀ p.1), K a g.1 x₀ t g.2.2 ⟨p.1, p.2.1, l⟩ *
      K b c x₀ p.1 ⟨g.1, l, g.2.1⟩ ⟨y, p.2.2, k₀⟩
  let U := T * W
  have key : ∀ N : MultiBlockLSymbols Nf M, MultiBlockCoupledPentagon F N →
      (∀ a b t, L a b x₀ t = N a b x₀ t) → N a b y t * U = 1 := by
    intro N hN hNag
    let R : Matrix (SequentialActionMultiplicity M a b y t)
        ((f : Fin r) × (Fin (Nf b c f) × FusionActionMultiplicity Nf M a f x₀ t)) ℂ :=
      fun p g ↦ ∑ l : Fin (M g.1 x₀ p.1),
        L b c x₀ p.1 ⟨y, p.2.2, k₀⟩ ⟨g.1, l, g.2.1⟩ * L a g.1 x₀ t ⟨p.1, p.2.1, l⟩ g.2.2
    have hT : N a b y t * T = R := by
      ext ⟨z, i, j⟩ ⟨f, μ, e, l', ν⟩
      refine Eq.trans ?_ ((hN a b c e f x₀ t z y i j k₀ l' μ ν).trans (by simp only [R, hNag]))
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, T, Finset.mul_sum, hNag, mul_assoc]
    rw [← Matrix.mul_assoc, hT]
    ext ⟨z, i, j⟩ ⟨z', i', j'⟩
    have hin : ∀ (f : Fin r) (l : Fin (M f x₀ z)) (m : Fin (M f x₀ z')),
        ∑ g, L a f x₀ t ⟨z, i, l⟩ g * K a f x₀ t g ⟨z', i', m⟩ =
          (1 : Matrix (SequentialActionMultiplicity M a f x₀ t)
            (SequentialActionMultiplicity M a f x₀ t) ℂ) ⟨z, i, l⟩ ⟨z', i', m⟩ :=
      fun f l m ↦ congrFun (congrFun (hLK a f x₀ t) ⟨z, i, l⟩) ⟨z', i', m⟩
    have hsum : (R * W) ⟨z, i, j⟩ ⟨z', i', j'⟩ =
        ∑ f, ∑ μ : Fin (Nf b c f), ∑ l : Fin (M f x₀ z), ∑ m : Fin (M f x₀ z'),
          L b c x₀ z ⟨y, j, k₀⟩ ⟨f, l, μ⟩ * K b c x₀ z' ⟨f, m, μ⟩ ⟨y, j', k₀⟩ *
          (1 : Matrix (SequentialActionMultiplicity M a f x₀ t)
            (SequentialActionMultiplicity M a f x₀ t) ℂ) ⟨z, i, l⟩ ⟨z', i', m⟩ := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [R, W, Finset.sum_mul_sum]
      change ∑ g : FusionActionMultiplicity Nf M a f x₀ t, ∑ l : Fin (M f x₀ z),
        ∑ m : Fin (M f x₀ z'), _ = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← hin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hsum]
    by_cases hz : z = z'
    · subst hz
      by_cases hi : i = i'
      · subst hi
        have hj := congrFun (congrFun (hLK b c x₀ z) ⟨y, j, k₀⟩) ⟨y, j', k₀⟩
        rw [Matrix.mul_apply, Fintype.sum_sigma] at hj
        simp only [Fintype.sum_prod_type] at hj
        simp only [Matrix.one_apply, Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq,
          and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true] at hj ⊢
        rw [← hj]
        exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm
      · simp [hi]
    · simp [hz]
  have h1 := key L hL.2 fun _ _ _ ↦ rfl
  have h2 := key L' hL'.2 hag
  obtain ⟨V, -, hV⟩ := hL.1 a b y t
  obtain ⟨V', -, hV'⟩ := hL'.1 a b y t
  have hUV : U = V := by rw [← Matrix.one_mul U, ← hV, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hUV' : U = V' := by rw [← Matrix.one_mul U, ← hV', Matrix.mul_assoc, h2, Matrix.mul_one]
  calc L a b y t = L a b y t * (U * L' a b y t) := by rw [hUV', hV', Matrix.mul_one]
    _ = L' a b y t := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Extension of a gauge from one block.** Let `L` and `L'` be solutions with the same
`F`-symbols. If invertible matrices `X a y t`, equal to the identity for `y = x₀`, carry the
transitions of `L'` starting at `x₀` to those of `L`, then `L` and `L'` are gauge equivalent.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` and lines 593–605. -/
theorem gaugeEquiv_of_agree_at_block {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F)
    (x₀ : Fin s) (hreach : ∀ y, ∃ c, 0 < M c x₀ y)
    (hX : ∀ y, ∃ X : ∀ a t, GL (Fin (M a y t)) ℂ, (y = x₀ → X = fun _ _ ↦ 1) ∧
      ∀ a b t (i : Fin (M a y t)) (j : Fin (M b x₀ y)) q,
        L a b x₀ t ⟨y, i, j⟩ q = ∑ i', (X a t : Matrix _ _ ℂ) i i' *
          L' a b x₀ t ⟨y, i', j⟩ q) :
    MultiBlockLSymbolGaugeEquiv L L' := by
  choose X hX₀ hX using hX
  refine ⟨fun a y t ↦ X y a t, ?_⟩
  refine eq_of_agree_at_block hL (multiBlockCoupledPentagon_regauge_invariant F _ L' hL')
    x₀ hreach ?_
  intro a b t
  ext ⟨y, i, j⟩ ⟨c, k, μ⟩
  rw [hX]
  simp only [regaugeMultiBlockLSymbols, hX₀ x₀ rfl, inv_one, Units.val_one, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp [mul_ite, ite_mul]

/-! ### Labels acting by a permutation -/

/-- A label `c` fixes the block `x₀` with multiplicity one, and right multiplication by `c`
permutes the labels by `τ`. -/
structure IsPermutingLabel (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (x₀ : Fin s) (c : Fin r) (τ : Fin r → Fin r) : Prop where
  /-- The label `c` fixes `x₀` with multiplicity one. -/
  action : ∀ z, M c x₀ z = if z = x₀ then 1 else 0
  /-- Right multiplication by `c` sends `b` to `τ b`. -/
  fusion : ∀ b v, Nf b c v = if v = τ b then 1 else 0
  /-- The label `τ b` reaches the same blocks as `b`. -/
  reach : ∀ b y, M (τ b) x₀ y = M b x₀ y

/-- The scalar entry of `L` for the transition `x₀ → x₀ → y` under `(c, b)`, where `c` permutes
the labels by `τ`; it is `1` when `b` does not reach `y`. -/
def permutingEntry (L : MultiBlockLSymbols Nf M) {x₀ : Fin s} {c : Fin r} {τ : Fin r → Fin r}
    (hc : IsPermutingLabel Nf M x₀ c τ) (b : Fin r) (y : Fin s) : ℂ :=
  if h : 0 < M b x₀ y then
    L b c x₀ y ⟨x₀, ⟨0, h⟩, ⟨0, by simp [hc.action]⟩⟩
      ⟨τ b, ⟨0, by rwa [hc.reach]⟩, ⟨0, by simp [hc.fusion]⟩⟩
  else 1

section Permuting

variable {x₀ : Fin s} {c : Fin r} {τ : Fin r → Fin r} (hc : IsPermutingLabel Nf M x₀ c τ)
  (hle : ∀ b y, M b x₀ y ≤ 1)

include hle in
theorem subsingleton_fin_of_le_one (b : Fin r) (y : Fin s) : Subsingleton (Fin (M b x₀ y)) :=
  Fin.subsingleton_iff_le_one.2 (hle b y)

include hle in
theorem apply_eq_permutingEntry (L : MultiBlockLSymbols Nf M) {b : Fin r} {y : Fin s}
    (p : SequentialActionMultiplicity M b c x₀ y) (q : FusionActionMultiplicity Nf M b c x₀ y) :
    L b c x₀ y p q = permutingEntry L hc b y := by
  obtain ⟨z, j, k⟩ := p
  obtain ⟨v, l, χ⟩ := q
  have hz : z = x₀ := by
    by_contra h; have := hc.action z; rw [ite_eq_right h] at this; exact (Fin.cast this k).elim0
  subst hz
  have hv : v = τ b := by
    by_contra h; have := hc.fusion b v; rw [ite_eq_right h] at this; exact (Fin.cast this χ).elim0
  subst hv
  have hs1 : Subsingleton (Fin (M b z y)) := subsingleton_fin_of_le_one hle b y
  have hs2 : Subsingleton (Fin (M c z z)) := subsingleton_fin_of_le_one hle c z
  have hs3 : Subsingleton (Fin (M (τ b) z y)) := subsingleton_fin_of_le_one hle _ y
  have hs4 : Subsingleton (Fin (Nf b c (τ b))) :=
    Fin.subsingleton_iff_le_one.2 (by simp [hc.fusion])
  rw [permutingEntry, dite_eq_left (Fin.pos j)]
  congr 1 <;> congr 1 <;> exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

include hle in
theorem permutingEntry_ne_zero {L : MultiBlockLSymbols Nf M}
    (hL : IsInvertibleMultiBlockLSymbol L) (b : Fin r) (y : Fin s) :
    permutingEntry L hc b y ≠ 0 := by
  by_cases h : 0 < M b x₀ y
  · intro h0
    obtain ⟨K, hLK, -⟩ := hL b c x₀ y
    let p : SequentialActionMultiplicity M b c x₀ y :=
      ⟨x₀, ⟨0, h⟩, ⟨0, by simp [hc.action]⟩⟩
    have := congrFun (congrFun hLK p) p
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun q _ ↦ by
      rw [apply_eq_permutingEntry hc hle L, h0, zero_mul], Matrix.one_apply_eq] at this
    exact zero_ne_one this
  · simp [permutingEntry, h]

/-- The matrix through which a permuting label `c` acts on the fused side of the coupled
pentagon; it depends on `L` only through the scalars `u`. -/
def permutingTransfer (F : FusionFSymbols Nf) (u : Fin r → ℂ) (a b c f : Fin r)
    (μ : Fin (Nf b c f)) (x₀ t : Fin s) :
    Matrix (FusionActionMultiplicity Nf M a b x₀ t) (FusionActionMultiplicity Nf M a f x₀ t) ℂ :=
  fun q q' ↦ ∑ χ' : Fin (Nf q.1 c q'.1),
    u q.1 * F a b c q'.1 ⟨q.1, q.2.2, χ'⟩ ⟨f, μ, q'.2.2⟩

include hle in
/-- The coupled pentagon for a permuting label `c`, as an intertwining relation between the
transitions under `(b, a)` and under `(b c, a)`. -/
theorem sum_mul_permutingTransfer {L : MultiBlockLSymbols Nf M}
    (hL : MultiBlockCoupledPentagon F L) (a b f : Fin r) (μ : Fin (Nf b c f)) (y t : Fin s)
    (i : Fin (M a y t)) (j : Fin (M b x₀ y)) (l : Fin (M f x₀ y))
    (q' : FusionActionMultiplicity Nf M a f x₀ t) :
    (∑ q, L a b x₀ t ⟨y, i, j⟩ q *
        permutingTransfer F (fun v ↦ permutingEntry L hc v t) a b c f μ x₀ t q q') =
      permutingEntry L hc b y * L a f x₀ t ⟨y, i, l⟩ q' := by
  obtain ⟨e, l', ν⟩ := q'
  have hs : Subsingleton (Fin (M f x₀ y)) := subsingleton_fin_of_le_one hle f y
  let k : Fin (M c x₀ x₀) := ⟨0, by simp [hc.action]⟩
  have h := hL a b c e f x₀ t y x₀ i j k l' μ ν
  rw [Fintype.sum_subsingleton _ l, apply_eq_permutingEntry hc hle L] at h
  rw [← h]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, permutingTransfer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun χ' _ ↦ ?_
  rw [apply_eq_permutingEntry hc hle L]; ring

include hle in
/-- The scalars of three permuting labels `b`, `c` and `f ∈ b c` satisfy a relation whose
coefficient depends only on the `F`-symbols. -/
theorem exists_permutingEntry_mul (F : FusionFSymbols Nf) {b f : Fin r} {τb τf : Fin r → Fin r}
    (hb : IsPermutingLabel Nf M x₀ b τb) (hf : IsPermutingLabel Nf M x₀ f τf)
    (hbcf : 0 < Nf b c f) : ∃ φ : Fin r → ℂ, ∀ L : MultiBlockLSymbols Nf M,
      MultiBlockCoupledPentagon F L → ∀ a t, 0 < M a x₀ t →
        permutingEntry L hb a t * permutingEntry L hc (τb a) t * φ a =
          permutingEntry L hc b x₀ * permutingEntry L hf a t := by
  refine ⟨fun a ↦ ∑ χ' : Fin (Nf (τb a) c (τf a)),
    F a b c (τf a) ⟨τb a, ⟨0, by simp [hb.fusion]⟩, χ'⟩ ⟨f, ⟨0, hbcf⟩, ⟨0, by simp [hf.fusion]⟩⟩,
    fun L hL a t ha ↦ ?_⟩
  have h := sum_mul_permutingTransfer hc hle hL a b f ⟨0, hbcf⟩ x₀ t ⟨0, ha⟩
    ⟨0, by simp [hb.action]⟩ ⟨0, by simp [hf.action]⟩
    ⟨τf a, ⟨0, by rwa [hf.reach]⟩, ⟨0, by simp [hf.fusion]⟩⟩
  rw [apply_eq_permutingEntry hf hle L] at h
  rw [← h]
  let q₀ : FusionActionMultiplicity Nf M a b x₀ t :=
    ⟨τb a, ⟨0, by rwa [hb.reach]⟩, ⟨0, by simp [hb.fusion]⟩⟩
  rw [Finset.sum_eq_single q₀ ?_ (by simp)]
  · rw [apply_eq_permutingEntry hb hle L, permutingTransfer, ← Finset.mul_sum, mul_assoc]
  · rintro ⟨v, l, χ⟩ - hne
    refine absurd ?_ hne
    have hv : v = τb a := by
      by_contra h; have := hb.fusion a v; rw [ite_eq_right h] at this; exact (Fin.cast this χ).elim0
    subst hv
    have hs3 : Subsingleton (Fin (M (τb a) x₀ t)) := subsingleton_fin_of_le_one hle _ t
    have hs4 : Subsingleton (Fin (Nf a b (τb a))) :=
      Fin.subsingleton_iff_le_one.2 (by simp [hb.fusion])
    exact congrArg (Sigma.mk _) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end Permuting

/-! ### Rescaling the transitions that start at the base block -/

/-- The scalar gauge transformation by `η` on the transitions starting at `x₀`. -/
def baseScalarGauge (M : Fin r → Fin s → Fin s → ℕ) (x₀ : Fin s) (η : Fin r → Fin s → ℂˣ)
    (a : Fin r) (x y : Fin s) : GL (Fin (M a x y)) ℂ :=
  Units.map (algebraMap ℂ (Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ)).toMonoidHom
    (if x = x₀ then η a y else 1)

theorem permutingEntry_regauge {x₀ : Fin s} {c : Fin r} {τ : Fin r → Fin r}
    (hc : IsPermutingLabel Nf M x₀ c τ) (η : Fin r → Fin s → ℂˣ) (L : MultiBlockLSymbols Nf M)
    {b : Fin r} {y : Fin s} (hb : 0 < M b x₀ y) :
    permutingEntry (regaugeMultiBlockLSymbols (baseScalarGauge M x₀ η) L) hc b y =
      η b y * η c x₀ * (η (τ b) y : ℂ)⁻¹ * permutingEntry L hc b y := by
  simp only [permutingEntry, dite_eq_left hb, regaugeMultiBlockLSymbols, baseScalarGauge,
    ite_eq_left, ← map_inv, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    Units.val_inv_eq_inv_val]

/-! ### Stabilizers generated by a label of order two -/

section OrderTwo

variable {x₀ : Fin s} {u g : Fin r} {τ : Fin r → Fin r}
  (hu : IsPermutingLabel Nf M x₀ u id) (hg : IsPermutingLabel Nf M x₀ g τ)
  (hle : ∀ b y, M b x₀ y ≤ 1)

include hu hle in
/-- The character by which `g` acts on the blocks reached by a label fixed by `τ` is not
constant. -/
theorem not_forall_permutingEntry_eq {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hug : u ≠ τ u) {b d : Fin r} (hb : τ b = b)
    (hd : 0 < Nf d b u) {v : ℂ} (hv : v ≠ 0) :
    ¬ ∀ y, 0 < M b x₀ y → permutingEntry L hg b y = v := by
  intro h
  obtain ⟨V, -, hV⟩ := hL.1 d b x₀ x₀
  have hμ : 0 < Nf b g b := by simp [hg.fusion, hb]
  let T := permutingTransfer (M := M) F (fun v ↦ permutingEntry L hg v x₀) d b g b ⟨0, hμ⟩ x₀ x₀
  have hT : L d b x₀ x₀ * T = v • L d b x₀ x₀ := by
    ext ⟨y, i, j⟩ q'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ← h y (Fin.pos j)]
    exact sum_mul_permutingTransfer hg hle hL.2 d b b ⟨0, hμ⟩ y x₀ i j j q'
  have hT1 : T = v • 1 := by
    rw [← Matrix.one_mul T, ← hV, Matrix.mul_assoc, hT, Matrix.mul_smul]
  let q : FusionActionMultiplicity Nf M d b x₀ x₀ :=
    ⟨u, ⟨0, by simp [hu.action]⟩, ⟨0, hd⟩⟩
  have hq := congrFun (congrFun hT1 q) q
  have he : IsEmpty (Fin (Nf u g u)) := by
    rw [hg.fusion, ite_eq_right hug]; infer_instance
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hq
  exact hv (hq.symm.trans (Fintype.sum_empty _))

include hle in
/-- **Transitions through equal characters.** Let `L` and `L'` have the same scalars for the
permuting label `g`. A matrix relating their transitions into `y` under `b` also relates those
under `τ b`. -/
theorem transfer_permuting {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F)
    (hLL' : ∀ b y, 0 < M b x₀ y → permutingEntry L hg b y = permutingEntry L' hg b y)
    {a b f : Fin r} (hf : f = τ b) {y t : Fin s} (X : Matrix (Fin (M a y t)) (Fin (M a y t)) ℂ)
    (j : Fin (M b x₀ y)) (l : Fin (M f x₀ y))
    (h : ∀ i q, L a b x₀ t ⟨y, i, j⟩ q = ∑ i', X i i' * L' a b x₀ t ⟨y, i', j⟩ q)
    (i : Fin (M a y t)) (q' : FusionActionMultiplicity Nf M a f x₀ t) :
    L a f x₀ t ⟨y, i, l⟩ q' = ∑ i', X i i' * L' a f x₀ t ⟨y, i', l⟩ q' := by
  have hμ : 0 < Nf b g f := by simp [hg.fusion, hf]
  have hT : permutingTransfer (M := M) F (fun v ↦ permutingEntry L hg v t) a b g f ⟨0, hμ⟩ x₀ t =
      permutingTransfer F (fun v ↦ permutingEntry L' hg v t) a b g f ⟨0, hμ⟩ x₀ t := by
    ext q q''
    simp only [permutingTransfer, hLL' q.1 t (Fin.pos q.2.1)]
  have h1 := sum_mul_permutingTransfer hg hle hL.2 a b f ⟨0, hμ⟩ y t i j l q'
  have h2 := fun i' ↦ sum_mul_permutingTransfer hg hle hL'.2 a b f ⟨0, hμ⟩ y t i' j l q'
  refine mul_left_cancel₀ (permutingEntry_ne_zero hg hle hL.1 b y) ?_
  rw [← h1, hT, Finset.mul_sum]
  simp only [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [mul_left_comm, hLL' b y (Fin.pos j), ← h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

include hle in
/-- For a label `b` fixed by `τ`, the change of basis between the transitions of two solutions
with the same scalars commutes with the character of `g`; it vanishes between blocks on which
the characters differ. -/
theorem mul_inv_apply_eq_zero {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F)
    (hLL' : ∀ b y, 0 < M b x₀ y → permutingEntry L hg b y = permutingEntry L' hg b y)
    {a b : Fin r} (hb : τ b = b) {t : Fin s}
    {K' : Matrix (FusionActionMultiplicity Nf M a b x₀ t)
      (SequentialActionMultiplicity M a b x₀ t) ℂ}
    (hK' : L' a b x₀ t * K' = 1) (hK'' : K' * L' a b x₀ t = 1)
    (p p' : SequentialActionMultiplicity M a b x₀ t)
    (hne : permutingEntry L hg b p.1 ≠ permutingEntry L hg b p'.1) :
    (L a b x₀ t * K') p p' = 0 := by
  have hμ : 0 < Nf b g b := by simp [hg.fusion, hb]
  let T := permutingTransfer (M := M) F (fun v ↦ permutingEntry L hg v t) a b g b ⟨0, hμ⟩ x₀ t
  let D : Matrix (SequentialActionMultiplicity M a b x₀ t) _ ℂ :=
    Matrix.diagonal fun p ↦ permutingEntry L hg b p.1
  have hT' : T = permutingTransfer F (fun v ↦ permutingEntry L' hg v t) a b g b ⟨0, hμ⟩ x₀ t := by
    ext q q''
    simp only [T, permutingTransfer, hLL' q.1 t (Fin.pos q.2.1)]
  have h1 : L a b x₀ t * T = D * L a b x₀ t := by
    ext ⟨y, i, j⟩ q'
    rw [Matrix.diagonal_mul]
    exact sum_mul_permutingTransfer hg hle hL.2 a b b ⟨0, hμ⟩ y t i j j q'
  have h2 : L' a b x₀ t * T = D * L' a b x₀ t := by
    ext ⟨y, i, j⟩ q'
    rw [Matrix.diagonal_mul, hT', hLL' b y (Fin.pos j)]
    exact sum_mul_permutingTransfer hg hle hL'.2 a b b ⟨0, hμ⟩ y t i j j q'
  have h3 : L a b x₀ t * K' * D = D * (L a b x₀ t * K') := by
    calc L a b x₀ t * K' * D = L a b x₀ t * K' * (D * L' a b x₀ t) * K' := by
          simp only [Matrix.mul_assoc, hK', Matrix.mul_one]
      _ = L a b x₀ t * (K' * L' a b x₀ t) * T * K' := by rw [← h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hK'', Matrix.mul_one, h1, Matrix.mul_assoc]
  have h4 := congrFun (congrFun h3 p) p'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h4
  have : (permutingEntry L hg b p'.1 - permutingEntry L hg b p.1) *
      (L a b x₀ t * K') p p' = 0 := by rw [sub_mul, h4, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)

end OrderTwo

/-! ### Block-diagonal changes of basis -/

/-- If the change of basis between the transitions of `L` and `L'` under `(b, a)` does not mix
the block `y` with other blocks, its block at `y` is invertible and relates the transitions
into `y`. -/
theorem exists_block_of_mul_inv_apply_eq_zero {L L' : MultiBlockLSymbols Nf M} {x₀ : Fin s}
    (hle : ∀ b y, M b x₀ y ≤ 1) {a b : Fin r} {t y : Fin s} (j : Fin (M b x₀ y))
    {K K' : Matrix (FusionActionMultiplicity Nf M a b x₀ t)
      (SequentialActionMultiplicity M a b x₀ t) ℂ}
    (hLK : L a b x₀ t * K = 1)
    (hK' : K' * L' a b x₀ t = 1)
    (h0 : ∀ i p', p'.1 ≠ y → (L a b x₀ t * K') ⟨y, i, j⟩ p' = 0) :
    ∃ X : GL (Fin (M a y t)) ℂ, ∀ i q,
      L a b x₀ t ⟨y, i, j⟩ q = ∑ i', (X : Matrix _ _ ℂ) i i' * L' a b x₀ t ⟨y, i', j⟩ q := by
  have hs : Subsingleton (Fin (M b x₀ y)) := subsingleton_fin_of_le_one hle b y
  let G := L a b x₀ t * K'
  let G' := L' a b x₀ t * K
  have hcol : ∀ {n : Type} (N : Matrix (SequentialActionMultiplicity M a b x₀ t) n ℂ) i q,
      (G * N) ⟨y, i, j⟩ q = ∑ i', G ⟨y, i, j⟩ ⟨y, i', j⟩ * N ⟨y, i', j⟩ q := by
    intro n N i q
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single y
      (fun z _ hz ↦ Finset.sum_eq_zero fun p _ ↦
        mul_eq_zero_of_left (h0 i ⟨z, p⟩ hz) _) (by simp),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i' _ ↦ Fintype.sum_subsingleton _ j
  let X : Matrix (Fin (M a y t)) (Fin (M a y t)) ℂ := fun i i' ↦ G ⟨y, i, j⟩ ⟨y, i', j⟩
  let X' : Matrix (Fin (M a y t)) (Fin (M a y t)) ℂ := fun i i' ↦ G' ⟨y, i, j⟩ ⟨y, i', j⟩
  have hXX' : X * X' = 1 := by
    ext i i'
    have h := hcol G' i ⟨y, i', j⟩
    have hGG' : G * G' = 1 := by
      calc G * G' = L a b x₀ t * (K' * L' a b x₀ t) * K := by simp only [G, G', Matrix.mul_assoc]
        _ = 1 := by rw [hK', Matrix.mul_one, hLK]
    rw [hGG'] at h
    rw [Matrix.mul_apply]
    refine h.symm.trans ?_
    simp [Matrix.one_apply]
  refine ⟨⟨X, X', hXX', mul_eq_one_comm.1 hXX'⟩, fun i q ↦ ?_⟩
  refine Eq.trans ?_ (hcol (L' a b x₀ t) i q)
  rw [show G * L' a b x₀ t = L a b x₀ t by rw [Matrix.mul_assoc, hK', Matrix.mul_one]]

/-- A family of changes of basis at one block, read off from the transitions under a label `b`
that reaches it. -/
theorem exists_family_of_mul_inv_apply_eq_zero {L L' : MultiBlockLSymbols Nf M}
    (hL : IsInvertibleMultiBlockLSymbol L) (hL' : IsInvertibleMultiBlockLSymbol L') {x₀ : Fin s}
    (hle : ∀ b y, M b x₀ y ≤ 1) {b : Fin r} {y : Fin s} (hb : 0 < M b x₀ y)
    (h0 : ∀ a t (K' : Matrix (FusionActionMultiplicity Nf M a b x₀ t)
        (SequentialActionMultiplicity M a b x₀ t) ℂ), L' a b x₀ t * K' = 1 →
      K' * L' a b x₀ t = 1 → ∀ p p' : SequentialActionMultiplicity M a b x₀ t,
        p.1 = y → p'.1 ≠ y → (L a b x₀ t * K') p p' = 0) :
    ∃ X : ∀ a t, GL (Fin (M a y t)) ℂ, ∀ a t i (j : Fin (M b x₀ y)) q,
      L a b x₀ t ⟨y, i, j⟩ q =
        ∑ i', (X a t : Matrix _ _ ℂ) i i' * L' a b x₀ t ⟨y, i', j⟩ q := by
  have h : ∀ a t, ∃ X : GL (Fin (M a y t)) ℂ, ∀ i q, L a b x₀ t ⟨y, i, ⟨0, hb⟩⟩ q =
      ∑ i', (X : Matrix _ _ ℂ) i i' * L' a b x₀ t ⟨y, i', ⟨0, hb⟩⟩ q := by
    intro a t
    obtain ⟨K, hLK, -⟩ := hL a b x₀ t
    obtain ⟨K', hLK', hK'⟩ := hL' a b x₀ t
    exact exists_block_of_mul_inv_apply_eq_zero hle ⟨0, hb⟩ hLK hK'
      fun i p' hp' ↦ h0 a t K' hLK' hK' _ p' rfl hp'
  choose X hX using h
  have hs : Subsingleton (Fin (M b x₀ y)) := subsingleton_fin_of_le_one hle b y
  refine ⟨X, fun a t i j q ↦ ?_⟩
  obtain rfl := Subsingleton.elim j ⟨0, hb⟩
  exact hX a t i q

/-! ### Uniqueness of the solution -/

section Unit

variable {x₀ : Fin s} {u : Fin r} (hu : IsPermutingLabel Nf M x₀ u id)
  (hle : ∀ b y, M b x₀ y ≤ 1)

include hle in
/-- The scalars of the unit label in two solutions differ by one constant. -/
theorem permutingEntry_unit_ratio {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F)
    {b : Fin r} {y : Fin s} (hb : 0 < M b x₀ y) :
    permutingEntry L hu b y * permutingEntry L' hu u x₀ =
      permutingEntry L hu u x₀ * permutingEntry L' hu b y := by
  obtain ⟨φ, hφ⟩ := exists_permutingEntry_mul (F := F) hu hle hu hu
    (show 0 < Nf u u u by simp [hu.fusion])
  have h1 := hφ L hL.2 b y hb
  have h2 := hφ L' hL'.2 b y hb
  have n1 := permutingEntry_ne_zero hu hle hL.1 b y
  have n2 := permutingEntry_ne_zero hu hle hL'.1 b y
  simp only [id_eq] at h1 h2
  have h1' : permutingEntry L hu b y * φ b = permutingEntry L hu u x₀ :=
    mul_right_cancel₀ n1 (by rw [← h1]; ring)
  have h2' : permutingEntry L' hu b y * φ b = permutingEntry L' hu u x₀ :=
    mul_right_cancel₀ n2 (by rw [← h2]; ring)
  rw [← h1', ← h2']; ring

include hu hle in
/-- **Uniqueness for a trivial stabilizer.** Suppose that the unit label acts trivially on `x₀`
and that every block is reached from `x₀` by exactly one label, which reaches no other block.
Then any two solutions of the coupled pentagon equation with the same `F`-symbols are gauge
equivalent. Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` and lines 593–605. -/
theorem gaugeEquiv_of_trivialStabilizer {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F)
    (hreach : ∀ y, ∃ c, 0 < M c x₀ y)
    (hlabel : ∀ b b' y, 0 < M b x₀ y → 0 < M b' x₀ y → b' = b)
    (hblock : ∀ b y y', 0 < M b x₀ y → 0 < M b x₀ y' → y' = y) :
    MultiBlockLSymbolGaugeEquiv L L' := by
  have n1 := permutingEntry_ne_zero hu hle hL.1 u x₀
  have n2 := permutingEntry_ne_zero hu hle hL'.1 u x₀
  let ρ : ℂˣ := Units.mk0 _ n1 / Units.mk0 _ n2
  let L₁ := regaugeMultiBlockLSymbols (baseScalarGauge M x₀ fun _ _ ↦ ρ) L'
  have hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus F :=
    multiBlockCoupledPentagon_regauge_invariant F _ L' hL'
  have hW : ∀ b y, 0 < M b x₀ y → permutingEntry L hu b y = permutingEntry L₁ hu b y := by
    intro b y hb
    rw [permutingEntry_regauge hu _ L' hb, mul_inv_cancel_right₀ ρ.ne_zero]
    simp only [ρ, Units.val_div_eq_div_val, Units.val_mk0]
    rw [div_mul_eq_mul_div, eq_div_iff n2]
    exact permutingEntry_unit_ratio hu hle hL hL' hb
  refine (gaugeEquiv_of_agree_at_block hL hL₁ x₀ hreach fun y ↦ ?_).trans
    (MultiBlockLSymbolGaugeEquiv.symm ⟨_, rfl⟩ |>.symm)
  have hux : 0 < M u x₀ x₀ := by simp [hu.action]
  by_cases hy : y = x₀
  · subst hy
    refine ⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun a b t i j q ↦ ?_⟩
    obtain rfl := hlabel u b y hux (Fin.pos j)
    simp only [Units.val_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [apply_eq_permutingEntry hu hle L, apply_eq_permutingEntry hu hle L₁, hW a t (Fin.pos i)]
  · obtain ⟨c, hc⟩ := hreach y
    obtain ⟨X, hX⟩ := exists_family_of_mul_inv_apply_eq_zero hL.1 hL₁.1 hle hc
      fun a t K' _ _ p p' _ hp' ↦ absurd (hblock c y p'.1 hc (Fin.pos p'.2.2)) hp'
    refine ⟨X, fun h ↦ absurd h hy, fun a b t i j q ↦ ?_⟩
    obtain rfl := hlabel c b y hc (Fin.pos j)
    exact hX a t i j q

end Unit

/-- **Uniqueness on the regular module.** For every fusion ring and all `F`-symbols, any two
solutions of the coupled pentagon equation on the regular module are gauge equivalent. The base
block is the unit, which every label carries to a different block.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` and lines 593–605. -/
theorem multiBlockLSymbolGaugeEquiv_regular {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) {L L' : MultiBlockLSymbols Nf Nf}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv L L' := by
  have hr : ∀ b c, Nf b e c = if c = b then 1 else 0 := fun b c ↦ (hN.isFusionUnit b c).2
  have hpos : ∀ {b c}, 0 < Nf b e c → c = b := fun {b c} h ↦ by
    by_contra hne; rw [hr, ite_eq_right hne] at h; exact h.false
  exact gaugeEquiv_of_trivialStabilizer (x₀ := e) (u := e) ⟨hr e, hr, fun _ _ ↦ rfl⟩
    (fun b c ↦ by rw [hr]; split_ifs <;> simp) hL hL' (fun y ↦ ⟨y, by simp [hr]⟩)
    (fun _ _ _ h h' ↦ (hpos h').symm.trans (hpos h))
    (fun _ _ _ h h' ↦ (hpos h').trans (hpos h).symm)

/-- **A base block with a stabilizer of order two.** The unit label `u` and a label `g` fix the
block `x₀` with multiplicity one, right multiplication by `g` is the involution `τ` of the
labels, and every block is reached from `x₀`, with multiplicity one, by one orbit of `τ`. At most
one label `b₀` is fixed by `τ`; it reaches at most two blocks, and every other label reaches at
most one. -/
structure IsOrderTwoBaseBlock (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (x₀ : Fin s) (u g b₀ : Fin r) (τ : Fin r → Fin r) (y₁ y₂ : Fin s) : Prop where
  unit : IsPermutingLabel Nf M x₀ u id
  generator : IsPermutingLabel Nf M x₀ g τ
  involutive : Function.Involutive τ
  map_unit : τ u = g
  unit_ne : u ≠ g
  le_one : ∀ b y, M b x₀ y ≤ 1
  reach : ∀ y, ∃ c, 0 < M c x₀ y
  orbit : ∀ b b' y, 0 < M b x₀ y → 0 < M b' x₀ y → b' = b ∨ b' = τ b
  fixed_iff : ∀ b, τ b = b ↔ b = b₀
  reach_fixed : ∀ y, 0 < M b₀ x₀ y ↔ y = y₁ ∨ y = y₂
  reach_unique : ∀ b y y', b ≠ b₀ → 0 < M b x₀ y → 0 < M b x₀ y' → y' = y
  dual_fixed : ∃ d, 0 < Nf d b₀ u

namespace IsOrderTwoBaseBlock

variable {x₀ y₁ y₂ : Fin s} {u g b₀ : Fin r} {τ : Fin r → Fin r}
  (h : IsOrderTwoBaseBlock Nf M x₀ u g b₀ τ y₁ y₂)

include h in
theorem generator_mul_generator : 0 < Nf g g u := by
  rw [h.generator.fusion, ite_eq_left (by rw [← h.map_unit, h.involutive])]
  exact one_pos

include h in
/-- The two values of the character of `g` on the blocks reached by `b₀` are opposite. -/
theorem permutingEntry_fixed_eq_neg {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hy : y₁ ≠ y₂) :
    permutingEntry L h.generator b₀ y₂ = -permutingEntry L h.generator b₀ y₁ := by
  have hτ : τ b₀ = b₀ := (h.fixed_iff b₀).2 rfl
  have r1 := (h.reach_fixed y₁).2 (Or.inl rfl)
  have r2 := (h.reach_fixed y₂).2 (Or.inr rfl)
  obtain ⟨φ, hφ⟩ := exists_permutingEntry_mul (F := F) h.generator h.le_one h.generator h.unit
    h.generator_mul_generator
  have hW : permutingEntry L h.unit b₀ y₁ = permutingEntry L h.unit b₀ y₂ := by
    have e1 := permutingEntry_unit_ratio h.unit h.le_one hL hL r1
    have e2 := permutingEntry_unit_ratio h.unit h.le_one hL hL r2
    have n := permutingEntry_ne_zero h.unit h.le_one hL.1 u x₀
    obtain ⟨ψ, hψ⟩ := exists_permutingEntry_mul (F := F) h.unit h.le_one h.unit h.unit
      (show 0 < Nf u u u by simp [h.unit.fusion])
    have p1 := hψ L hL.2 b₀ y₁ r1
    have p2 := hψ L hL.2 b₀ y₂ r2
    have n1 := permutingEntry_ne_zero h.unit h.le_one hL.1 b₀ y₁
    have n2 := permutingEntry_ne_zero h.unit h.le_one hL.1 b₀ y₂
    simp only [id_eq] at p1 p2
    have q1 : permutingEntry L h.unit b₀ y₁ * ψ b₀ = permutingEntry L h.unit u x₀ :=
      mul_right_cancel₀ n1 (by rw [← p1]; ring)
    have q2 : permutingEntry L h.unit b₀ y₂ * ψ b₀ = permutingEntry L h.unit u x₀ :=
      mul_right_cancel₀ n2 (by rw [← p2]; ring)
    exact mul_right_cancel₀ (right_ne_zero_of_mul (q1.trans_ne n)) (q1.trans q2.symm)
  have p1 := hφ L hL.2 b₀ y₁ r1
  have p2 := hφ L hL.2 b₀ y₂ r2
  rw [hτ] at p1 p2
  have n := mul_ne_zero (permutingEntry_ne_zero h.generator h.le_one hL.1 g x₀)
    (permutingEntry_ne_zero h.unit h.le_one hL.1 b₀ y₁)
  have hsq : permutingEntry L h.generator b₀ y₂ * permutingEntry L h.generator b₀ y₂ =
      permutingEntry L h.generator b₀ y₁ * permutingEntry L h.generator b₀ y₁ :=
    mul_right_cancel₀ (right_ne_zero_of_mul (p1.trans_ne n)) (by rw [p1, p2, hW])
  refine (mul_self_eq_mul_self_iff.1 hsq).resolve_left fun he ↦ ?_
  obtain ⟨d, hd⟩ := h.dual_fixed
  refine not_forall_permutingEntry_eq h.unit h.generator h.le_one hL
    (by rw [h.map_unit]; exact h.unit_ne) hτ hd
    (permutingEntry_ne_zero h.generator h.le_one hL.1 b₀ y₁) fun y hy ↦ ?_
  rcases (h.reach_fixed y).1 hy with rfl | rfl
  exacts [rfl, he]

include h in
/-- **Uniqueness for a stabilizer of order two.** Two solutions of the coupled pentagon equation
with the same `F`-symbols are gauge equivalent when the multiplicities have a base block with a
stabilizer of order two. No condition on the `F`-symbols is needed.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` and lines 593–605. -/
theorem gaugeEquiv {L L' : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (hL' : L' ∈ MultiBlockCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv L L' := by
  let V := fun b y ↦ Units.mk0 _ (permutingEntry_ne_zero h.generator h.le_one hL.1 b y)
  let V' := fun b y ↦ Units.mk0 _ (permutingEntry_ne_zero h.generator h.le_one hL'.1 b y)
  let W := fun b y ↦ Units.mk0 _ (permutingEntry_ne_zero h.unit h.le_one hL.1 b y)
  let W' := fun b y ↦ Units.mk0 _ (permutingEntry_ne_zero h.unit h.le_one hL'.1 b y)
  let R := fun b y ↦ V b y / V' b y
  let ρ := W u x₀ / W' u x₀
  have hux : 0 < M u x₀ x₀ := by simp [h.unit.action]
  have hgx : 0 < M g x₀ x₀ := by simp [h.generator.action]
  have hWρ : ∀ b y, 0 < M b x₀ y → W b y = ρ * W' b y := by
    intro b y hb
    have := permutingEntry_unit_ratio h.unit h.le_one hL hL' hb
    have e : W b y * W' u x₀ = W u x₀ * W' b y := Units.ext this
    rw [div_mul_eq_mul_div, ← e, mul_div_cancel_right]
  have hR : ∀ b y, 0 < M b x₀ y → R b y * R (τ b) y = R g x₀ * ρ := by
    intro b y hb
    obtain ⟨φ, hφ⟩ := exists_permutingEntry_mul (F := F) h.generator h.le_one h.generator h.unit
      h.generator_mul_generator
    have p1 := hφ L hL.2 b y hb
    have p2 := hφ L' hL'.2 b y hb
    have n : φ b ≠ 0 := right_ne_zero_of_mul (p1.trans_ne
      (mul_ne_zero (permutingEntry_ne_zero h.generator h.le_one hL.1 g x₀)
        (permutingEntry_ne_zero h.unit h.le_one hL.1 b y)))
    have e1 : V b y * V (τ b) y * Units.mk0 _ n = V g x₀ * W b y := Units.ext p1
    have e2 : V' b y * V' (τ b) y * Units.mk0 _ n = V' g x₀ * W' b y := Units.ext p2
    have e3 := hWρ b y hb
    have aux : ∀ a a' w ρ : ℂˣ, a * (ρ * w) / (a' * w) = a / a' * ρ := fun a a' w ρ ↦ by
      rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul]; ac_rfl
    calc R b y * R (τ b) y = V b y * V (τ b) y / (V' b y * V' (τ b) y) := div_mul_div_comm _ _ _ _
      _ = V b y * V (τ b) y * Units.mk0 _ n / (V' b y * V' (τ b) y * Units.mk0 _ n) :=
        (mul_div_mul_right_eq_div _ _ _).symm
      _ = R g x₀ * ρ := by rw [e1, e2, e3]; exact aux _ _ _ _
  have hRu : R u x₀ = ρ := by
    obtain ⟨φ, hφ⟩ := exists_permutingEntry_mul (F := F) h.generator h.le_one h.unit h.generator
      (show 0 < Nf u g g by simp [h.generator.fusion, h.map_unit])
    have p1 := hφ L hL.2 u x₀ hux
    have p2 := hφ L' hL'.2 u x₀ hux
    have n : φ u ≠ 0 := right_ne_zero_of_mul (p1.trans_ne
      (mul_ne_zero (permutingEntry_ne_zero h.generator h.le_one hL.1 u x₀)
        (permutingEntry_ne_zero h.generator h.le_one hL.1 u x₀)))
    have e1 : W u x₀ * V u x₀ * Units.mk0 _ n = V u x₀ * V u x₀ := Units.ext p1
    have e2 : W' u x₀ * V' u x₀ * Units.mk0 _ n = V' u x₀ * V' u x₀ := Units.ext p2
    have e1' : W u x₀ * Units.mk0 _ n = V u x₀ :=
      mul_right_cancel (b := V u x₀) (by rw [← e1]; ac_rfl)
    have e2' : W' u x₀ * Units.mk0 _ n = V' u x₀ :=
      mul_right_cancel (b := V' u x₀) (by rw [← e2]; ac_rfl)
    simp only [R, ρ, ← e1', ← e2']
    exact mul_div_mul_right_eq_div _ _ _
  have hτb₀ : τ b₀ = b₀ := (h.fixed_iff b₀).2 rfl
  have r1 := (h.reach_fixed y₁).2 (Or.inl rfl)
  let σ := R b₀ y₁
  have hσ : ∀ y, 0 < M b₀ x₀ y → R b₀ y = σ := by
    intro y hy
    by_cases h12 : y₁ = y₂
    · rcases (h.reach_fixed y).1 hy with rfl | rfl
      exacts [rfl, by rw [← h12]]
    · rcases (h.reach_fixed y).1 hy with rfl | rfl
      · rfl
      · refine Units.ext ?_
        simp only [σ, R, V, V', Units.val_div_eq_div_val, Units.val_mk0,
          h.permutingEntry_fixed_eq_neg hL h12, h.permutingEntry_fixed_eq_neg hL' h12,
          neg_div_neg_eq]
  have hσ2 : σ * σ = R g x₀ * ρ := by
    have := hR b₀ y₁ r1
    rwa [hτb₀] at this
  -- An injective numbering of the labels that starts at the unit picks one label in each orbit.
  let κ : Fin r → ℕ := fun b ↦ if b = u then 0 else b.val + 1
  have hκ : Function.Injective κ := by
    intro b b' hbb'
    by_cases hb : b = u <;> by_cases hb' : b' = u <;> simp_all [κ, Fin.ext_iff]
  have hκu : κ u = 0 := ite_eq_left rfl
  have hκg : ¬κ g ≤ κ u := by simp [κ, h.unit_ne.symm]
  let η : Fin r → Fin s → ℂˣ := fun b y ↦ if κ b ≤ κ (τ b) then ρ else ρ * σ / R (τ b) y
  have hηu : η u x₀ = ρ := ite_eq_left (by rw [hκu]; exact Nat.zero_le _)
  have hτg : τ g = u := by rw [← h.map_unit, h.involutive]
  have hηg : η g x₀ = σ := by
    refine (ite_eq_right (by rw [hτg]; exact hκg)).trans ?_
    rw [hτg, hRu, mul_div_cancel_left]
  have hη : ∀ b y, 0 < M b x₀ y → R b y * η (τ b) y = η b y * σ := by
    intro b y hb
    rcases lt_trichotomy (κ b) (κ (τ b)) with hlt | heq | hgt
    · simp only [η, h.involutive b, ite_eq_left hlt.le, ite_eq_right hlt.not_ge]
      exact mul_div_cancel _ _
    · obtain rfl := (h.fixed_iff b).1 (hκ heq).symm
      rw [hτb₀, hσ y hb, mul_comm]
    · simp only [η, h.involutive b, ite_eq_left hgt.le, ite_eq_right hgt.not_ge]
      have aux : ∀ a d ρ σ : ℂˣ, σ * σ = a * d → a * ρ = ρ * σ / d * σ := fun a d ρ σ h ↦ by
        rw [div_mul_eq_mul_div, mul_assoc, h, eq_div_iff_mul_eq']; ac_rfl
      exact aux _ _ _ _ (hσ2.trans (hR b y hb).symm)
  let L₁ := regaugeMultiBlockLSymbols (baseScalarGauge M x₀ η) L'
  have hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus F :=
    multiBlockCoupledPentagon_regauge_invariant F _ L' hL'
  have hWL : ∀ b y, 0 < M b x₀ y → permutingEntry L h.unit b y = permutingEntry L₁ h.unit b y := by
    intro b y hb
    rw [permutingEntry_regauge h.unit _ L' hb, hηu]
    have := congrArg Units.val (hWρ b y hb)
    simp only [Units.val_mul] at this
    refine this.trans ?_
    rw [id_eq, mul_comm (η b y : ℂ), mul_inv_cancel_right₀ (η b y).ne_zero]
    rfl
  have hVL : ∀ b y, 0 < M b x₀ y →
      permutingEntry L h.generator b y = permutingEntry L₁ h.generator b y := by
    intro b y hb
    rw [permutingEntry_regauge h.generator _ L' hb, hηg]
    have e : V b y = η b y * σ * (η (τ b) y)⁻¹ * V' b y := by
      rw [← hη b y hb, mul_inv_cancel_right]
      exact (div_mul_cancel _ _).symm
    have := congrArg Units.val e
    simp only [Units.val_mul, Units.val_inv_eq_inv_val] at this
    exact this
  refine (gaugeEquiv_of_agree_at_block hL hL₁ x₀ h.reach fun y ↦ ?_).trans
    (MultiBlockLSymbolGaugeEquiv.symm ⟨_, rfl⟩ |>.symm)
  by_cases hy : y = x₀
  · subst hy
    refine ⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun a b t i j q ↦ ?_⟩
    have hunit : ∀ i q, L a u y t ⟨y, i, ⟨0, hux⟩⟩ q =
        ∑ i', (1 : Matrix (Fin (M a y t)) (Fin (M a y t)) ℂ) i i' *
          L₁ a u y t ⟨y, i', ⟨0, hux⟩⟩ q := by
      intro i q
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [apply_eq_permutingEntry h.unit h.le_one L, apply_eq_permutingEntry h.unit h.le_one L₁,
        hWL a t (Fin.pos i)]
    have hs := subsingleton_fin_of_le_one h.le_one b y
    rcases h.orbit u b y hux (Fin.pos j) with rfl | hb
    · obtain rfl := Subsingleton.elim j ⟨0, hux⟩
      exact hunit i q
    · exact transfer_permuting h.generator h.le_one hL hL₁ hVL hb 1 ⟨0, hux⟩ j hunit i q
  · obtain ⟨c, hc⟩ := h.reach y
    obtain ⟨X, hX⟩ := exists_family_of_mul_inv_apply_eq_zero hL.1 hL₁.1 h.le_one hc (by
      intro a t K' hK' hK'' p p' hp hp'
      by_cases hcb : c = b₀
      · subst hcb
        have rp := (h.reach_fixed p.1).1 (Fin.pos p.2.2)
        have rp' := (h.reach_fixed p'.1).1 (Fin.pos p'.2.2)
        refine mul_inv_apply_eq_zero h.generator h.le_one hL hL₁ hVL hτb₀ hK' hK'' p p' ?_
        have hne : p.1 ≠ p'.1 := fun e ↦ hp' (e.symm.trans hp)
        have h12 : y₁ ≠ y₂ := by
          rintro rfl
          exact hne ((or_self_iff.1 rp).trans (or_self_iff.1 rp').symm)
        have hneg := h.permutingEntry_fixed_eq_neg hL h12
        have n1 := permutingEntry_ne_zero h.generator h.le_one hL.1 c y₁
        rcases rp with e | e <;> rcases rp' with e' | e' <;> rw [e, e'] at hne ⊢
        · exact absurd rfl hne
        · rw [hneg]; exact fun e ↦ n1 (self_eq_neg.1 e)
        · rw [hneg]; exact fun e ↦ n1 (neg_eq_self.1 e)
        · exact absurd rfl hne
      · exact absurd (h.reach_unique c y p'.1 hcb hc (Fin.pos p'.2.2)) hp')
    refine ⟨X, fun h ↦ absurd h hy, fun a b t i j q ↦ ?_⟩
    rcases h.orbit c b y hc (Fin.pos j) with rfl | hb
    · exact hX a t i j q
    · exact transfer_permuting h.generator h.le_one hL hL₁ hVL hb _ ⟨0, hc⟩ j
        (fun i q ↦ hX a t i _ q) i q

end IsOrderTwoBaseBlock

end MPSTensor.MPOSymmetry
