/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusHolonomy
public import TNLean.PEPS.Injectivity.Closure.TorusGClosure
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDouble
import TNLean.PEPS.Injectivity.TorusSector.TorusFlatConnectionGauge

/-!
# Common kernel, topological sectors, and degeneracy of the quantum double

SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2861–2923 and Theorem 5.9:
on the periodic `w × h` torus (`3 ≤ w, h`), each commuting torus closure
`torusGClosure (rightRegularMatrix G) (quantumDoubleKTensor G) g h` equals
`|Z_G(g) ∩ Z_G(h)|` times the indicator vector of its flat holonomy sector.
The sector indicator vectors form an orthogonal basis of the common kernel
`ker (quantumDoubleKHamiltonian G width height)`, which therefore equals the
span of the commuting torus closures, has exact dimension
`Nat.card (CommutingPairConjugacyClass G)` (`|G|²` for abelian `G`), and
renders the interaction frustration free.

**Scope restriction (native simple torus):** Both periods are at least three.
See `docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex` and
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- Contracting any torus site network through right-regular bond matrices reduces
to one group color per horizontal and vertical bond, shifted by the bond element. -/
theorem torusBondNetwork_rightRegularMatrix (A : TV → G × G × G × G → ℂ)
    (hmap gmap : TV → G) :
    torusBondNetwork A (fun v => rightRegularMatrix G (hmap v))
        (fun v => rightRegularMatrix G (gmap v)) =
      ∑ hb : TV → G, ∑ vb : TV → G,
        ∏ v, A v (vb v, hb v * hmap v,
          vb (v.1, v.2 - 1) * gmap (v.1, v.2 - 1), hb (v.1 - 1, v.2)) := by
  have hR (k a b : G) : rightRegularMatrix G k a b = if a * k = b then 1 else 0 := by
    simp [rightRegularMatrix, PEquiv.toMatrix_apply]
  rw [← Fintype.sum_prod_type']
  unfold torusBondNetwork
  refine (Fintype.sum_of_injective
    (fun p : (TV → G) × (TV → G) => fun v =>
      (p.1 v * hmap v, p.1 v, p.2 v * gmap v, p.2 v)) ?_ _ _ ?_ ?_).symm
  · intro p q h
    have h' := fun v => congrFun h v
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (funext fun v => (h' v).2.1) (funext fun v => (h' v).2.2.2)
  · intro β hβ
    have : ∃ v, (β v).2.1 * hmap v ≠ (β v).1 ∨ (β v).2.2.2 * gmap v ≠ (β v).2.2.1 := by
      by_contra hne
      push Not at hne
      exact hβ ⟨(fun v => (β v).2.1, fun v => (β v).2.2.2), funext fun v =>
        Prod.ext (hne v).1 (Prod.ext rfl (Prod.ext (hne v).2 rfl))⟩
    obtain ⟨v, hv⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    rcases hv with hv | hv <;> simp [hR, hv]
  · intro p
    simp [hR]

open Classical in
/-- The topological sector indicator vector on the full ambient physical space:
`1` on flat configurations in holonomy class `C` and `0` elsewhere. -/
noncomputable def quantumDoubleKSectorVector (C : CommutingPairConjugacyClass G) :
    QuantumDoubleKLatticeConfig width height G → ℂ := fun x =>
  if hx : IsQuantumDoubleKFlat x then
    if quantumDoubleKHolonomyClass x hx = C then 1 else 0
  else 0

omit [Fintype G] [DecidableEq G] in
/-- A function on a cycle that is transported by `c`, except for the factor `a` on the closing
edge, is determined by its value at `0`, and the transport around the cycle is conjugate to `a`. -/
private theorem apply_eq_zmodTransport_mul_of_seam {n : ℕ} [NeZero n] {c l : ZMod n → G} {a : G}
    (h : ∀ i, l (i + 1) * (if i + 1 = 0 then a else 1) = c i * l i) :
    (∀ i, l i = zmodTransport c i.val * l 0) ∧ zmodTransport c n * l 0 = l 0 * a := by
  have key (k : ℕ) (hk : k < n) : l k = zmodTransport c k * l 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hz : (k : ZMod n) + 1 ≠ 0 := by
        rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt k.succ_pos hk
      have hs := h k
      rw [ite_eq_right hz, mul_one, ih (by omega)] at hs
      rw [Nat.cast_succ, hs, zmodTransport_succ, mul_assoc]
  refine ⟨fun i => by simpa using key i.val i.val_lt, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hz : (m : ZMod (m + 1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (m + 1)
  have hs := h m
  rw [hz, ite_eq_left rfl, key m m.lt_succ_self] at hs
  rw [zmodTransport_succ, mul_assoc, hs]

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] [DecidableEq G] in
private theorem twistedSection_iff_treeGauge
    {x : QuantumDoubleKLatticeConfig width height G} {g h : G} (hgh : Commute g h)
    (l : TV → G) :
    ((∀ v : TV, quantumDoubleKHolonomy (x v) = 1) ∧
      (∀ v : TV, l (v.1 + 1, v.2) =
          quantumDoubleKRowTransport x v * l v * (torusHorizontalClosureElement h v)⁻¹ ∧
        l (v.1, v.2 + 1) =
          quantumDoubleKColTransport x v * l v * torusVerticalClosureElement g v)) ↔
      ∃ _hx : IsQuantumDoubleKFlat x,
        l = (fun v => torusTreeGauge (quantumDoubleKRowTransport x)
              (quantumDoubleKColTransport x) v * l (0 : TV)) ∧
          (quantumDoubleKVertHolonomy x)⁻¹ = l (0 : TV) * g * (l (0 : TV))⁻¹ ∧
          quantumDoubleKHorizHolonomy x = l (0 : TV) * h * (l (0 : TV))⁻¹ := by
  constructor
  · rintro ⟨hloc, hstep⟩
    have hflatT : IsTorusFlat (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x) := by
      intro v
      have h1 := (hstep (v.1 + 1, v.2)).2
      have h2 := (hstep (v.1, v.2 + 1)).1
      simp only at h1 h2
      rw [(hstep v).1] at h1
      rw [(hstep v).2] at h2
      have hcomm : (torusHorizontalClosureElement h v)⁻¹ *
          torusVerticalClosureElement g (v.1 + 1, v.2) =
          torusVerticalClosureElement g v *
            (torusHorizontalClosureElement h (v.1, v.2 + 1))⁻¹ := by
        simp only [torusHorizontalClosureElement, torusVerticalClosureElement]
        split_ifs
        · exact hgh.inv_right.symm.eq
        · simp
        · simp
        · simp
      have heq : quantumDoubleKColTransport x (v.1 + 1, v.2) * quantumDoubleKRowTransport x v *
          (l v * ((torusHorizontalClosureElement h v)⁻¹ *
            torusVerticalClosureElement g (v.1 + 1, v.2))) =
          quantumDoubleKRowTransport x (v.1, v.2 + 1) * quantumDoubleKColTransport x v *
          (l v * (torusVerticalClosureElement g v *
            (torusHorizontalClosureElement h (v.1, v.2 + 1))⁻¹)) := by
        simpa [mul_assoc] using h1.symm.trans h2
      rw [hcomm] at heq
      exact mul_right_cancel heq
    have hx : IsQuantumDoubleKFlat x :=
      (isQuantumDoubleKFlat_iff_isTorusFlat x).mpr ⟨hloc, hflatT⟩
    have hrow := apply_eq_zmodTransport_mul_of_seam (a := h) (l := fun i => l (i, 0))
      (c := fun i => quantumDoubleKRowTransport x (i, 0)) fun i => by
        rw [(hstep (i, 0)).1, torusHorizontalClosureElement]
        split_ifs <;> simp
    have hcol (i : ZMod width) := apply_eq_zmodTransport_mul_of_seam (a := g⁻¹)
      (l := fun j => l (i, j)) (c := fun j => quantumDoubleKColTransport x (i, j)) fun j => by
        rw [(hstep (i, j)).2, torusVerticalClosureElement]
        split_ifs <;> simp
    have hB : quantumDoubleKVertHolonomy x = l (0 : TV) * g⁻¹ * (l (0 : TV))⁻¹ :=
      eq_mul_inv_of_mul_eq (hcol 0).2
    refine ⟨hx, funext fun v => ?_, by rw [hB]; group, eq_mul_inv_of_mul_eq hrow.2⟩
    exact ((hcol v.1).1 v.2).trans
      ((congrArg (_ * ·) (hrow.1 v.1)).trans (mul_assoc _ _ _).symm)
  · rintro ⟨hx, hl, hBinv, hA⟩
    have hflatT := ((isQuantumDoubleKFlat_iff_isTorusFlat x).mp hx).2
    have hB : quantumDoubleKVertHolonomy x = l (0 : TV) * g⁻¹ * (l (0 : TV))⁻¹ := by
      have := congrArg Inv.inv hBinv
      simpa [mul_inv_rev, mul_assoc] using this
    refine ⟨hx.1, fun v => ⟨?_, ?_⟩⟩
    · have hr : (torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x)
          (v.1 + 1, v.2))⁻¹ * quantumDoubleKRowTransport x v *
          torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x) v =
          if v.1 + 1 = 0 then quantumDoubleKHorizHolonomy x else 1 := hflatT.torusTreeGauge_right v
      have hr' : quantumDoubleKRowTransport x v *
          torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x) v =
          torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x)
            (v.1 + 1, v.2) * (if v.1 + 1 = 0 then quantumDoubleKHorizHolonomy x else 1) := by
        rw [← hr]; group
      conv_lhs => rw [hl]
      conv_rhs => rw [hl]
      simp only [← mul_assoc, hr', torusHorizontalClosureElement]
      split_ifs
      · rw [hA]; group
      · simp
    · have hu : (torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x)
          (v.1, v.2 + 1))⁻¹ * quantumDoubleKColTransport x v *
          torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x) v =
          if v.2 + 1 = 0 then quantumDoubleKVertHolonomy x else 1 := hflatT.torusTreeGauge_up v
      have hu' : quantumDoubleKColTransport x v *
          torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x) v =
          torusTreeGauge (quantumDoubleKRowTransport x) (quantumDoubleKColTransport x)
            (v.1, v.2 + 1) * (if v.2 + 1 = 0 then quantumDoubleKVertHolonomy x else 1) := by
        rw [← hu]; group
      conv_lhs => rw [hl]
      conv_rhs => rw [hl]
      simp only [← mul_assoc, hu', torusVerticalClosureElement]
      split_ifs
      · rw [hB]; group
      · simp

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- Exact amplitude formula for every commuting torus closure of the clockwise
`K`-tensor: it equals `|Z_G(g) ∩ Z_G(h)|` times the indicator vector of its
topological holonomy sector. SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 5.9. -/
theorem torusGClosure_quantumDoubleKTensor_eq {g h : G} (hgh : Commute g h) :
    torusGClosure (width := width) (height := height)
        (rightRegularMatrix G) (quantumDoubleKTensor G) g h =
      (Nat.card (Subgroup.centralizer ({g, h} : Set G)) : ℂ) •
        quantumDoubleKSectorVector ⟨pairConjugacyClass G (g, h),
          (PairConjugacyClass.isCommuting_pairConjugacyClass (g, h)).mpr hgh⟩ := by
  classical
  funext x
  unfold torusGClosure
  rw [show torusHorizontalClosure (width := width) (height := height) (rightRegularMatrix G) h =
      fun v => rightRegularMatrix G (torusHorizontalClosureElement h v) from
        funext fun v => torusHorizontalClosure_eq_map_element _ h v,
    show torusVerticalClosure (width := width) (height := height) (rightRegularMatrix G) g =
      fun v => rightRegularMatrix G (torusVerticalClosureElement g v) from
        funext fun v => torusVerticalClosure_eq_map_element _ g v]
  rw [torusBondNetwork_rightRegularMatrix]
  let eL : (TV → G) ≃ (TV → G) :=
    Equiv.arrowCongr (Equiv.addRight ((1, 0) : TV)).symm (Equiv.refl G)
  rw [← Equiv.sum_comp eL]
  have hterm (l vb : TV → G) :
      (∏ v : TV, quantumDoubleKTensor G (vb v)
        (eL l v * torusHorizontalClosureElement h v)
        (vb (v.1, v.2 - 1) * torusVerticalClosureElement g (v.1, v.2 - 1))
        (eL l (v.1 - 1, v.2)) (x v)) =
      if vb = (fun v => (x v).2.2.2⁻¹ * l v) ∧
        (∀ v : TV, quantumDoubleKHolonomy (x v) = 1) ∧
        (∀ v : TV, l (v.1 + 1, v.2) =
            quantumDoubleKRowTransport x v * l v * (torusHorizontalClosureElement h v)⁻¹ ∧
          l (v.1, v.2 + 1) =
            quantumDoubleKColTransport x v * l v * torusVerticalClosureElement g v)
        then 1 else 0 := by
    simp only [quantumDoubleKTensor, Fintype.prod_boole]
    congr 1
    apply propext
    have heL1 (v : TV) : eL l v = l (v.1 + 1, v.2) := by
      simp [eL, Equiv.arrowCongr_apply, Prod.add_def]
    simp only [heL1, sub_add_cancel, quantumDoubleKSpins, Prod.ext_iff]
    constructor
    · intro hAll
      have hvb : vb = fun v => (x v).2.2.2⁻¹ * l v := by
        funext v
        have h4 := (hAll v).2.2.2
        rw [h4]; group
      refine ⟨hvb, fun v => ?_, fun v => ⟨?_, ?_⟩⟩
      · simp only [quantumDoubleKHolonomy]
        rw [(hAll v).1, (hAll v).2.1, (hAll v).2.2.1, (hAll v).2.2.2]
        group
      · have h1 := (hAll v).1
        rw [hvb] at h1
        simp only [quantumDoubleKRowTransport]
        rw [h1]; group
      · have h3 := (hAll (v.1, v.2 + 1)).2.2.1
        simp only [add_sub_cancel_right] at h3
        rw [hvb] at h3
        simp only [quantumDoubleKColTransport]
        rw [h3]; group
    · rintro ⟨rfl, hloc, hstep⟩ v
      have h1 := (hstep v).1
      have h3 := (hstep (v.1, v.2 - 1)).2
      simp only [quantumDoubleKRowTransport] at h1
      simp only [quantumDoubleKColTransport, sub_add_cancel, Prod.mk.eta] at h3
      refine ⟨?_, ?_, ?_, by group⟩
      · rw [h1]; group
      · have hloc' := hloc v
        simp only [quantumDoubleKHolonomy] at hloc'
        have hb : (x v).1⁻¹ * (x v).2.2.2⁻¹ * (x v).2.2.1⁻¹ = (x v).2.1 := by
          have hmul : (x v).2.1 * ((x v).2.2.1 * (x v).2.2.2) = (x v).1⁻¹ :=
            eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hloc')
          calc
            (x v).1⁻¹ * (x v).2.2.2⁻¹ * (x v).2.2.1⁻¹
                = (x v).2.1 * ((x v).2.2.1 * (x v).2.2.2) * (x v).2.2.2⁻¹ *
                    (x v).2.2.1⁻¹ := by rw [← hmul]
            _ = (x v).2.1 := by group
        rw [h1, ← hb]
        have h3' : (x (v.1, v.2 - 1)).2.2.2⁻¹ * l (v.1, v.2 - 1) *
            torusVerticalClosureElement g (v.1, v.2 - 1) = (x v).2.2.1 * l v := by
          rw [h3]; group
        rw [h3']; group
      · simp only
        rw [h3]; group
  simp only [hterm, ite_and, Fintype.sum_ite_eq', twistedSection_iff_treeGauge hgh]
  simp only [Pi.smul_apply, smul_eq_mul, quantumDoubleKSectorVector]
  by_cases hx : IsQuantumDoubleKFlat x
  · rw [dite_eq_left hx]
    have hsimp (l : TV → G) :
        (∃ hx' : IsQuantumDoubleKFlat x,
          l = (fun v => torusTreeGauge (quantumDoubleKRowTransport x)
                (quantumDoubleKColTransport x) v * l (0 : TV)) ∧
            (quantumDoubleKVertHolonomy x)⁻¹ = l (0 : TV) * g * (l (0 : TV))⁻¹ ∧
            quantumDoubleKHorizHolonomy x = l (0 : TV) * h * (l (0 : TV))⁻¹) ↔
        ∃ q₀ : G,
          l = (fun v => torusTreeGauge (quantumDoubleKRowTransport x)
                (quantumDoubleKColTransport x) v * q₀) ∧
            (quantumDoubleKVertHolonomy x)⁻¹ = q₀ * g * q₀⁻¹ ∧
            quantumDoubleKHorizHolonomy x = q₀ * h * q₀⁻¹ := by
      constructor
      · rintro ⟨_, hl, hB, hA⟩
        exact ⟨l 0, hl, hB, hA⟩
      · rintro ⟨q₀, hl, hB, hA⟩
        have hl0 : l 0 = q₀ := by
          have := congrFun hl (0 : TV)
          simpa [torusTreeGauge] using this
        exact ⟨hx, hl0 ▸ hl, hl0 ▸ hB, hl0 ▸ hA⟩
    simp_rw [hsimp]
    let emb : G ↪ (TV → G) :=
      { toFun := fun q₀ v => torusTreeGauge (quantumDoubleKRowTransport x)
          (quantumDoubleKColTransport x) v * q₀
        inj' := fun q₁ q₂ h => by
          have := congrFun h (0 : TV)
          simpa [torusTreeGauge] using this }
    have hsum :
        (∑ l : TV → G, if ∃ q₀ : G,
            l = (fun v => torusTreeGauge (quantumDoubleKRowTransport x)
              (quantumDoubleKColTransport x) v * q₀) ∧
            (quantumDoubleKVertHolonomy x)⁻¹ = q₀ * g * q₀⁻¹ ∧
            quantumDoubleKHorizHolonomy x = q₀ * h * q₀⁻¹ then (1 : ℂ) else 0) =
        ∑ q₀ : G, if (quantumDoubleKVertHolonomy x)⁻¹ = q₀ * g * q₀⁻¹ ∧
            quantumDoubleKHorizHolonomy x = q₀ * h * q₀⁻¹ then (1 : ℂ) else 0 := by
      symm
      refine Fintype.sum_of_injective emb emb.injective _ _ ?_ ?_
      · intro l hl
        have hnot : ¬∃ q₀ : G, l = emb q₀ ∧
            (quantumDoubleKVertHolonomy x)⁻¹ = q₀ * g * q₀⁻¹ ∧
            quantumDoubleKHorizHolonomy x = q₀ * h * q₀⁻¹ := by
          rintro ⟨q₀, rfl, _⟩
          exact hl ⟨q₀, rfl⟩
        exact ite_eq_right hnot
      · intro q₀
        congr 1
        apply propext
        constructor
        · intro h; exact ⟨q₀, rfl, h⟩
        · rintro ⟨q₁, heq, h⟩
          obtain rfl : q₁ = q₀ := emb.injective heq.symm
          exact h
    rw [hsum]
    by_cases hC : quantumDoubleKHolonomyClass x hx = ⟨pairConjugacyClass G (g, h), hgh⟩
    · rw [ite_eq_left hC, mul_one]
      have hclass : pairConjugacyClass G
          ((quantumDoubleKVertHolonomy x)⁻¹, quantumDoubleKHorizHolonomy x) =
          pairConjugacyClass G (g, h) := congrArg Subtype.val hC
      obtain ⟨q₁, hB1, hA1⟩ := (pairConjugacyClass_eq_iff _ _).mp hclass
      dsimp only at hB1 hA1
      rw [Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
      congr 1
      refine Fintype.card_congr ((Equiv.mulLeft q₁).subtypeEquiv fun z => ?_).symm
      rw [← conj_fixed_iff_mem_centralizer (g, h), hB1, hA1]
      simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, mul_right_inj]
      simp only [← mul_assoc, mul_left_inj]
    · rw [ite_eq_right hC, mul_zero]
      apply Finset.sum_eq_zero
      intro q₀ _
      apply ite_eq_right
      rintro ⟨hB, hA⟩
      apply hC
      apply Subtype.ext
      exact (pairConjugacyClass_eq_iff _ _).mpr ⟨q₀, hB, hA⟩
  · rw [dite_eq_right hx, mul_zero]
    apply Finset.sum_eq_zero
    intro l _
    apply ite_eq_right
    rintro ⟨hx', _⟩
    exact hx hx'

theorem quantumDoubleKSectorVector_mem_ker (C : CommutingPairConjugacyClass G) :
    quantumDoubleKSectorVector (width := width) (height := height) C ∈
      (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker := by
  rw [mem_ker_quantumDoubleKHamiltonian_iff]
  refine ⟨fun x hx => by simp [quantumDoubleKSectorVector, hx], fun u x => ?_⟩
  by_cases hx : IsQuantumDoubleKFlat x
  · have hxu : IsQuantumDoubleKFlat (quantumDoubleKLatticeGauge u x) :=
      (isQuantumDoubleKFlat_latticeGauge_iff u x).mpr hx
    simp only [quantumDoubleKSectorVector, dite_eq_left hx, dite_eq_left hxu]
    rw [quantumDoubleKHolonomyClass_gauge u x hx]
  · have hxu : ¬IsQuantumDoubleKFlat (quantumDoubleKLatticeGauge u x) := by
      rwa [isQuantumDoubleKFlat_latticeGauge_iff]
    simp only [quantumDoubleKSectorVector, dite_eq_right hx, dite_eq_right hxu]

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] [DecidableEq G] in
theorem quantumDoubleKSectorVector_witness {g h : G} (hgh : Commute g h) :
    quantumDoubleKSectorVector (width := width) (height := height)
        ⟨pairConjugacyClass G (g, h),
          (PairConjugacyClass.isCommuting_pairConjugacyClass (g, h)).mpr hgh⟩
        (quantumDoubleKSectorWitness g h) = 1 := by
  simp [quantumDoubleKSectorVector, isQuantumDoubleKFlat_sectorWitness hgh,
    quantumDoubleKHolonomyClass_sectorWitness hgh]

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] [DecidableEq G] in
theorem quantumDoubleKSectorVector_ne_zero (C : CommutingPairConjugacyClass G) :
    quantumDoubleKSectorVector (width := width) (height := height) C ≠ 0 := by
  rcases C with ⟨C, hC⟩
  obtain ⟨⟨g, h⟩, hrep⟩ := Quotient.exists_rep C
  change pairConjugacyClass G (g, h) = C at hrep
  subst hrep
  have hgh : Commute g h := hC
  intro hzero
  have hv := congrFun hzero (quantumDoubleKSectorWitness g h)
  rw [quantumDoubleKSectorVector_witness hgh, Pi.zero_apply] at hv
  exact one_ne_zero hv

omit [Fact (2 < width)] [Fact (2 < height)] [DecidableEq G] in
theorem dotProduct_quantumDoubleKSectorVector_eq_zero_of_ne
    {C C' : CommutingPairConjugacyClass G} (hne : C ≠ C') :
    dotProduct (star (quantumDoubleKSectorVector (width := width) (height := height) C))
      (quantumDoubleKSectorVector (width := width) (height := height) C') = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : IsQuantumDoubleKFlat x
  · simp only [Pi.star_apply, quantumDoubleKSectorVector, dite_eq_left hx]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp
  · simp [quantumDoubleKSectorVector, hx]

omit [Fact (2 < width)] [Fact (2 < height)] [Fintype G] [DecidableEq G] in
theorem linearIndependent_quantumDoubleKSectorVector :
    LinearIndependent ℂ
      (quantumDoubleKSectorVector (width := width) (height := height) (G := G)) := by
  rw [linearIndependent_iff']
  intro s c hc C hCs
  rcases C with ⟨C, hC⟩
  obtain ⟨⟨g, h⟩, hrep⟩ := Quotient.exists_rep C
  change pairConjugacyClass G (g, h) = C at hrep
  subst hrep
  have hgh : Commute g h := hC
  have hv := congrFun hc (quantumDoubleKSectorWitness g h)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
  rw [Finset.sum_eq_single ⟨pairConjugacyClass G (g, h), hgh⟩] at hv
  · simpa [quantumDoubleKSectorVector_witness hgh] using hv
  · intro C' _ hne
    have hval : quantumDoubleKSectorVector (width := width) (height := height) C'
        (quantumDoubleKSectorWitness g h) = 0 := by
      simp [quantumDoubleKSectorVector, isQuantumDoubleKFlat_sectorWitness hgh,
        quantumDoubleKHolonomyClass_sectorWitness hgh, Ne.symm hne]
    simp [hval]
  · intro hnot; exact absurd hCs hnot

/-- The common kernel of the full-lattice quantum-double Hamiltonian is spanned
by the orthogonal topological sector indicator vectors.
SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2918–2923. -/
theorem ker_quantumDoubleKHamiltonian_eq_span_sectorVector :
    (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker =
      Submodule.span ℂ
        (Set.range (quantumDoubleKSectorVector (width := width) (height := height) (G := G))) := by
  classical
  apply le_antisymm
  · intro ψ hψ
    obtain ⟨hflat, hgauge⟩ := (mem_ker_quantumDoubleKHamiltonian_iff ψ).mp hψ
    let wit : CommutingPairConjugacyClass G → QuantumDoubleKLatticeConfig width height G :=
      fun C => quantumDoubleKSectorWitness C.val.out.1 C.val.out.2
    have hwit_comm (C : CommutingPairConjugacyClass G) : Commute C.val.out.1 C.val.out.2 := by
      have hC2 := C.property
      have hout : pairConjugacyClass G C.val.out = C.val := Quotient.out_eq C.val
      rw [← hout] at hC2
      exact (PairConjugacyClass.isCommuting_pairConjugacyClass C.val.out).mp hC2
    have hwit_flat (C : CommutingPairConjugacyClass G) : IsQuantumDoubleKFlat (wit C) :=
      isQuantumDoubleKFlat_sectorWitness (hwit_comm C)
    have hwit_class (C : CommutingPairConjugacyClass G) :
        quantumDoubleKHolonomyClass (wit C) (hwit_flat C) = C := by
      apply Subtype.ext
      have hout : pairConjugacyClass G C.val.out = C.val := Quotient.out_eq C.val
      exact (congrArg Subtype.val
        (quantumDoubleKHolonomyClass_sectorWitness (hwit_comm C))).trans hout
    have hdecomp : ψ = ∑ C : CommutingPairConjugacyClass G,
        ψ (wit C) • quantumDoubleKSectorVector (width := width) (height := height) C := by
      funext x
      rw [Finset.sum_apply]
      by_cases hx : IsQuantumDoubleKFlat x
      · let C := quantumDoubleKHolonomyClass x hx
        rw [Finset.sum_eq_single C]
        · simp only [Pi.smul_apply, smul_eq_mul, quantumDoubleKSectorVector, dite_eq_left hx]
          rw [ite_eq_left (rfl : quantumDoubleKHolonomyClass x hx = C), mul_one]
          obtain ⟨u, hu⟩ := exists_quantumDoubleKLatticeGauge_eq_of_holonomyClass_eq
            (hwit_flat C) hx (hwit_class C)
          rw [← hu, hgauge]
        · intro C' _ hne
          simp [quantumDoubleKSectorVector, dite_eq_left hx, Ne.symm hne, C]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [hflat x hx]
        symm
        apply Finset.sum_eq_zero
        intro C _
        simp [quantumDoubleKSectorVector, hx]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun C _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨C, rfl⟩
    exact quantumDoubleKSectorVector_mem_ker C

/-- The common kernel of the full-lattice quantum-double Hamiltonian equals the
span of the commuting torus PEPS closures of `K`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 5.7. -/
theorem ker_quantumDoubleKHamiltonian_eq_span_commutingClosure :
    (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} =>
        torusGClosure (width := width) (height := height)
          (rightRegularMatrix G) (quantumDoubleKTensor G) p.val.1 p.val.2)) := by
  rw [ker_quantumDoubleKHamiltonian_eq_span_sectorVector]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨C, hC⟩, rfl⟩
    obtain ⟨⟨g, h⟩, hrep⟩ := Quotient.exists_rep C
    change pairConjugacyClass G (g, h) = C at hrep
    subst hrep
    have hgh : Commute g h := hC
    have hcl := torusGClosure_quantumDoubleKTensor_eq (width := width) (height := height) hgh
    have hpos : 0 < Nat.card (Subgroup.centralizer ({g, h} : Set G)) :=
      Nat.card_pos_iff.mpr ⟨⟨1, Subgroup.one_mem _⟩, inferInstance⟩
    have hne : (Nat.card (Subgroup.centralizer ({g, h} : Set G)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hpos)
    have hmem : torusGClosure (width := width) (height := height)
        (rightRegularMatrix G) (quantumDoubleKTensor G) g h ∈
        Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} =>
          torusGClosure (width := width) (height := height)
            (rightRegularMatrix G) (quantumDoubleKTensor G) p.val.1 p.val.2)) :=
      Submodule.subset_span ⟨⟨(g, h), hgh⟩, rfl⟩
    rw [hcl] at hmem
    have hsmul := Submodule.smul_mem _
      (Nat.card (Subgroup.centralizer ({g, h} : Set G)) : ℂ)⁻¹ hmem
    simpa [smul_smul, inv_mul_cancel₀ hne] using hsmul
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨g, h⟩, hgh⟩, rfl⟩
    dsimp only
    rw [torusGClosure_quantumDoubleKTensor_eq hgh]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨pairConjugacyClass G (g, h), hgh⟩, rfl⟩)

/-- Topological degeneracy of the full-lattice quantum-double Hamiltonian on the
torus: its common-kernel dimension equals `Nat.card (CommutingPairConjugacyClass G)`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 5.9. -/
theorem finrank_ker_quantumDoubleKHamiltonian :
    Module.finrank ℂ (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  classical
  rw [ker_quantumDoubleKHamiltonian_eq_span_sectorVector,
    finrank_span_eq_card linearIndependent_quantumDoubleKSectorVector,
    Nat.card_eq_fintype_card]

/-- The full-lattice quantum-double interaction has a nonzero zero-energy ground space. -/
theorem zeroSpace_quantumDoubleKInteraction_ne_bot :
    (quantumDoubleKInteraction G width height).zeroSpace ≠ ⊥ := by
  intro hbot
  let C₀ : CommutingPairConjugacyClass G := ⟨pairConjugacyClass G (1, 1), Commute.one_left 1⟩
  let ψ := WithLp.toLp 2 (quantumDoubleKSectorVector (width := width) (height := height) C₀)
  have hmem : ψ ∈ (quantumDoubleKInteraction G width height).zeroSpace := by
    rw [ManyBody.Interaction.mem_zeroSpace_iff]
    have hker := quantumDoubleKSectorVector_mem_ker (width := width) (height := height) C₀
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, quantumDoubleKHamiltonian,
      ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
        (fun i => quantumDoubleKInteraction_posSemidef i)] at hker
    exact hker
  rw [hbot, Submodule.mem_bot] at hmem
  exact quantumDoubleKSectorVector_ne_zero C₀ (congrArg WithLp.ofLp hmem)

/-- The full-lattice quantum-double interaction is frustration free, with a
nonzero zero-energy ground space. -/
theorem isFrustrationFree_quantumDoubleKInteraction :
    (quantumDoubleKInteraction G width height).IsFrustrationFree :=
  ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot
    (Φ := quantumDoubleKInteraction G width height) quantumDoubleKInteraction_posSemidef
    zeroSpace_quantumDoubleKInteraction_ne_bot

/-- For a finite abelian group `G`, the torus quantum-double ground-space
degeneracy is `|G|²`. -/
theorem finrank_ker_quantumDoubleKHamiltonian_of_commGroup {A : Type*} [CommGroup A]
    [Fintype A] [DecidableEq A] :
    Module.finrank ℂ (Matrix.mulVecLin (quantumDoubleKHamiltonian A width height)).ker =
      Fintype.card A ^ 2 := by
  rw [finrank_ker_quantumDoubleKHamiltonian, card_commutingPairConjugacyClass_of_commGroup,
    Nat.card_eq_fintype_card]

end TNLean.PEPS
