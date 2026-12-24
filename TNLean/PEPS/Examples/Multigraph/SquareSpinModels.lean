/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.AKLT
public import TNLean.PEPS.Examples.Multigraph.SquareSimpleModels
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDouble
public import TNLean.PEPS.Examples.RVB

/-!
# Small-torus multigraph PEPS: AKLT, RVB, and dual quantum-double models

**Source.** Cirac, Pérez-García, Schuch, Verstraete 2021 (arXiv:2011.12127), Appendix A,
"Two dimensions: PEPS", `Papers/2011.12127/TN-Review-main.tex` lines 2432–2465, and
Schuch, Cirac, Pérez-García 2010 (arXiv:1001.3807), `Papers/1001.3807/paper_v3.tex`
lines 2824–2827 and 2904–2923.

**Formalized here.** On the labelled torus multigraph `TorusLabelledBond width height`, every site
carries four distinct incident virtual legs for **all** positive periods `width, height ≥ 1`
(`[NeZero width] [NeZero height]`), retaining distinct parallel bonds at `width = 2` or
`height = 2` and both incidences of self-loops at `width = 1` or `height = 1`. This completes the
resolution of the square-torus restrictions in `docs/paper-gaps/rmp_peps_examples_small_torus.tex`:

* **2D AKLT state** (`labelledTorusStateCoeff_aklt`): exact contraction of the symmetric-subspace
  site tensor with a singlet $\lvert 01\rangle-\lvert 10\rangle$ on every labelled bond for all
  `width, height ≥ 1`, agreement with `akltPEPS` for `width, height ≥ 3`, and an explicit
  nonvanishing Néel witness on the `2 × 2` torus (`labelledTorusStateCoeff_aklt_two_two_ne_zero`).
* **2D RVB state** (`labelledTorusOrientedRVBCoeff_eq_sum_dimer`, `labelledTorusStateCoeff_rvb`):
  exact dimer-covering singlet expansion on `TorusLabelledBond width height` for all
  `width, height ≥ 1` and arbitrary `±Y` bond orientations (source line 2445), specialized to the
  translation-invariant orientation `rvbSiteTensor` (source line 2447), plus agreement with
  `rvbPEPS` for `width, height ≥ 3`.
* **The `2 × 3` RVB contrast:**
  1. on the simple graph `torusGraph 2 3`, opposite horizontal legs share one edge and kill all
     horizontal dimers, so `stateCoeff (rvbPEPS 2 3) σ = 0` for every `σ`
     (`stateCoeff_rvbPEPS_two_three_eq_zero`);
  2. on `TorusLabelledBond 2 3` with the translation-invariant orientation `sign ≡ 1`, the two
     parallel horizontal bonds of each row carry opposite singlet orientations (`+Y` vs `-Y`) and
     cancel in pairs, so `labelledTorusStateCoeff rvbSiteTensor σ = 0` for every `σ`
     (`labelledTorusStateCoeff_rvb_two_three_eq_zero`);
  3. on the multigraph `TorusLabelledBond 2 3` with consistent left-to-right horizontal bond
     orientations (`rvbTwoColumnSign`, source line 2445), the state is explicitly nonzero: its
     amplitude at the column-polarized spin configuration `rvbTwoThreeWitnessSpin` equals `8 ≠ 0`
     (`labelledTorusOrientedRVBCoeff_two_three_witness`,
     `labelledTorusOrientedRVBCoeff_two_three_ne_zero`).
* **Dual quantum-double state** (`labelledTorusStateCoeff_quantumDoubleDual`): for every finite
  group `G` and all `width, height ≥ 1`, the dual tensor contracts to `|G|` on configurations
  satisfying Gauss' law with trivial holonomy and `0` otherwise, agreeing with
  `quantumDoubleDualPEPS` for `width, height ≥ 3`.

**Local fix (RVB singlet on the vacuum):** as in `TNLean/PEPS/Examples/RVB.lean`, the bond matrix
is `Y ⊕ 1` rather than `Y ⊕ 0`. Documented in `docs/paper-gaps/rmp_peps_rvb_bond_vacuum.tex`.

## References

- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product states and projected entangled pair states:
  Concepts, symmetries, theorems*, Appendix A
- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace TNLean
namespace PEPS

variable {width height : ℕ} [NeZero width] [NeZero height]

/-! ### 2D AKLT state on the labelled torus multigraph -/

section AKLT

/-- The singlet coefficient `Y_{b, a}` on a labelled torus bond `e`: between the right leg (`1`)
of `tail e` and left leg (`3`) of `head e` on horizontal bonds, and between the top leg (`0`) of
`head e` and down leg (`2`) of `tail e` on vertical bonds. -/
def akltLabelledBondSinglet (τ : TorusVertex width height → Fin 4 → Fin 2)
    (e : TorusLabelledBond width height) : ℂ :=
  if e.2 then
    singletY (τ (torusLabelledBondTail e) 2) (τ (torusLabelledBondHead e) 0)
  else
    singletY (τ (torusLabelledBondHead e) 3) (τ (torusLabelledBondTail e) 1)

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2432–2436.
On `TorusLabelledBond width height` for all positive `width` and `height`, the AKLT PEPS equals
$\bigotimes_v \Pi_{\mathrm{sym}}$ applied to a singlet $\lvert 01\rangle-\lvert 10\rangle$ on
every labelled bond, retaining distinct parallel bonds at period `2` and self-loops at period `1`.
-/
theorem labelledTorusStateCoeff_aklt (σ : TorusVertex width height → Fin 16) :
    labelledTorusStateCoeff akltSiteTensor σ =
      ∑ τ : TorusVertex width height → Fin 4 → Fin 2,
        (∏ v, symProjector (finFunctionFinEquiv.symm (σ v)) (τ v)) *
          ∏ e : TorusLabelledBond width height, akltLabelledBondSinglet τ e := by
  have hbond : ∀ τ : TorusVertex width height → Fin 4 → Fin 2,
      ∏ e : TorusLabelledBond width height, akltLabelledBondSinglet τ e =
        ∏ v, (singletY (τ (v.1 + 1, v.2) 3) (τ v 1) *
          singletY (τ (v.1, v.2 + 1) 2) (τ v 0)) := by
    intro τ
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [Fintype.prod_bool, akltLabelledBondSinglet, torusLabelledBondTail,
      torusLabelledBondHead, ↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [hbond]
  rw [labelledTorusStateCoeff_eq_sum]
  simp only [akltSiteTensor, akltSiteTensorFun, Matrix.mul_apply, Fintype.prod_sum]
  calc _ = ∑ τ : TorusVertex width height → Fin 4 → Fin 2,
        ∑ hb : TorusVertex width height → Fin 2, ∑ vb : TorusVertex width height → Fin 2,
          ∏ v, symProjector (finFunctionFinEquiv.symm (σ v)) (τ v) *
            akltLegs (τ v) ![vb v, hb v, vb (v.1, v.2 - 1), hb (v.1 - 1, v.2)] := by
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp only [Finset.prod_mul_distrib, ← Finset.mul_sum]
        congr 1
        simp only [akltLegs_vec]
        rw [Fintype.sum_eq_single (fun v => τ v 1), Fintype.sum_eq_single (fun v => τ v 0)]
        · simp only [one_apply_eq, one_mul, Finset.prod_mul_distrib]
          rw [mul_comm]
          congr 1
          · exact prod_torus_sub_fst fun a b => singletY (τ a 3) (τ b 1)
          · exact prod_torus_sub_snd fun a b => singletY (τ a 2) (τ b 0)
        · intro vb hvb
          obtain ⟨v, hv⟩ := Function.ne_iff.mp hvb
          exact Finset.prod_eq_zero (Finset.mem_univ v)
            (by rw [one_apply_ne (Ne.symm hv)]; ring)
        · intro hb hhb
          obtain ⟨v, hv⟩ := Function.ne_iff.mp hhb
          exact Finset.sum_eq_zero fun vb _ => Finset.prod_eq_zero (Finset.mem_univ v)
            (by rw [one_apply_ne (Ne.symm hv)]; ring)

/-- For `width, height ≥ 3`, the labelled-multigraph AKLT state agrees with `akltPEPS`. -/
theorem labelledTorusStateCoeff_aklt_eq_stateCoeff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    (σ : TorusVertex width height → Fin 16) :
    labelledTorusStateCoeff akltSiteTensor σ = stateCoeff (akltPEPS width height) σ :=
  labelledTorusStateCoeff_eq_stateCoeff_torusSiteTensor akltSiteTensor σ

/-- The Néel spin configuration on the `2 × 2` torus: all four spin-1/2 legs carry `0` on the
even sublattice (`x = y`) and `1` on the odd sublattice (`x ≠ y`). -/
def akltTwoTwoNeel (v : TorusVertex 2 2) : Fin 16 :=
  finFunctionFinEquiv (m := 2) (n := 4) fun _ => if v.1 = v.2 then 0 else 1

private theorem legWeight_eq_zero_iff (j : Fin 4 → Fin 2) :
    legWeight j = 0 ↔ j = fun _ => 0 := by
  revert j
  decide

private theorem legWeight_eq_four_iff (j : Fin 4 → Fin 2) :
    legWeight j = 4 ↔ j = fun _ => 1 := by
  revert j
  decide

private theorem akltTwoTwoNeel_singlet (v : TorusVertex 2 2) :
    singletY (if v.1 + 1 = v.2 then (0 : Fin 2) else 1) (if v.1 = v.2 then 0 else 1) *
      singletY (if v.1 = v.2 + 1 then (0 : Fin 2) else 1) (if v.1 = v.2 then 0 else 1) = 1 := by
  rcases v with ⟨x, y⟩
  have h1 : x + 1 = y ↔ x ≠ y := by revert x y; decide
  have h2 : x = y + 1 ↔ x ≠ y := by revert x y; decide
  simp only [h1, h2]
  by_cases h : x = y
  · simp [h, singletY_apply]
  · simp [h, singletY_apply]

/-- Explicit nonvanishing witness for the `2 × 2` multigraph AKLT state: its Néel amplitude
equals `1`. -/
theorem labelledTorusStateCoeff_aklt_two_two_neel :
    labelledTorusStateCoeff akltSiteTensor akltTwoTwoNeel = 1 := by
  rw [labelledTorusStateCoeff_aklt]
  let τ₀ : TorusVertex 2 2 → Fin 4 → Fin 2 := fun v _ => if v.1 = v.2 then 0 else 1
  rw [Fintype.sum_eq_single τ₀]
  · have hproj : ∏ v : TorusVertex 2 2,
        symProjector (finFunctionFinEquiv.symm (akltTwoTwoNeel v)) (τ₀ v) = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      simp only [akltTwoTwoNeel, Equiv.symm_apply_apply, symProjector_apply, τ₀]
      by_cases h : v.1 = v.2
      · have hw : legWeight (fun _ : Fin 4 => (0 : Fin 2)) = 0 := by decide
        simp [h, hw]
      · have hw : legWeight (fun _ : Fin 4 => (1 : Fin 2)) = 4 := by decide
        simp [h, hw]
    have hsing : ∏ e : TorusLabelledBond 2 2, akltLabelledBondSinglet τ₀ e = 1 := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_eq_one fun v _ => ?_
      simp only [Fintype.prod_bool, akltLabelledBondSinglet, torusLabelledBondTail,
        torusLabelledBondHead, ↓reduceIte, Bool.false_eq_true, τ₀]
      rw [mul_comm]
      exact akltTwoTwoNeel_singlet v
    rw [hproj, hsing, one_mul]
  · intro τ hτ
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hτ
    have hzero : ∏ u : TorusVertex 2 2,
        symProjector (finFunctionFinEquiv.symm (akltTwoTwoNeel u)) (τ u) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp only [akltTwoTwoNeel, Equiv.symm_apply_apply, symProjector_apply]
      by_cases hveq : v.1 = v.2
      · have hw : legWeight (fun _ : Fin 4 => (0 : Fin 2)) = 0 := by decide
        simp only [hveq, ↓reduceIte, hw]
        refine ite_eq_right fun heq => ?_
        have hτv : τ v = fun _ => 0 := (legWeight_eq_zero_iff (τ v)).mp heq.symm
        exact hv (by simp [τ₀, hveq, hτv])
      · have hw : legWeight (fun _ : Fin 4 => (1 : Fin 2)) = 4 := by decide
        simp only [hveq, ↓reduceIte, hw]
        refine ite_eq_right fun heq => ?_
        have hτv : τ v = fun _ => 1 := (legWeight_eq_four_iff (τ v)).mp heq.symm
        exact hv (by simp [τ₀, hveq, hτv])
    rw [hzero, zero_mul]

/-- The labelled-multigraph AKLT state is nonzero on the `2 × 2` torus. -/
theorem labelledTorusStateCoeff_aklt_two_two_ne_zero :
    labelledTorusStateCoeff (width := 2) (height := 2) akltSiteTensor ≠ 0 := by
  intro h
  have h1 := congrFun h akltTwoTwoNeel
  rw [labelledTorusStateCoeff_aklt_two_two_neel] at h1
  exact one_ne_zero h1

end AKLT

/-! ### 2D RVB state on the labelled torus multigraph -/

section RVB

/-- A dimer covering of the labelled torus multigraph `TorusLabelledBond width height`: every
site is covered by exactly one of its four incident labelled bonds. Parallel bonds at width or
height two are distinct edges, and self-loops at width or height one cannot be occupied. -/
def IsLabelledTorusDimerCovering (c : TorusLabelledBond width height → Bool) : Prop :=
  IsTorusDimerCovering (fun v => c (v, false)) (fun v => c (v, true))

instance (c : TorusLabelledBond width height → Bool) :
    Decidable (IsLabelledTorusDimerCovering c) := by
  unfold IsLabelledTorusDimerCovering
  infer_instance

/-- Diagonal bond-orientation matrix `diag(s, s, 1)` implementing the `±Y` link orientation of
arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` line 2445: scales spin
labels `0, 1` by `s` and fixes the vacuum `2`. -/
def rvbBondSignMatrix (s : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun a : Fin 3 => if a = 2 then 1 else (s : ℂ)

/-- The RVB PEPS on `TorusLabelledBond width height` with arbitrary per-bond orientation sign
`sign e` (`±1` on each link, source line 2445), for all positive `width` and `height`. -/
noncomputable def labelledTorusOrientedRVBCoeff (sign : TorusLabelledBond width height → ℤ)
    (σ : TorusVertex width height → Fin 2) : ℂ :=
  labelledTorusBondStateCoeff rvbSiteTensor (fun e => rvbBondSignMatrix (sign e)) σ

/-- The singlet weight `Y_{σ(head), σ(tail)}` on a horizontal labelled bond and
`Y_{σ(tail), σ(head)}` on a vertical labelled bond (matching the rightward/upward orientation of
`rvbSiteTensor`). -/
def rvbLabelledBondSinglet (σ : TorusVertex width height → Fin 2)
    (e : TorusLabelledBond width height) : ℂ :=
  if e.2 then
    (rvbSingletY (σ (torusLabelledBondTail e)).castSucc
      (σ (torusLabelledBondHead e)).castSucc : ℂ)
  else
    (rvbSingletY (σ (torusLabelledBondHead e)).castSucc
      (σ (torusLabelledBondTail e)).castSucc : ℂ)

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2440–2448.
For all positive `width` and `height` and any bond-orientation assignment `sign`, the RVB
multigraph PEPS equals the sum over all labelled-bond dimer coverings of the product of oriented
singlets `sign e · Y` on the occupied bonds. -/
theorem labelledTorusOrientedRVBCoeff_eq_sum_dimer
    (sign : TorusLabelledBond width height → ℤ) (σ : TorusVertex width height → Fin 2) :
    labelledTorusOrientedRVBCoeff sign σ =
      ∑ c : {c : TorusLabelledBond width height → Bool // IsLabelledTorusDimerCovering c},
        ∏ e : TorusLabelledBond width height,
          if c.val e then (sign e : ℂ) * rvbLabelledBondSinglet σ e else 1 := by
  rw [labelledTorusOrientedRVBCoeff, labelledTorusBondStateCoeff_eq_torusBondNetwork]
  change torusBondNetwork _ (fun v => Matrix.diagonal _) (fun v => Matrix.diagonal _) = _
  rw [torusBondNetwork_diagonal, ← Fintype.sum_prod_type']
  let enc : {c : TorusLabelledBond width height → Bool // IsLabelledTorusDimerCovering c} →
      (TorusVertex width height → Fin 3) × (TorusVertex width height → Fin 3) :=
    fun c => rvbCoveringBonds σ (fun v => c.val (v, false), fun v => c.val (v, true))
  have hval : ∀ c : {c : TorusLabelledBond width height → Bool // IsLabelledTorusDimerCovering c},
      (∏ v, (if (enc c).1 v = 2 then (1 : ℂ) else (sign (v, false) : ℂ)) *
          (if (enc c).2 v = 2 then (1 : ℂ) else (sign (v, true) : ℂ))) *
        (∏ v, rvbSiteTensor ((enc c).2 v) ((enc c).1 v) ((enc c).2 (v.1, v.2 - 1))
          ((enc c).1 (v.1 - 1, v.2)) (σ v)) =
      ∏ e : TorusLabelledBond width height,
        if c.val e then (sign e : ℂ) * rvbLabelledBondSinglet σ e else 1 := by
    intro c
    have hsite : ∀ v : TorusVertex width height,
        rvbSiteTensor ((enc c).2 v) ((enc c).1 v) ((enc c).2 (v.1, v.2 - 1))
          ((enc c).1 (v.1 - 1, v.2)) (σ v) =
        (if c.val ((v.1, v.2 - 1), true) then
            (rvbSingletY (σ v).castSucc (σ (v.1, v.2 - 1)).castSucc : ℂ) else 1) *
          (if c.val ((v.1 - 1, v.2), false) then
            (rvbSingletY (σ v).castSucc (σ (v.1 - 1, v.2)).castSucc : ℂ) else 1) := by
      intro v
      rw [rvbSiteTensor]
      dsimp only [enc, rvbCoveringBonds]
      rw [rvbSiteTensorInt_bondLabel _ _ _ _ _ _ _ (c.property v)]
      split_ifs <;> simp
    have hprodSite :
        (∏ v, rvbSiteTensor ((enc c).2 v) ((enc c).1 v) ((enc c).2 (v.1, v.2 - 1))
          ((enc c).1 (v.1 - 1, v.2)) (σ v)) =
        ∏ v, ((if c.val (v, false) then
            (rvbSingletY (σ (v.1 + 1, v.2)).castSucc (σ v).castSucc : ℂ) else 1) *
          (if c.val (v, true) then
            (rvbSingletY (σ (v.1, v.2 + 1)).castSucc (σ v).castSucc : ℂ) else 1)) := by
      simp only [hsite, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      · exact prod_torus_sub_fst fun a b =>
          if c.val (b, false) then (rvbSingletY (σ a).castSucc (σ b).castSucc : ℂ) else 1
      · exact prod_torus_sub_snd fun a b =>
          if c.val (b, true) then (rvbSingletY (σ a).castSucc (σ b).castSucc : ℂ) else 1
    rw [hprodSite, ← Finset.prod_mul_distrib,
      Fintype.prod_prod_type (f := fun e : TorusLabelledBond width height =>
        if c.val e then (sign e : ℂ) * rvbLabelledBondSinglet σ e else 1)]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [Fintype.prod_bool, rvbLabelledBondSinglet, torusLabelledBondTail,
      torusLabelledBondHead, ↓reduceIte, Bool.false_eq_true, enc, rvbCoveringBonds]
    have hf : (rvbBondLabel (c.val (v, false)) (σ v) = 2) ↔ c.val (v, false) = false := by
      simpa only [ne_eq, not_not, Bool.not_eq_true] using
        not_congr (rvbBondLabel_ne_two_iff (c.val (v, false)) (σ v))
    have ht : (rvbBondLabel (c.val (v, true)) (σ v) = 2) ↔ c.val (v, true) = false := by
      simpa only [ne_eq, not_not, Bool.not_eq_true] using
        not_congr (rvbBondLabel_ne_two_iff (c.val (v, true)) (σ v))
    simp only [hf, ht]
    cases c.val (v, false) <;> cases c.val (v, true) <;> simp
    ring
  symm
  refine Finset.sum_bij_ne_zero (fun c _ _ => enc c) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ _ _ c₂ _ _ h
    apply Subtype.ext
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext ⟨v, b⟩
    cases b
    · have hv := congrFun h1 v
      simp only [enc, rvbCoveringBonds] at hv
      have e1 := rvbBondLabel_ne_two_iff (c₁.val (v, false)) (σ v)
      have e2 := rvbBondLabel_ne_two_iff (c₂.val (v, false)) (σ v)
      rw [hv] at e1
      exact Bool.eq_iff_iff.mpr (e1.symm.trans e2)
    · have hv := congrFun h2 v
      simp only [enc, rvbCoveringBonds] at hv
      have e1 := rvbBondLabel_ne_two_iff (c₁.val (v, true)) (σ v)
      have e2 := rvbBondLabel_ne_two_iff (c₂.val (v, true)) (σ v)
      rw [hv] at e1
      exact Bool.eq_iff_iff.mpr (e1.symm.trans e2)
  · intro x _ hx
    have hsite : ∀ v, rvbSiteTensorInt (σ v) (x.2 v) (x.1 v) (x.2 (v.1, v.2 - 1))
        (x.1 (v.1 - 1, v.2)) ≠ 0 := by
      intro v hv
      apply hx
      have hzero : (∏ u, rvbSiteTensor (x.2 u) (x.1 u) (x.2 (u.1, u.2 - 1))
          (x.1 (u.1 - 1, u.2)) (σ u)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [rvbSiteTensor, hv])
      exact mul_eq_zero_of_right _ hzero
    let c : {c : TorusLabelledBond width height → Bool // IsLabelledTorusDimerCovering c} :=
      ⟨fun e => if e.2 then decide (x.2 e.1 ≠ 2) else decide (x.1 e.1 ≠ 2), fun v =>
        (rvbSiteTensorInt_ne_zero _ _ _ _ _ (hsite v)).1⟩
    have hbond : enc c = x :=
      Prod.ext (funext fun v => (rvbSiteTensorInt_ne_zero _ _ _ _ _ (hsite v)).2.2)
        (funext fun v => (rvbSiteTensorInt_ne_zero _ _ _ _ _ (hsite v)).2.1)
    refine ⟨c, Finset.mem_univ _, ?_, hbond⟩
    rw [← hval, hbond]
    exact hx
  · intro c _ _
    exact (hval c).symm

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2440–2448.
For all positive `width` and `height`, the translation-invariant RVB tensor `rvbSiteTensor`
contracts on `TorusLabelledBond width height` to the superposition over all labelled-bond dimer
coverings of products of singlets. -/
theorem labelledTorusStateCoeff_rvb (σ : TorusVertex width height → Fin 2) :
    labelledTorusStateCoeff rvbSiteTensor σ =
      ∑ c : {c : TorusLabelledBond width height → Bool // IsLabelledTorusDimerCovering c},
        ∏ e : TorusLabelledBond width height,
          if c.val e then rvbLabelledBondSinglet σ e else 1 := by
  have h1 : (fun _ : TorusLabelledBond width height => rvbBondSignMatrix 1) = fun _ => 1 := by
    funext _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rvbBondSignMatrix]
  have h0 : labelledTorusStateCoeff rvbSiteTensor σ =
      labelledTorusOrientedRVBCoeff (fun _ => 1) σ := by
    rw [labelledTorusOrientedRVBCoeff, h1]
    rfl
  rw [h0, labelledTorusOrientedRVBCoeff_eq_sum_dimer]
  simp

/-- For `width, height ≥ 3`, the labelled-multigraph RVB state agrees with `rvbPEPS`. -/
theorem labelledTorusStateCoeff_rvb_eq_stateCoeff
    [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)] [Fact (2 < height)]
    (σ : TorusVertex width height → Fin 2) :
    labelledTorusStateCoeff rvbSiteTensor σ = stateCoeff (rvbPEPS width height) σ :=
  labelledTorusStateCoeff_eq_stateCoeff_torusSiteTensor rvbSiteTensor σ

/-! #### The `2 × 3` torus contrast -/

private theorem rvbSiteTensorInt_right_eq_left_eq_two (s : Fin 2) (u r d : Fin 3)
    (h : rvbSiteTensorInt s u r d r ≠ 0) : r = 2 := by
  revert h
  revert s u r d
  decide

private theorem rvbSiteTensorInt_two_two_ne_iff (s : Fin 2) (u d : Fin 3)
    (h : rvbSiteTensorInt s u 2 d 2 ≠ 0) : decide (u ≠ 2) ≠ decide (d ≠ 2) := by
  revert h
  revert s u d
  decide

private theorem torusLeftEdge_eq_torusRightEdge_two [Fact (1 < height)]
    (v : TorusVertex 2 height) :
    torusLeftEdge v = torusRightEdge v := by
  rw [torusLeftEdge, torusRightEdge, torusRightEdge]
  refine ManyBody.Edge.ofAdj_eq_of_endpoints _ _ ?_
  have hsub : v.1 - 1 = v.1 + 1 := by
    generalize v.1 = x
    fin_cases x <;> decide
  have hend := ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right v.1 v.2)
  rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [h2, hsub]
    · rw [h1, Prod.ext_iff]
      exact ⟨sub_add_cancel _ _, rfl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [h1, hsub]
    · rw [h2, Prod.ext_iff]
      exact ⟨sub_add_cancel _ _, rfl⟩

/-- On the simple-graph `2 × 3` torus `torusGraph 2 3`, the right and left legs of every site
share one edge, eliminating all horizontal dimers; since a 3-cycle admits no vertical dimer
covering, `rvbPEPS 2 3` vanishes identically for every spin configuration `σ`. -/
theorem stateCoeff_rvbPEPS_two_three_eq_zero (σ : TorusVertex 2 3 → Fin 2) :
    stateCoeff (rvbPEPS 2 3) σ = 0 := by
  have : Fact (1 < (2 : ℕ)) := ⟨by decide⟩
  have : Fact (1 < (3 : ℕ)) := ⟨by decide⟩
  rw [rvbPEPS, stateCoeff_torusSiteTensor_eq_sum_edge]
  refine Finset.sum_eq_zero fun η _ => ?_
  by_contra hnz
  have hsite : ∀ v : TorusVertex 2 3,
      rvbSiteTensorInt (σ v) (η (torusUpEdge v)) (η (torusRightEdge v))
        (η (torusDownEdge v)) (η (torusLeftEdge v)) ≠ 0 := by
    intro v hv
    apply hnz
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [rvbSiteTensor, hv])
  have hhor : ∀ v : TorusVertex 2 3, η (torusRightEdge v) = 2 := by
    intro v
    have h := hsite v
    rw [torusLeftEdge_eq_torusRightEdge_two v] at h
    exact rvbSiteTensorInt_right_eq_left_eq_two _ _ _ _ h
  have hstep : ∀ y : ZMod 3,
      decide (η (torusUpEdge (0, y)) ≠ 2) ≠ decide (η (torusUpEdge (0, y - 1)) ≠ 2) := by
    intro y
    have h := hsite (0, y)
    rw [torusLeftEdge_eq_torusRightEdge_two, hhor (0, y), torusDownEdge] at h
    exact rvbSiteTensorInt_two_two_ne_iff _ _ _ h
  have h0 := hstep 0
  have h1 := hstep 1
  have h2 := hstep 2
  have s0 : (0 : ZMod 3) - 1 = 2 := by decide
  have s1 : (1 : ZMod 3) - 1 = 0 := by decide
  have s2 : (2 : ZMod 3) - 1 = 1 := by decide
  rw [s0] at h0
  rw [s1] at h1
  rw [s2] at h2
  generalize decide (η (torusUpEdge (0, 0)) ≠ 2) = b0 at h0 h1
  generalize decide (η (torusUpEdge (0, 1)) ≠ 2) = b1 at h1 h2
  generalize decide (η (torusUpEdge (0, 2)) ≠ 2) = b2 at h0 h2
  cases b0 <;> cases b1 <;> cases b2 <;> simp_all

private theorem rvbSingletY_antisymm (a b : Fin 2) :
    rvbSingletY a.castSucc b.castSucc = -rvbSingletY b.castSucc a.castSucc := by
  revert a b
  decide

private theorem covering_two_three_has_horiz {c : TorusLabelledBond 2 3 → Bool}
    (hc : IsLabelledTorusDimerCovering c) :
    (c ((0, 0), false) || c ((1, 0), false)) = true ∨
      (c ((0, 1), false) || c ((1, 1), false)) = true ∨
      (c ((0, 2), false) || c ((1, 2), false)) = true := by
  by_contra h
  simp only [not_or, Bool.or_eq_true, Bool.not_eq_true] at h
  obtain ⟨⟨h00, h10⟩, ⟨h01, h11⟩, ⟨h02, h12⟩⟩ := h
  have hv : ∀ y : ZMod 3, c ((0, y), false) = false → c ((1, y), false) = false →
      c ((0, y), true) ≠ c ((0, y - 1), true) := by
    intro y hr hl
    have hcount := hc (0, y)
    have hsub : (0 : ZMod 2) - 1 = 1 := by decide
    simp only [hsub, hr, hl] at hcount
    generalize c ((0, y), true) = a at hcount ⊢
    generalize c ((0, y - 1), true) = b at hcount ⊢
    cases a <;> cases b <;> simp_all
  have e0 := hv 0 h00 h10
  have e1 := hv 1 h01 h11
  have e2 := hv 2 h02 h12
  have s0 : (0 : ZMod 3) - 1 = 2 := by decide
  have s1 : (1 : ZMod 3) - 1 = 0 := by decide
  have s2 : (2 : ZMod 3) - 1 = 1 := by decide
  rw [s0] at e0
  rw [s1] at e1
  rw [s2] at e2
  generalize c ((0, 0), true) = b0 at e0 e1
  generalize c ((0, 1), true) = b1 at e1 e2
  generalize c ((0, 2), true) = b2 at e0 e2
  cases b0 <;> cases b1 <;> cases b2 <;> simp_all

private def rvbTwoThreeFirstHorizRow (c : TorusLabelledBond 2 3 → Bool) : ZMod 3 :=
  if c ((0, 0), false) || c ((1, 0), false) then 0
  else if c ((0, 1), false) || c ((1, 1), false) then 1
  else 2

private def rvbTwoThreeSwapRow (y₀ : ZMod 3) (c : TorusLabelledBond 2 3 → Bool) :
    TorusLabelledBond 2 3 → Bool :=
  fun e => if !e.2 && e.1.2 = y₀ then c ((e.1.1 + 1, y₀), false) else c e

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem zmod2_sub_one (x : ZMod 2) : x - 1 = x + 1 := by
  revert x; decide

private theorem zmod2_add_one_add_one (x : ZMod 2) : (x + 1) + 1 = x := by
  revert x; decide

private theorem rvbTwoThreeSwapRow_covering {c : TorusLabelledBond 2 3 → Bool}
    (hc : IsLabelledTorusDimerCovering c) (y₀ : ZMod 3) :
    IsLabelledTorusDimerCovering (rvbTwoThreeSwapRow y₀ c) := by
  intro ⟨x, y⟩
  have horig := hc (x, y)
  by_cases hy : y = y₀
  · subst hy
    have hx := zmod2_sub_one x
    have hx2 := zmod2_add_one_add_one x
    simp only [rvbTwoThreeSwapRow, Bool.not_true, Bool.false_and, Bool.not_false, Bool.true_and,
      hx, hx2] at horig ⊢
    generalize c ((x, y), true) = a at horig ⊢
    generalize c ((x, y), false) = b at horig ⊢
    generalize c ((x, y - 1), true) = d at horig ⊢
    generalize c ((x + 1, y), false) = e at horig ⊢
    cases a <;> cases b <;> cases d <;> cases e <;> simp_all
  · simp only [rvbTwoThreeSwapRow, Bool.not_true, Bool.false_and, Bool.not_false, Bool.true_and,
      hy]
    exact horig

private theorem rvbTwoThreeFirstHorizRow_swap (y₀ : ZMod 3) (c : TorusLabelledBond 2 3 → Bool) :
    rvbTwoThreeFirstHorizRow (rvbTwoThreeSwapRow y₀ c) = rvbTwoThreeFirstHorizRow c := by
  have hrow : ∀ y : ZMod 3,
      (rvbTwoThreeSwapRow y₀ c ((0, y), false) || rvbTwoThreeSwapRow y₀ c ((1, y), false)) =
        (c ((0, y), false) || c ((1, y), false)) := by
    intro y
    by_cases hy : y = y₀
    · subst hy
      simp only [rvbTwoThreeSwapRow, Bool.not_false, Bool.true_and,
        show (0 : ZMod 2) + 1 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from by decide]
      exact Bool.or_comm _ _
    · simp [rvbTwoThreeSwapRow, hy]
  simp only [rvbTwoThreeFirstHorizRow, hrow]

private theorem rvbTwoThreeSwapRow_invol (y₀ : ZMod 3) (c : TorusLabelledBond 2 3 → Bool) :
    rvbTwoThreeSwapRow y₀ (rvbTwoThreeSwapRow y₀ c) = c := by
  funext ⟨⟨x, y⟩, b⟩
  cases b
  · by_cases hy : y = y₀
    · subst hy
      simp [rvbTwoThreeSwapRow, zmod2_add_one_add_one x]
    · simp [rvbTwoThreeSwapRow, hy]
  · simp [rvbTwoThreeSwapRow]

/-- On `TorusLabelledBond 2 3`, even though horizontal dimer coverings exist, the
translation-invariant orientation `rvbSiteTensor` gives opposite singlet orientations (`+Y` and
`-Y`) to the two parallel horizontal bonds in every row. Swapping the two parallel horizontal
bonds on the first horizontally covered row is a sign-reversing involution on dimer coverings,
so the translation-invariant multigraph RVB state vanishes identically on `2 × 3`. -/
theorem labelledTorusStateCoeff_rvb_two_three_eq_zero (σ : TorusVertex 2 3 → Fin 2) :
    labelledTorusStateCoeff rvbSiteTensor σ = 0 := by
  rw [labelledTorusStateCoeff_rvb]
  let D := {c : TorusLabelledBond 2 3 → Bool // IsLabelledTorusDimerCovering c}
  let swap : D ≃ D :=
    { toFun := fun c => ⟨rvbTwoThreeSwapRow (rvbTwoThreeFirstHorizRow c.val) c.val,
        rvbTwoThreeSwapRow_covering c.property _⟩
      invFun := fun c => ⟨rvbTwoThreeSwapRow (rvbTwoThreeFirstHorizRow c.val) c.val,
        rvbTwoThreeSwapRow_covering c.property _⟩
      left_inv := fun c => Subtype.ext (by
        simp [rvbTwoThreeFirstHorizRow_swap, rvbTwoThreeSwapRow_invol])
      right_inv := fun c => Subtype.ext (by
        simp [rvbTwoThreeFirstHorizRow_swap, rvbTwoThreeSwapRow_invol]) }
  let w : D → ℂ := fun c =>
    ∏ e : TorusLabelledBond 2 3, if c.val e then rvbLabelledBondSinglet σ e else 1
  have hneg : ∀ c : D, w (swap c) = -w c := by
    intro c
    set y₀ := rvbTwoThreeFirstHorizRow c.val
    have hactive : (c.val ((0, y₀), false) || c.val ((1, y₀), false)) = true := by
      rcases covering_two_three_has_horiz c.property with h0 | h1 | h2
      · simp [y₀, rvbTwoThreeFirstHorizRow, h0]
      · by_cases h0 : (c.val ((0, 0), false) || c.val ((1, 0), false)) = true
        · simp [y₀, rvbTwoThreeFirstHorizRow, h0]
        · simp [y₀, rvbTwoThreeFirstHorizRow, h0, h1]
      · by_cases h0 : (c.val ((0, 0), false) || c.val ((1, 0), false)) = true
        · simp [y₀, rvbTwoThreeFirstHorizRow, h0]
        · by_cases h1 : (c.val ((0, 1), false) || c.val ((1, 1), false)) = true
          · simp [y₀, rvbTwoThreeFirstHorizRow, h0, h1]
          · simp [y₀, rvbTwoThreeFirstHorizRow, h0, h1, h2]
    have hnotboth : ¬(c.val ((0, y₀), false) = true ∧ c.val ((1, y₀), false) = true) := by
      rintro ⟨h0, h1⟩
      have hc0 := c.property (0, y₀)
      have hsub : (0 : ZMod 2) - 1 = 1 := by decide
      simp only [hsub, h0, h1] at hc0
      generalize c.val ((0, y₀), true) = a at hc0
      generalize c.val ((0, y₀ - 1), true) = b at hc0
      cases a <;> cases b <;> simp at hc0
    have hrowNeg :
        (if (swap c).val ((0, y₀), false) then rvbLabelledBondSinglet σ ((0, y₀), false) else 1) *
        (if (swap c).val ((1, y₀), false) then rvbLabelledBondSinglet σ ((1, y₀), false) else 1) =
        -((if c.val ((0, y₀), false) then rvbLabelledBondSinglet σ ((0, y₀), false) else 1) *
          (if c.val ((1, y₀), false) then rvbLabelledBondSinglet σ ((1, y₀), false) else 1)) := by
      have hs0 : (swap c).val ((0, y₀), false) = c.val ((1, y₀), false) := by
        simp [swap, rvbTwoThreeSwapRow, y₀, show (0 : ZMod 2) + 1 = 1 from rfl]
      have hs1 : (swap c).val ((1, y₀), false) = c.val ((0, y₀), false) := by
        simp [swap, rvbTwoThreeSwapRow, y₀, show (1 : ZMod 2) + 1 = 0 from by decide]
      have hanti : rvbLabelledBondSinglet σ ((1, y₀), false) =
          -rvbLabelledBondSinglet σ ((0, y₀), false) := by
        simp only [rvbLabelledBondSinglet, torusLabelledBondTail, torusLabelledBondHead,
          Bool.false_eq_true, ↓reduceIte, show (0 : ZMod 2) + 1 = 1 from rfl,
          show (1 : ZMod 2) + 1 = 0 from by decide]
        exact_mod_cast rvbSingletY_antisymm (σ (0, y₀)) (σ (1, y₀))
      rw [hs0, hs1]
      cases h0 : c.val ((0, y₀), false) <;> cases h1 : c.val ((1, y₀), false)
      · simp [h0, h1] at hactive
      · simp [hanti]
      · simp [hanti]
      · exact absurd ⟨h0, h1⟩ hnotboth
    let S : Finset (TorusLabelledBond 2 3) := {((0, y₀), false), ((1, y₀), false)}
    have hpair : (((0 : ZMod 2), y₀), false) ≠ (((1 : ZMod 2), y₀), false) := fun h =>
      (by decide : (0 : ZMod 2) ≠ 1) (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
    have hother : ∀ e ∈ Sᶜ,
        (if (swap c).val e then rvbLabelledBondSinglet σ e else 1) =
          (if c.val e then rvbLabelledBondSinglet σ e else 1) := by
      intro ⟨⟨x, y⟩, b⟩ he
      have hmem : ((x, y), b) ∉ S := Finset.mem_compl.mp he
      cases b
      · have hy : y ≠ y₀ := by
          intro hy
          subst hy
          apply hmem
          rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [S]
        simp [swap, rvbTwoThreeSwapRow, y₀, hy]
      · simp [swap, rvbTwoThreeSwapRow]
    dsimp only [w]
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S,
      Finset.prod_congr rfl hother]
    dsimp only [S]
    rw [Finset.prod_pair hpair, Finset.prod_pair hpair, hrowNeg, neg_mul]
  have hsum : ∑ c : D, w c = -∑ c : D, w c := by
    calc ∑ c : D, w c = ∑ c : D, w (swap c) := (Fintype.sum_equiv swap _ _ fun _ => rfl).symm
      _ = ∑ c : D, -w c := Finset.sum_congr rfl fun c _ => hneg c
      _ = -∑ c : D, w c := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ c : D, w c = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Consistent left-to-right horizontal bond orientation on a width-2 torus: `+1` on
`((0, y), false)` and `-1` on `((1, y), false)`, so both parallel horizontal links between
`(0, y)` and `(1, y)` carry the singlet $\lvert 01\rangle-\lvert 10\rangle$ from column `0` to
column `1` (the per-link `±Y` orientation of arXiv:2011.12127, line 2445). -/
def rvbTwoColumnSign {h : ℕ} (e : TorusLabelledBond 2 h) : ℤ :=
  if !e.2 && e.1.1 = 1 then -1 else 1

/-- Column-polarized spin configuration on the `2 × 3` torus: spin `0` in column `0` and spin `1`
in column `1`. -/
def rvbTwoThreeWitnessSpin (v : TorusVertex 2 3) : Fin 2 :=
  if v.1 = 0 then 0 else 1

private theorem horizCov_count (x : ZMod 2) (b : Bool) :
    [false, decide (x = if b then 1 else 0), false,
      decide (x + 1 = if b then 1 else 0)].count true = 1 := by
  revert x b
  decide

private theorem rvbTwoThreeWitness_horiz_factor (x : ZMod 2) (y : ZMod 3) (b : Bool) :
    (if (!false && decide (x = if b then 1 else 0)) = true then
        (rvbTwoColumnSign ((x, y), false) : ℂ) *
          rvbLabelledBondSinglet rvbTwoThreeWitnessSpin ((x, y), false)
      else 1) = 1 := by
  have hx01 : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx01 with rfl | rfl <;> cases b
  · have h1 : (0 : ZMod 2) + 1 = 1 := rfl
    simp [rvbTwoColumnSign, rvbLabelledBondSinglet, torusLabelledBondTail,
      torusLabelledBondHead, rvbTwoThreeWitnessSpin, rvbSingletY, h1]
  · simp
  · simp
  · have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [rvbTwoColumnSign, rvbLabelledBondSinglet, torusLabelledBondTail,
      torusLabelledBondHead, rvbTwoThreeWitnessSpin, rvbSingletY, h1]

/-- Source: arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2440–2445.
On the labelled multigraph `TorusLabelledBond 2 3` with consistent left-to-right horizontal
singlet orientations (`rvbTwoColumnSign`), the `2 × 3` RVB state at `rvbTwoThreeWitnessSpin`
equals `8`, receiving `+1` from each of the `2^3 = 8` purely horizontal coverings. -/
theorem labelledTorusOrientedRVBCoeff_two_three_witness :
    labelledTorusOrientedRVBCoeff rvbTwoColumnSign rvbTwoThreeWitnessSpin = 8 := by
  rw [labelledTorusOrientedRVBCoeff_eq_sum_dimer]
  let D := {c : TorusLabelledBond 2 3 → Bool // IsLabelledTorusDimerCovering c}
  let horizCov : (ZMod 3 → Bool) → D := fun f =>
    ⟨fun e => !e.2 && decide (e.1.1 = if f e.1.2 then 1 else 0), by
      intro ⟨x, y⟩
      simp only [Bool.not_true, Bool.false_and, Bool.not_false, Bool.true_and, zmod2_sub_one x]
      exact horizCov_count x (f y)⟩
  have hval : ∀ f : ZMod 3 → Bool,
      (∏ e : TorusLabelledBond 2 3,
        if (horizCov f).val e then
          (rvbTwoColumnSign e : ℂ) * rvbLabelledBondSinglet rvbTwoThreeWitnessSpin e
        else 1) = 1 := by
    intro f
    refine Finset.prod_eq_one fun ⟨⟨x, y⟩, b⟩ _ => ?_
    cases b
    · exact rvbTwoThreeWitness_horiz_factor x y (f y)
    · simp [horizCov]
  calc
    (∑ c : D, ∏ e : TorusLabelledBond 2 3,
        if c.val e then (rvbTwoColumnSign e : ℂ) * rvbLabelledBondSinglet rvbTwoThreeWitnessSpin e
        else 1)
      = ∑ f : ZMod 3 → Bool, (1 : ℂ) := by
          symm
          refine Finset.sum_bij_ne_zero (fun f _ _ => horizCov f)
            (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro f₁ _ _ f₂ _ _ h
            funext y
            have he := congrFun (congrArg Subtype.val h) ((1, y), false)
            simp only [horizCov, Bool.not_false, Bool.true_and] at he
            cases h1 : f₁ y <;> cases h2 : f₂ y <;> simp [h1, h2] at he ⊢
          · intro c _ hc
            have hvert0 : ∀ v : TorusVertex 2 3, c.val (v, true) = false := by
              intro v
              by_contra htrue
              have hct : c.val (v, true) = true := Bool.eq_true_of_not_eq_false htrue
              apply hc
              refine Finset.prod_eq_zero (Finset.mem_univ (v, true)) ?_
              simp only [hct, ↓reduceIte, rvbLabelledBondSinglet, torusLabelledBondTail,
                torusLabelledBondHead, rvbTwoThreeWitnessSpin]
              have hdiag : ∀ a : Fin 2, (rvbSingletY a.castSucc a.castSucc : ℂ) = 0 := by
                intro a; fin_cases a <;> simp [rvbSingletY]
              rw [hdiag, mul_zero]
            let f : ZMod 3 → Bool := fun y => c.val ((1, y), false)
            refine ⟨f, Finset.mem_univ _, one_ne_zero, Subtype.ext ?_⟩
            funext ⟨⟨x, y⟩, b⟩
            cases b
            · have hrow := c.property (0, y)
              have hsub : (0 : ZMod 2) - 1 = 1 := by decide
              simp only [hsub, hvert0] at hrow
              have hne : c.val ((0, y), false) = !c.val ((1, y), false) := by
                generalize c.val ((0, y), false) = a at hrow ⊢
                generalize c.val ((1, y), false) = b at hrow ⊢
                cases a <;> cases b <;> simp_all
              have h0 : ∀ b : Bool, decide ((0 : ZMod 2) = if b then 1 else 0) = !b := by decide
              have h1 : ∀ b : Bool, decide ((1 : ZMod 2) = if b then 1 else 0) = b := by decide
              rcases zmod2_eq_zero_or_one x with rfl | rfl
              · simp only [horizCov, f, hne, Bool.not_false, Bool.true_and, h0]
              · simp only [horizCov, f, Bool.not_false, Bool.true_and, h1]
            · simp [horizCov, hvert0]
          · intro f _ _
            exact (hval f).symm
    _ = 8 := by
          simp [Finset.sum_const, Fintype.card_pi, ZMod.card]

/-- Explicit nonvanishing witness on `TorusLabelledBond 2 3`: with consistent horizontal singlet
orientations (`rvbTwoColumnSign`), the multigraph RVB state is nonzero, contrasting the
identically vanishing simple-graph `rvbPEPS 2 3`. -/
theorem labelledTorusOrientedRVBCoeff_two_three_ne_zero :
    labelledTorusOrientedRVBCoeff (height := 3) rvbTwoColumnSign ≠ 0 := by
  intro h
  have h8 := congrFun h rvbTwoThreeWitnessSpin
  rw [labelledTorusOrientedRVBCoeff_two_three_witness] at h8
  norm_num at h8

end RVB

/-! ### Dual quantum-double state on the labelled torus multigraph -/

section QuantumDoubleDual

open Classical in
/-- Source: arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex` lines 2824–2827 and 2914–2923;
arXiv:2011.12127, Appendix A, `Papers/2011.12127/TN-Review-main.tex` lines 2460–2461.
On `TorusLabelledBond width height` for any finite group `G` and all positive `width` and
`height`, the dual quantum-double tensor contracts to `|G|` on configurations satisfying Gauss'
law with trivial holonomy and `0` otherwise. -/
theorem labelledTorusStateCoeff_quantumDoubleDual {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (s : TorusVertex width height → G × G × G × G) :
    labelledTorusStateCoeff (quantumDoubleDualTensor G) s =
      if IsQuantumDoubleGaussLaw s ∧ IsQuantumDoubleTrivialHolonomy s then
        (Fintype.card G : ℂ) else 0 := by
  classical
  set P : (TorusVertex width height → G) → (TorusVertex width height → G) → Prop :=
    fun f U => ∀ v, s v = quantumDoubleDualSpins (U v, f (v.1 + 1, v.2), U (v.1, v.2 - 1), f v)
  have hsum : labelledTorusStateCoeff (quantumDoubleDualTensor G) s =
      ∑ f : TorusVertex width height → G, ∑ U : TorusVertex width height → G,
        if P f U then (1 : ℂ) else 0 := by
    rw [labelledTorusStateCoeff_eq_sum]
    let eR : (TorusVertex width height → G) ≃ (TorusVertex width height → G) :=
      Equiv.arrowCongr (Equiv.addRight ((1, 0) : TorusVertex width height)).symm (Equiv.refl G)
    rw [← Equiv.sum_comp eR]
    refine Fintype.sum_congr _ _ fun f => ?_
    refine Fintype.sum_congr _ _ fun U => ?_
    simp only [eR, P, quantumDoubleDualTensor, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_symm, Function.comp_apply, Equiv.coe_addRight, Fintype.prod_boole]
    have hx : ∀ i : TorusVertex width height, i + (1, 0) = (i.1 + 1, i.2) :=
      fun i => Prod.ext rfl (add_zero _)
    simp only [hx, sub_add_cancel]
  rw [hsum]
  simp only [P, forall_eq_quantumDoubleDualSpins_iff, ite_and, Fintype.sum_ite_eq']
  have hiff : ((∀ v, (s v).2.1 * (s v).1 = (s v).2.2.1 * (s v).2.2.2) ∧
      ∃ f, IsTorusParallelSection (quantumDoubleDualRowTransport s)
        (quantumDoubleDualColumnTransport s) f) ↔
      IsQuantumDoubleGaussLaw s ∧ IsQuantumDoubleTrivialHolonomy s := by
    constructor
    · rintro ⟨hV, hE⟩
      obtain ⟨hflat, hrow, hcol⟩ := exists_isTorusParallelSection_iff.mp hE
      exact ⟨⟨hV, (isTorusFlat_quantumDoubleDualTransport_iff hV).mp hflat⟩, hrow, hcol⟩
    · rintro ⟨⟨hV, hP⟩, hrow, hcol⟩
      exact ⟨hV, exists_isTorusParallelSection_iff.mpr
        ⟨(isTorusFlat_quantumDoubleDualTransport_iff hV).mpr hP, hrow, hcol⟩⟩
  by_cases hV : ∀ v, (s v).2.1 * (s v).1 = (s v).2.2.1 * (s v).2.2.2
  · rw [Finset.sum_congr rfl fun f _ => ite_eq_left hV, Finset.sum_boole,
      ← Fintype.card_subtype, card_isTorusParallelSection]
    split_ifs with hE hGL hTH hGL hTH <;> push_cast
    all_goals first
      | rfl
      | exact absurd (hiff.mp ⟨hV, hE⟩) (by tauto)
      | exact absurd (hiff.mpr ⟨hGL, hTH⟩).2 hE
  · simp only [hV, ite_false, Finset.sum_const_zero]
    have : ¬IsQuantumDoubleGaussLaw s := fun h => hV h.vertex
    simp [this]

/-- For `width, height ≥ 3`, the labelled-multigraph dual quantum-double contraction agrees with
`quantumDoubleDualPEPS`. -/
theorem labelledTorusStateCoeff_quantumDoubleDual_eq_stateCoeff {G : Type*} [Group G]
    [DecidableEq G] [Fintype G] [Fact (1 < width)] [Fact (1 < height)] [Fact (2 < width)]
    [Fact (2 < height)] (s : TorusVertex width height → G × G × G × G) :
    labelledTorusStateCoeff (quantumDoubleDualTensor G) s =
      stateCoeff (quantumDoubleDualPEPS G width height)
        (fun v => Fintype.equivFin (G × G × G × G) (s v)) := by
  rw [labelledTorusStateCoeff_quantumDoubleDual, stateCoeff_quantumDoubleDualPEPS]

end QuantumDoubleDual

end PEPS
end TNLean
