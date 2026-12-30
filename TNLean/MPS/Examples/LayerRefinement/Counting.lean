/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Classification
import TNLean.MPS.Examples.LayerRefinement.CharacterGauge
import TNLean.MPS.FundamentalTheorem.Refinement.LayerSchedule
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Counting the roots

For a weight of multiplicity \(n\), arranging its labels in marked cycles
of length \(p\) gives \(n!/(n/p)!\) choices. For a stack of \(k\) layers
each arrangement admits \(4^{k-k/p}\) distinct phases. We count maps,
so changing the Kraus representation introduces no additional choices.

## References

* Bhat, Hillier, Mallick, Kumar, *Roots of completely positive maps*,
  arXiv:1812.08123, Problem 3.11.
* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement LayerCycles

variable {ι : Type*}

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

section LabelledEquivalences

variable {α β γ : Type*}

private abbrev Labelled (u : α → γ) (v : β → γ) :=
  {e : α ≃ β // ∀ i, v (e i) = u i}

private def byLabel (u : α → γ) (v : β → γ) :
    (∀ c, {i // u i = c} ≃ {j // v j = c}) ≃ Labelled u v where
  toFun f := ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩
  invFun e c := Equiv.subtypeEquiv e.val (fun i ↦ by rw [e.property])
  left_inv f := by
    funext c
    ext ⟨i, hi⟩
    subst c
    rfl
  right_inv e := by
    apply Subtype.ext
    ext i
    rfl

private theorem card_labelled [Finite α] [Finite β] [Fintype γ] (u : α → γ) (v : β → γ)
    (h : ∀ c, Nat.card {i // u i = c} = Nat.card {j // v j = c}) :
    Nat.card (Labelled u v) = ∏ c, (Nat.card {j // v j = c}).factorial := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [← Nat.card_congr (byLabel u v), Nat.card_pi]
  refine prod_congr rfl fun c _ ↦ ?_
  have hc := h c
  simp only [Nat.card_eq_fintype_card] at hc
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq hc), hc,
    Nat.card_eq_fintype_card]

end LabelledEquivalences

section Schedules

variable {γ : Type*} {u : ι → γ} [DecidableEq ι] {p : ℕ}

variable [NeZero p]

section

variable {κ : Type*} {v : κ → γ}

private abbrev Enumerated (u : ι → γ) (p : ℕ) (v : κ → γ) :=
  Σ s : Schedule u p, Labelled v (fun i : s.marks ↦ u i.val)

private noncomputable def arrange [Finite ι] (d : Enumerated u p v) :
    Labelled (fun z : κ × Fin p ↦ v z.1) u :=
  ⟨(Equiv.prodCongr d.2.val (Equiv.refl _)).trans d.1.slots,
    fun z ↦ (d.1.slots_label _ _).trans (d.2.property z.1)⟩

private theorem arranged_zero [Finite ι] (d : Enumerated u p v) (k : κ) :
    (arrange d).val (k, 0) = (d.2.val k).val := d.1.slots_zero _

private theorem arranged_marks [Finite ι] (d : Enumerated u p v) :
    Set.range (fun k ↦ (arrange d).val (k, 0)) = (d.1.marks : Set ι) := by
  simp_rw [arranged_zero]
  ext i
  constructor
  · rintro ⟨k, rfl⟩
    exact (d.2.val k).property
  · intro hi
    obtain ⟨k, hk⟩ := d.2.val.surjective ⟨i, hi⟩
    exact ⟨k, congrArg Subtype.val hk⟩

private theorem arranged_perm [Finite ι] (d : Enumerated u p v) (k : κ) (r : Fin p) :
    d.1.perm ((arrange d).val (k, r)) = (arrange d).val (k, r + 1) :=
  d.1.slots_next _ _

private theorem arrange_injective [Finite ι] :
    Function.Injective (fun d : Enumerated u p v ↦ arrange d) := by
  intro d d' he
  change arrange d = arrange d' at he
  have hs : d.1 = d'.1 := by
    apply Schedule.ext
    · ext i
      obtain ⟨⟨k, r⟩, rfl⟩ := (arrange d).val.surjective i
      rw [arranged_perm, he, arranged_perm]
    · apply Finset.coe_injective
      rw [← arranged_marks, ← arranged_marks, he]
  obtain ⟨s, e⟩ := d
  obtain ⟨s', e'⟩ := d'
  change s = s' at hs
  subst s'
  have h : e = e' := by
    apply Subtype.ext
    ext k
    exact (arranged_zero ⟨s, e⟩ k).symm.trans (by rw [he]; exact arranged_zero ⟨s, e'⟩ k)
  rw [h]

open Fin.NatCast in
private theorem arrange_surjective [Finite ι] :
    Function.Surjective (fun d : Enumerated u p v ↦ arrange d) := by
  let := Fintype.ofFinite ι
  intro e
  let f := e.val
  let σ := f.symm.trans ((Equiv.prodCongr (Equiv.refl κ) (Equiv.addRight 1)).trans f)
  let A := univ.filter fun i ↦ (f.symm i).2 = 0
  have hσ (k : κ) (r : Fin p) : σ (f (k, r)) = f (k, r + 1) := by simp [σ]
  have hpow (k : κ) (r : Fin p) (n : ℕ) :
      (σ ^ n) (f (k, r)) = f (k, r + n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ, Nat.cast_succ, add_assoc]
  have hs (i : ι) : u (σ i) = u i := by
    obtain ⟨⟨k, r⟩, rfl⟩ := f.surjective i
    rw [hσ]
    exact (e.property (k, r + 1)).trans (e.property (k, r)).symm
  have hc : σ ^ p = 1 := by
    ext i
    obtain ⟨⟨k, r⟩, rfl⟩ := f.surjective i
    rw [hpow, Fin.natCast_self, add_zero]
    rfl
  have hw (i : ι) : ∑ n ∈ range p, (if (σ ^ n) i ∈ A then 1 else 0 : ℕ) = 1 := by
    obtain ⟨⟨k, r⟩, rfl⟩ := f.surjective i
    simp only [hpow, A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ (if r + (n : Fin p) = 0 then 1 else 0 : ℕ))]
    simp only [Fin.cast_val_eq_self]
    exact (Equiv.sum_comp (Equiv.addLeft r) fun j ↦ (if j = 0 then 1 else 0 : ℕ)).trans
      (by simp)
  let s : Schedule u p := ⟨σ, A, hs, hc, hw⟩
  let g : κ ≃ s.marks :=
    { toFun := fun k ↦ ⟨f (k, 0), by simp [s, A]⟩
      invFun := fun i ↦ (f.symm i.val).1
      left_inv := fun k ↦ by simp
      right_inv := fun i ↦ by
        have hi : (f.symm i.val).2 = 0 := (mem_filter.mp i.property).2
        apply Subtype.ext
        change f ((f.symm i.val).1, 0) = i.val
        rw [← hi, Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨⟨s, g, fun k ↦ e.property (k, 0)⟩, ?_⟩
  apply Subtype.ext
  ext ⟨k, r⟩
  change (σ ^ r.val) (f (k, 0)) = f (k, r)
  rw [hpow, Fin.cast_val_eq_self, zero_add]

end

private theorem card_schedules [Finite ι] [Fintype γ] (s₀ : Schedule u p) :
    Nat.card (Schedule u p) * ∏ c, (Nat.card {i // u i = c} / p).factorial =
      ∏ c, (Nat.card {i // u i = c}).factorial := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (Schedule u p)
  let v (k : s₀.marks) := u k.val
  let f (z : s₀.marks × Fin p) := v z.1
  have h (c : γ) : Nat.card {z // f z = c} = Nat.card {i // u i = c} := by
    refine Nat.card_congr (Equiv.subtypeEquiv s₀.slots ?_)
    rintro ⟨k, r⟩
    rw [s₀.slots_label]
  have hm (s : Schedule u p) (c : γ) :
      Nat.card {i : s.marks // u i.val = c} = Nat.card {i // u i = c} / p := by
    rw [← s.card_fiber c, Nat.mul_div_cancel _ (NeZero.pos p)]
  have hg (s : Schedule u p) :
      Nat.card (Labelled v (fun k : s.marks ↦ u k.val)) =
        ∏ c, (Nat.card {i // u i = c} / p).factorial := by
    rw [card_labelled _ _ (fun c ↦ (hm s₀ c).trans (hm s c).symm)]
    exact prod_congr rfl fun c _ ↦ congrArg Nat.factorial (hm s c)
  let e : Enumerated u p v ≃ Labelled f u :=
    Equiv.ofBijective (fun d ↦ arrange d) ⟨arrange_injective, arrange_surjective⟩
  have he := (Nat.card_congr e).trans (card_labelled f u h)
  rw [Nat.card_sigma] at he
  simpa only [hg, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card] using he

end Schedules

section Counting

variable [Fintype ι] [DecidableEq ι] {t : ι → ℝ} {p : ℕ}

private abbrev ValidData (t : ι → ℝ) (p : ℕ) :=
  Σ s : Schedule (Set.rangeFactorization t) p,
    {χ : AddChar Cfg ℂ // ∀ x, ∏ r ∈ range p, χ ((reorder s.perm ^ r) x) = 1}

private noncomputable def realize (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    (d : ValidData t p) :
    {F : End // IsCPMap F ∧ F ^ p = Kraus.mapLM (stack t)} :=
  ⟨_, (cp_root_iff_cycleTensor ht hp _).mpr
    ⟨d.1.perm, d.1.marks, d.2.val, fun i ↦ congrArg Subtype.val (d.1.preserve i),
      d.1.period, d.1.visits, d.2.property, rfl⟩⟩

private theorem realize_bijective (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) :
    Function.Bijective (realize ht hp) := by
  constructor
  · rintro ⟨s, χ⟩ ⟨s', χ'⟩ he
    obtain ⟨hσ, hA, hχ⟩ := cycleTensor_unique (σ := s.perm) (τ := s'.perm)
      (A := s.marks) (B := s'.marks) (χ := χ.val) (ψ := χ'.val) ht (congrArg Subtype.val he)
    have hs := Schedule.ext hσ hA
    subst s'
    rw [Subtype.ext hχ]
  · intro F
    obtain ⟨σ, A, χ, hs, hc, hw, hχ, he⟩ := (cp_root_iff_cycleTensor ht hp F.val).mp F.property
    exact ⟨⟨⟨σ, A, fun i ↦ Subtype.ext (hs i), hc, hw⟩, χ, hχ⟩, Subtype.ext he.symm⟩

omit [DecidableEq ι] in
/-- There are finitely many completely positive roots, including at the singular point. -/
theorem finite_cp_roots (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) :
    Finite {F : End // IsCPMap F ∧ F ^ p = Kraus.mapLM (stack t)} := by
  classical
  exact Finite.of_surjective _ (realize_bijective ht hp).2

omit [DecidableEq ι] in
/-- Exact number of distinct completely positive roots when the multiplicities
admit the order \(p\). Writing \(n_u\) for the multiplicities and \(k\) for
their sum, this number is \(4^{k-k/p}\prod_u n_u!/(n_u/p)!\). -/
theorem card_cp_roots (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    (hd : ∀ u, p ∣ Nat.card {i // t i = u}) :
    Nat.card {F : End // IsCPMap F ∧ F ^ p = Kraus.mapLM (stack t)} *
        ∏ u : Set.range t, (Nat.card {i // t i = u.val} / p).factorial =
      4 ^ (Fintype.card ι - Fintype.card ι / p) *
        ∏ u : Set.range t, (Nat.card {i // t i = u.val}).factorial := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let S := Schedule (Set.rangeFactorization t) p
  let := Fintype.ofFinite S
  obtain ⟨F, hF, he⟩ := (isPDivisibleChannel_iff ht hp).mpr hd
  obtain ⟨σ, A, χ, hs, hc, hw, _, _⟩ := (cp_root_iff_cycleTensor ht hp F).mp ⟨hF.cp, he.symm⟩
  let s₀ : S := ⟨σ, A, fun i ↦ Subtype.ext (hs i), hc, hw⟩
  have hg := card_schedules s₀
  have hu (u : Set.range t) : Nat.card {i // Set.rangeFactorization t i = u} =
      Nat.card {i // t i = u.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
  simp_rw [hu] at hg
  have hcount : Nat.card (ValidData t p) =
      4 ^ (Fintype.card ι - Fintype.card ι / p) * Nat.card S := by
    rw [Nat.card_sigma, Nat.card_eq_fintype_card, mul_comm, ← card_univ, ← smul_eq_mul,
      ← sum_const]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [card_characters hp s.period s.visits]
    have hmarks : s.marks.card = Fintype.card ι / p := by
      rw [← s.card_marks, Nat.mul_div_cancel _ hp]
    rw [hmarks]
  rw [← Nat.card_congr (Equiv.ofBijective _ (realize_bijective ht hp)), hcount,
    mul_assoc, hg]

end Counting

end MPSTensor.ReflectionShift
