/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.Restriction.CutRank

/-!
# Wires between two parties

The wire of dimension `q` between two parties `a` and `b` is the unnormalized maximally
entangled vector `∑_{i < q} |i⟩_a |i⟩_b`, read as a vector of all the parties: the parties `a`
and `b` hold the basis `Fin q` and every other party holds a one-point basis. Its coefficient
at a configuration is one when the entries at `a` and `b` agree.

Contracting the two indices at `b` turns the tensor product of the wires from `a` to `b` and
from `b` to `c` into the wire from `a` to `c`, so wires satisfy a triangle inequality in
multiplicative form at every point of the asymptotic spectrum. The flattening rank of a wire
is `q` across a cut that separates its two ends, and one across every other cut.

## Main definitions

* `TNLean.Spectrum.wireDim`, `TNLean.Spectrum.WireSites` — the local dimensions and the basis
  types of a wire.
* `TNLean.Spectrum.wire` — the wire between two parties.

## Main results

* `TNLean.Spectrum.restricts_tensor_wire` — the wire from `a` to `c` is a restriction of the
  tensor product of the wires from `a` to `b` and from `b` to `c`.
* `TNLean.Spectrum.IsSpectralPoint.wire_le_mul` — the triangle inequality at a point of the
  spectrum.
* `TNLean.Spectrum.cutRank_wire_of_mem_of_notMem`, `TNLean.Spectrum.cutRank_wire_of_notMem_of_mem`,
  `TNLean.Spectrum.cutRank_wire_of_mem_iff` — the flattening ranks of a wire.

## References

* M. Christandl, P. Vrana, J. Zuiddam, *Asymptotic tensor rank of graph tensors: beyond matrix
  multiplication*, arXiv:1609.07476, §1 (tensors of graphs with a maximally entangled pair on
  every edge).
* M. Christandl, P. Vrana, J. Zuiddam, *Universal points in the asymptotic spectrum of
  tensors*, arXiv:1709.07851, §1.1.
-/

@[expose] public section

open Matrix ManyBody

namespace TNLean.Spectrum

variable {V : Type*} [DecidableEq V]

/-- The local dimensions of the wire of dimension `q` between `a` and `b`: `q` at the two ends
and one elsewhere. -/
def wireDim (a b : V) (q : ℕ) (v : V) : ℕ :=
  if v = a ∨ v = b then q else 1

/-- The basis types of the wire of dimension `q` between `a` and `b`. -/
abbrev WireSites (a b : V) (q : ℕ) : V → Type :=
  fun v ↦ Fin (wireDim a b q v)

/-- **The wire** of dimension `q` between the parties `a` and `b`: the vector
`∑_{i < q} |i⟩_a |i⟩_b`, with a one-point basis at every other party.
Source: arXiv:1609.07476, §1. -/
def wire (a b : V) (q : ℕ) : Config (WireSites a b q) → ℂ :=
  fun w ↦ if (w a : ℕ) = (w b : ℕ) then 1 else 0

theorem wireDim_left (a b : V) (q : ℕ) : wireDim a b q a = q := by
  simp [wireDim]

theorem wireDim_right (a b : V) (q : ℕ) : wireDim a b q b = q := by
  simp [wireDim]

theorem wireDim_of_ne {a b v : V} (ha : v ≠ a) (hb : v ≠ b) (q : ℕ) : wireDim a b q v = 1 := by
  simp [wireDim, ha, hb]

/-- The configuration of the wire with the value `i` at the two ends. -/
def wireConfig (a b : V) {q : ℕ} (i : Fin q) : Config (WireSites a b q) :=
  fun v ↦ ⟨if v = a ∨ v = b then i else 0, by
    have := i.isLt
    unfold wireDim
    split_ifs <;> omega⟩

theorem wireConfig_apply_val (a b : V) {q : ℕ} (i : Fin q) (v : V) :
    (wireConfig a b i v : ℕ) = if v = a ∨ v = b then (i : ℕ) else 0 :=
  rfl

@[simp] theorem wireConfig_left_val (a b : V) {q : ℕ} (i : Fin q) :
    (wireConfig a b i a : ℕ) = i := by
  simp [wireConfig_apply_val]

@[simp] theorem wireConfig_right_val (a b : V) {q : ℕ} (i : Fin q) :
    (wireConfig a b i b : ℕ) = i := by
  simp [wireConfig_apply_val]

/-- A wire of positive dimension is not zero. -/
theorem wire_ne_zero (a b : V) {q : ℕ} (hq : 0 < q) : wire a b q ≠ 0 := fun h ↦ by
  simpa [wire] using congrFun h (wireConfig a b ⟨0, hq⟩)

/-! ### The triangle inequality -/

section Triangle

variable [Fintype V]

/-- **Wires compose.** For three different parties, the wire from `a` to `c` is a restriction
of the tensor product of the wires from `a` to `b` and from `b` to `c`: the party `b`
contracts its two indices. -/
theorem restricts_tensor_wire {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (q : ℕ) :
    Restricts (tensor (wire a b q) (wire b c q)) (wire a c q) := by
  refine ⟨fun v ↦ Matrix.of fun y z ↦
    if (v = b ∧ (z.1 : ℕ) = z.2) ∨ (v ≠ b ∧ (y : ℕ) = z.1 + z.2) then 1 else 0, ?_⟩
  funext w
  let P (z : Config fun v ↦ WireSites a b q v × WireSites b c q v) : Prop :=
    (∀ v, (v = b ∧ ((z v).1 : ℕ) = (z v).2) ∨ (v ≠ b ∧ (w v : ℕ) = (z v).1 + (z v).2)) ∧
      ((z a).1 : ℕ) = (z b).1 ∧ ((z b).2 : ℕ) = (z c).2
  -- the configurations that contribute are determined by `w a`
  have hP (z : Config fun v ↦ WireSites a b q v × WireSites b c q v) (hz : P z) :
      (w a : ℕ) = w c ∧ ∀ v, ((z v).1 : ℕ) = (if v = a ∨ v = b then (w a : ℕ) else 0) ∧
        ((z v).2 : ℕ) = (if v = b ∨ v = c then (w a : ℕ) else 0) := by
    obtain ⟨h₁, h₂, h₃⟩ := hz
    have ha := (h₁ a).resolve_left fun h ↦ hab h.1
    have hb := (h₁ b).resolve_right fun h ↦ h.1 rfl
    have hc := (h₁ c).resolve_left fun h ↦ hbc h.1.symm
    have ha2 : ((z a).2 : ℕ) < 1 := (z a).2.isLt.trans_eq (wireDim_of_ne hab hac q)
    have hc1 : ((z c).1 : ℕ) < 1 := (z c).1.isLt.trans_eq (wireDim_of_ne hac.symm hbc.symm q)
    refine ⟨by omega, fun v ↦ ?_⟩
    by_cases hva : v = a
    · subst hva
      simp only [true_or, ite_true, hab, hac, or_self, ite_false]
      omega
    by_cases hvb : v = b
    · subst hvb
      simp only [true_or, or_true, ite_true]
      omega
    by_cases hvc : v = c
    · subst hvc
      simp only [hva, hvb, or_self, ite_false, or_true, ite_true]
      omega
    · have h1 : ((z v).1 : ℕ) < 1 := (z v).1.isLt.trans_eq (wireDim_of_ne hva hvb q)
      have h2 : ((z v).2 : ℕ) < 1 := (z v).2.isLt.trans_eq (wireDim_of_ne hvb hvc q)
      simp only [hva, hvb, hvc, or_self, ite_false]
      omega
  have hterm (z : Config fun v ↦ WireSites a b q v × WireSites b c q v) :
      (∏ v, if (v = b ∧ ((z v).1 : ℕ) = (z v).2) ∨ (v ≠ b ∧ (w v : ℕ) = (z v).1 + (z v).2)
        then (1 : ℂ) else 0) * ((if ((z a).1 : ℕ) = (z b).1 then 1 else 0) *
          (if ((z b).2 : ℕ) = (z c).2 then 1 else 0)) = if P z then 1 else 0 := by
    rw [Fintype.prod_boole]
    by_cases h₁ : ∀ v, (v = b ∧ ((z v).1 : ℕ) = (z v).2) ∨
        (v ≠ b ∧ (w v : ℕ) = (z v).1 + (z v).2)
    · by_cases h₂ : ((z a).1 : ℕ) = (z b).1
      · by_cases h₃ : ((z b).2 : ℕ) = (z c).2
        · simp [P, h₁, h₂, h₃]
        · simp [P, h₃]
      · simp [P, h₂]
    · simp [P, h₁]
  simp only [mulVec, dotProduct, piKronecker_apply, tensor_apply, wire, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
  by_cases hw : (w a : ℕ) = w c
  · rw [ite_eq_left hw]
    have hlt : (w a : ℕ) < q := (w a).isLt.trans_eq (wireDim_left a c q)
    let i : Fin q := ⟨w a, hlt⟩
    let z₀ : Config fun v ↦ WireSites a b q v × WireSites b c q v :=
      fun v ↦ (wireConfig a b i v, wireConfig b c i v)
    rw [Finset.sum_eq_single z₀]
    · refine ite_eq_left ⟨fun v ↦ ?_, ?_, ?_⟩
      · by_cases hvb : v = b
        · exact Or.inl ⟨hvb, by simp [z₀, wireConfig_apply_val, hvb]⟩
        · refine Or.inr ⟨hvb, ?_⟩
          simp only [z₀, wireConfig_apply_val, hvb, or_false, false_or]
          by_cases hva : v = a
          · subst hva
            simp [hac, i]
          by_cases hvc : v = c
          · subst hvc
            simp [hva, i, hw]
          · have : (w v : ℕ) < 1 := (w v).isLt.trans_eq (wireDim_of_ne hva hvc q)
            simp only [hva, hvc, ite_false]
            omega
      · simp [z₀]
      · simp [z₀]
    · intro z _ hz
      refine ite_eq_right fun hPz ↦ hz (funext fun v ↦ ?_)
      obtain ⟨h1, h2⟩ := (hP z hPz).2 v
      exact Prod.ext (Fin.ext (h1.trans (wireConfig_apply_val a b i v).symm))
        (Fin.ext (h2.trans (wireConfig_apply_val b c i v).symm))
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hw]
    exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun hPz ↦ hw (hP z hPz).1

/-- **The triangle inequality for wires**, in multiplicative form, at every point of the
asymptotic spectrum: `F (wire a c) ≤ F (wire a b) * F (wire b c)`. -/
theorem IsSpectralPoint.wire_le_mul
    {F : ∀ {X : V → Type} [∀ v, Fintype (X v)], (Config X → ℂ) → ℝ} (hF : IsSpectralPoint F)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (q : ℕ) :
    F (wire a c q) ≤ F (wire a b q) * F (wire b c q) :=
  hF.le_mul_of_restricts_tensor (restricts_tensor_wire hab hbc hac q)

end Triangle

/-! ### Flattening ranks -/

section CutRank

variable [Finite V] {a b : V} {D : Finset V}

/-- **The flattening rank of a wire across a cut separating its ends** is its dimension. -/
theorem cutRank_wire_of_mem_of_notMem (ha : a ∈ D) (hb : b ∉ D) (q : ℕ) :
    cutRank D (wire a b q) = q := by
  refine le_antisymm ((cutRank_le_prod_card _).trans_eq ?_) ?_
  · simp only [Fintype.card_fin]
    rw [Finset.prod_congr rfl fun v hv ↦ show wireDim a b q v = if v = a then q else 1 by
      have hvb : v ≠ b := fun h ↦ hb (h ▸ hv)
      simp [wireDim, hvb], Finset.prod_ite_eq' D a, ite_eq_left ha]
  · have h : (cutMatrix D (wire a b q)).submatrix
        (fun i : Fin q ↦ (cutEquiv (WireSites a b q) D (wireConfig a b i)).1)
        (fun j : Fin q ↦ (cutEquiv (WireSites a b q) D (wireConfig a b j)).2) = 1 := by
      ext i j
      rw [submatrix_apply, cutMatrix_apply, wire, cutEquiv_symm_apply_mem _ _ ha,
        cutEquiv_symm_apply_not_mem _ _ hb, Matrix.one_apply]
      simp [Fin.ext_iff]
    calc q = (1 : Matrix (Fin q) (Fin q) ℂ).rank := by rw [rank_one, Fintype.card_fin]
      _ ≤ cutRank D (wire a b q) := by
        rw [← h]
        exact rank_submatrix_le_of_finite_width _ _ _

/-- The flattening rank of a wire across a cut separating its ends is its dimension. -/
theorem cutRank_wire_of_notMem_of_mem (ha : a ∉ D) (hb : b ∈ D) (q : ℕ) :
    cutRank D (wire a b q) = q := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [← cutRank_compl]
  exact cutRank_wire_of_mem_of_notMem (Finset.mem_compl.mpr ha) (by simpa using hb) q

/-- **The flattening rank of a wire across a cut that does not separate its ends** is one. -/
theorem cutRank_wire_of_mem_iff (h : a ∈ D ↔ b ∈ D) {q : ℕ} (hq : 0 < q) :
    cutRank D (wire a b q) = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ (cutRank_pos (wire_ne_zero a b hq))
  by_cases ha : a ∈ D
  · refine (cutRank_le_prod_card_compl _).trans_eq (Finset.prod_eq_one fun v hv ↦ ?_)
    have hv' : v ∉ D := Finset.mem_compl.mp hv
    have hva : v ≠ a := fun e ↦ hv' (e ▸ ha)
    have hvb : v ≠ b := fun e ↦ hv' (e ▸ h.mp ha)
    rw [Fintype.card_fin, wireDim_of_ne hva hvb]
  · refine (cutRank_le_prod_card _).trans_eq (Finset.prod_eq_one fun v hv ↦ ?_)
    have hva : v ≠ a := fun e ↦ ha (e ▸ hv)
    have hvb : v ≠ b := fun e ↦ ha (h.mpr (e ▸ hv))
    rw [Fintype.card_fin, wireDim_of_ne hva hvb]

end CutRank

end TNLean.Spectrum
