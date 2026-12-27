/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Packed
public import TNLean.PEPS.Examples.BellColumns.Regional
public import TNLean.PEPS.AreaLaw.WordRecord.Compression
import QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# Area law for singlet columns with general boundary terms

Keep the side strip in full, and read the remaining columns as ordered
colour words. A global ground state killed by the regional Hamiltonian
has rank at most one for each tuple together with the extra spins. Only
the changes near the ends of the retained columns enter the edit cost.
-/

@[expose] public section

open Finset Matrix ManyBody WordRecord
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

namespace BellColumns

variable {I Y J : Type} [Fintype I] [DecidableEq I] {n : ℕ}

-- The colours of the retained columns alone may not distinguish the side spins.
private abbrev Extra (S : Finset I) (n : ℕ) :=
  (↥S → Fin (n + 1) → Spin) × Slow.State n × (I → Fin 3)

private def extra (S : Finset I) (x : Inside I n) : Extra S n :=
  (fun i k ↦ x.1.1 (i, k), x.1.2, x.2)

private def kept (S : Finset I) (x : Inside I n) (i : ↥Sᶜ) := record x.1.1 i

private def label (S : Finset I) (x : Inside I n) :=
  (Set.rangeFactorization (kept (n := n) S) x, extra S x)

private theorem record_of_label_eq {S : Finset I} {x y : Inside I n} (h : label S x = label S y) :
    record x.1.1 = record y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  obtain ⟨hw, he⟩ := Prod.mk.inj h
  refine ⟨?_, Prod.mk.inj (Prod.mk.inj he).2⟩
  funext i
  by_cases hi : i ∈ S
  · have e := congrFun (Prod.mk.inj he).1 ⟨i, hi⟩
    exact congrArg columnWord (congrArg (fun f k ↦ letter (f k)) e)
  · exact congrFun (congrArg Subtype.val hw) ⟨i, mem_compl.mpr hi⟩

-- The interior indices combine the grid and both kinds of extra spins.
set_option synthInstance.maxSize 256

variable [Fintype Y] [DecidableEq Y] [Fintype J]

private theorem minor_of_label_eq {Ω : EuclideanSpace ℂ (Inside I n × Y)}
    (hreg : (regional I n ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ Ω.ofLp = 0)
    (S : Finset I) (x x' : Inside I n) (h : label S x = label S x') (y y' : Y) :
    Ω (x, y) * Ω (x', y') = Ω (x, y') * Ω (x', y) := by
  have hv (y : Y) : WithLp.toLp 2 (fun p ↦ Ω (p, y)) ∈ groundSpace (regional I n) 0 := by
    rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
    funext p
    simpa only [kronecker_one_mulVec_apply, Pi.zero_apply] using congrFun hreg (p, y)
  obtain ⟨hr, hs, hz⟩ := record_of_label_eq h
  obtain ⟨⟨a, s⟩, z⟩ := x
  obtain ⟨⟨b, t⟩, w⟩ := x'
  change s = t at hs
  change z = w at hz
  subst t w
  exact minor_eq_zero ((regional_slices (hv y) z).1 s) ((regional_slices (hv y') z).1 s) hr

omit [Fintype Y] in
private theorem regional_record {x y : Inside I n × Y} {B : Matrix Y Y ℂ}
    (h : (regional I n ⊗ₖ (1 : Matrix Y Y ℂ) +
      (1 : Matrix (Inside I n) (Inside I n) ℂ) ⊗ₖ B) x y ≠ 0) :
    record x.1.1.1 = record y.1.1.1 := by
  by_contra he
  have hd : x.1.1.1 ≠ y.1.1.1 := fun h ↦ he (congrArg record h)
  have hl : x.1 ≠ y.1 := fun h ↦ hd (h ▸ rfl)
  have hb : bulk I n x.1.1.1 y.1.1.1 = 0 :=
    by_contra fun hn ↦ he (funext (record_eq_of_bulk_ne_zero hn))
  simp [regional, core, Matrix.one_apply, hb, hd, hl] at h

/-- **Singlet-column area law.** The exterior operator and the contacts
are arbitrary subject to the displayed spectral and support conditions.
The side strip can be touched at any height. The extra factor counts
its full labels, the side qubits and the unpaired bottom qutrits. -/
theorem entropy_le_of_faces {Ω : EuclideanSpace ℂ (Inside I n × Y)}
    {H : Matrix (Inside I n × Y) (Inside I n × Y) ℂ} {E Δ : ℝ}
    (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hg : IsGapped H E Δ)
    (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (hreg : (regional I n ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ Ω.ofLp = 0)
    (B : Matrix Y Y ℂ) (A : J → Matrix (Inside I n × Y) (Inside I n × Y) ℂ)
    (hs : H = regional I n ⊗ₖ 1 + 1 ⊗ₖ B + ∑ j, A j)
    (S : Finset I) (r : ↥Sᶜ → J → ℕ)
    (ha : ∀ i j x y, A j x y ≠ 0 → ∀ k : Fin (n + 1),
      r i j ≤ k.val → k.val + r i j < n + 1 → x.1.1.1 (i, k) = y.1.1.1 (i, k)) :
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      Real.log ((9 : ℝ) ^ ((n + 1) * S.card) * (2 ^ (n + 1) * 3 ^ Fintype.card I)) +
        (Sᶜ.card : ℝ) * Real.log 2 + Real.log 76 * (9 *
          ((∑ j, ‖A j‖ * ∑ i, (4 * r i j : ℝ) * 38 ^ (4 * r i j)) / (2 * Δ))) := by
  classical
  let W := Set.range (kept (n := n) S)
  let w (p : W × Extra S n) := p.1.val
  have hf (v) : (univ.filter fun u ↦ w u = v).card ≤ Fintype.card (Extra S n) := by
    refine card_le_card_of_injOn Prod.snd (t := univ) (fun _ _ ↦ mem_univ _) ?_
    exact fun _ ha _ hb h ↦ Prod.ext
      (Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)) h
  let D := regional I n ⊗ₖ (1 : Matrix Y Y ℂ) + (1 : Matrix (Inside I n) (Inside I n) ℂ) ⊗ₖ B
  let C (j : Option J) := j.elim D A
  let d (i : ↥Sᶜ) (j : Option J) := j.elim 0 fun t ↦ 4 * r i t
  have hc : H = ∑ j, C j := by rw [Fintype.sum_option]; exact hs
  have hd (i j x y) (h : C j x y ≠ 0) :
      WordRecord.dist (w (label S x.1) i) (w (label S y.1) i) ≤ d i j := by
    cases j with
    | none =>
      change WordRecord.dist (record x.1.1.1 i) (record y.1.1.1 i) ≤ 0
      rw [regional_record (B := B) h]
      simp
    | some j =>
      exact columnWord_dist_le _ _ fun k hk hk' ↦ congrArg letter (ha i j x y h k hk hk')
  refine (entropy_le_of_compression hH hΩ hg hl hΔ (label S) (minor_of_label_eq hreg S)
    w (Fintype.card_pos (α := Extra S n)) hf C hc d hd).trans_eq ?_
  simp only [Fintype.sum_option, C, d, Option.elim_none, Option.elim_some,
    Extra, Spin, Slow.State, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_coe, ← pow_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_zero, zero_mul, sum_const_zero, mul_zero, zero_add]
  norm_num

end BellColumns
