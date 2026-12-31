/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Basic
public import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Analysis.FunctionalCalculus.SimultaneousCongruence
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Channel.KrausMap.KrausCPTP
import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import QICLean.Channel.Schwarz.PositiveMapProperties
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Reversibility at a faithful reference weight

For two oppositely directed unital completely positive maps preserving
faithful weights, recoverable matrices lie in the multiplicative domain
and the modular operator intertwines on these matrices. The two matrix
sizes may differ. The weights live on the supports of the reference
operators, with no trace-one condition.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 4.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace MPOTensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A unital completely positive map carrying one faithful weighted trace
to the other by precomposition. Both matrices are given in support coordinates. -/
structure IsWeightPreserving (G : Matrix ι ι ℂ) (K : Matrix κ κ ℂ)
    (A : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop where
  source : G.PosDef
  target : K.PosDef
  cp : IsCPMap A
  unital : A 1 = 1
  weight : ∀ X, trace (K * A X) = trace (G * X)

namespace IsWeightPreserving

variable {G : Matrix ι ι ℂ} {K : Matrix κ κ ℂ}
  {A : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {B : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ}

private theorem contraction (h : IsWeightPreserving G K A) (X : Matrix ι ι ℂ) :
    trace (K * ((A X)ᴴ * A X)) ≤ trace (G * (Xᴴ * X)) := by
  have hgap := h.target.posSemidef.trace_mul_nonneg
    (h.cp.kadison_schwarz_of_map_one_eq_one h.unital X)
  rwa [Matrix.mul_sub, trace_sub, h.weight, sub_nonneg] at hgap

private theorem schwarz_eq (h : IsWeightPreserving G K A)
    (k : IsWeightPreserving K G B) (ha : A X = Y) (hb : B Y = X) :
    A (Xᴴ * X) = Yᴴ * Y := by
  have hs := h.cp.kadison_schwarz_of_map_one_eq_one h.unital X
  rw [ha] at hs
  apply sub_eq_zero.mp
  apply posSemidef_eq_zero_of_posDef_trace_mul_eq_zero hs h.target
  rw [Matrix.mul_sub, trace_sub, h.weight, sub_eq_zero]
  exact le_antisymm (by simpa only [hb] using k.contraction Y)
    (by simpa only [ha] using h.contraction X)

private theorem cross_sum (h : IsWeightPreserving G K A)
    (k : IsWeightPreserving K G B) (ha : A X = Y) (hb : B Y = X) (Z : Matrix ι ι ℂ) :
    A (Xᴴ * Z) - Yᴴ * A Z + (A (Zᴴ * X) - (A Z)ᴴ * Y) = 0 := by
  obtain ⟨hL, hR⟩ := SchwarzMap.eq_zero_of_forall_quadratic_posSemidef
    (L := A (Xᴴ * Z) - Yᴴ * A Z) (R := A (Zᴴ * X) - (A Z)ᴴ * Y)
    (Q := A (Zᴴ * Z) - (A Z)ᴴ * A Z) (fun c ↦ by
      convert h.cp.kadison_schwarz_of_map_one_eq_one h.unital (X + c • Z) using 1
      simp only [map_add, map_smul, ha, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, h.schwarz_eq k ha hb]
      module)
  rw [hL, hR, add_zero]

/-- Rectangular multiplicative-domain identity on a reversible pair. -/
theorem map_mul (h : IsWeightPreserving G K A)
    (k : IsWeightPreserving K G B) (ha : A X = Y) (hb : B Y = X) (Z : Matrix ι ι ℂ) :
    A (X * Z) = Y * A Z := by
  have h1 : A Xᴴ = Yᴴ := by rw [h.cp.isPositiveMap.map_conjTranspose, ha]
  have h2 : B Yᴴ = Xᴴ := by rw [k.cp.isPositiveMap.map_conjTranspose, hb]
  have hs := h.cross_sum k h1 h2 Z
  have hi := h.cross_sum k h1 h2 (Complex.I • Z)
  simp only [conjTranspose_conjTranspose, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    map_smul, Complex.star_def, Complex.conj_I, neg_smul, Matrix.neg_mul, map_neg] at hs hi
  have he : Complex.I • ((2 : ℂ) • (A (X * Z) - Y * A Z)) = 0 := by
    calc
      _ = Complex.I • (A (X * Z) - Y * A Z + (A (Zᴴ * Xᴴ) - (A Z)ᴴ * Yᴴ)) +
          (Complex.I • A (X * Z) - Complex.I • (Y * A Z) +
            (-(Complex.I • A (Zᴴ * Xᴴ)) - -(Complex.I • ((A Z)ᴴ * Yᴴ)))) := by module
      _ = 0 := by rw [hs, hi, smul_zero, zero_add]
  simpa [sub_eq_zero] using he

/-- Products, including all powers, pass through the reversible pair. -/
theorem map_pow (h : IsWeightPreserving G K A)
    (k : IsWeightPreserving K G B) (ha : A X = Y) (hb : B Y = X) (n : ℕ) :
    A (X ^ n) = Y ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using h.unital
  | succ n ih => rw [pow_succ', h.map_mul k ha hb, ih, ← pow_succ']

private theorem trace_flip (h : IsWeightPreserving G K A) (X Z : Matrix ι ι ℂ) :
    trace (G * (Z * (G * X * G⁻¹))) = trace (G * (X * Z)) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.source.isUnit
  rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc]

private theorem weighted_self (h : IsWeightPreserving G K A)
    (k : IsWeightPreserving K G B) (ha : A X = Y) (hb : B Y = X) (Z : Matrix ι ι ℂ) :
    trace (K * (A Z * (K * Y * K⁻¹))) = trace (G * (Z * (G * X * G⁻¹))) := by
  rw [k.trace_flip, h.trace_flip, ← h.map_mul k ha hb, h.weight]

private theorem norm_le_of_pairing (h : IsWeightPreserving G K A)
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (ht : ∀ Z, trace (K * (A Z * V)) = trace (G * (Z * U))) :
    trace (K * ((A U - V)ᴴ * (A U - V))) + trace (G * (Uᴴ * U)) ≤ trace (K * (Vᴴ * V)) := by
  have h₁ := ht Uᴴ
  rw [h.cp.isPositiveMap.map_conjTranspose] at h₁
  have h₂ := congrArg star h₁
  rw [← trace_conjTranspose, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    h.target.isHermitian.eq, conjTranspose_conjTranspose, trace_mul_comm,
    conjTranspose_mul, conjTranspose_mul, h.source.isHermitian.eq, conjTranspose_conjTranspose,
    trace_mul_comm _ G] at h₂
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, h₁, h₂]
  calc
    _ = trace (K * ((A U)ᴴ * A U)) - trace (G * (Uᴴ * U)) + trace (K * (Vᴴ * V)) := by abel
    _ ≤ _ := add_le_of_nonpos_left (sub_nonpos.mpr (h.contraction U))

/-- The modular operator is conjugation by the reference weight. Its action
on a reversible pair is again reversible, even for nonscalar weights. -/
theorem map_modular (h : IsWeightPreserving G K A) (k : IsWeightPreserving K G B)
    (ha : A X = Y) (hb : B Y = X) :
    A (G * X * G⁻¹) = K * Y * K⁻¹ := by
  have h₁ := h.norm_le_of_pairing (h.weighted_self k ha hb)
  have h₂ := k.norm_le_of_pairing (k.weighted_self h hb ha)
  have hle := (le_add_of_nonneg_left (h.source.posSemidef.trace_mul_nonneg
    (posSemidef_conjTranspose_mul_self _))).trans h₂
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  apply posSemidef_eq_zero_of_posDef_trace_mul_eq_zero
    (posSemidef_conjTranspose_mul_self _) h.target
  exact le_antisymm (nonpos_of_add_le_left (h₁.trans hle))
    (h.target.posSemidef.trace_mul_nonneg (posSemidef_conjTranspose_mul_self _))

private theorem spectrum_subset (h : IsWeightPreserving G K A) (k : IsWeightPreserving K G B)
    (ha : A X = Y) (hb : B Y = X) : spectrum ℂ Y ⊆ spectrum ℂ X := by
  intro z hz hunit
  obtain ⟨Z, hZ⟩ := hunit.exists_right_inv
  apply hz
  refine IsUnit.of_mul_eq_one (A Z) ?_
  have hmap := congrArg A hZ
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    map_sub, map_smul, h.map_mul k ha hb, h.unital] at hmap ⊢
  exact hmap

/-- Preservation of the spectrum as a set. Multiplicities can change. -/
theorem spectrum_eq (h : IsWeightPreserving G K A) (k : IsWeightPreserving K G B)
    (ha : A X = Y) (hb : B Y = X) : spectrum ℂ X = spectrum ℂ Y :=
  Set.Subset.antisymm (k.spectrum_subset h hb ha) (h.spectrum_subset k ha hb)

private theorem modular_entry {g : ι → ℂ} (hg : (diagonal g).PosDef)
    (X : Matrix ι ι ℂ) (i j : ι) :
    (diagonal g * X * (diagonal g)⁻¹) i j = (g i / g j) * X i j := by
  have hn : g j ≠ 0 := by
    simpa using (hg.diag_pos (i := j)).ne'
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit
  have he := congrArg (fun Z : Matrix ι ι ℂ ↦ Z i j)
    (show diagonal g * X * (diagonal g)⁻¹ * diagonal g = diagonal g * X by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one])
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  exact he

private theorem filter_ratios {g : ι → ℂ} {k : κ → ℂ}
    (h : IsWeightPreserving (diagonal g) (diagonal k) A)
    (h' : IsWeightPreserving (diagonal k) (diagonal g) B)
    (ha : A X = Y) (hb : B Y = X) (s : List ℂ) :
    ∃ U V, A U = V ∧ B V = U ∧
      (∀ i j, U i j = (s.map fun t ↦ g i / g j - t).prod * X i j) ∧
      (∀ i j, V i j = (s.map fun t ↦ k i / k j - t).prod * Y i j) := by
  induction s with
  | nil => exact ⟨X, Y, ha, hb, by simp, by simp⟩
  | cons t s ih =>
    obtain ⟨U, V, hu, hv, hu', hv'⟩ := ih
    refine ⟨diagonal g * U * (diagonal g)⁻¹ - t • U,
      diagonal k * V * (diagonal k)⁻¹ - t • V, ?_, ?_, ?_, ?_⟩
    · rw [map_sub, map_smul, h.map_modular h' hu hv, hu]
    · rw [map_sub, map_smul, h'.map_modular h hv hu, hv]
    · intro i j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, modular_entry h.source, hu',
        List.map_cons, List.prod_cons, sub_mul, sub_mul, mul_assoc, mul_assoc]
    · intro i j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, modular_entry h.target, hv',
        List.map_cons, List.prod_cons, sub_mul, sub_mul, mul_assoc, mul_assoc]

/-- Every ratio of reference eigenvalues seen by a nonzero entry on one side
occurs on the other side. The two bases diagonalize the respective weights. -/
theorem exists_ratio_eq {g : ι → ℂ} {k : κ → ℂ}
    (h : IsWeightPreserving (diagonal g) (diagonal k) A)
    (h' : IsWeightPreserving (diagonal k) (diagonal g) B)
    (ha : A X = Y) (hb : B Y = X) {i j : ι} (hij : X i j ≠ 0) :
    ∃ a b, g i / g j = k a / k b := by
  let s := (Finset.univ : Finset (κ × κ)).toList.map fun p ↦ k p.1 / k p.2
  obtain ⟨U, V, -, hv, hu', hv'⟩ := h.filter_ratios h' ha hb s
  have hz : V = 0 := by
    ext a b
    rw [hv', Matrix.zero_apply, List.prod_eq_zero (List.mem_map.mpr
      ⟨k a / k b, List.mem_map.mpr ⟨(a, b), by simp, rfl⟩, sub_self _⟩), zero_mul]
  have hi := hu' i j
  rw [← hv, hz, map_zero, Matrix.zero_apply] at hi
  have hp := (mul_eq_zero.mp hi.symm).resolve_right hij
  obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hp)
  obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨a, b, sub_eq_zero.mp he⟩

/-- Unitalize a channel carrying one reference matrix to the other.
The inverse square roots are taken after restriction to the supports. -/
theorem exists_of_channel (hG : G.PosDef) (hK : K.PosDef)
    {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (ht : IsChannel T) (htg : T G = K) :
    ∃ F, IsWeightPreserving G K F ∧ ∀ Z,
      F ((CFC.sqrt G)⁻¹ * Z * (CFC.sqrt G)⁻¹) =
        (CFC.sqrt K)⁻¹ * T Z * (CFC.sqrt K)⁻¹ := by
  let F := (singleKrausMap (CFC.sqrt K)⁻¹).comp (T.comp (singleKrausMap (CFC.sqrt G)))
  have hf (Z) : F Z = (CFC.sqrt K)⁻¹ * T (CFC.sqrt G * Z * CFC.sqrt G) * (CFC.sqrt K)⁻¹ := by
    simp only [F, LinearMap.comp_apply, singleKrausMap_apply, conjTranspose_nonsing_inv,
      conjTranspose_cfc_sqrt]
  have hi := conjTranspose_inv_sqrt_mul_self_mul_inv_sqrt_eq_one_of_posDef K hK
  rw [conjTranspose_nonsing_inv, conjTranspose_cfc_sqrt] at hi
  refine ⟨F, ⟨hG, hK, (singleKrausMap_isCPMap _).comp
    (ht.cp.comp (singleKrausMap_isCPMap _)), ?_, ?_⟩, ?_⟩
  · rw [hf, Matrix.mul_one, CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg, htg, hi]
  · intro Z
    rw [hf, ← Matrix.mul_assoc K, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi,
      Matrix.one_mul, ht.tp, trace_mul_comm, ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
  · intro Z
    rw [hf, ← Matrix.mul_assoc (CFC.sqrt G), ← Matrix.mul_assoc (CFC.sqrt G),
      Matrix.mul_nonsing_inv _ hG.isUnit_det_cfc_sqrt, Matrix.one_mul, Matrix.mul_assoc Z,
      Matrix.nonsing_inv_mul _ hG.isUnit_det_cfc_sqrt, Matrix.mul_one]

/-- Joint recovery preserves the relative spectrum, including zero on the
reference support. -/
theorem relative_spectrum_eq (hG : G.PosDef) (hK : K.PosDef)
    (ha : IsChannel A) (hb : IsChannel B) (hg : A G = K) (hk : B K = G)
    (hx : A X = Y) (hy : B Y = X) :
    spectrum ℂ ((CFC.sqrt G)⁻¹ * X * (CFC.sqrt G)⁻¹) =
      spectrum ℂ ((CFC.sqrt K)⁻¹ * Y * (CFC.sqrt K)⁻¹) := by
  obtain ⟨F, hf, he⟩ := exists_of_channel hG hK ha hg
  obtain ⟨R, hr, he'⟩ := exists_of_channel hK hG hb hk
  exact hf.spectrum_eq hr (by rw [he, hx]) (by rw [he', hy])

/-- For jointly recoverable matrices in eigenbases of the two reference
weights, a nonzero entry of the original matrix can only connect a ratio
of eigenvalues already present on the other side. -/
theorem exists_ratio_of_channels {g : ι → ℝ} {k : κ → ℝ}
    (hg : ∀ i, 0 < g i) (hk : ∀ a, 0 < k a)
    (ha : IsChannel A) (hb : IsChannel B)
    (hga : A (diagonal fun i ↦ (g i : ℂ)) = diagonal fun a ↦ (k a : ℂ))
    (hkb : B (diagonal fun a ↦ (k a : ℂ)) = diagonal fun i ↦ (g i : ℂ))
    (hx : A X = Y) (hy : B Y = X) {i j : ι} (hij : X i j ≠ 0) :
    ∃ a b, g i / g j = k a / k b := by
  have hG : (diagonal fun i ↦ (g i : ℂ)).PosDef :=
    PosDef.diagonal fun i ↦ by exact_mod_cast hg i
  have hK : (diagonal fun a ↦ (k a : ℂ)).PosDef :=
    PosDef.diagonal fun a ↦ by exact_mod_cast hk a
  obtain ⟨F, hf, he⟩ := exists_of_channel hG hK ha hga
  obtain ⟨R, hr, he'⟩ := exists_of_channel hK hG hb hkb
  have hne :
      ((CFC.sqrt (diagonal fun i ↦ (g i : ℂ)))⁻¹ * X *
        (CFC.sqrt (diagonal fun i ↦ (g i : ℂ)))⁻¹) i j ≠ 0 := by
    intro hz
    let S := CFC.sqrt (diagonal fun i ↦ (g i : ℂ))
    have hrec : S * (S⁻¹ * X * S⁻¹) * S = X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG.isUnit_det_cfc_sqrt,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG.isUnit_det_cfc_sqrt,
        Matrix.mul_one]
    have hs : S = diagonal fun i ↦ (Real.sqrt (g i) : ℂ) := by
      unfold S
      rw [CFC.sqrt_eq_real_sqrt _ hG.posSemidef.nonneg, cfcₙ_eq_cfc,
        cfc_diagonal g Real.sqrt]
    apply hij
    change (S⁻¹ * X * S⁻¹) i j = 0 at hz
    rw [hs] at hrec hz
    rw [← hrec, Matrix.mul_diagonal, Matrix.diagonal_mul, hz, mul_zero, zero_mul]
  have heX := he X
  have heY := he' Y
  rw [hx] at heX
  rw [hy] at heY
  obtain ⟨a, b, hab⟩ := hf.exists_ratio_eq hr heX heY hne
  exact ⟨a, b, by exact_mod_cast hab⟩

end IsWeightPreserving
end MPOTensor
