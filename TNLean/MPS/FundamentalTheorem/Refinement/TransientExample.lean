/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QICLean.Channel.KrausMap.KrausCPTP
public import TNLean.MPS.FundamentalTheorem.Refinement.TransientChannelRoot
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.FundamentalTheorem.Refinement.OrthogonalInputRank
import TNLean.MPS.FundamentalTheorem.Refinement.SectorEnsemble

/-!
# Quadratic cost of refinement with transient inputs

These idempotent channels retain the input on one corner and send its
complement to that corner through a mixture of rectangular shifts. Every
completely positive root has exactly the target's Choi rank. For every
dimension at least four this is the integer part of the squared dimension
divided by four, even for square roots.

The lower bound concerns roots of the specified transfer map. An MPS
in which transient degrees of freedom have been discarded may have a
different transfer map.
-/

@[expose] public section

/-!
## The rectangular shift and phase basis

When the output has at least as many dimensions as the input, cyclically
shift an inclusion and multiply each column by a Fourier phase. This gives
an orthogonal basis of isometries. Omitting any one of them leaves a
hyperplane with a surjective trace annihilator.
-/

noncomputable section

open Matrix Finset Submodule

namespace MPSTensor.Transient

variable {m n : ℕ}

private def shift [NeZero m] (hm : n ≤ m) (z : Fin n → Fin n → ℂ) (i : Fin m × Fin n) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun a b ↦ if a = i.1 + Fin.castLE hm b then z i.2 b else 0

private theorem shift_inner [NeZero m] (hm : n ≤ m) (z : Fin n → Fin n → ℂ)
    (i j : Fin m × Fin n) (b c : Fin n) :
    ((shift hm z i)ᴴ * shift hm z j) b c =
      if i.1 + Fin.castLE hm b = j.1 + Fin.castLE hm c then
        z j.2 c * star (z i.2 b) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i.1 + Fin.castLE hm b)]
  · simp [shift, mul_comm]
  · intro a _ ha
    simp [shift, ha]
  · simp

/-- Cyclic shifts of the inclusion from \(n\) dimensions into `m`, with
Fourier phases, form an orthogonal basis of isometries. -/
theorem exists_rectangular_basis (hn : 0 < n) (hm : n ≤ m) :
    ∃ A : Fin m × Fin n → Matrix (Fin m) (Fin n) ℂ,
      (∀ i, (A i)ᴴ * A i = 1) ∧
      (∀ i j, ((A i)ᴴ * A j).trace = if i = j then (n : ℂ) else 0) ∧
      LinearIndependent ℂ A ∧ span ℂ (Set.range A) = ⊤ := by
  let : NeZero m := ⟨(hn.trans_le hm).ne'⟩
  obtain ⟨z, hz, ho⟩ := SectorTransport.exists_phases hn
  let A := shift hm z
  have hiso (i) : (A i)ᴴ * A i = 1 := by
    ext b c
    simp only [A, shift_inner, Matrix.one_apply, add_right_inj, Fin.castLE_inj]
    split_ifs with h
    · subst c
      exact hz _ _
    · rfl
  have htrace (i j) : ((A i)ᴴ * A j).trace = if i = j then (n : ℂ) else 0 := by
    simp only [A, Matrix.trace, Matrix.diag_apply, shift_inner, add_left_inj]
    by_cases he : i.1 = j.1
    · simp only [he, ite_true, ho, Prod.ext_iff, true_and, eq_comm]
    · simp [he, Prod.ext_iff]
  have hli : LinearIndependent ℂ A := by
    refine Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_
    have he := congrArg (fun X ↦ ((A i)ᴴ * X).trace) hf
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, htrace, Matrix.mul_zero, trace_zero, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ite_true] at he
    exact (mul_eq_zero.mp he).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨A, hiso, htrace, hli, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [finrank_span_eq_card hli, Module.finrank_matrix, Module.finrank_self, Fintype.card_prod,
    mul_one]

/-- Deleting a single basis isometry leaves a family whose trace
annihilator consists of the multiples of its adjoint. -/
theorem annihilator_of_missing_isometry (hn : 0 < n)
    {A : Fin m × Fin n → Matrix (Fin m) (Fin n) ℂ}
    (ht : ∀ i j, ((A i)ᴴ * A j).trace = if i = j then (n : ℂ) else 0)
    (hs : span ℂ (Set.range A) = ⊤) (i : Fin m × Fin n)
    (Z : Matrix (Fin n) (Fin m) ℂ) (hz : ∀ j, j ≠ i → (Z * A j).trace = 0) :
    ∃ c : ℂ, Z = c • (A i)ᴴ := by
  refine ⟨(Z * A i).trace / n, Matrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_⟩
  have hx : X ∈ span ℂ (Set.range A) := hs ▸ mem_top
  obtain ⟨f, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, ht]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  · rw [ite_eq_right (Ne.symm he), hz j he, mul_zero, mul_zero, mul_zero]

end MPSTensor.Transient

/-!
## Quadratic cost of refinement with transient inputs
-/

open Matrix Finset Submodule

namespace MPSTensor.Transient

variable {D m n : ℕ} {ι : Type} [Fintype ι]

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

variable {U : Matrix (Fin D) (Fin m) ℂ} {J : Matrix (Fin D) (Fin n) ℂ}
  {A : ι → Matrix (Fin m) (Fin n) ℂ} {c : ℂ}

private def family (U : Matrix (Fin D) (Fin m) ℂ) (J : Matrix (Fin D) (Fin n) ℂ)
    (A : ι → Matrix (Fin m) (Fin n) ℂ) (c : ℂ) : Option ι → Mat
  | none => U * Uᴴ
  | some i => c • (U * A i * Jᴴ)

private theorem isTP_family (hu : Uᴴ * U = 1) (hs : U * Uᴴ + J * Jᴴ = 1)
    (ha : ∀ i, (A i)ᴴ * A i = 1) (hc : (Fintype.card ι : ℂ) * (star c * c) = 1) :
    Kraus.IsTP (family U J A c) := by
  have he (i) : (family U J A c (some i))ᴴ * family U J A c (some i) =
      (star c * c) • (J * Jᴴ) := by
    simp only [family, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu,
      Matrix.one_mul, ← Matrix.mul_assoc (A i)ᴴ, ha, Matrix.one_mul, mul_comm c]
  unfold Kraus.IsTP
  rw [Fintype.sum_option]
  simp only [he, sum_const, card_univ]
  simp only [family, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, one_smul, hs]

omit [Fintype ι] in
private theorem family_image (hu : Uᴴ * U = 1) (X : Mat)
    (hx : X ∈ span ℂ (Set.range (family U J A c))) : U * Uᴴ * X = X := by
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨_ | i, rfl⟩ := hx
    · rw [family, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
    · rw [family, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_assoc U Uᴴ, hu, Matrix.mul_one]
  | zero => rw [Matrix.mul_zero]
  | add _ _ _ _ hX hY => rw [Matrix.mul_add, hX, hY]
  | smul _ _ _ hX => rw [Matrix.mul_smul, hX]

private theorem combination (f : Option ι → ℂ) :
    ∑ i, f i • family U J A c i =
      f none • (U * Uᴴ) + U * (∑ i, (f (some i) * c) • A i) * Jᴴ := by
  rw [Fintype.sum_option]
  simp only [family, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

private theorem restrict_combination (hu : Uᴴ * U = 1) (ho : Jᴴ * U = 0)
    (f : Option ι → ℂ) :
    (∑ i, f i • family U J A c i) * (U * Uᴴ) = f none • (U * Uᴴ) := by
  rw [combination, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc U Uᴴ,
    ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul, Matrix.mul_assoc _ Jᴴ,
    ← Matrix.mul_assoc Jᴴ, ho, Matrix.zero_mul, Matrix.mul_zero, add_zero]

private theorem unembed (hu : Uᴴ * U = 1) (hj : Jᴴ * J = 1)
    {X : Matrix (Fin m) (Fin n) ℂ} (he : U * X * Jᴴ = 0) : X = 0 := by
  have := congrArg (fun Z ↦ Uᴴ * Z * J) he
  simpa only [← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_assoc X, hj, Matrix.mul_one] using this

private theorem projection_ne (hu : Uᴴ * U = 1) (hm : 0 < m) : U * Uᴴ ≠ 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro he
  have he' := congrArg (fun Z ↦ Uᴴ * Z * U) he
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at he'
  exact one_ne_zero he'

omit [Fintype ι] in
private theorem family_independent [Finite ι] (hu : Uᴴ * U = 1) (hj : Jᴴ * J = 1) (ho : Jᴴ * U = 0)
    (hm : 0 < m) (hc : c ≠ 0) (hli : LinearIndependent ℂ A) :
    LinearIndependent ℂ (family U J A c) := by
  let := Fintype.ofFinite ι
  refine Fintype.linearIndependent_iff.mpr fun f hf ↦ ?_
  have hn : f none = 0 := by
    have he := restrict_combination (A := A) (c := c) hu ho f
    rw [hf, Matrix.zero_mul] at he
    exact (smul_eq_zero.mp he.symm).resolve_right (projection_ne hu hm)
  rw [combination, hn, zero_smul, zero_add] at hf
  rintro (_ | i)
  · exact hn
  · exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli
      (fun i ↦ f (some i) * c) (unembed hu hj hf) i)).resolve_right hc

omit [Fintype ι] in
private theorem family_hyperplane [Finite ι] (hu : Uᴴ * U = 1) (hj : Jᴴ * J = 1)
    (ho : Jᴴ * U = 0) (hs : U * Uᴴ + J * Jᴴ = 1) (hm : 0 < m)
    (hc : c ≠ 0) {H : Matrix (Fin m) (Fin n) ℂ} (hh : Hᴴ * H = 1)
    (ha : ∀ i, (Hᴴ * A i).trace = 0)
    (huniq : ∀ Z : Matrix (Fin n) (Fin m) ℂ, (∀ i, (Z * A i).trace = 0) →
      ∃ t : ℂ, Z = t • Hᴴ) :
    IsHyperplaneCorner (span ℂ (Set.range (family U J A c))) (U * Uᴴ) (J * Hᴴ * Uᴴ) := by
  let := Fintype.ofFinite ι
  have hq : 1 - U * Uᴴ = J * Jᴴ := (eq_sub_of_add_eq (by rwa [add_comm])).symm
  have hsupp : J * Hᴴ * Uᴴ * (U * Uᴴ) = J * Hᴴ * Uᴴ := by
    rw [Matrix.mul_assoc _ Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul]
  have hpair (Z : Mat) (i : ι) : (Z * family U J A c (some i)).trace =
      c * (Jᴴ * Z * U * A i).trace := by
    rw [family, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ Jᴴ]
    simp only [Matrix.mul_assoc]
  refine ⟨subset_span ⟨none, rfl⟩, projection_ne hu hm, family_image hu, ?_, hsupp, ?_, ?_, ?_⟩
  · intro X hx
    obtain ⟨f, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
    exact ⟨_, restrict_combination hu ho f⟩
  · intro X hx
    obtain ⟨f, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul]
    cases i with
    | none =>
      rw [family, hsupp, Matrix.trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc,
        show Uᴴ * J = 0 by simpa using congrArg conjTranspose ho,
        Matrix.zero_mul, trace_zero, smul_zero]
    | some i =>
      rw [hpair, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hj, Matrix.one_mul,
        Matrix.mul_assoc _ Uᴴ, hu, Matrix.mul_one, ha, mul_zero, smul_zero]
  · intro Z hz
    obtain ⟨t, ht⟩ := huniq (Jᴴ * Z * U) fun i ↦ by
      have he := hz _ (subset_span ⟨some i, rfl⟩)
      rw [hpair] at he
      exact (mul_eq_zero.mp he).resolve_left hc
    refine ⟨t, ?_⟩
    rw [hq, Matrix.mul_assoc J, ← Matrix.mul_assoc _ U, Matrix.mul_assoc J, ht,
      Matrix.mul_smul, Matrix.smul_mul]
  · refine ⟨U * H * Jᴴ, ?_⟩
    rw [hq, Matrix.mul_assoc _ Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
      hu, Matrix.one_mul, Matrix.mul_assoc J, ← Matrix.mul_assoc Hᴴ, hh, Matrix.one_mul]

private theorem map_output (hu : Uᴴ * U = 1) (Y : Mat) :
    U * Uᴴ * Kraus.mapLM (family U J A c) Y = Kraus.mapLM (family U J A c) Y ∧
    Kraus.mapLM (family U J A c) Y * (U * Uᴴ) = Kraus.mapLM (family U J A c) Y := by
  have hl (i : Option ι) : U * Uᴴ * family U J A c i = family U J A c i :=
    family_image hu _ (subset_span ⟨i, rfl⟩)
  have hr (i : Option ι) : (family U J A c i)ᴴ * (U * Uᴴ) = (family U J A c i)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose (hl i)
  rw [Kraus.mapLM_apply, Kraus.map_apply]
  constructor
  · simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hl]
  · simp only [Matrix.sum_mul, Matrix.mul_assoc, hr]

private theorem fixes_output (ho : Jᴴ * U = 0) {Y : Mat}
    (hl : U * Uᴴ * Y = Y) (hr : Y * (U * Uᴴ) = Y) :
    Kraus.mapLM (family U J A c) Y = Y := by
  have hz (i : ι) : family U J A c (some i) * Y = 0 := by
    rw [← hl, family, Matrix.smul_mul, Matrix.mul_assoc _ Jᴴ, ← Matrix.mul_assoc Jᴴ,
      ← Matrix.mul_assoc Jᴴ, ho, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
  rw [Kraus.mapLM_apply, Kraus.map_apply, Fintype.sum_option]
  simp only [hz, Matrix.zero_mul, sum_const_zero, add_zero]
  rw [family, conjTranspose_mul, conjTranspose_conjTranspose, hl, hr]

private theorem idempotent (hu : Uᴴ * U = 1) (ho : Jᴴ * U = 0) :
    Kraus.mapLM (family U J A c) ^ 2 = Kraus.mapLM (family U J A c) := by
  rw [pow_two]
  apply LinearMap.ext
  intro X
  rw [mul_apply_eq_comp]
  obtain ⟨hl, hr⟩ := map_output (J := J) (A := A) (c := c) hu X
  exact fixes_output ho hl hr

private theorem corner_rank (hu : Uᴴ * U = 1) (ho : Jᴴ * U = 0) :
    Channel.choiRank (Kraus.mapLM (family U J A c) * singleKrausMap (U * Uᴴ)) ≤ 1 := by
  refine Channel.choiRank_le_of_hasKrausCard ⟨fun _ ↦ U * Uᴴ, fun Y ↦ ?_⟩
  rw [mul_apply_eq_comp, singleKrausMap_apply]
  simp only [Fintype.sum_unique]
  apply fixes_output ho <;>
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]

private theorem exists_scale (h : Nonempty ι) :
    ∃ c : ℂ, c ≠ 0 ∧ (Fintype.card ι : ℂ) * (star c * c) = 1 := by
  let a : ℝ := Fintype.card ι
  have ha : 0 < a := by unfold a; exact_mod_cast Fintype.card_pos (α := ι)
  refine ⟨(Real.sqrt a : ℂ)⁻¹, by positivity, ?_⟩
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ha.le, show (a : ℂ) = Fintype.card ι by simp [a]]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

/-- Omit one shift from the rectangular basis and apply the normalized
mixture of the remaining isometries to the transient corner. Adjoining
the identity on the output corner costs exactly one further operator. -/
theorem exists_idempotent_all_roots_mul (hn : 0 < n) (hm : n ≤ m)
    (hmn : 1 < m * n) (hd : m + n = D) :
    ∃ E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), IsChannel E ∧ E ^ 2 = E ∧
      (∀ Y ∈ LinearMap.range E, ¬ IsUnit Y) ∧ Channel.choiRank E = m * n ∧
      (∃ U : Matrix (Fin D) (Fin m) ℂ, Uᴴ * U = 1 ∧
        (∀ Y, U * Uᴴ * E Y = E Y) ∧ Channel.choiRank (E * singleKrausMap (U * Uᴴ)) ≤ 1) ∧
      ∀ p : ℕ, 0 < p → ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
        IsCPMap F → F ^ p = E → Channel.choiRank F = Channel.choiRank E := by
  obtain ⟨U, J, hu, hj, ho, hs⟩ :=
    exists_orthogonal_embeddings (α := Fin m) (n := n) (by simpa using hd)
  obtain ⟨A, ha, ht, hli, htop⟩ := exists_rectangular_basis hn hm
  let j : Fin m × Fin n := (⟨0, hn.trans_le hm⟩, ⟨0, hn⟩)
  let κ := {i : Fin m × Fin n // i ≠ j}
  let B (i : κ) := A i.val
  have hcard : Fintype.card κ = m * n - 1 := by
    unfold κ
    rw [Fintype.card_subtype_compl (fun i ↦ i = j)]
    simp
  obtain ⟨c, hc, hnorm⟩ := exists_scale (ι := κ) (Fintype.card_pos_iff.mp (by omega))
  have htp := isTP_family (A := B) hu hs (fun i ↦ ha i.val) hnorm
  have hgap := family_hyperplane (A := B) hu hj ho hs (hn.trans_le hm) hc (ha j)
    (fun i ↦ by unfold B; rw [ht, ite_eq_right (Ne.symm i.property)])
    (fun Z hz ↦ annihilator_of_missing_isometry hn ht htop j Z (fun i hi ↦ hz ⟨i, hi⟩))
  refine ⟨_, Kraus.isChannel_mapLM _ htp, idempotent hu ho, ?_, ?_,
    ⟨U, hu, fun Y ↦ (map_output (J := J) (A := B) (c := c) hu Y).1,
      corner_rank (A := B) (c := c) hu ho⟩, fun p hp F hF he ↦ hgap.choiRank_eq_of_pow hp hF he⟩
  · rintro _ ⟨Y, rfl⟩ hy
    have hp : U * Uᴴ = 1 := hy.mul_right_cancel (by
      rw [Matrix.one_mul, (map_output hu Y).1])
    have hz : Jᴴ = 0 := by
      rw [← Matrix.mul_one Jᴴ, ← hp, ← Matrix.mul_assoc, ho, Matrix.zero_mul]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hz, Matrix.zero_mul] at hj
    exact zero_ne_one hj
  · have hb : LinearIndependent ℂ B := hli.comp _ Subtype.val_injective
    rw [Channel.choiRank_mapLM_eq_finrank_span,
      finrank_span_eq_card (family_independent hu hj ho (hn.trans_le hm) hc hb),
      Fintype.card_option, hcard]
    omega

/-- **Quadratic obstruction with transient inputs.** In every dimension
at least four there is an idempotent channel with no invertible output
such that *every* completely positive root of *any* positive order has
Choi rank \(\lfloor D^2/4\rfloor\), rounded down. The channel itself is a root at
every order. -/
theorem exists_idempotent_all_roots_quadratic (hd : 4 ≤ D) :
    ∃ E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ), IsChannel E ∧ E ^ 2 = E ∧
      (∀ Y ∈ LinearMap.range E, ¬ IsUnit Y) ∧ Channel.choiRank E = D ^ 2 / 4 ∧
      (∃ U : Matrix (Fin D) (Fin (D - D / 2)) ℂ, Uᴴ * U = 1 ∧
        (∀ Y, U * Uᴴ * E Y = E Y) ∧ Channel.choiRank (E * singleKrausMap (U * Uᴴ)) ≤ 1) ∧
      ∀ p : ℕ, 0 < p → ∀ F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
        IsCPMap F → F ^ p = E → Channel.choiRank F = Channel.choiRank E := by
  let n := D / 2
  let m := D - n
  have he : m + n = D := by omega
  have hn : 2 ≤ n := by omega
  have hm : n ≤ m := by omega
  have hmn : 1 < m * n := by nlinarith
  have heq : m * n = D ^ 2 / 4 := by
    have h : D ^ 2 = 4 * (m * n) ∨ D ^ 2 = 4 * (m * n) + 1 := by
      rcases (show m = n ∨ m = n + 1 by omega) with h | h
      · left
        rw [← he, h]
        ring
      · right
        rw [← he, h]
        ring
    omega
  rw [← heq]
  exact exists_idempotent_all_roots_mul (by omega) hm hmn he

end MPSTensor.Transient
