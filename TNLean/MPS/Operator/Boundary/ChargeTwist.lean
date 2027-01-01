/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleIntervention
public import TNLean.Algebra.ChargeSpin
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TNLean.Algebra.TracePowers
import QICLean.Algebra.Polynomial.ScalarPowerSumIdentity

/-!
# Finite shift experiments at an open MPO cut

The boundary labels of a finite abelian shift group multiply under stacking.
After a physical intervention on the support of the stack unit, the commuting
transfer matrix has a spectrum in each charge sector. Twining the traces by
the shift operators recovers those nonzero spectra with multiplicity, with
a finite bound on the number of powers. This applies to arbitrary complex
transfer matrices, even with a singular supported unit.

For the inverse question of TNLean #11725, use the lowest energy in each
sector together with the iterated Dehn-twist residue. The identification
of transfer energies with lattice energies is a separate hypothesis.
-/

@[expose] public section

noncomputable section

open Module
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {A : Type*} [AddCommGroup A] {d i : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- At a two-sided rank plateau the words of length at most `n` already span
the full algebra seen by all open boundary labels. -/
theorem span_mark_of_rank_eq_succ {D n m : ℕ} {M : MPOTensor d D}
    (h : rank M n m = rank M (n + 1) (m + 1)) :
    Submodule.span ℂ (Set.range fun a : Through (Site d) n ↦ mark M a.1 a.2) = ⊤ := by
  obtain ⟨hfin, he⟩ := finite_and_finrank_imageSpace h
  let _ : FiniteDimensional ℂ (imageAlgebra M) := hfin
  let S := Submodule.span ℂ (Set.range fun a : Through (Site d) n ↦ mark M a.1 a.2)
  let R : imageAlgebra M →ₗ[ℂ] (Through (Edge D) m → ℂ) :=
    observe m ∘ₗ (imageAlgebra M).toSubmodule.subtype
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  change finrank ℂ (imageSpace M) ≤ finrank ℂ S
  rw [he, rank, ← Matrix.finrank_span_range_row]
  refine le_trans (Submodule.finrank_mono ?_) ((R.domRestrict S).finrank_range_le)
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨mark M a.1 a.2, Submodule.subset_span ⟨a, rfl⟩⟩, rfl⟩

/-- A proposed fusion law of marked labels can be checked on the finite
physical side of a stabilized rectangle. -/
theorem IsStackCoproduct.stack_eq_iff_of_rank_eq_succ {D n m : ℕ} {M : MPOTensor d D}
    {δ : imageAlgebra M →ₗ[ℂ] imageAlgebra M ⊗[ℂ] imageAlgebra M}
    (hδ : IsStackCoproduct (mark M) δ) (h : rank M n m = rank M (n + 1) (m + 1))
    (f g k : Dual ℂ (imageAlgebra M)) :
    stack δ f g = k ↔ ∀ i, i < n →
      readout (mark M) i f * readout (mark M) i g = readout (mark M) i k := by
  simp_rw [← hδ.readout_stack]
  constructor
  · intro he i _
    rw [he]
  · intro he
    apply LinearMap.ext_on_range (span_mark_of_rank_eq_succ h)
    rintro ⟨i, σ, τ⟩
    exact congrArg (fun X ↦ X σ τ) (he i i.isLt)

/-- Shifts read from marked words with a common stacking coproduct. The shift group
is the character group of the additive charge labels `A`. -/
structure ShiftCut (A : Type*) [AddCommGroup A] (d : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] where
  words : ∀ i, Site d i → V
  split : V →ₗ[ℂ] V ⊗[ℂ] V
  coproduct : IsStackCoproduct words split
  endpoint : AddChar A ℂ → Dual ℂ V
  fusion : ∀ ψ χ, stack split (endpoint ψ) (endpoint χ) = endpoint (ψ + χ)

namespace ShiftCut

/-- Construct a shift action on the simultaneous image from its finite multiplication
test. The given labels can be linear combinations of open endpoints. -/
def ofRankEqSucc {D n m : ℕ} (M : MPOTensor d D)
    (h : rank M n m = rank M (n + 1) (m + 1)) (ℓ : AddChar A ℂ → Dual ℂ (imageAlgebra M))
    (hf : ∀ ψ χ i, i < n →
      readout (mark M) i (ℓ ψ) * readout (mark M) i (ℓ χ) = readout (mark M) i (ℓ (ψ + χ))) :
    ShiftCut A d (imageAlgebra M) where
  words := mark M
  split := (existsUnique_stackCoproduct M).exists.choose
  coproduct := (existsUnique_stackCoproduct M).exists.choose_spec
  endpoint := ℓ
  fusion ψ χ :=
    ((existsUnique_stackCoproduct M).exists.choose_spec.stack_eq_iff_of_rank_eq_succ h
      _ _ _).mpr (hf ψ χ)

variable (B : ShiftCut A d V)

/-- A closed shift with specified endpoints on an interval of `i + 1` sites. -/
def shiftOp (i : ℕ) (ψ : AddChar A ℂ) :=
  readout B.words i (B.endpoint ψ)

theorem shiftOp_mul (i : ℕ) (ψ χ : AddChar A ℂ) :
    B.shiftOp i ψ * B.shiftOp i χ = B.shiftOp i (ψ + χ) := by
  rw [shiftOp, shiftOp, ← B.coproduct.readout_stack, B.fusion]
  rfl

variable {X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ}

/-- The intervention criterion provides the commutation needed for the transfer
experiment. The unit may support a proper subspace of the physical interval. -/
theorem commute_of_inserted_mem_range (hε : IsStackUnit B.split (B.endpoint 0))
    (hX : ∀ σ τ, inserted B.words i X σ τ ∈ LinearMap.range B.split) (ψ : AddChar A ℂ) :
    Commute (B.shiftOp i 0 * X * B.shiftOp i 0) (B.shiftOp i ψ) :=
  (B.coproduct.inserted_mem_range_iff hε i X).mp hX _

variable [Fintype A]

/-- Project onto the charge `a` by Fourier averaging. -/
def chargeProjector (i : ℕ) (a : A) :=
  (Fintype.card A : ℂ)⁻¹ • ∑ ψ : AddChar A ℂ, ψ (-a) • B.shiftOp i ψ

theorem shiftOp_mul_chargeProjector (i : ℕ) (ψ : AddChar A ℂ) (a : A) :
    B.shiftOp i ψ * B.chargeProjector i a = ψ a • B.chargeProjector i a := by
  rw [chargeProjector, Matrix.mul_smul, Matrix.mul_sum, smul_comm (ψ a)]
  apply congrArg ((Fintype.card A : ℂ)⁻¹ • ·)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft ψ) _ _ fun χ ↦ ?_
  rw [Matrix.mul_smul, B.shiftOp_mul, show Equiv.addLeft ψ χ = ψ + χ from rfl,
    smul_smul, AddChar.add_apply,
    ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

theorem chargeProjector_mul_shiftOp (i : ℕ) (ψ : AddChar A ℂ) (a : A) :
    B.chargeProjector i a * B.shiftOp i ψ = ψ a • B.chargeProjector i a := by
  rw [← B.shiftOp_mul_chargeProjector]
  have h (χ : AddChar A ℂ) : Commute (B.shiftOp i χ) (B.shiftOp i ψ) := by
    rw [commute_iff_eq, B.shiftOp_mul, B.shiftOp_mul, add_comm χ ψ]
  exact ((Commute.sum_left _ _ _ fun χ _ ↦ (h χ).smul_left (χ (-a))).smul_left
    (Fintype.card A : ℂ)⁻¹).eq

/-- Fourier inversion on the support, which may be a proper subspace. -/
theorem sum_chargeProjector (i : ℕ) :
    ∑ a, B.chargeProjector i a = B.shiftOp i 0 := by
  classical
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum (ψ : AddChar A ℂ) : ∑ a, ψ (-a) = if ψ = 0 then (Fintype.card A : ℂ) else 0 :=
    (Equiv.sum_comp (Equiv.neg A) ψ).trans (AddChar.sum_eq_ite ψ)
  simp only [chargeProjector, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hsum, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_smul, inv_mul_cancel₀ hA, one_smul]

theorem sum_smul_chargeProjector (i : ℕ) (ψ : AddChar A ℂ) :
    ∑ a, ψ a • B.chargeProjector i a = B.shiftOp i ψ := by
  simp_rw [← B.shiftOp_mul_chargeProjector]
  rw [← Matrix.mul_sum, B.sum_chargeProjector, B.shiftOp_mul, add_zero]

theorem chargeProjector_mul (i : ℕ) (a b : A) [DecidableEq A] :
    B.chargeProjector i a * B.chargeProjector i b =
      if a = b then B.chargeProjector i b else 0 := by
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  conv_lhs => lhs; unfold chargeProjector
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, B.shiftOp_mul_chargeProjector, smul_smul, ← AddChar.map_add_eq_mul]
  rw [← Finset.sum_smul, AddChar.sum_apply_eq_ite]
  simp only [neg_add_eq_zero]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left h, smul_smul, inv_mul_cancel₀ hA, one_smul]
  · rw [ite_eq_right h, ite_eq_right h, zero_smul, smul_zero]

/-- All phases read by a physical insertion from its nonzero transitions.
One can test each transition by the squared Hilbert--Schmidt norm of its block. -/
def response (i : ℕ) (ψ : AddChar A ℂ)
    (X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ) : Set ℂ :=
  {z | ∃ a b, B.chargeProjector i a * X * B.chargeProjector i b ≠ 0 ∧ ψ (a - b) = z}

private theorem block_shifts (ψ χ : AddChar A ℂ) (a b : A) :
    B.chargeProjector i a * (B.shiftOp i ψ * X * B.shiftOp i χ) * B.chargeProjector i b =
    (ψ a * χ b) • (B.chargeProjector i a * X * B.chargeProjector i b) := by
  rw [← mul_assoc, ← mul_assoc, B.chargeProjector_mul_shiftOp, mul_assoc _ (B.shiftOp i χ),
    B.shiftOp_mul_chargeProjector, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem expand_shifts (ψ χ : AddChar A ℂ) :
    B.shiftOp i ψ * X * B.shiftOp i χ =
    ∑ a, ∑ b, (ψ a * χ b) • (B.chargeProjector i a * X * B.chargeProjector i b) := by
  rw [← B.sum_smul_chargeProjector i ψ, ← B.sum_smul_chargeProjector i χ]
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (χ _) (ψ _)]

/-- Inserting an arbitrary physical operator measures exactly one phase iff it is
nonzero on the support and transforms by that phase when a shift crosses it. -/
theorem response_eq_singleton_iff (ψ : AddChar A ℂ) (z : ℂ) :
    B.response i ψ X = {z} ↔ B.shiftOp i 0 * X * B.shiftOp i 0 ≠ 0 ∧
      B.shiftOp i ψ * X * B.shiftOp i 0 = z • (B.shiftOp i 0 * X * B.shiftOp i ψ) := by
  have nz : B.shiftOp i 0 * X * B.shiftOp i 0 ≠ 0 ↔ (B.response i ψ X).Nonempty := by
    constructor
    · intro h
      by_contra hn
      apply h
      rw [B.expand_shifts]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        have he : B.chargeProjector i a * X * B.chargeProjector i b = 0 :=
          Classical.byContradiction fun hb ↦ hn ⟨_, a, b, hb, rfl⟩
        rw [he, smul_zero]
    · rintro ⟨_, a, b, hb, rfl⟩ he
      have h := B.block_shifts (X := X) 0 0 a b
      rw [he] at h
      exact hb (by simpa using h.symm)
  rw [nz]
  constructor
  · intro h
    refine ⟨h.symm ▸ Set.singleton_nonempty z, ?_⟩
    rw [B.expand_shifts, B.expand_shifts, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases he : B.chargeProjector i a * X * B.chargeProjector i b = 0
    · simp [he]
    have hm : ψ (a - b) ∈ B.response i ψ X := ⟨a, b, he, rfl⟩
    rw [h, Set.mem_singleton_iff, AddChar.map_sub_eq_div, div_eq_iff (ψ.val_isUnit b).ne_zero] at hm
    simp [hm, smul_smul]
  · rintro ⟨⟨w, hw⟩, he⟩
    have sub : B.response i ψ X ⊆ {z} := by
      rintro _ ⟨a, b, hb, rfl⟩
      have h := B.block_shifts (X := X) ψ 0 a b
      rw [he, Matrix.mul_smul, Matrix.smul_mul, B.block_shifts, smul_smul] at h
      rw [Set.mem_singleton_iff, AddChar.map_sub_eq_div, div_eq_iff (ψ.val_isUnit b).ne_zero]
      exact smul_left_injective ℂ hb (by simpa using h.symm)
    exact Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp
      (sub hw)) ▸ hw))

/-- The component of a physical insertion carrying joint charge `a`.
Conjugation is by supported shifts, so this definition also projects to
the measured subspace when the stack unit is singular. -/
def component (i : ℕ) (a : A)
    (X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ) :=
  (Fintype.card A : ℂ)⁻¹ • ∑ ψ : AddChar A ℂ,
    ψ (-a) • (B.shiftOp i ψ * X * B.shiftOp i (-ψ))

/-- The Fourier average retains exactly the transition from `b` to `a + b`. -/
theorem component_mul_projector (a b : A) :
    B.component i a X * B.chargeProjector i b =
      B.chargeProjector i (a + b) * X * B.chargeProjector i b := by
  rw [component, Matrix.smul_mul, Matrix.sum_mul]
  conv_rhs => lhs; lhs; unfold chargeProjector
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_mul]
  apply congrArg ((Fintype.card A : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [Matrix.smul_mul, mul_assoc, B.shiftOp_mul_chargeProjector,
    Matrix.mul_smul, smul_smul, AddChar.neg_apply, ← AddChar.map_add_eq_mul, ← neg_add,
    Matrix.smul_mul, Matrix.smul_mul]

/-- Summing all incoming charges recovers the joint component. -/
theorem component_eq_sum (a : A) :
    B.component i a X = ∑ b, B.chargeProjector i (a + b) * X * B.chargeProjector i b := by
  simp_rw [← B.component_mul_projector]
  rw [← Matrix.mul_sum, B.sum_chargeProjector, component, Matrix.smul_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, mul_assoc, B.shiftOp_mul, add_zero]

/-- A joint charge occurs iff some matrix block of that charge is visible. -/
theorem component_ne_zero_iff (a : A) :
    B.component i a X ≠ 0 ↔ ∃ b, B.chargeProjector i (a + b) * X * B.chargeProjector i b ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    exact h ((B.component_eq_sum a).trans (Finset.sum_eq_zero fun b _ ↦ hz b))
  · rintro ⟨b, hb⟩ h
    rw [← B.component_mul_projector, h, zero_mul] at hb
    exact hb rfl

private theorem translated_sum (i : ℕ) (b : A) :
    ∑ a, B.chargeProjector i (a + b) = B.shiftOp i 0 :=
  (Equiv.sum_comp (Equiv.addRight b) (B.chargeProjector i)).trans (B.sum_chargeProjector i)

/-- Fourier components recover precisely the supported insertion. -/
theorem sum_component :
    ∑ a, B.component i a X = B.shiftOp i 0 * X * B.shiftOp i 0 := by
  simp_rw [B.component_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [← Matrix.sum_mul, B.translated_sum]
  rw [← Matrix.mul_sum, B.sum_chargeProjector]

variable {Y : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ}

/-- Products of general supported insertions have the convolution of their
charge components, with ordinary ordered matrix multiplication as coefficient. -/
theorem component_product (a : A) :
    B.component i a (X * B.shiftOp i 0 * Y) =
      ∑ b, B.component i (a - b) X * B.component i b Y := by
  conv_rhs => enter [2, b, 2]; rw [B.component_eq_sum b]
  simp only [Matrix.mul_sum]
  rw [Finset.sum_comm, B.component_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [← mul_assoc, B.component_mul_projector, ← add_assoc, sub_add_cancel]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, B.translated_sum]

/-- Trace on a cylinder with a shift inserted across the time seam. -/
def twinedTrace (i : ℕ)
    (T : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ)
    (ψ : AddChar A ℂ) (n : ℕ) : ℂ :=
  (B.shiftOp i ψ * T ^ n).trace

/-- The measured Fourier coefficient is the trace of a power of the transfer
matrix projected onto the selected sector. -/
theorem trace_chargeProjector_pow (hX : ∀ ψ, Commute X (B.shiftOp i ψ))
    (a : A) {n : ℕ} (hn : 0 < n) :
    ((B.chargeProjector i a * X) ^ n).trace =
      (Fintype.card A : ℂ)⁻¹ * ∑ ψ : AddChar A ℂ, ψ (-a) * B.twinedTrace i X ψ n := by
  classical
  have hc : Commute (B.chargeProjector i a) X :=
    (Commute.sum_left _ _ _ (fun ψ _ ↦ (hX ψ).symm.smul_left (ψ (-a)))).smul_left _
  have he : IsIdempotentElem (B.chargeProjector i a) := by
    rw [IsIdempotentElem, B.chargeProjector_mul, ite_eq_left rfl]
  rw [hc.mul_pow, he.pow_eq hn.ne', chargeProjector, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twinedTrace]

/-- All nonzero transfer eigenvalues in a charge sector, with algebraic multiplicity. -/
def sectorRoots (i : ℕ)
    (T : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ)
    (a : A) : Multiset ℂ :=
  (B.chargeProjector i a * T).charpoly.roots.filter (· ≠ 0)

variable {e j : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (C : ShiftCut A e W)
  {Y : Matrix (Fin (j + 1) → Fin e) (Fin (j + 1) → Fin e) ℂ}

/-- Only as many positive powers are needed as there are nonzero eigenvalues
in the larger of the two sectors under comparison. -/
theorem sectorRoots_eq_of_twinedTrace_eq (hX : ∀ ψ, Commute X (B.shiftOp i ψ))
    (hY : ∀ ψ, Commute Y (C.shiftOp j ψ)) (a : A)
    (heq : ∀ ψ n, 0 < n →
      n ≤ max (B.sectorRoots i X a).card (C.sectorRoots j Y a).card →
        B.twinedTrace i X ψ n = C.twinedTrace j Y ψ n) :
    B.sectorRoots i X a = C.sectorRoots j Y a := by
  have hs := Matrix.sum_pow_eq_implies_nonzero_multiset_eq_of_le_max_length
    (B.sectorRoots i X a).toList (C.sectorRoots j Y a).toList (by
      intro n hn hle
      rw [Multiset.length_toList, Multiset.length_toList] at hle
      rw [← Multiset.sum_coe, ← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.map_coe,
        Multiset.coe_toList, Multiset.coe_toList, sectorRoots, sectorRoots,
        ← Matrix.trace_pow_eq_sum_filter_roots_charpoly _ hn,
        ← Matrix.trace_pow_eq_sum_filter_roots_charpoly _ hn,
        B.trace_chargeProjector_pow hX _ hn, C.trace_chargeProjector_pow hY _ hn]
      simp_rw [fun ψ ↦ heq ψ n hn hle])
  have filter (s : Multiset ℂ) (hz : 0 ∉ s) : (↑(s.toList.filter (· != 0)) : Multiset ℂ) = s := by
    rw [List.filter_eq_self.mpr, Multiset.coe_toList]
    intro z hz'
    have : z ≠ 0 := ne_of_mem_of_not_mem (Multiset.mem_toList.mp hz') hz
    simpa using this
  rwa [filter _ (by simp [sectorRoots]), filter _ (by simp [sectorRoots])] at hs

/-- If each sector has been calibrated by a common energy function, the finite
cylinder test and the iterated twist residues classify the two charge lattices.
No equality of continuum limits is inferred from finite transfers alone. -/
theorem existsUnique_isometry_of_twinedTrace_eq
    (hX : ∀ ψ, Commute X (B.shiftOp i ψ)) (hY : ∀ ψ, Commute Y (C.shiftOp j ψ))
    {K : ℕ} (hK : ∀ a, max (B.sectorRoots i X a).card (C.sectorRoots j Y a).card ≤ K)
    (heq : ∀ ψ n, 0 < n → n ≤ K → B.twinedTrace i X ψ n = C.twinedTrace j Y ψ n)
    (energy : ℂ → ℝ) {f g : A → ℝ}
    (hf : ∀ a, IsLeast (energy '' {z | z ∈ B.sectorRoots i X a}) (f a))
    (hg : ∀ a, IsLeast (energy '' {z | z ∈ C.sectorRoots j Y a}) (g a))
    {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    {Q : QuadraticMap ℤ L ℝ} {R : QuadraticMap ℤ M ℝ}
    {p : L →+ A} {r : M →+ A} {s : QuadraticMap ℤ L ℤ} {t : QuadraticMap ℤ M ℤ}
    {N : ℕ} (h : ChargeSpectrum.IsLevelSpectrum N Q p f)
    (k : ChargeSpectrum.IsLevelSpectrum N R r g)
    [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair]
    (hs : ChargeSpectrum.IsSelfDual Q s) (ht : ChargeSpectrum.IsSelfDual R t)
    (τ : A → ZMod N) (hτ : ∀ x, (s x : ZMod N) = τ (p x))
    (hτ' : ∀ x, (t x : ZMod N) = τ (r x)) :
    ∃! e : L ≃+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) ∧ s x = t (e x) := by
  have he : f = g := by
    funext a
    have hroots := B.sectorRoots_eq_of_twinedTrace_eq C hX hY a
      (fun ψ n hn hle ↦ heq ψ n hn (hle.trans (hK a)))
    exact (hf a).unique (hroots.symm ▸ hg a)
  subst g
  exact h.existsUnique_isometry_of_spin k hs ht τ hτ hτ'

end ShiftCut

end MPOTensor.Rectangle
