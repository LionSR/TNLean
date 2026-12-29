/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.GapBounds
public import TNLean.MPS.ParentHamiltonian.Gap.Centering
public import QICLean.ManyBody.Hamiltonian.Models
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.SymmetricRepresentative

/-!
# Averaging inhomogeneous interactions on a ring

Suppose a prescribed ground projection is invariant under the translations
and reflections of a finite ring. A Hamiltonian with that projection and
an extensive bound on the sum of its centred term norms can be replaced by
the translates of one reflection-invariant positive operator. This preserves
the gap lower bound and controls the norm of the repeated term. Neither
translation invariance nor separate Hermiticity is assumed initially.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [Fintype V] [DecidableEq V] {T : ι → Finset V}

open Fin.CommRing

variable {N R : ℕ} [NeZero N] {α : Type*} [Fintype α] [DecidableEq α]

/-- Relabelling all sites by a permutation. -/
def permuteSites (e : Equiv.Perm V) (H : Matrix (V → α) (V → α) ℂ) :
    Matrix (V → α) (V → α) ℂ :=
  H.submatrix (· ∘ e) (· ∘ e)

theorem GapBounds.permuteSites {P H : Matrix (V → α) (V → α) ℂ} {E δ : ℝ}
    (h : GapBounds H P E δ) (e : Equiv.Perm V) (he : permuteSites e P = P) :
    GapBounds (ManyBody.permuteSites e H) P E δ :=
  h.submatrix (e.symm.arrowCongr (Equiv.refl α)) he

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
theorem permuteSites_mono (e : Equiv.Perm V) {H K : Matrix (V → α) (V → α) ℂ}
    (h : H ≤ K) : permuteSites e H ≤ permuteSites e K :=
  Matrix.submatrix_mono _ h

omit [DecidableEq V] [Fintype α] in
theorem permuteSites_one (e : Equiv.Perm V) :
    permuteSites e (1 : Matrix (V → α) (V → α) ℂ) = 1 :=
  Matrix.submatrix_one _ (e.symm.arrowCongr (Equiv.refl α)).injective

/-- Taking all translates of one placement produces the homogeneous
ring Hamiltonian, irrespective of the initial offset. -/
theorem sum_permuteSites_placeAlong (hR : R ≤ N) (a : Fin N)
    (A : Matrix (Fin R → α) (Fin R → α) ℂ) :
    ∑ i : Fin N, permuteSites (Equiv.addLeft i)
        (placeAlong (X := fun _ ↦ α) (ringWindow hR a) A) =
      (Interaction.translationInvariant N A).hamiltonian := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hR]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun i ↦ ?_
  rw [permuteSites, placeAlong_submatrix_comp]
  congr 2
  ext j
  simp [add_assoc]

/-- The Hamiltonian of a real multiple of a repeated term. -/
theorem Interaction.hamiltonian_translationInvariant_real_smul (c : ℝ)
    (A : Matrix (Fin R → α) (Fin R → α) ℂ) :
    (Interaction.translationInvariant N (c • A)).hamiltonian =
      c • (Interaction.translationInvariant N A).hamiltonian := by
  rw [← Complex.coe_smul, Interaction.hamiltonian_translationInvariant_smul, Complex.coe_smul]

/-- The Hamiltonian of the sum of local terms is the sum of their
individual periodic Hamiltonians. -/
theorem Interaction.hamiltonian_translationInvariant_sum [Fintype ι] (hR : R ≤ N)
    (A : ι → Matrix (Fin R → α) (Fin R → α) ℂ) :
    (Interaction.translationInvariant N (∑ i, A i)).hamiltonian =
      ∑ i, (Interaction.translationInvariant N (A i)).hamiltonian := by
  simp only [Interaction.hamiltonian_translationInvariant_of_le _ hR, placeAlong_sum]
  exact sum_comm

variable [Nonempty α] [Fintype ι] {S : ι → Finset (Fin N)}
  {P : Matrix (Fin N → α) (Fin N → α) ℂ} {E δ b : ℝ}

omit [NeZero N] in
private theorem lift_window_term (hR : R ≤ N) {a : Fin N}
    {H : Matrix (Fin N → α) (Fin N → α) ℂ}
    (hm : H ∈ supportedOperators (fun _ ↦ α) (univ.map (ringWindow hR a)))
    (h : 0 ≤ H ∧ H ≤ b • 1) :
    ∃ A : Matrix (Fin R → α) (Fin R → α) ℂ,
      H = placeAlong (X := fun _ ↦ α) (ringWindow hR a) A ∧ 0 ≤ A ∧ A ≤ b • 1 := by
  obtain ⟨A, rfl⟩ := exists_eq_placeAlong_of_mem_supportedOperators (ringWindow hR a) hm
  refine ⟨A, rfl, ?_, ?_⟩
  · rw [← placeAlong_le_placeAlong_iff (X := fun _ ↦ α) (ringWindow hR a), placeAlong_zero]
    exact h.1
  rw [← placeAlong_le_placeAlong_iff (X := fun _ ↦ α) (ringWindow hR a), ← Complex.coe_smul,
    placeAlong_smul, placeAlong_one, Complex.coe_smul]
  exact h.2

/-- **Restoring translation symmetry at fixed range and gap.** A
centred strength sum at most `Nb/2` gives a single repeated positive
term bounded by `b I`, possibly shifting the ground energy. -/
theorem Interaction.exists_translationInvariant_of_gapBounds
    (Φ : Interaction (fun _ : Fin N ↦ α) S) (hR : R ≤ N)
    (hS : ∀ t, ∃ a : Fin N, S t ⊆ univ.map (ringWindow hR a))
    (hH : Φ.hamiltonian.IsHermitian) (hg : GapBounds Φ.hamiltonian P E δ)
    (hp : ∀ i : Fin N, permuteSites (Equiv.addLeft i) P = P)
    (c : ι → ℂ) (hc : 2 * ∑ t, ‖Φ.term t - c t • 1‖ ≤ N * b) :
    ∃ (A : Matrix (Fin R → α) (Fin R → α) ℂ) (F : ℝ),
      0 ≤ A ∧ A ≤ b • 1 ∧ GapBounds (Interaction.translationInvariant N A).hamiltonian P F δ := by
  choose a ha using hS
  obtain ⟨Ψ, d, he, hΨ⟩ := Φ.exists_nonneg_of_centered_norm hH c
  choose K hK hl hu using fun t ↦ lift_window_term hR
    (supportedOperators_mono (ha t) (Ψ.mem t)) (hΨ t)
  let A := (N : ℝ)⁻¹ • ∑ t, K t
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨A, E + d, smul_nonneg (by positivity) (sum_nonneg fun t _ ↦ hl t), ?_, ?_⟩
  · have hsum := sum_le_sum (s := univ) (fun t _ ↦ hu t)
    rw [← sum_smul, ← Finset.mul_sum] at hsum
    have hs : ∑ t, K t ≤ (N * b) • 1 := hsum.trans
      (smul_le_smul_of_nonneg_right hc zero_le_one)
    exact (smul_le_smul_of_nonneg_left hs (inv_pos.mpr hn).le).trans_eq (by
      rw [smul_smul, inv_mul_cancel_left₀ hn.ne'])
  have hsum : (Interaction.translationInvariant N A).hamiltonian =
      (Fintype.card (Fin N) : ℝ)⁻¹ •
        ∑ i : Fin N, permuteSites (Equiv.addLeft i) Ψ.hamiltonian := by
    unfold A
    rw [Interaction.hamiltonian_translationInvariant_real_smul,
      Interaction.hamiltonian_translationInvariant_sum hR, Fintype.card_fin]
    congr 1
    conv_rhs =>
      simp only [LocalInteraction.hamiltonian, permuteSites, Matrix.submatrix_sum]
      rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hK t]
    exact (sum_permuteSites_placeAlong hR (a t) (K t)).symm
  rw [hsum, he]
  exact GapBounds.average fun i ↦ (hg.shift d).permuteSites _ (hp i)

omit [Nonempty α] [Fintype α] in
private theorem permuteSites_as_placeAlong (e : Equiv.Perm V) (H : Matrix (V → α) (V → α) ℂ) :
    permuteSites e H = placeAlong (X := fun _ ↦ α) e.toEmbedding H := by
  have h := placeAlong_submatrix_comp (Function.Embedding.refl V) e H
  rw [placeAlong_refl] at h
  exact h

private theorem reverse_window (hR : R ≤ N) (i : Fin N) :
    (ringWindow hR i).trans (Equiv.neg (Fin N)).toEmbedding =
      (Fin.revPerm.toEmbedding.trans
        (ringWindow hR ((-((R - 1 : ℕ) : Fin N)) - i))) := by
  ext j
  have he (j : Fin R) : Fin.castLE hR j = (j.val : Fin N) :=
    Fin.ext (by simp [Fin.val_natCast, Nat.mod_eq_of_lt (j.isLt.trans_le hR)])
  have hr : j.rev.val + j.val = R - 1 := by rw [Fin.val_rev]; omega
  have hw : (j.rev.val : Fin N) + (j.val : Fin N) = ((R - 1 : ℕ) : Fin N) := by
    rw [← Nat.cast_add, hr]
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, ringWindow_apply,
    Fin.revPerm_apply, he, Equiv.neg_apply, ← hw]
  abel_nf

omit [Nonempty α] in
/-- Reflecting the ring reverses the repeated window term. -/
theorem permuteSites_neg_translationInvariant (hR : R ≤ N)
    (A : Matrix (Fin R → α) (Fin R → α) ℂ) :
    permuteSites (Equiv.neg (Fin N)) (Interaction.translationInvariant N A).hamiltonian =
      (Interaction.translationInvariant N (permuteSites Fin.revPerm A)).hamiltonian := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hR,
    Interaction.hamiltonian_translationInvariant_of_le _ hR,
    permuteSites_as_placeAlong Fin.revPerm, permuteSites, Matrix.submatrix_sum]
  refine Fintype.sum_equiv (Equiv.subLeft (-((R - 1 : ℕ) : Fin N))) _ _ fun i ↦ ?_
  rw [placeAlong_submatrix_comp, placeAlong_placeAlong, reverse_window]
  rfl

/-- **Dihedral averaging.** If the ground projection is also invariant
under a reflection, the single repeated term can be chosen invariant
under reversal of its sites with the same strength budget. -/
theorem Interaction.exists_reversalInvariant_of_gapBounds
    (Φ : Interaction (fun _ : Fin N ↦ α) S) (hR : R ≤ N)
    (hS : ∀ t, ∃ a : Fin N, S t ⊆ univ.map (ringWindow hR a))
    (hH : Φ.hamiltonian.IsHermitian) (hg : GapBounds Φ.hamiltonian P E δ)
    (hp : ∀ i : Fin N, permuteSites (Equiv.addLeft i) P = P)
    (hr : permuteSites (Equiv.neg (Fin N)) P = P)
    (c : ι → ℂ) (hc : 2 * ∑ t, ‖Φ.term t - c t • 1‖ ≤ N * b) :
    ∃ (A : Matrix (Fin R → α) (Fin R → α) ℂ) (F : ℝ),
      0 ≤ A ∧ A ≤ b • 1 ∧ permuteSites Fin.revPerm A = A ∧
      GapBounds (Interaction.translationInvariant N A).hamiltonian P F δ := by
  obtain ⟨A, F, h₀, h₁, h⟩ :=
    Φ.exists_translationInvariant_of_gapBounds hR hS hH hg hp c hc
  let B := permuteSites Fin.revPerm A
  have hb : permuteSites Fin.revPerm B = A := by
    have he : (fun σ : Fin R → α ↦ (σ ∘ Fin.revPerm) ∘ Fin.revPerm) = id := by
      funext σ j
      simp
    unfold B permuteSites
    rw [submatrix_submatrix, Function.comp_def, he]
    rfl
  have hb₀ : 0 ≤ B := permuteSites_mono Fin.revPerm h₀
  have hb₁ : B ≤ b • 1 := by
    have he := permuteSites_mono Fin.revPerm h₁
    exact he.trans_eq (by
      rw [permuteSites, submatrix_smul, Pi.smul_apply, Pi.smul_apply]
      exact congrArg (b • ·) (permuteSites_one Fin.revPerm))
  have he := h.permuteSites _ hr
  rw [permuteSites_neg_translationInvariant hR] at he
  refine ⟨(2 : ℝ)⁻¹ • (A + B), F, smul_nonneg (by norm_num) (add_nonneg h₀ hb₀), ?_, ?_, ?_⟩
  · refine (smul_le_smul_of_nonneg_left (add_le_add h₁ hb₁)
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹)).trans_eq ?_
    rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · have eq : permuteSites Fin.revPerm ((2 : ℝ)⁻¹ • (A + B)) =
        (2 : ℝ)⁻¹ • (B + permuteSites Fin.revPerm B) := rfl
    rw [eq, hb, add_comm B]
  rw [Interaction.hamiltonian_translationInvariant_real_smul,
    Interaction.hamiltonian_translationInvariant_add]
  have ht := (h.add he).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [← two_mul, ← two_mul, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0),
    inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  exact ht

end ManyBody
