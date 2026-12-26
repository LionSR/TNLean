/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Examples.Neel
public import QICLean.Kraus.Blocking
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Periodic.NoCanonicalForm

/-!
# The antiferromagnetic state

The vectors of the Néel tensor, before and after blocking two sites, and the absence of a canonical
form.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 174--184.
-/

public section

open MPTensor

namespace MPSTensor

/-- The product of the Néel tensor along a word is a matrix unit if the word alternates, and zero
otherwise. -/
theorem evalWord_neelTensor {N : ℕ} (σ : Fin N → Fin 2) :
    Kraus.evalWord neelTensor (List.ofFn σ) =
      ∑ s : Fin 2, if ∀ k : Fin N, (σ k : ℕ) = (s + k) % 2 then
        Matrix.single s (Fin.ofNat 2 (s + N)) 1 else 0 := by
  induction N with
  | zero =>
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ N ih =>
    rw [List.ofFn_succ, Kraus.evalWord_cons, ih, Finset.mul_sum, neelTensor,
      Finset.sum_eq_single (σ 0).rev, Finset.sum_eq_single (σ 0)]
    · have hiff : (∀ k : Fin N, (σ k.succ : ℕ) = ((σ 0).rev + k) % 2) ↔
          ∀ k : Fin (N + 1), (σ k : ℕ) = (σ 0 + k) % 2 := by
        rw [Fin.forall_fin_succ]
        have := (σ 0).isLt
        simp only [Fin.val_succ, Fin.val_rev, Fin.val_zero]
        constructor
        · exact fun h ↦ ⟨by omega, fun k ↦ by rw [h]; omega⟩
        · exact fun h k ↦ by rw [h.2]; omega
      have hs : Fin.ofNat 2 ((σ 0).rev + N) = Fin.ofNat 2 (σ 0 + (N + 1)) := by
        have := (σ 0).isLt
        ext
        simp only [Fin.val_ofNat, Fin.val_rev]
        omega
      simp only [hiff, hs, mul_ite, Matrix.single_mul_single_same, mul_one, mul_zero]
    · refine fun s _ hs ↦ ite_eq_right fun h ↦ hs (Fin.ext ?_)
      have := h 0
      simp only [Fin.val_zero, add_zero] at this
      omega
    · simp
    · intro s _ hs
      rw [mul_ite, Matrix.single_mul_single_of_ne _ _ _ _ hs.symm, mul_zero, ite_self]
    · simp

/-- On an even chain the vector of the Néel tensor is `|0101…⟩ + |1010…⟩`.

Source: arXiv:1708.00029, lines 176--177. -/
theorem mpv_neelTensor {N : ℕ} (hN : Even N) (σ : Fin N → Fin 2) :
    mpv neelTensor σ = ∑ s : Fin 2, if ∀ k : Fin N, (σ k : ℕ) = (s + k) % 2 then 1 else 0 := by
  rw [mpv, coeff, evalWord_neelTensor, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have : Fin.ofNat 2 (s + N) = s := by
    ext
    simp only [Fin.val_ofNat]
    have := s.isLt
    obtain ⟨k, rfl⟩ := hN
    omega
  rw [this]
  split_ifs <;> simp

/-- **The blocked antiferromagnet is a ferromagnet.** After blocking two sites the vector of the
Néel tensor is `|aa…a⟩ + |bb…b⟩` with the two block states `a = 01` and `b = 10`.

Source: arXiv:1708.00029, lines 182--184. -/
theorem mpv_block_neelTensor_two {N : ℕ} (τ : Fin N → Fin 2 → Fin 2) :
    mpv (Kraus.block neelTensor 2) τ = ∑ s : Fin 2, if ∀ k, τ k = ![s, s.rev] then 1 else 0 := by
  have hword : Kraus.evalWord (Kraus.block neelTensor 2) (List.ofFn τ) =
      ∑ s : Fin 2, if ∀ k, τ k = ![s, s.rev] then Matrix.single s s 1 else 0 := by
    induction N with
    | zero =>
      rw [Fin.sum_univ_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ N ih =>
      have hletter (t : Fin 2 → Fin 2) : Kraus.block neelTensor 2 t =
          ∑ s : Fin 2, if t = ![s, s.rev] then Matrix.single s s 1 else 0 := by
        rw [Kraus.block_apply, evalWord_neelTensor]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hiff : (∀ k : Fin 2, (t k : ℕ) = (s + k) % 2) ↔ t = ![s, s.rev] := by
          decide +revert
        have hs : Fin.ofNat 2 (s + 2) = s := by decide +revert
        simp only [hiff, hs]
      rw [List.ofFn_succ, Kraus.evalWord_cons, ih, hletter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single s]
      · simp only [Fin.forall_fin_succ (n := N)]
        split_ifs <;> simp_all
      · intro s' _ hs
        split_ifs <;> simp [Matrix.single_mul_single_of_ne _ _ _ _ hs.symm]
      · simp
  rw [mpv, coeff, hword, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

/-- **The antiferromagnetic state has no canonical form.** No tensor in canonical form, of whatever
bond dimension, generates the vectors `|0101…⟩ + |1010…⟩`.

Source: arXiv:1708.00029, lines 174--178. -/
theorem not_isCanonicalForm_of_sameMPV₂Pos_neelTensor {D : ℕ} {T : MPSTensor 2 D}
    (hT : SameMPV₂Pos T neelTensor) : ¬ IsCanonicalForm T := fun h ↦
  neelTensor_isPeriodic.isSpectrallyPeriodic.not_sameMPV₂Pos_of_isCanonicalForm (by decide) h hT

end MPSTensor
