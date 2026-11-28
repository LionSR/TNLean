/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Physical.Blocking

/-!
# Block-to-letter translation of the boundary block matrix equation

After blocking \(L_0\) sites into one, the comparison used when closing the
periodic boundary in [Cirac--Perez-Garcia--Schuch--Verstraete 2021,
arXiv:2011.12127, Section IV.C, lines 2078--2079] reduces to the single-site
matrix identity for the blocked tensor \(A^{[L_0]}\). The result transports the
blocked matrix identity to ordinary length-\(L_0\) and length-\(L_0 K\) word
products of \(A\).

Starting from the blocked matrix equation
\[
  X \, A^{w(b)} \, A^{\mathrm{flatten}(w(c_b))}
  =
  A^{w(b)} \, Y_{c_b},
\]
where \(b\) is a single block letter and \(c_b\) is an iterated block index of the
complement, the result gives the block matrix equation used by the
boundary-matrix commutation lemma from the coordinate comparison, with the first
factor ranging over every length-\(L_0\) word and the complement over every
length-\(L_0K\) word.

A length-\(L_0\) word \(s\) is itself a block letter, and the proof regroups each
length-\(L_0 K\) complement word \(c\) into \(K\) consecutive blocks of length \(L_0\)
through `nestedBlockEquiv`, whose blocks concatenate back to \(c\).

This is the block-to-word form of the comparison used when closing the periodic
boundary in the normal range-reduction argument; see
docs/paper-gaps/cpgsv21_normal_range_reduction.tex for the remaining
comparison at the periodic boundary.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C, lines 2078--2079
-/

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Block-to-letter translation of the boundary block matrix equation.**

Suppose the blocked tensor satisfies, for every single block letter \(b\) and
every iterated block index \(c_b\) of the complement,
\[
  X \, A^{w(b)} \, A^{\mathrm{flatten}(w(c_b))} = A^{w(b)} \, Y_{c_b},
\]
where \(w(b)\) is the length-\(L_0\) word of \(b\) and \(\widetilde{w(c_b)}\) is the
length-\(L_0 K\) complement word obtained by concatenating the blocks of \(c_b\).
Then there is a complement-indexed family \(Y\)
for which the block matrix equation
\[
  X \, A^{\sigma_{\mathrm{tail}}} \, A^{\sigma_{\mathrm{comp}}}
  = A^{\sigma_{\mathrm{tail}}} \, Y_{\sigma_{\mathrm{comp}}}
\]
holds for *every* length-\(L_0\) head word \(\sigma_{\mathrm{tail}}\) and *every*
length-\(L_0 K\) complement word \(\sigma_{\mathrm{comp}}\).

The conclusion is the block matrix equation used by the boundary-matrix
commutation step. -/
theorem block_matEq_of_blocked_matEq
    {A : MPTensor α (Fin D)} {L₀ Kb : ℕ}
    {X : Matrix (Fin D) (Fin D) ℂ}
    (YB : (Fin Kb → Fin L₀ → α) → Matrix (Fin D) (Fin D) ℂ)
    (hBlk : ∀ (b : Fin L₀ → α) (cb : Fin Kb → Fin L₀ → α),
      X * Kraus.evalWord A (List.ofFn b) * Kraus.evalWord A ((List.ofFn cb).flatMap List.ofFn)
        = Kraus.evalWord A (List.ofFn b) * YB cb) :
    ∃ Y : (Fin (L₀ * Kb) → α) → Matrix (Fin D) (Fin D) ℂ,
      ∀ (s : Fin L₀ → α) (c : Fin (L₀ * Kb) → α),
        X * Kraus.evalWord A (List.ofFn s) * Kraus.evalWord A (List.ofFn c)
          = Kraus.evalWord A (List.ofFn s) * Y c := by
  refine ⟨fun c => YB (nestedBlockEquiv α (p := L₀ * Kb) (m := L₀) (e := Kb) rfl c), ?_⟩
  intro s c
  -- Regroup the complement word into `Kb` consecutive blocks of length `L₀`.
  have hcword : (List.ofFn (nestedBlockEquiv α (p := L₀ * Kb) (m := L₀) (e := Kb) rfl c)).flatMap
      List.ofFn = List.ofFn c := by
    rw [← Kraus.ofFn_blockConfigEquiv]
    simp only [nestedBlockEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (List.ofFn_congr (Nat.mul_comm L₀ Kb) c).symm
  simpa only [hcword] using hBlk s (nestedBlockEquiv α (p := L₀ * Kb) (m := L₀) (e := Kb) rfl c)

end MPSTensor
