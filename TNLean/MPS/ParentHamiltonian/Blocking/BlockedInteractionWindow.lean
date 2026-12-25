/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.BlockedConfiguration
public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.QCA.QuasiLocal.QuasiLocalBlocking
public import TNLean.QCA.QuasiLocal.QuasiLocalInterval
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import TNLean.QCA.QuasiLocal.BlockingIntervalCoordinates

/-!
# Nonwrapping interaction windows under physical blocking

Placing an arbitrary operator on consecutive blocked sites and then decoding
the configurations gives the same matrix as decoding the local operator
first and placing it on the corresponding original sites. The window start
and length are multiplied by the block length. This follows from the exact
interval observable identities and injectivity of the interval inclusion.

Consequently, the blocked open interaction sum becomes a sum over aligned
original windows. For a positive interaction, these aligned terms are bounded
by the sum over all original starts, with coefficient one. Volumes shorter
than the interaction range are included.

The window and blocking identities assume positive physical dimension and
positive block length. The positive-term counting bound requires only the
latter. No tensor, normalization, state, or spectral-gap data enter these
operator identities.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equation (3.12),
and site regrouping at lines 825--836; CPGSV17, arXiv:1703.09188,
Appendix, lines 2308 and 2313--2320. The aligned-window upper bound is a
derived positive-term counting statement.

## Original local observables in blocked interval coordinates

Every observable on a nonempty original interval is the image under blocking
of an observable on a nonempty blocked interval. Enlarge the original support
to an aligned interval, adjoin identities, and invert the configuration
reindexing. Negative starts are included. No tensor, state, or translation
invariance is assumed.

Source: Nachtergaele, arXiv:cond-mat/9410110, site regrouping at lines
825--836 and the local observable convention in Section 3.
-/

@[expose] public section

section

open SpinChain
open scoped ComplexOrder MatrixOrder
open ManyBody (placeAlong chainWindow)

open ManyBody.Interaction (chainTranslates hamiltonian_chainTranslates_eq_sum_range)

namespace MPSTensor

section WordBlocking

variable {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}

omit [Fintype α] in
/-- Physical blocking commutes with placement on a window that does not wrap
around the chain: a window starting at blocked site \(b\) starts at original
site \(bL\). This is an operator identity, requiring no tensor or state data.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3 and lines 825--836;
CPGSV17, arXiv:1703.09188, Appendix, lines 2308 and 2313--2320. -/
theorem placeAlong_chainWindow_blocking_reindex {K N b : ℕ}
    (h : Matrix (Fin K → Fin L → α) (Fin K → Fin L → α) ℂ) (hb : b + K ≤ N) :
    Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
        (placeAlong (X := fun _ ↦ Fin L → α) (chainWindow b hb) h) =
      placeAlong (X := fun _ ↦ α)
        (chainWindow (b * L) (by simpa only [Nat.add_mul] using Nat.mul_le_mul_right L hb))
        (Matrix.reindex (Kraus.blockConfigEquiv α K L) (Kraus.blockConfigEquiv α K L) h) := by
  have hbL : b * L + K * L ≤ N * L := by
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right L hb
  have key : ∀ (M : ℕ) (s : Fin (M * L) → α) (i : Fin M) (r : Fin L),
      (Kraus.blockConfigEquiv α M L).symm s i r = s (finProdFinEquiv (i, r)) :=
    fun _ _ _ _ => rfl
  have hres : ∀ σ : Fin (N * L) → α,
      (fun u : Fin K => (Kraus.blockConfigEquiv α N L).symm σ (chainWindow b hb u)) =
        (Kraus.blockConfigEquiv α K L).symm (fun t => σ (chainWindow (b * L) hbL t)) := by
    intro σ
    funext u r
    rw [key, key]
    congr 1
    ext
    simp only [finProdFinEquiv_apply_val, ManyBody.val_chainWindow]
    ring
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [ManyBody.placeAlong_apply, ManyBody.placeAlong_apply, hres, hres]
  congr 1
  apply propext
  refine ⟨fun hout v hv => ?_, fun hout i hi => ?_⟩
  · obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective v
    have hi : ∀ u : Fin K, chainWindow b hb u ≠ i := by
      intro u hu
      refine hv ⟨u.val * L + r.val, ?_⟩ (Fin.ext ?_)
      · have := u.isLt; have := r.isLt; nlinarith
      · simp only [ManyBody.val_chainWindow, finProdFinEquiv_apply_val, ← hu]
        ring
    have := congrFun (hout i hi) r
    rwa [key, key] at this
  · funext r
    rw [key, key]
    apply hout
    intro t ht
    have hv := congrArg Fin.val ht
    simp only [ManyBody.val_chainWindow, finProdFinEquiv_apply_val] at hv
    have hr := r.isLt
    have htl := t.isLt
    have hib : b ≤ i.val := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hiK : i.val < b + K := by
      by_contra hge
      push Not at hge
      nlinarith
    exact hi ⟨i.val - b, by omega⟩ (Fin.ext (by simp only [ManyBody.val_chainWindow]; omega))

/-- The reindexed open interaction sum on a blocked chain is the sum of
original-chain windows whose starts are multiples of the block length; every
start in the summation range gives a window of the chain. This includes
volumes shorter than the interaction range, when both sums vanish. Source:
Nachtergaele, arXiv:cond-mat/9410110, equation (3.12), under the site
regrouping at lines 825--836. -/
theorem hamiltonian_chainTranslates_blocking_reindex {K : ℕ}
    (h : Matrix (Fin K → Fin L → α) (Fin K → Fin L → α) ℂ) (N : ℕ) :
    Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
        ((chainTranslates _ N h).hamiltonian) =
      ∑ i ∈ Finset.range (N + 1 - K),
        if hi : i * L + K * L ≤ N * L then
          placeAlong (X := fun _ ↦ α) (chainWindow (i * L) hi)
            (Matrix.reindex (Kraus.blockConfigEquiv α K L) (Kraus.blockConfigEquiv α K L) h)
        else 0 := by
  change (Matrix.reindexLinearEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L)
    (Kraus.blockConfigEquiv α N L)) ((chainTranslates _ N h).hamiltonian) = _
  rw [hamiltonian_chainTranslates_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + K ≤ N := by
    have hi'' := Finset.mem_range.mp hi
    omega
  have hiL : i * L + K * L ≤ N * L := by
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right L hi'
  simp only [dite_eq_left hi', dite_eq_left hiL]
  exact placeAlong_chainWindow_blocking_reindex h hi'

end WordBlocking

variable {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ} [NeZero L]

/-- For a positive interaction, summing only windows aligned with the block
partition is bounded by the open sum over all windows, with coefficient one.
This holds at every volume and needs no nonemptiness hypothesis on the alphabet.
Source: a positive-term counting consequence of Nachtergaele,
arXiv:cond-mat/9410110, equation (3.12). -/
theorem sum_aligned_placeAlong_chainWindow_le_hamiltonian_chainTranslates {K : ℕ}
    (h : Matrix (Fin (K * L) → α) (Fin (K * L) → α) ℂ)
    (hh : h.PosSemidef) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1 - K),
      if hi : i * L + K * L ≤ N * L then
        placeAlong (X := fun _ ↦ α) (chainWindow (i * L) hi) h else 0) ≤
      (chainTranslates _ (N * L) h).hamiltonian := by
  have hsub : (Finset.range (N + 1 - K)).image (fun i => i * L) ⊆
      Finset.range (N * L + 1 - K * L) := by
    rintro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hb : i + K ≤ N := by
      have hi' := Finset.mem_range.mp hi
      omega
    have hscaled : i * L + K * L ≤ N * L := by
      simpa only [Nat.add_mul] using Nat.mul_le_mul_right L hb
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ j ∈ (Finset.range (N + 1 - K)).image (fun i => i * L),
      if hj : j + K * L ≤ N * L then
        placeAlong (X := fun _ ↦ α) (chainWindow j hj) h else 0) =
      ∑ i ∈ Finset.range (N + 1 - K),
        if hi : i * L + K * L ≤ N * L then
          placeAlong (X := fun _ ↦ α) (chainWindow (i * L) hi) h else 0 :=
    Finset.sum_image (fun i _ j _ hij => mul_left_injective₀ (NeZero.ne L) hij)
  rw [← hsum, hamiltonian_chainTranslates_eq_sum_range]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro j _ _
  by_cases hj : j + K * L ≤ N * L
  · simp only [dite_eq_left hj]
    exact Matrix.nonneg_iff_posSemidef.mpr (ManyBody.posSemidef_placeAlong _ hh)
  · simp only [dite_eq_right hj, le_refl]

end MPSTensor

end

section

open SpinChain MPSTensor
namespace SpinChain
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {L : ℕ} [NeZero L]
/-- An arbitrary positive-length original interval observable is the
blocked image of a positive-length interval observable. Its blocked support
may be larger than necessary. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 825--836 and Section 3. -/
theorem exists_blocked_quasiLocalIntervalObservable
    (a : ℤ) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hk : 0 < k) :
    ∃ (b : ℤ) (N : ℕ), 0 < N ∧
      ∃ Y : Matrix (Fin N → Fin L → α) (Fin N → Fin L → α) ℂ,
        quasiLocalBlocking α L (quasiLocalIntervalObservable (Fin L → α) b N Y) =
          quasiLocalIntervalObservable α a k X := by
  let c := (a % (L : ℤ)).toNat
  have hc : (c : ℤ) = a % (L : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast NeZero.ne L))
  have hcL : c + k ≤ (c + k) * L := Nat.le_mul_of_pos_right (c + k) (NeZero.pos L)
  refine ⟨a / (L : ℤ), c + k, by omega,
    (Matrix.reindexLinearEquiv ℂ ℂ (Kraus.blockConfigEquiv α (c + k) L)
      (Kraus.blockConfigEquiv α (c + k) L)).symm
      (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow c hcL) X), ?_⟩
  rw [quasiLocalBlocking_quasiLocalIntervalObservable]
  change quasiLocalIntervalObservable α ((a / (L : ℤ)) * L) ((c + k) * L)
    ((Matrix.reindexLinearEquiv ℂ ℂ (Kraus.blockConfigEquiv α (c + k) L)
      (Kraus.blockConfigEquiv α (c + k) L))
      ((Matrix.reindexLinearEquiv ℂ ℂ (Kraus.blockConfigEquiv α (c + k) L)
        (Kraus.blockConfigEquiv α (c + k) L)).symm
          (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow c hcL) X))) = _
  rw [LinearEquiv.apply_symm_apply, quasiLocalIntervalObservable_placeAlong_chainWindow _ _ _ X hcL]
  simp only [hc, Int.ediv_mul_add_emod]

end SpinChain

end
