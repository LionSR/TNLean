/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.QuasiLocal.QuasiLocalInterval
public import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableCommutator
public import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableRegionExpectation
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableAlgebra

/-!
# Quasi-local coordinates of a finite observable window

Identity extensions and nonwrapping finite-chain windows represent the same
quasi-local observable. These are shared interval-coordinate identities for
parent-Hamiltonian commutators and actual MPU circuit windows.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, local observable
convention; CPSV17, arXiv:1703.09188, Appendix, lines 2292--2306.

## Fixed support of finite-volume commutator energies

The quasi-local inclusion of an interior observable is independent of the
free physical intervals around it. For a finite-range interaction, its
commutator energy is supported on the fixed interval obtained by adjoining
one interaction margin on each side. Consequently its quasi-local image is
literally constant once the finite volume contains those margins.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3 and lines 2649--2675.
These are locality identities for arbitrary finite matrices; they do not
require a tensor, a state, or a spectral-gap assumption.
-/

@[expose] public section

section

open MPSTensor
open scoped Matrix

namespace SpinChain

open SpinSystem

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Identity extensions of an interval observable have the same quasi-local
image, including empty intervals. Source: Nachtergaele,
arXiv:cond-mat/9410110, Section 3, the local observable convention. -/
theorem quasiLocalIntervalObservable_bulkObservable (a : ℤ) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (ℓ r : ℕ) :
    quasiLocalIntervalObservable α (a - (ℓ : ℤ)) ((ℓ + k) + r)
      (bulkObservable X ℓ r) = quasiLocalIntervalObservable α a k X := by
  have h := congrArg (quasiLocalIntervalObservable α (a - (ℓ : ℤ)) ((ℓ + k) + r))
    (intervalCoordinates_localInclusion_eq_bulkObservable α a k ℓ r
      ((intervalCoordinates α a k).symm X))
  simpa only [quasiLocalIntervalObservable_apply, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion] using h.symm

/-- An observable placed on a window of a finite chain that does not wrap around
has its ordinary translated interval image in the quasi-local algebra.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3. -/
theorem quasiLocalIntervalObservable_placeAlong_chainWindow (a : ℤ) (N b : ℕ) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hb : b + k ≤ N) :
    quasiLocalIntervalObservable α a N
        (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow b hb) X) =
      quasiLocalIntervalObservable α (a + (b : ℤ)) k X := by
  obtain ⟨r, rfl⟩ : ∃ r, N = (b + k) + r := ⟨N - (b + k), (Nat.add_sub_of_le hb).symm⟩
  have h := quasiLocalIntervalObservable_bulkObservable (a + (b : ℤ)) X b r
  rw [bulkObservable_eq_placeAlong_chainWindow, add_sub_cancel_right] at h
  exact h

end SpinChain

end

section

open Filter MPSTensor
open scoped Matrix Topology

open ManyBody.Interaction (chainTranslates)

namespace SpinChain

open SpinSystem

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The finite-volume commutator energy has a fixed quasi-local support once
both interaction margins are present. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem quasiLocalIntervalObservable_bulkObservable_commutator (a : ℤ) {R k ℓ r : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hR : 0 < R) (hℓ : R - 1 ≤ ℓ) (hr : R - 1 ≤ r) :
    quasiLocalIntervalObservable α (a - (ℓ : ℤ)) ((ℓ + k) + r)
      ((bulkObservable X ℓ r)ᴴ *
        ((chainTranslates R ((ℓ + k) + r) h).hamiltonian * bulkObservable X ℓ r -
          bulkObservable X ℓ r * (chainTranslates R ((ℓ + k) + r) h).hamiltonian)) =
      quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
        ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X) := by
  rw [bulkObservable_adjoint_mul_hamiltonian_chainTranslates_commutator h X hR hℓ hr]
  rw [quasiLocalIntervalObservable_placeAlong_chainWindow (a - (ℓ : ℤ)) ((ℓ + k) + r)
    (ℓ - (R - 1)) (localCommutatorObservable h X) (by omega)]
  congr 2
  omega

/-- Along expanding free intervals, the quasi-local commutator energy is
eventually equal to one fixed local observable. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem eventually_quasiLocalIntervalObservable_bulkObservable_commutator_eq
    (a : ℤ) {R k : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    ∀ᶠ n in f,
      quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
        ((bulkObservable X (ℓ n) (r n))ᴴ *
          ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian * bulkObservable X (ℓ n) (r n) -
            bulkObservable X (ℓ n) (r n) * (chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)) =
        quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
          ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X) := by
  filter_upwards [hℓ.eventually (eventually_ge_atTop (R - 1)),
    hr.eventually (eventually_ge_atTop (R - 1))] with n hln hrn
  exact quasiLocalIntervalObservable_bulkObservable_commutator a h X hR hln hrn

/-- The literal finite-volume commutator energies converge in the quasi-local
algebra to their fixed local representative. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem tendsto_quasiLocalIntervalObservable_bulkObservable_commutator
    (a : ℤ) {R k : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    Tendsto (fun n ↦
      quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
        ((bulkObservable X (ℓ n) (r n))ᴴ *
          ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian * bulkObservable X (ℓ n) (r n) -
            bulkObservable X (ℓ n) (r n) * (chainTranslates R ((ℓ n + k) + r n) h).hamiltonian))) f
      (nhds (quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
        ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X))) :=
  tendsto_const_nhds.congr'
    (Filter.EventuallyEq.symm
      (eventually_quasiLocalIntervalObservable_bulkObservable_commutator_eq a h X hR hℓ hr))

/-- Evaluation of the literal commutator energy converges to evaluation of
its fixed local representative. Because the quasi-local observable is
eventually constant, continuity or positivity of the functional is not needed.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem tendsto_apply_quasiLocalIntervalObservable_bulkObservable_commutator
    (ω : QuasiLocalAlgebra α → ℂ) (a : ℤ) {R k : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hR : 0 < R)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    Tendsto (fun n ↦ ω
      (quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
        ((bulkObservable X (ℓ n) (r n))ᴴ *
          ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian * bulkObservable X (ℓ n) (r n) -
            bulkObservable X (ℓ n) (r n) * (chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f
      (nhds (ω (quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
        ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X)))) :=
  tendsto_const_nhds.congr'
    (Filter.EventuallyEq.fun_comp (Filter.EventuallyEq.symm
      (eventually_quasiLocalIntervalObservable_bulkObservable_commutator_eq a h X hR hℓ hr)) ω)

/-- The literal quasi-local product \(X^*[H_N,X]\) is the fixed local
commutator observable once the finite volume contains both interaction
margins. Source: Nachtergaele, arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem quasiLocalIntervalObservable_commutator_locality (a : ℤ) {R k ℓ r : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hR : 0 < R) (hℓ : R - 1 ≤ ℓ) (hr : R - 1 ≤ r) :
    star (quasiLocalIntervalObservable α a k X) *
        (quasiLocalIntervalObservable α (a - (ℓ : ℤ)) ((ℓ + k) + r)
            ((chainTranslates R ((ℓ + k) + r) h).hamiltonian) *
          quasiLocalIntervalObservable α a k X -
          quasiLocalIntervalObservable α a k X *
            quasiLocalIntervalObservable α (a - (ℓ : ℤ)) ((ℓ + k) + r)
              ((chainTranslates R ((ℓ + k) + r) h).hamiltonian)) =
      quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
        ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X) := by
  simpa only [← Matrix.star_eq_conjTranspose, map_mul, map_sub, map_star,
    quasiLocalIntervalObservable_bulkObservable] using
      quasiLocalIntervalObservable_bulkObservable_commutator a h X hR hℓ hr

/-- Evaluation of the literal finite-volume quasi-local commutator energy
converges to evaluation of the fixed local commutator observable. This holds
for every functional, since the energy observable is eventually constant.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 2649--2675. -/
theorem tendsto_apply_quasiLocalIntervalObservable_commutator
    (ω : QuasiLocalAlgebra α → ℂ) (a : ℤ) {R k : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hR : 0 < R)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    Tendsto (fun n ↦ ω (star (quasiLocalIntervalObservable α a k X) *
      (quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
          ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian) *
        quasiLocalIntervalObservable α a k X -
        quasiLocalIntervalObservable α a k X *
          quasiLocalIntervalObservable α (a - (ℓ n : ℤ)) ((ℓ n + k) + r n)
            ((chainTranslates R ((ℓ n + k) + r n) h).hamiltonian)))) f
      (nhds (ω (quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
        ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X)))) := by
  simpa only [← Matrix.star_eq_conjTranspose, map_mul, map_sub, map_star,
    quasiLocalIntervalObservable_bulkObservable] using
      tendsto_apply_quasiLocalIntervalObservable_bulkObservable_commutator ω a h X hR hℓ hr

end SpinChain

end
