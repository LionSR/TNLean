/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeBulk
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Tactic.Linarith

/-!
# Powers and signs of charged vertex products

The left and right powers of the charged primary product determine the two
quadratic forms. Any two integral bilinear choices for the standard sign with
the same diagonal differ by a field rephasing. The marked bulk and the flux
minima therefore classify these product data at every level at least three.

This is the algebraic part of the local product test for TNLean #11725.
It concerns the two powers and the sign, not operator-valued distributions
or convergence of lattice correlations.
-/

@[expose] public section

namespace ChargeSpectrum

open LinearMap (BilinMap)

variable {L M : Type*} [AddCommGroup L] [AddCommGroup M]

private theorem triangular [Module.Free ℤ L] (d : BilinMap ℤ L ℤ) (hd : ∀ x, d x x = 0) :
    ∃ a : BilinMap ℤ L ℤ, d = a - a.flip := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := ℤ) (M := L)
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have halt (x y : L) : d x y = -d y x := by
    have h := hd (x + y)
    rw [map_add d, LinearMap.add_apply, map_add, map_add, hd, hd, zero_add, add_zero] at h
    exact add_eq_zero_iff_eq_neg.mp h
  let a : BilinMap ℤ L ℤ := b.constr (S := ℤ) fun i ↦
    b.constr (S := ℤ) fun j ↦ if i < j then d (b i) (b j) else 0
  refine ⟨a, b.ext fun i ↦ b.ext fun j ↦ ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [a, h, not_lt_of_ge h.le]
  · simp [a, hd]
  · simp [a, h, not_lt_of_ge h.le, halt (b i) (b j)]

/-- If two bilinear signs agree on the diagonal, rephase the field of charge `x`
by `(-1)^(q x)` for one integral quadratic map `q`. -/
theorem exists_rephasing [Module.Free ℤ L] (c d : BilinMap ℤ L ℤ)
    (h : ∀ x, c x x = d x x) :
    ∃ q : QuadraticMap ℤ L ℤ, ∀ x y, (c x y : ZMod 2) = (d x y + q.polarBilin x y : ℤ) := by
  obtain ⟨a, ha⟩ := triangular (c - d) (fun x ↦ sub_eq_zero.mpr (h x))
  refine ⟨a.toQuadraticMap, fun x y ↦ ?_⟩
  have he : c x y - d x y = a x y - a y x :=
    LinearMap.congr_fun (LinearMap.congr_fun ha x) y
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr
  rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap]
  exact ⟨a y x, by simp; omega⟩

/-- Powers of the holomorphic and antiholomorphic separations in a product. -/
noncomputable def vertexPowers (Q : QuadraticMap ℤ L ℝ) (s : QuadraticMap ℤ L ℤ) (x y : L) :
    ℝ × ℝ :=
  ((Q.polarBilin x y + 2 * s.polarBilin x y) / 4,
    (Q.polarBilin x y - 2 * s.polarBilin x y) / 4)

/-- An identification of the powers and signs of the charged primary products,
allowing a single quadratic rephasing for all fields. -/
def PreservesVertexProducts (Q : QuadraticMap ℤ L ℝ) (R : QuadraticMap ℤ M ℝ)
    (c : BilinMap ℤ L ℤ) (d : BilinMap ℤ M ℤ) (e : L ≃+ M) : Prop :=
  ∃ q : QuadraticMap ℤ L ℤ, ∀ x y,
    vertexPowers Q c.toQuadraticMap x y = vertexPowers R d.toQuadraticMap (e x) (e y) ∧
    (c x y : ZMod 2) = (d (e x) (e y) + q.polarBilin x y : ℤ)

/-- Only the energy and diagonal spin constrain a matching of all vertex products. -/
theorem preservesVertexProducts_iff [Module.Free ℤ L] (Q : QuadraticMap ℤ L ℝ)
    (R : QuadraticMap ℤ M ℝ) (c : BilinMap ℤ L ℤ) (d : BilinMap ℤ M ℤ) (e : L ≃+ M) :
    PreservesVertexProducts Q R c d e ↔
      ∀ x, Q x = R (e x) ∧ c.toQuadraticMap x = d.toQuadraticMap (e x) := by
  constructor
  · rintro ⟨_, h⟩ x
    have he := (h x x).1
    simp only [vertexPowers, Prod.mk.injEq, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_self, two_nsmul, Int.cast_add] at he
    refine ⟨by linarith [he.1, he.2], ?_⟩
    apply Int.cast_injective (α := ℝ)
    linarith [he.1, he.2]
  · intro h
    obtain ⟨q, hq⟩ := exists_rephasing c (d.compl₁₂ e.toIntLinearEquiv.toLinearMap
      e.toIntLinearEquiv.toLinearMap) fun x ↦ (h x).2
    refine ⟨q, fun x y ↦ ⟨?_, hq x y⟩⟩
    simp only [vertexPowers, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      fun x ↦ (h x).1, fun x ↦ (h x).2, map_add]

/-- A flux matching preserves the measured minima and admits a marked bulk
isometry iff it lifts to a unique charge map preserving the vertex product data.
Uniqueness is only about the charge map. -/
theorem IsLevelSpectrum.bulk_iff_vertexProducts [Module.Free ℤ L] [Module.Free ℤ M]
    {n : ℕ} {Q : QuadraticMap ℤ L ℝ} {R : QuadraticMap ℤ M ℝ}
    {f : Residues n L → ℝ} {g : Residues n M → ℝ}
    (h : IsLevelSpectrum n Q (residue n) f) (k : IsLevelSpectrum n R (residue n) g)
    (c : BilinMap ℤ L ℤ) (d : BilinMap ℤ M ℤ)
    [c.toQuadraticMap.polarBilin.IsPerfPair] [d.toQuadraticMap.polarBilin.IsPerfPair]
    (hs : IsSelfDual Q c.toQuadraticMap) (ht : IsSelfDual R d.toQuadraticMap)
    (α : Residues n L ≃+ Residues n M) :
    ((∀ a, f a = g (α a)) ∧ ∃ β, IsBulkLift c.toQuadraticMap d.toQuadraticMap α β) ↔
      ∃! e : L ≃+ M, (∀ x, α (residue n x) = residue n (e x)) ∧
        PreservesVertexProducts Q R c d e := by
  rw [h.bulk_classification k hs ht α]
  simp only [preservesVertexProducts_iff, forall_and]

end ChargeSpectrum
