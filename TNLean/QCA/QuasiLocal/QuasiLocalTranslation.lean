/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.LocalAlgebra
import TNLean.QCA.QuasiLocal.AlgebraicTranslation
import TNLean.QCA.QuasiLocal.QuasiLocal

/-!
# Translations of quasi-local observables

Extends lattice translations on an additive abelian lattice `V` (`[AddCommGroup V]`) continuously
to `SpinSystem.QuasiLocalAlgebra (fun _ : V ↦ α)`, and specializes the interface to `V = ℤ` in
`namespace SpinChain`.

## Main definitions

* `SpinSystem.quasiLocalTranslation` — quasi-local translation on an additive lattice `V`.
* `SpinChain.quasiLocalTranslation` — the `V = ℤ` specialization.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, Appendix, lines 2292--2306.
* Schumacher--Werner, quant-ph/0405174, Definition 1, lines 287--293.
-/

section QuasiLocalTranslation

open scoped ComplexOrder

namespace SpinSystem

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

section LatticeTranslation

variable (V α : Type*) [AddCommGroup V] [DecidableEq V] [Fintype α] [DecidableEq α] [Nonempty α]

/-- Lattice translation `τ_a` as a star-algebra automorphism of
`QuasiLocalAlgebra (fun _ : V ↦ α)`. Sources: arXiv:1703.09188, lines 2292--2306;
SW lines 287--293. -/
noncomputable def quasiLocalTranslation (a : V) :
    QuasiLocalAlgebra (fun _ : V ↦ α) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (fun _ : V ↦ α) :=
  UniformSpace.Completion.mapStarAlgEquiv
    (algebraicLocalTranslation V α a)
    (algebraicLocalTranslation_isometry V α a).continuous
    (by
      rw [algebraicLocalTranslation_symm]
      exact (algebraicLocalTranslation_isometry V α (-a)).continuous)

lemma quasiLocalTranslation_apply (a : V) (A : QuasiLocalAlgebra (fun _ : V ↦ α)) :
    quasiLocalTranslation V α a A =
      UniformSpace.Completion.map (algebraicLocalTranslation V α a) A :=
  rfl

@[simp]
lemma quasiLocalTranslation_algebraicToQuasiLocal (a : V)
    (A : AlgebraicLocalAlgebra (fun _ : V ↦ α)) :
    quasiLocalTranslation V α a (algebraicToQuasiLocal (fun _ : V ↦ α) A) =
      algebraicToQuasiLocal (fun _ : V ↦ α) (algebraicLocalTranslation V α a A) :=
  UniformSpace.Completion.mapStarAlgEquiv_coe _ _ _ A

lemma quasiLocalTranslation_quasiLocalObservable (a : V) (Λ : Finset V)
    (A : LocalAlgebra (fun _ : V ↦ α) Λ) :
    quasiLocalTranslation V α a (quasiLocalObservable (fun _ : V ↦ α) Λ A) =
      quasiLocalObservable (fun _ : V ↦ α) (translateRegion a Λ) (localTranslation α a Λ A) := by
  rw [quasiLocalObservable, quasiLocalObservable, StarAlgHom.comp_apply,
    StarAlgHom.comp_apply, quasiLocalTranslation_algebraicToQuasiLocal,
    algebraicLocalTranslation_localObservable]

@[simp]
lemma quasiLocalTranslation_zero :
    quasiLocalTranslation V α 0 =
      StarAlgEquiv.refl ℂ (QuasiLocalAlgebra (fun _ : V ↦ α)) := by
  apply DFunLike.coe_injective
  refine UniformSpace.Completion.ext
    (StarAlgEquiv.isometry _).continuous (StarAlgEquiv.isometry _).continuous ?_
  intro A
  change quasiLocalTranslation V α 0 (algebraicToQuasiLocal (fun _ : V ↦ α) A) =
    algebraicToQuasiLocal (fun _ : V ↦ α) A
  rw [quasiLocalTranslation_algebraicToQuasiLocal, algebraicLocalTranslation_zero]
  rfl

lemma quasiLocalTranslation_add (a b : V) :
    (quasiLocalTranslation V α a).trans (quasiLocalTranslation V α b) =
      quasiLocalTranslation V α (a + b) := by
  apply DFunLike.coe_injective
  refine UniformSpace.Completion.ext
    (StarAlgEquiv.isometry _).continuous (StarAlgEquiv.isometry _).continuous ?_
  intro A
  change quasiLocalTranslation V α b
      (quasiLocalTranslation V α a (algebraicToQuasiLocal (fun _ : V ↦ α) A)) =
    quasiLocalTranslation V α (a + b) (algebraicToQuasiLocal (fun _ : V ↦ α) A)
  simp only [quasiLocalTranslation_algebraicToQuasiLocal]
  rw [← StarAlgEquiv.trans_apply, algebraicLocalTranslation_add]

@[simp]
lemma quasiLocalTranslation_symm (a : V) :
    (quasiLocalTranslation V α a).symm = quasiLocalTranslation V α (-a) := by
  apply StarAlgEquiv.ext
  intro A
  apply (quasiLocalTranslation V α a).symm_apply_eq.mpr
  rw [← StarAlgEquiv.trans_apply, quasiLocalTranslation_add, neg_add_cancel,
    quasiLocalTranslation_zero]
  rfl

@[simp]
lemma quasiLocalTranslation_mul (a b : V) :
    quasiLocalTranslation V α a * quasiLocalTranslation V α b =
      quasiLocalTranslation V α (b + a) := by
  simpa only [StarAlgEquiv.aut_mul] using quasiLocalTranslation_add V α b a

@[simp]
lemma quasiLocalTranslation_inv (a : V) :
    (quasiLocalTranslation V α a)⁻¹ = quasiLocalTranslation V α (-a) := by
  rw [StarAlgEquiv.aut_inv, quasiLocalTranslation_symm]

lemma quasiLocalTranslation_one :
    (1 : QuasiLocalAlgebra (fun _ : V ↦ α) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (fun _ : V ↦ α)) =
      quasiLocalTranslation V α 0 := by
  rw [StarAlgEquiv.aut_one, quasiLocalTranslation_zero]

@[simp]
lemma norm_quasiLocalTranslation (a : V) (A : QuasiLocalAlgebra (fun _ : V ↦ α)) :
    ‖quasiLocalTranslation V α a A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (quasiLocalTranslation V α a) A

lemma quasiLocalTranslation_isometry (a : V) :
    Isometry (quasiLocalTranslation V α a) :=
  StarAlgEquiv.isometry (quasiLocalTranslation V α a)

end LatticeTranslation

end SpinSystem

namespace SpinChain

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

noncomputable abbrev quasiLocalTranslation (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (a : ℤ) : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α :=
  SpinSystem.quasiLocalTranslation ℤ α a

lemma quasiLocalTranslation_apply (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ)
    (A : QuasiLocalAlgebra α) :
    quasiLocalTranslation α a A =
      UniformSpace.Completion.map (algebraicLocalTranslation α a) A :=
  rfl

@[simp]
lemma quasiLocalTranslation_algebraicToQuasiLocal (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (a : ℤ) (A : AlgebraicLocalAlgebra α) :
    quasiLocalTranslation α a (algebraicToQuasiLocal α A) =
      algebraicToQuasiLocal α (algebraicLocalTranslation α a A) :=
  SpinSystem.quasiLocalTranslation_algebraicToQuasiLocal ℤ α a A

lemma quasiLocalTranslation_quasiLocalObservable (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (a : ℤ) (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    quasiLocalTranslation α a (quasiLocalObservable α Λ A) =
      quasiLocalObservable α (translateRegion a Λ) (localTranslation α a Λ A) :=
  SpinSystem.quasiLocalTranslation_quasiLocalObservable ℤ α a Λ A

@[simp]
lemma quasiLocalTranslation_zero (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    quasiLocalTranslation α 0 = StarAlgEquiv.refl ℂ (QuasiLocalAlgebra α) :=
  SpinSystem.quasiLocalTranslation_zero ℤ α

lemma quasiLocalTranslation_add (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a b : ℤ) :
    (quasiLocalTranslation α a).trans (quasiLocalTranslation α b) =
      quasiLocalTranslation α (a + b) :=
  SpinSystem.quasiLocalTranslation_add ℤ α a b

@[simp]
lemma quasiLocalTranslation_symm (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ) :
    (quasiLocalTranslation α a).symm = quasiLocalTranslation α (-a) :=
  SpinSystem.quasiLocalTranslation_symm ℤ α a

@[simp]
lemma quasiLocalTranslation_mul (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a b : ℤ) :
    quasiLocalTranslation α a * quasiLocalTranslation α b =
      quasiLocalTranslation α (b + a) :=
  SpinSystem.quasiLocalTranslation_mul ℤ α a b

@[simp]
lemma quasiLocalTranslation_inv (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ) :
    (quasiLocalTranslation α a)⁻¹ = quasiLocalTranslation α (-a) :=
  SpinSystem.quasiLocalTranslation_inv ℤ α a

lemma quasiLocalTranslation_one (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    (1 : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) = quasiLocalTranslation α 0 :=
  SpinSystem.quasiLocalTranslation_one ℤ α

@[simp]
lemma norm_quasiLocalTranslation (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (a : ℤ)
    (A : QuasiLocalAlgebra α) :
    ‖quasiLocalTranslation α a A‖ = ‖A‖ :=
  SpinSystem.norm_quasiLocalTranslation ℤ α a A

lemma quasiLocalTranslation_isometry (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (a : ℤ) :
    Isometry (quasiLocalTranslation α a) :=
  SpinSystem.quasiLocalTranslation_isometry ℤ α a

end SpinChain

end QuasiLocalTranslation

section ConsecutivePairObservables

/-!
## Translation in ordered physical pair coordinates

Source: Schumacher--Werner, bruleU/bruleV and translation compatibility, quant-ph/0405174,
lines 980--1001 and 1033--1041; CPSV17, Appendix, arXiv:1703.09188, lines 2292--2306.
-/

namespace SpinChain

/-- Actual translation preserves the ordered physical matrix of a consecutive pair, including at
negative anchors. Source: Schumacher--Werner, translation compatibility, lines 1033--1041. -/
theorem quasiLocalTranslation_consecutivePair (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] (t a : ℤ) (A : Matrix (α × α) (α × α) ℂ) :
    quasiLocalTranslation α t
        (matrixToQuasiLocalObservable α ({a, a + 1} : Finset ℤ)
          (Matrix.reindex (consecutivePairConfigEquiv α a)
            (consecutivePairConfigEquiv α a) A)) =
      matrixToQuasiLocalObservable α ({a + t, a + t + 1} : Finset ℤ)
        (Matrix.reindex (consecutivePairConfigEquiv α (a + t))
          (consecutivePairConfigEquiv α (a + t)) A) := by
  classical
  have hregion : translateRegion t ({a, a + 1} : Finset ℤ) =
      ({a + t, a + t + 1} : Finset ℤ) := by
    ext z
    simp only [mem_translateRegion, Finset.mem_insert, Finset.mem_singleton]
    omega
  change quasiLocalTranslation α t (quasiLocalObservable α {a, a + 1}
      (CStarMatrix.ofMatrix _)) =
    quasiLocalObservable α {a + t, a + t + 1} (CStarMatrix.ofMatrix _)
  rw [quasiLocalTranslation_quasiLocalObservable,
    ← quasiLocalObservable_localInclusion α hregion.le]
  apply congrArg (quasiLocalObservable α ({a + t, a + t + 1} : Finset ℤ))
  apply CStarMatrix.ext
  intro x y
  have hcomp : (Config.splitEquiv hregion.le x).2 =
      (Config.splitEquiv hregion.le y).2 := by
    funext z
    exact False.elim ((Finset.mem_sdiff.mp z.property).2
      (hregion.ge (Finset.mem_sdiff.mp z.property).1))
  rw [localInclusion_apply, ite_eq_left hcomp, mul_one, localTranslation_apply]
  change A ((consecutivePairConfigEquiv α a).symm
      ((Config.translation α t _).symm (Config.restrict hregion.le x)))
    ((consecutivePairConfigEquiv α a).symm
      ((Config.translation α t _).symm (Config.restrict hregion.le y))) =
    A ((consecutivePairConfigEquiv α (a + t)).symm x)
      ((consecutivePairConfigEquiv α (a + t)).symm y)
  have hcoords (z : Config α ({a + t, a + t + 1} : Finset ℤ)) :
      (consecutivePairConfigEquiv α a).symm
        ((Config.translation α t _).symm (Config.restrict hregion.le z)) =
          (consecutivePairConfigEquiv α (a + t)).symm z := by
    apply Prod.ext
    · change z _ = z _
      congr 1
    · change z _ = z _
      congr 1
      apply Subtype.ext
      simp only [siteTranslation_apply_val]
      omega
  rw [hcoords, hcoords]

end SpinChain

end ConsecutivePairObservables
