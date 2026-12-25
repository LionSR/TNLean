/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import TNLean.MPS.Symmetry.OnSite.IntegerFilling

/-!
# A projective symmetry of a unique matrix product ground state is linear

Let `U` be a projective representation on one site with factor system `ω`, and let the periodic
vectors of a tensor be eigenvectors of `U g ^ {⊗ N}` with eigenvalue `c N g`. Comparing two group
elements on a nonzero vector gives `c N g * c N h = ω(g, h) ^ N * c N (g h)`. If the vectors on `N`
and on `N + 1` sites are nonzero, the quotient of the two equations shows that `ω` is the
coboundary of `c (N + 1) / c N`. A normal tensor has nonzero vectors on all long rings. The vectors
of a state that is broken into dimers vanish on odd rings, where only `ω ^ 2` is trivial.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1941–1952 and 2600–2612.
-/

public section

open Matrix MPTensor

/-- The power of the factor system by the dimension is the coboundary of the determinant, so the
`D`-th tensor power of the representation is linear up to scalars
(`TNLean.projectiveTensorPower`). Source: arXiv:1010.3732, lines 1953–1956. -/
theorem TNLean.factorSystem_pow_mul_det {G : Type} [Group G] {D : ℕ} {ω : ScalarCocycle G}
    (V : ProjectiveRepresentation (D := D) ω) (g h : G) :
    ω (g, h) ^ D * GeneralLinearGroup.det (V.X (g * h)) =
      GeneralLinearGroup.det (V.X g) * GeneralLinearGroup.det (V.X h) := by
  ext
  have := congrArg Matrix.det (V.map_mul g h)
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at this
  simpa using this.symm

namespace MPSTensor

variable {G : Type} [Group G] {d D : ℕ} {ω : ScalarCocycle G}

/-- The eigenvalues of a projective on-site symmetry on a nonzero periodic vector of `N` sites are
nonzero and trivialize the power `N` of the factor system. -/
private theorem exists_eigenvalue_mul {A : MPSTensor d D} (U : ProjectiveRepresentation (D := d) ω)
    {N : ℕ} (hA : (mpv A : (Fin N → Fin d) → ℂ) ≠ 0)
    (hU : ∀ g, ∃ c : ℂ, ∀ s : Fin N → Fin d,
      mpv (rotatePhysical (U.X g : Matrix (Fin d) (Fin d) ℂ) A) s = c * mpv A s) :
    ∃ c : G → ℂˣ, ∀ g h, c g * c h = ω (g, h) ^ N * c (g * h) := by
  let K (g : G) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    piKronecker fun _ ↦ (U.X g : Matrix (Fin d) (Fin d) ℂ)
  choose c hc using hU
  have hK (g : G) : K g *ᵥ mpv A = c g • mpv A :=
    (mpv_rotatePhysical_eq_toLin' _ A N).symm.trans (funext (hc g))
  have hKmul (g h : G) : K g * K h = (ω (g, h) : ℂ) ^ N • K (g * h) := by
    simp only [K, piKronecker_mul, U.map_mul, piKronecker_smul, Fintype.card_fin]
  have hmul (g h : G) : c g * c h = (ω (g, h) : ℂ) ^ N * c (g * h) := by
    refine smul_left_injective ℂ hA ?_
    have := congrArg (· *ᵥ (mpv A : (Fin N → Fin d) → ℂ)) (hKmul g h)
    simpa only [← mulVec_mulVec, hK, mulVec_smul, smul_mulVec, smul_smul, mul_comm (c h)] using this
  have hne (g : G) : c g ≠ 0 := fun h0 ↦ hA <| by
    have hinv : (piKronecker fun _ : Fin N ↦ (((U.X g)⁻¹ : GL (Fin d) ℂ).val)) * K g = 1 := by
      simp only [K, piKronecker_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        piKronecker_one]
    rw [← one_mulVec (mpv A : (Fin N → Fin d) → ℂ), ← hinv, ← mulVec_mulVec, hK, h0, zero_smul,
      mulVec_zero]
  exact ⟨fun g ↦ Units.mk0 (c g) (hne g), fun g h ↦ Units.ext (by simpa using hmul g h)⟩

/-- **A projective symmetry is linear if two consecutive rings carry nonzero vectors.** Suppose that
the periodic vectors of a tensor on `N` and on `N + 1` sites are nonzero and invariant up to scalars
under a projective representation of the sites. Then the factor system is a coboundary. Source:
arXiv:1010.3732, lines 1941–1952 and 2600–2612. -/
theorem factorSystem_eq_coboundary_of_consecutive {A : MPSTensor d D}
    (U : ProjectiveRepresentation (D := d) ω) {N : ℕ}
    (hN : (mpv A : (Fin N → Fin d) → ℂ) ≠ 0) (hN' : (mpv A : (Fin (N + 1) → Fin d) → ℂ) ≠ 0)
    (hU : ∀ (g : G) (M : ℕ), ∃ c : ℂ, ∀ s : Fin M → Fin d,
      mpv (rotatePhysical (U.X g : Matrix (Fin d) (Fin d) ℂ) A) s = c * mpv A s) :
    ∃ b : G → ℂˣ, ∀ g h, ω (g, h) = b g * b h / b (g * h) := by
  obtain ⟨c, hc⟩ := exists_eigenvalue_mul U hN fun g ↦ hU g N
  obtain ⟨c', hc'⟩ := exists_eigenvalue_mul U hN' fun g ↦ hU g (N + 1)
  refine ⟨fun g ↦ c' g / c g, fun g h ↦ ?_⟩
  rw [div_mul_div_comm, hc, hc', div_div_div_eq, eq_div_iff_mul_eq', pow_succ]
  ac_rfl

/-- **Symmetries of an injective matrix product state are linear.** If the periodic vectors of a
normal tensor are invariant up to scalars under a projective representation of the sites, then the
factor system is a coboundary: after multiplication by scalars, the symmetry is a linear
representation. Source: arXiv:1010.3732, lines 1941–1943 and 2600–2612. -/
theorem factorSystem_eq_coboundary_of_isNormal [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (U : ProjectiveRepresentation (D := d) ω)
    (hU : ∀ (g : G) (M : ℕ), ∃ c : ℂ, ∀ s : Fin M → Fin d,
      mpv (rotatePhysical (U.X g : Matrix (Fin d) (Fin d) ℂ) A) s = c * mpv A s) :
    ∃ b : G → ℂˣ, ∀ g h, ω (g, h) = b g * b h / b (g * h) := by
  obtain ⟨N₀, h⟩ := exists_mpv_ne_zero_of_isNormal hA
  have hne {N : ℕ} (hN : N > N₀) : (mpv A : (Fin N → Fin d) → ℂ) ≠ 0 := fun h0 ↦ by
    obtain ⟨w, hw⟩ := h N hN
    exact hw (congrFun h0 w)
  exact factorSystem_eq_coboundary_of_consecutive U (hne N₀.lt_succ_self)
    (hne (N₀.lt_succ_self.trans (Nat.lt_succ_self _))) hU

end MPSTensor
