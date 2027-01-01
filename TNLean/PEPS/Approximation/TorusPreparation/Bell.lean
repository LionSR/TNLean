/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Testing
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Using one half of a maximally entangled pair

Suppose a matrix on the physical sites of a gap acts as its
transpose on an untouched copy. An exterior test leaves the
resulting linear functional tracial on the gap. The other end
of the pair must be outside the test as well.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : ℕ} {A B S T C : Finset V} {x : EuclideanSpace ℂ (W → Fin q)} {f g : V ↪ W}

/-- The transpose relation on two labelled copies of a region. -/
def BellOn (f g : V ↪ W) (B : Finset V) (x : EuclideanSpace ℂ (W → Fin q)) : Prop :=
  ∀ M : Matrix (RegionConfig (Qudits V q) B) (RegionConfig (Qudits V q) B) ℂ,
    toEuclideanLin (placeAlong (X := Qudits W q) f (place B M)) x =
      toEuclideanLin (placeAlong (X := Qudits W q) g (place B Mᵀ)) x

private theorem cycle {α : Type} [Fintype α] [DecidableEq α]
    {M N L : Matrix α α ℂ} {z : EuclideanSpace ℂ α}
    (h : toEuclideanLin M z = toEuclideanLin N z)
    (ha : toEuclideanLin Mᴴ z = toEuclideanLin Nᴴ z) (hc : Commute N L) :
    ⟪z, toEuclideanLin (M * L) z⟫_ℂ = ⟪z, toEuclideanLin (L * M) z⟫_ℂ := by
  rw [toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ha, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, ← toEuclideanLin_mul_apply, hc.eq,
    toEuclideanLin_mul_apply, ← h, toEuclideanLin_mul_apply]

variable {O : Matrix (W → Fin q) (W → Fin q) ℂ} {D : Finset W}

theorem BellOn.trace (hp : BellOn f g B x) (hfg : Disjoint (B.map f) (B.map g))
    (ho : O ∈ supportedOperators (Qudits W q) D) (hf : Disjoint (B.map f) D)
    (hg : Disjoint (B.map g) D)
    (M : Matrix (RegionConfig (Qudits V q) B) (RegionConfig (Qudits V q) B) ℂ) :
    Fintype.card (RegionConfig (Qudits V q) B) *
        ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place B M) * O) x⟫_ℂ =
      M.trace * ⟪x, toEuclideanLin O x⟫_ℂ := by
  let φ : Matrix (RegionConfig (Qudits V q) B) (RegionConfig (Qudits V q) B) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ ⟪x, toEuclideanLin (placeAlong (X := Qudits W q) f (place B A) * O) x⟫_ℂ
      map_add' := by
        intro A N
        rw [place_add, placeAlong_add, add_mul, map_add, LinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro z A
        rw [place_smul, placeAlong_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
          inner_smul_right]
        rfl }
  have ht (A N) : φ (A * N) = φ (N * A) := by
    have hA := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
      (place_mem_supportedOperators A)
    have hN := placeAlong_mem_supportedOperators_map (X := Qudits W q) f
      (place_mem_supportedOperators N)
    have hT := placeAlong_mem_supportedOperators_map (X := Qudits W q) g
      (place_mem_supportedOperators Aᵀ)
    have ha := hp Aᴴ
    rw [place_conjTranspose, placeAlong_conjTranspose,
      show Aᴴᵀ = Aᵀᴴ by ext; rfl, place_conjTranspose, placeAlong_conjTranspose] at ha
    have h := cycle (hp A) ha
      ((commute_of_mem_supportedOperators_of_disjoint hT hN hfg.symm).mul_right
        (commute_of_mem_supportedOperators_of_disjoint hT ho hg))
    dsimp [φ]
    rw [place_mul, place_mul, placeAlong_mul, placeAlong_mul, Matrix.mul_assoc, h,
      Matrix.mul_assoc, ← (commute_of_mem_supportedOperators_of_disjoint hA ho hf).eq,
      ← Matrix.mul_assoc]
  have he := tracial φ ht M
  dsimp [φ] at he
  rwa [place_one, placeAlong_one, one_mul] at he

end TNLean.PEPS.TorusPreparation
