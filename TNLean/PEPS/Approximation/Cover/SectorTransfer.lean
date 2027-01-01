/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.StripTransition

/-!
# Transferring a putative extra sector to a gapped square

The cut rectangle has generator A. A vector w orthogonal to the
reference p is approximately fixed by A. On a second geometry with
gapped generator G, a contraction away from J produces the right
vector of a split evolution. The ground line on the physical square,
with all spectators retained, agrees with p on J.

The estimate bounds the overlap of that split evolution. In particular,
a fixed positive overlap excludes such a w as the errors vanish. The
proof uses a gap for G only.
-/

@[expose] public section

open ManyBody Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {J : Finset V}
    {Q R p w : EuclideanSpace ℂ (Config X)}
    {A C G P : Matrix (Config X) (Config X) ℂ} {μ α d δ η T : ℝ} {s : ℝ≥0}

/-- Every operator on the physical strip compresses approximately to
its scalar expectation on the reference state. -/
def RepresentsOn (J : Finset V) (P : Matrix (Config X) (Config X) ℂ)
    (p : EuclideanSpace ℂ (Config X)) (μ : ℝ) : Prop :=
  ∀ Z ∈ supportedOperators X J, ‖Z‖ ≤ 1 →
    ‖P * Z * P - amplitude p p Z • P‖ ≤ μ

theorem RepresentsOn.agreesOn (h : RepresentsOn J P p μ)
    (hP : IsStarProjection P) (hQ : ‖Q‖ ≤ 1) :
    let ξ := toEuclideanLin P Q
    AgreesOn J ((‖ξ‖ : ℂ) • p) ξ μ := by
  intro ξ Z hZ hn
  have hs : Pᴴ = P := hP.isSelfAdjoint
  have he : amplitude Q Q P = (‖ξ‖ : ℂ) ^ 2 := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ξ]
    unfold ξ
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hs,
      ← toEuclideanLin_mul_apply, hP.isIdempotentElem.eq, amplitude_apply]
  have h₁ : amplitude Q Q (P * Z * P) = amplitude ξ ξ Z := by
    rw [amplitude_apply, Matrix.mul_assoc, toEuclideanLin_mul_apply,
      ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hs,
      toEuclideanLin_mul_apply]
    rfl
  have h₂ : amplitude Q Q (amplitude p p Z • P) =
      amplitude ((‖ξ‖ : ℂ) • p) ((‖ξ‖ : ℂ) • p) Z := by
    rw [map_smul, smul_eq_mul, he, amplitude_apply, amplitude_apply, map_smul,
      inner_smul_left, inner_smul_right, conj_ofReal]
    ring
  have hb := (norm_amplitude_le hQ hQ _).trans (h Z hZ hn)
  rwa [map_sub, h₁, h₂, norm_sub_rev] at hb

/-- A local filter test. The scalar can depend on O. -/
def FilterTest (A : Matrix (Config X) (Config X) ℂ) (J : Finset V)
    (p : EuclideanSpace ℂ (Config X)) (s : ℝ≥0) (α : ℝ) : Prop :=
  ∀ O ∈ supportedOperators X Jᶜ, ‖O‖ ≤ 1 →
    ∃ x : ℂ, ‖toEuclideanLin (window A s * O) p - x • p‖ ≤ α

/-- A finite-size obstruction. The overlap of the lifted pair cannot
exceed the displayed errors, independently of multiplicity on the
spectators and of any spectral separation for A. -/
theorem sector_transfer (hG : G.IsHermitian) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ spectrum ℝ G, x = 0 ∨ d ≤ x)
    (hQ : ‖Q‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hp : ‖p‖ ≤ 1) (ho : ⟪w, p⟫_ℂ = 0)
    (hc : C ∈ supportedOperators X Jᶜ) (hn : ‖C‖ ≤ 1)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hflow : SplitEvolution G Q (toEuclideanLin C w) T δ)
    (hstrip : RepresentsOn J (1 - spectralProjectionGE G d) p μ)
    (hA : A.IsHermitian) (htest : FilterTest A J p s α)
    (hinv : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (hermitianUnitaryPath A t) w - w‖ ≤ η) :
    ‖amplitude Q w C‖ ≤ α + Real.sqrt μ + η + δ + response s d +
      4 * Real.exp (-T ^ 2 / (2 * (s : ℝ))) := by
  let P := 1 - spectralProjectionGE G d
  have hP : IsStarProjection P := (hG.isStarProjection_spectralProjectionGE d).one_sub
  have hξ := (norm_toEuclideanLin_apply_le_of_norm_le_one hP.norm_le Q).trans hQ
  have hb := (hstrip.agreesOn hP hQ).lift_bound hξ hw hc hn
    (b := α + η + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * 2)
    (fun O hO hnorm ↦ by
      obtain ⟨x, hx⟩ := htest O hO hnorm
      exact small_transition hA hp hw ho hnorm hT hη hinv hx)
  have hR := (norm_toEuclideanLin_apply_le_of_norm_le_one hn w).trans hw
  have he := hflow.ground_detected hG hQ hR hT hδ s hd hgap
  have h₁ : amplitude Q (toEuclideanLin C w) P = amplitude (toEuclideanLin P Q) w C := by
    rw [amplitude_apply, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, show Pᴴ = P from hP.isSelfAdjoint]
    rfl
  rw [h₁] at he
  change ‖amplitude Q w C‖ ≤ _ at he
  linarith

end TNLean.PEPS.TorusCover
