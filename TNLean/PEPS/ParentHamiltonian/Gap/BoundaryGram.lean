/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFactorization
public import QICLean.ManyBody.Sites.Placement.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith

/-!
# Relative products of supported operators on a virtual boundary

Write `G = Dᴴ D` for the Gram matrix of the open tensor of the middle region.
A product `A B` of operators supported off the right and left interfaces,
respectively, suffices if `‖D⁻ᴴ A B D⁻¹ - I‖ ≤ ε`. This is the middle inequality
of Kastoryano, Lucia and Pérez-García, arXiv:1709.07691, equation (15), up to
taking the adjoint to reverse the order. The two factors can be non-Hermitian.
We allow an arbitrary factor `D` with a left inverse.

For a single Hamiltonian `H` on `L E R`, let `A,B,C` be its restrictions to
`L E`, `E R` and `E`. The candidate for `exp (2H)` is
`exp (2A) exp (-2C) exp (2B)`. We compare the relative exponentials for
removing the couplings across each interface, with and without the opposite
end. Truncation to disjoint neighborhoods gives two commuting operators.
No comparison of boundary Hamiltonians of different PEPS regions is involved.

The estimates here separate the noncommutative algebra from the input about
imaginary-time locality. Compare Pérez-García and Pérez-Hernández,
arXiv:2004.10516, Theorems 5.5 and 5.7.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.Overlap

variable {I L E R H : Type*} {X : I → Type*}

/-- Coordinates on a virtual boundary. Fixing a leg fixes exactly the labels
on the corresponding interface. Varying it changes no other site. -/
structure Boundary (X : I → Type*) (L E R : Type*) where
  /-- Sites in the left interface. -/
  left : Finset I
  /-- Sites in the right interface. -/
  right : Finset I
  /-- The interfaces are disjoint. -/
  disjoint : Disjoint left right
  /-- Assemble a virtual configuration. -/
  pack : L × E × R ≃ Config X
  /-- The left label records exactly the left interface. -/
  left_iff : ∀ x y, (∀ i ∈ left, pack x i = pack y i) ↔ x.1 = y.1
  /-- The right label records exactly the right interface. -/
  right_iff : ∀ x y, (∀ i ∈ right, pack x i = pack y i) ↔ x.2.2 = y.2.2
  /-- Varying the left label leaves all sites off this interface unchanged. -/
  away_left : ∀ e r l l', ∀ i ∉ left, pack (l, e, r) i = pack (l', e, r) i
  /-- Varying the right label leaves all sites off this interface unchanged. -/
  away_right : ∀ l e r r', ∀ i ∉ right, pack (l, e, r) i = pack (l, e, r') i

namespace Boundary

section Cuts

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Op" => Matrix n n ℂ

/-- Approximate the relative exponential of a cut from `H` to `K` by `W`.
We use the same norm bound for the relative exponential, its inverse, and `W`. -/
structure CutEstimate (H K W : Op) (M η : ℝ) : Prop where
  /-- Bound for the relative exponential. -/
  bound : ‖exp K * exp (-H)‖ ≤ M
  /-- Bound for its inverse. -/
  inverse : ‖exp H * exp (-K)‖ ≤ M
  /-- Bound for the local approximation. -/
  local_bound : ‖W‖ ≤ M
  /-- Error of the local approximation. -/
  error : ‖exp K * exp (-H) - W‖ ≤ η

private lemma prod_dist {U V X Y : Op} {M η : ℝ}
    (hu : ‖U - X‖ ≤ η) (hv : ‖V - Y‖ ≤ η) (hx : ‖X‖ ≤ M) (hV : ‖V‖ ≤ M) :
    ‖U * V - X * Y‖ ≤ 2 * M * η := by
  rw [show U * V - X * Y = (U - X) * V + X * (V - Y) by rw [sub_mul, mul_sub]; abel]
  have hη : 0 ≤ η := (norm_nonneg _).trans hu
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hu hV (norm_nonneg _) hη))
    ((norm_mul_le _ _).trans (mul_le_mul hx hv (norm_nonneg _) hM))).trans_eq ?_
  ring

private lemma product_error {L L' R R' X Y T U : Op} {M η : ℝ}
    (hl : ‖L - X‖ ≤ η) (hl' : ‖L' - X‖ ≤ η) (hr : ‖R - Y‖ ≤ η) (hr' : ‖R' - Y‖ ≤ η)
    (hc : Commute X Y) (hL : ‖L‖ ≤ M) (hR : ‖R‖ ≤ M) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (ht : ‖T‖ ≤ M) (hu : ‖U‖ ≤ M) (htr : T * R = 1) (hul : U * L' = 1) :
    ‖T * U * (R' * L) - 1‖ ≤ 4 * M ^ 3 * η := by
  have hdiff : ‖R' * L - L' * R‖ ≤ 2 * M * η + 2 * M * η := by
    rw [← sub_sub_sub_cancel_right (R' * L) (L' * R) (X * Y)]
    exact norm_sub_le_of_le (hc.eq.symm ▸ prod_dist hr' hl hY hL) (prod_dist hl' hr hX hR)
  have he : T * U * (L' * R) = 1 := by rw [← mul_assoc, mul_assoc T U, hul, mul_one, htr]
  have hM : 0 ≤ M := (norm_nonneg _).trans ht
  rw [← he, ← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ht hu (norm_nonneg _) hM))
    hdiff (norm_nonneg _) (mul_nonneg hM hM)).trans_eq ?_
  ring

private lemma neg_exp_mul (A : Op) : exp (-A) * exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

private lemma exp_mul_neg (A : Op) : exp A * exp (-A) = 1 := by
  simpa using neg_exp_mul (-A)

private lemma undo (H K : Op) :
    exp H * exp (-K) * (exp K * exp (-H)) = 1 := by
  rw [← mul_assoc, mul_assoc (exp H), neg_exp_mul, mul_one, exp_mul_neg]

/-- The two extensive end Hamiltonians cancel from the relative product. -/
private lemma cancel_ends (H A B C P Q : Op) (hPB : Commute P B) (hPC : Commute P C)
    (hQA : Commute Q A) (hQC : Commute Q C) (hPQ : Commute P Q) :
    exp (-H) * exp (A + Q) * (exp A * exp (-(C + P))) *
        (exp (-(C + Q)) * exp B * (exp (B + P) * exp (-H))) =
      exp (-H) * ((exp A * exp A * (exp (-C) * exp (-C))) * (exp B * exp B)) * exp (-H) := by
  rw [Matrix.exp_add_of_commute _ _ hQA.symm, neg_add, neg_add,
    Matrix.exp_add_of_commute _ _ hPC.symm.neg_left.neg_right,
    add_comm (-C) (-Q), Matrix.exp_add_of_commute _ _ hQC.neg_left.neg_right,
    add_comm B P, Matrix.exp_add_of_commute _ _ hPB]
  simp only [mul_assoc]
  rw [hPQ.neg_left.neg_right.exp.left_comm, hQA.exp.left_comm, hQC.neg_right.exp.left_comm,
    ← mul_assoc (exp Q) (exp (-Q)), exp_mul_neg, one_mul,
    hPC.neg_left.neg_right.exp.left_comm, hPB.neg_left.exp.left_comm,
    ← mul_assoc (exp (-P)) (exp P), neg_exp_mul, one_mul]

/-- Four local cut estimates on a single matrix imply a relative product
bound. `P,Q` denote the two end Hamiltonians. The two approximants `X,Y`
commute, for instance when supported on disjoint neighborhoods. -/
theorem relative_product_of_cuts {H A B C P Q X Y : Op} {M η : ℝ}
    (hPB : Commute P B) (hPC : Commute P C) (hQA : Commute Q A)
    (hQC : Commute Q C) (hPQ : Commute P Q)
    (hl : CutEstimate H (B + P) X M η) (hl' : CutEstimate A (C + P) X M η)
    (hr : CutEstimate (-H) (-(A + Q)) Y M η) (hr' : CutEstimate (-B) (-(C + Q)) Y M η)
    (hc : Commute X Y) :
    ‖exp (-H) * ((exp A * exp A * (exp (-C) * exp (-C))) * (exp B * exp B)) *
      exp (-H) - 1‖ ≤ 4 * M ^ 3 * η := by
  have he := product_error hl.error hl'.error hr.error hr'.error hc hl.bound hr.bound
    hl.local_bound hr.local_bound hr.inverse hl'.inverse
    (undo (-H) (-(A + Q))) (undo A (C + P))
  simpa only [neg_neg, cancel_ends H A B C P Q hPB hPC hQA hQC hPQ] using he

end Cuts

variable (b : Boundary X L E R)

/-- View a virtual amplitude in the Euclidean space of boundary configurations. -/
def vector (x : L → E → R → ℂ) : EuclideanSpace ℂ (Config X) :=
  WithLp.toLp 2 fun i ↦ x (b.pack.symm i).1 (b.pack.symm i).2.1 (b.pack.symm i).2.2

@[simp]
theorem vector_apply (x : L → E → R → ℂ) (l e r) :
    b.vector x (b.pack (l, e, r)) = x l e r := by simp [vector]

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private lemma exists_action {α β : Type*} [Finite α] [Finite β] [Nonempty β]
    (e : α × β ≃ Config X) (D : Finset I)
    (hout : ∀ x y, (∀ i ∈ D, e x i = e y i) ↔ x.2 = y.2)
    (hin : ∀ a b b', ∀ i ∉ D, e (a, b) i = e (a, b') i)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X Dᶜ) :
    ∃ F : (α → ℂ) →ₗ[ℂ] (α → ℂ), ∀ x : EuclideanSpace ℂ (Config X), ∀ a b,
      toEuclideanLin A x (e (a, b)) = F (fun a' ↦ x (e (a', b))) a := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨b₀⟩ := ‹Nonempty β›
  let K : Matrix α α ℂ := of fun a a' ↦ A (e (a, b₀)) (e (a', b₀))
  have hk (a b a' b') : A (e (a, b)) (e (a', b')) = if b' = b then K a a' else 0 := by
    obtain ⟨hzero, hsame⟩ := mem_supportedOperators_iff.mp hA
    split
    · subst b'
      apply hsame
      · exact fun i hi ↦ hin _ _ _ i (Finset.mem_compl.mp hi)
      · exact fun i hi ↦ hin _ _ _ i (Finset.mem_compl.mp hi)
      · exact fun i hi ↦ (hout (a, b) (a', b)).mpr rfl i (by simpa using hi)
      · exact fun i hi ↦ (hout (a, b₀) (a', b₀)).mpr rfl i (by simpa using hi)
    · rename_i h
      apply hzero
      by_contra! he
      exact h ((hout (a, b) (a', b')).mp (fun i hi ↦ he i (by simpa using hi))).symm
  refine ⟨K.mulVecLin, fun x a b ↦ ?_⟩
  change (∑ t, A (e (a, b)) t * x t) = ∑ a', K a a' * x (e (a', b))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [hk, ite_mul]

variable [Fintype L] [Fintype E] [Fintype R] [Nonempty L] [Nonempty R]

private noncomputable def rightVector :
    (E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (E × R) :=
  (WithLp.linearEquiv 2 ℂ (E × R → ℂ)).symm.toLinearMap.comp
    (LinearEquiv.curry ℂ ℂ E R).symm.toLinearMap

private lemma product_inner {A B : Matrix (Config X) (Config X) ℂ}
    (hA : A ∈ supportedOperators X b.rightᶜ) (hB : B ∈ supportedOperators X b.leftᶜ) :
    ∃ (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ))
      (F : (E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (E × R)), ∀ x y,
        ⟪b.vector x, toEuclideanLin (A * B) (b.vector y)⟫_ℂ =
        ∑ l, ⟪rightVector (onLeft S x l), F (y l)⟫_ℂ := by
  obtain ⟨S, hS⟩ := exists_action ((Equiv.prodAssoc L E R).trans b.pack) b.right
    (fun x y ↦ b.right_iff _ _) (fun a ↦ b.away_right a.1 a.2)
    (show Aᴴ ∈ supportedOperators X b.rightᶜ from star_mem hA)
  obtain ⟨F, hF⟩ := exists_action ((Equiv.prodComm (E × R) L).trans b.pack) b.left
    (fun x y ↦ b.left_iff _ _) (fun a ↦ b.away_left a.1 a.2) hB
  let c := LinearEquiv.curry ℂ ℂ L E
  let d := LinearEquiv.curry ℂ ℂ E R
  refine ⟨(c.toLinearMap.comp S).comp c.symm.toLinearMap,
    (rightVector.comp d.toLinearMap).comp (F.comp d.symm.toLinearMap), fun x y ↦ ?_⟩
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, PiLp.inner_apply, ← Equiv.sum_comp b.pack,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hs := hS (b.vector x) (l, e) r
  have hf := hF (b.vector y) (e, r) l
  simp only [Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.swap,
    vector_apply] at hs hf
  have hp (t : E × R) : b.vector y (b.pack (l, t)) = y l t.1 t.2 := b.vector_apply y l _ _
  simp_rw [hp] at hf
  exact congrArg₂ (fun u v : ℂ ↦ ⟪u, v⟫_ℂ) hs hf

private lemma relative_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D F Q : Matrix ι ι ℂ) (hD : F * D = 1) {ε : ℝ}
    (h : ‖Fᴴ * Q * F - 1‖ ≤ ε) (x y : EuclideanSpace ℂ ι) :
    ‖⟪toEuclideanLin D x, toEuclideanLin D y⟫_ℂ - ⟪x, toEuclideanLin Q y⟫_ℂ‖ ≤
      ‖toEuclideanLin D x‖ * (ε * ‖toEuclideanLin D y‖) := by
  have hx (u : EuclideanSpace ℂ ι) : toEuclideanLin F (toEuclideanLin D u) = u := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hD, Matrix.toLpLin_one]
    rfl
  have he : ⟪toEuclideanLin D x, toEuclideanLin (Fᴴ * Q * F - 1) (toEuclideanLin D y)⟫_ℂ =
      ⟪x, toEuclideanLin Q y⟫_ℂ - ⟪toEuclideanLin D x, toEuclideanLin D y⟫_ℂ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply, hx, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, hx]
  rw [norm_sub_rev, ← he]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((Fᴴ * Q * F - 1).l2_opNorm_mulVec (toEuclideanLin D y)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `Dᴴ D` is the open Gram on the boundary in the given coordinates. -/
def HasGram (M : (L → E → R → ℂ) →ₗ[ℂ] H) (D : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∀ x y, ⟪M x, M y⟫_ℂ = ⟪toEuclideanLin D (b.vector x), toEuclideanLin D (b.vector y)⟫_ℂ

omit [Fintype L] [Fintype E] [Fintype R] [Nonempty L] [Nonempty R] in
private lemma norm_eq {M : (L → E → R → ℂ) →ₗ[ℂ] H} {D : Matrix (Config X) (Config X) ℂ}
    (hg : b.HasGram M D) (x) : ‖toEuclideanLin D (b.vector x)‖ = ‖M x‖ := by
  have h := congrArg RCLike.re (hg x x)
  simp only [inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

/-- The single relative norm condition implies the form criterion.
The two supplied operators need not be Hermitian or commute. -/
theorem factorization {M : (L → E → R → ℂ) →ₗ[ℂ] H}
    {D F A B : Matrix (Config X) (Config X) ℂ} {ε : ℝ}
    (hg : b.HasGram M D) (hD : F * D = 1)
    (hA : A ∈ supportedOperators X b.rightᶜ) (hB : B ∈ supportedOperators X b.leftᶜ)
    (h : ‖Fᴴ * (A * B) * F - 1‖ ≤ ε) :
    HasFactorization M ε := by
  have hi : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : toEuclideanLin D (b.vector x) = 0 := norm_eq_zero.mp
      ((b.norm_eq hg x).trans (by rw [hx, norm_zero]))
    have hv : b.vector x = 0 := by
      have hv' := congrArg (toEuclideanLin F) hx'
      rw [map_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hD,
        Matrix.toLpLin_one] at hv'
      exact hv'
    funext l e r
    rw [← b.vector_apply x l e r, hv]
    rfl
  obtain ⟨S, U, he⟩ := b.product_inner hA hB
  refine ⟨S, rightVector, U, IsFactorization.of_injective hi ?_⟩
  intro x y
  rw [hg, ← he]
  simpa only [b.norm_eq hg] using relative_bound D F (A * B) hD h (b.vector x) (b.vector y)

/-- A factorization from relative exponentials of cuts of one boundary.
`P,Q` are the interactions internal to the left and right interfaces,
`A,B` omit the right and left interface respectively, and `C` omits both. -/
theorem factorization_of_cuts {Z : (L → E → R → ℂ) →ₗ[ℂ] H}
    {D A B C P Q U W : Matrix (Config X) (Config X) ℂ} {M η : ℝ}
    (hg : b.HasGram Z (exp D)) (hd : D.IsHermitian)
    (hA : A ∈ supportedOperators X b.rightᶜ) (hB : B ∈ supportedOperators X b.leftᶜ)
    (hC : C ∈ supportedOperators X (b.leftᶜ ∩ b.rightᶜ))
    (hP : P ∈ supportedOperators X b.left) (hQ : Q ∈ supportedOperators X b.right)
    (hl : CutEstimate D (B + P) U M η) (hl' : CutEstimate A (C + P) U M η)
    (hr : CutEstimate (-D) (-(A + Q)) W M η) (hr' : CutEstimate (-B) (-(C + Q)) W M η)
    (hc : Commute U W) : HasFactorization Z (4 * M ^ 3 * η) := by
  have hCl := supportedOperators_mono (Finset.inter_subset_left (s₁ := b.leftᶜ)
    (s₂ := b.rightᶜ)) hC
  have hCr := supportedOperators_mono (Finset.inter_subset_right (s₁ := b.leftᶜ)
    (s₂ := b.rightᶜ)) hC
  have he := relative_product_of_cuts
    (commute_of_mem_supportedOperators_of_disjoint hP hB disjoint_compl_right)
    (commute_of_mem_supportedOperators_of_disjoint hP hCl disjoint_compl_right)
    (commute_of_mem_supportedOperators_of_disjoint hQ hA disjoint_compl_right)
    (commute_of_mem_supportedOperators_of_disjoint hQ hCr disjoint_compl_right)
    (commute_of_mem_supportedOperators_of_disjoint hP hQ b.disjoint) hl hl' hr hr' hc
  have ha := exp_mem_supportedOperators hA
  have hb := exp_mem_supportedOperators hB
  have hcr := exp_mem_supportedOperators (neg_mem hCr)
  apply b.factorization hg (neg_exp_mul D)
    (mul_mem (mul_mem ha ha) (mul_mem hcr hcr)) (mul_mem hb hb)
  rw [hd.neg.exp.eq]
  exact he

end Boundary

end TNLean.PEPS.Overlap
