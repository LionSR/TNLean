/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.BasedRingDuality
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import TNLean.MPS.FundamentalTheorem.OperatorProduct.NIMRep
import QICLean.Spectral.Radius.NonnegativeSpectralRadius
import Mathlib.Analysis.Matrix.Spectrum
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.BlockPartition

/-!
# Matrix product operator symmetries: positive symmetric boundary states

**Source.** Garre-Rubio, Lootens, Molnár 2023 (arXiv:2203.12563), Section "Connection with
gapped boundaries of (2+1)d topological phases", `Papers/2203.12563/REsubmission.tex`
lines 1795–1805 (`symboundary`): for every subspace spanned by matrix product states and
invariant under the matrix product operator algebra of a fusion category, that is for every
module category, there is a periodic state `ψ = ∑_α v_α ψ_{A_α}` with positive weights `v_α`
and `O_a ψ = r_a ψ` for every label `a`, where `r_a > 0` is the spectral radius of the
multiplicity matrix `M_a`; the weights form a positive common eigenvector
`∑_α M_{a,α}^β v_α = r_a v_β`.

**Formalized here.** For a nonnegative integer representation `M` of a fusion ring
(`MPOTensor.IsFusionRing`) on which the unit acts as the identity, the vector
`v_y = ∑_{x,b} r_b M_{b,x}^y` built from the positive regular element `r` of the ring is a
positive common left eigenvector, `∑_x v_x M_{a,x}^y = d_a v_y`, with `d_a > 0` the
Perron–Frobenius dimension of `a`, and `d_a` is the spectral radius of `M_a`. For a family of
normal blocks symmetric under a matrix product operator fusion algebra with such structure
constants, the periodic state `∑_x v_x ψ_{A_x}` is a common eigenvector `O_a ψ = d_a ψ` at every
positive length. The source's fusion category enters only through its fusion ring and the unit
constraint of the module; neither indecomposability of the module nor commutativity of the
fusion ring is used.

**Scope restriction (periodic boundary):** the symmetry hypothesis is the periodic-boundary
form `MPOTensor.IsMPOSymmetricFamily` of the source's invariance of the arbitrary-boundary
subspace (lines 431–434), the form recalled at line 1801; documented in
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

## Main results

* `MPOTensor.IsNIMRep.exists_pos_left_eigenvector`: a positive common left eigenvector of the
  multiplicity matrices with the Perron–Frobenius dimensions as eigenvalues.
* `MPOTensor.IsNIMRep.spectralRadius_eq_perronFrobeniusDim`: the spectral radius `r_a` of `M_a`
  is the Perron–Frobenius dimension `d_a`.
* `MPOTensor.IsMPOSymmetricFamily.mpo_mulVec_sum_eq_smul`: a left eigenvector of the
  multiplicities gives an eigenvector of the periodic operator.
* `MPOTensor.exists_pos_symmetric_boundary_state`: the symmetric boundary state of
  `symboundary`.
* `MPOTensor.FusionRing.exists_pos_mulVec_eq_perronFrobeniusDimHom`,
  `MPOTensor.FusionRing.spectralRadius_eq_perronFrobeniusDimHom_basis`: based-ring homomorphism
  form of the positive common eigenvector and spectral radius identity.

## References
- [arXiv:2203.12563](https://arxiv.org/abs/2203.12563) -- J. Garre-Rubio, L. Lootens,
  A. Molnár, *Classifying phases protected by matrix product operator symmetries using matrix
  product states*
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPOTensor

open MPSTensor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The nonnegative integer representation identity as an identity of real matrices:
`M_b M_a = ∑_c N_{ab}^c M_c`. -/
theorem IsNIMRep.map_mul_map {N : ι → ι → ι → ℕ} {M : ι → κ → κ → ℕ} (hM : IsNIMRep N M)
    (a b : ι) :
    (Matrix.of (M b)).map ((↑) : ℕ → ℝ) * (Matrix.of (M a)).map ((↑) : ℕ → ℝ) =
      ∑ c, (N a b c : ℝ) • (Matrix.of (M c)).map ((↑) : ℕ → ℝ) := by
  ext x y
  have h := hM a b x y
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast h.symm

/-- **A positive common left eigenvector of a nonnegative integer representation.**

Source: arXiv:2203.12563, lines 1801–1803: for a module over a fusion category, "there is a
vector with positive entries such that it is the common eigenstate of all `M_a`",
`∑_α M_{a,α}^β v_α = r_a v_β`. Here the fusion category enters through its fusion ring `N`
(`MPOTensor.IsFusionRing`) and the unit constraint `M_{e,x}^y = δ_{xy}` of the module; the
eigenvalue is the Perron–Frobenius dimension `d_a`, positive by
`MPOTensor.IsFusionRing.perronFrobeniusDim_pos`, and equal to the spectral radius of `M_a` by
`MPOTensor.IsNIMRep.spectralRadius_eq_perronFrobeniusDim`. The vector is
`v_y = ∑_{x,b} r_b M_{b,x}^y` for the positive regular element `r` of the ring
(`MPOTensor.IsFusionRing.exists_pos_regular`). -/
theorem IsNIMRep.exists_pos_left_eigenvector {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
    (hN : IsFusionRing N e dual) {M : ι → κ → κ → ℕ} (hM : IsNIMRep N M)
    (hunit : ∀ x y, M e x y = if x = y then 1 else 0) :
    ∃ v : κ → ℝ, (∀ x, 0 < v x) ∧
      ∀ a y, ∑ x, v x * M a x y = perronFrobeniusDim N a * v y := by
  obtain ⟨r, hr, hreg⟩ := hN.exists_pos_regular
  set Mr : ι → Matrix κ κ ℝ := fun b => (Matrix.of (M b)).map ((↑) : ℕ → ℝ) with hMr
  set S : Matrix κ κ ℝ := ∑ b, r b • Mr b with hS
  have hSM : ∀ a, S * Mr a = perronFrobeniusDim N a • S := by
    intro a
    calc S * Mr a = ∑ b, r b • ∑ c, (N a b c : ℝ) • Mr c := by
          rw [hS, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_mul, hM.map_mul_map a b]
      _ = ∑ c, (∑ b, r b * N a b c) • Mr c := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = perronFrobeniusDim N a • S := by
          simp_rw [hreg, hS, Finset.smul_sum, smul_smul]
  refine ⟨fun y => ∑ x, S x y, fun y => ?_, fun a y => ?_⟩
  · have hSnn : ∀ x y, 0 ≤ S x y := fun x y => by
      simp only [hS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hMr, Matrix.map_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hr b).le (Nat.cast_nonneg _)
    have hyy : r e ≤ S y y := by
      have := Finset.single_le_sum (f := fun b => r b * (M b y y : ℝ))
        (fun b _ => mul_nonneg (hr b).le (Nat.cast_nonneg _)) (Finset.mem_univ e)
      simpa [hS, Matrix.sum_apply, hMr, hunit] using this
    exact (hr e).trans_le (hyy.trans (Finset.single_le_sum (fun x _ => hSnn x y)
      (Finset.mem_univ y)))
  · have h := congrFun (congrArg (fun T => (1 : κ → ℝ) ᵥ* T) (hSM a)) y
    simp only [← Matrix.vecMul_vecMul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul] at h
    simpa [Matrix.vecMul, dotProduct, hMr] using h

/-- Every label of a fusion ring leads into every block of a module whose unit fixes the blocks. -/
theorem IsNIMRep.exists_pos {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
    (hN : IsFusionRing N e dual) {M : ι → κ → κ → ℕ} (hM : IsNIMRep N M)
    (hunit : ∀ x y, M e x y = if x = y then 1 else 0) (a : ι) (y : κ) : ∃ x, 0 < M a x y := by
  obtain ⟨v, hv, h⟩ := hM.exists_pos_left_eigenvector hN hunit
  by_contra! h0
  have := mul_pos (hN.perronFrobeniusDim_pos a) (hv y)
  simp [← h a y, fun x ↦ Nat.le_zero.mp (h0 x)] at this

/-- The opposite of a fusion ring is a fusion ring with the same duality. -/
theorem IsFusionRing.op {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
    (hN : IsFusionRing N e dual) : IsFusionRing (fun a b c ↦ N b a c) e dual where
  assoc a b c f := by
    simpa only [mul_comm] using (hN.assoc c b a f).symm
  isFusionUnit b c := (hN.isFusionUnit b c).symm
  dual_dual := hN.dual_dual
  apply_unit a b := by
    have h : a = dual b ↔ b = dual a :=
      ⟨fun h ↦ by rw [h, hN.dual_dual], fun h ↦ by rw [h, hN.dual_dual]⟩
    simp only [hN.apply_unit, h]
  dual_anti a b c := hN.dual_anti b a c

/-- **Transitions of a module over a fusion ring are reversible.** If the unit fixes every block
and some label takes `x` to `y`, then some label takes `y` to `x`. The blocks reached from `y`
form a set `T` closed under transitions; pairing the common positive left and right eigenvectors
on `T` leaves no transition entering `T` from outside.

Source context: arXiv:2203.12563, lines 1801–1803. -/
theorem IsNIMRep.exists_pos_symm {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
    (hN : IsFusionRing N e dual) {M : ι → κ → κ → ℕ} (hM : IsNIMRep N M)
    (hunit : ∀ x y, M e x y = if x = y then 1 else 0) {x y : κ} (h : ∃ a, 0 < M a x y) :
    ∃ a, 0 < M a y x := by
  classical
  obtain ⟨v, hv, hvM⟩ := hM.exists_pos_left_eigenvector hN hunit
  obtain ⟨u, hu, huM⟩ := IsNIMRep.exists_pos_left_eigenvector hN.op (M := fun a x y ↦ M a y x)
    (fun a b x y ↦ by simpa only [mul_comm] using hM b a y x)
    (fun x y ↦ by simp only [hunit, eq_comm])
  let P : κ → κ → ℝ := fun x y ↦ ∑ a, (M a x y : ℝ)
  have hP (x y) : 0 ≤ P x y := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hPpos (x y) : 0 < P x y ↔ ∃ a, 0 < M a x y := by
    rw [Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _]
    simp
  obtain ⟨c, hvP⟩ : ∃ c : ℝ, ∀ y, ∑ x, v x * P x y = c * v y := by
    refine ⟨∑ a, perronFrobeniusDim N a, fun y ↦ ?_⟩
    simp only [P, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ hvM a y
  obtain ⟨c', huP⟩ : ∃ c' : ℝ, ∀ x, ∑ y, P x y * u y = c' * u x := by
    refine ⟨∑ a, perronFrobeniusDim (fun a b c ↦ N b a c) a, fun x ↦ ?_⟩
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by simpa only [mul_comm] using huM a x
  have hvu : 0 < ∑ z, v z * u z :=
    Finset.sum_pos (fun z _ ↦ mul_pos (hv z) (hu z)) ⟨x, Finset.mem_univ x⟩
  have hc : c = c' := by
    refine mul_right_cancel₀ hvu.ne' ?_
    calc c * ∑ z, v z * u z = ∑ z, (∑ w, v w * P w z) * u z := by
          simp only [hvP, Finset.mul_sum, mul_assoc]
      _ = ∑ w, v w * ∑ z, P w z * u z := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = c' * ∑ z, v z * u z := by
          simp only [huP, Finset.mul_sum, mul_left_comm]
  let T : Finset κ := Finset.univ.filter fun z ↦ ∃ a, 0 < M a y z
  have hy : y ∈ T := by simpa [T] using ⟨e, by simp [hunit]⟩
  have hT {w z : κ} (hw : w ∈ T) (hz : z ∉ T) : P w z = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := (hPpos w z).mp ((hP w z).lt_of_ne' hne)
    obtain ⟨b, hb⟩ : ∃ b, 0 < M b y w := by simpa [T] using hw
    have hpos : 0 < ∑ q, N a b q * M q y z := by
      rw [hM a b y z]
      exact (Nat.mul_pos hb ha).trans_le (Finset.single_le_sum
        (f := fun q ↦ M b y q * M a q z) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact hz (by simpa [T] using ⟨q, Nat.pos_of_ne_zero (right_ne_zero_of_mul hq)⟩)
  by_contra hyx
  have hx : x ∉ T := by simpa [T] using hyx
  have hin : ∑ z ∈ T, ∑ w, v w * P w z * u z = ∑ z ∈ T, ∑ w ∈ T, v w * P w z * u z := by
    calc _ = ∑ z ∈ T, c * (v z * u z) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul, hvP, mul_assoc]
      _ = ∑ w ∈ T, ∑ z, v w * P w z * u z := by
          simp only [mul_assoc, ← Finset.mul_sum, huP, hc, mul_left_comm]
      _ = ∑ w ∈ T, ∑ z ∈ T, v w * P w z * u z :=
          Finset.sum_congr rfl fun w hw ↦ (Finset.sum_subset (Finset.subset_univ T)
            fun z _ hz ↦ by rw [hT hw hz, mul_zero, zero_mul]).symm
      _ = _ := Finset.sum_comm
  have hlt : ∑ w ∈ T, v w * P w y * u y < ∑ w, v w * P w y * u y :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ T) (Finset.mem_univ x) hx
      (mul_pos (mul_pos (hv x) ((hPpos x y).mpr h)) (hu y))
      fun w _ _ ↦ mul_nonneg (mul_nonneg (hv w).le (hP w y)) (hu y).le
  exact (Finset.sum_lt_sum (fun z _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ T) fun w _ _ ↦ mul_nonneg (mul_nonneg (hv w).le (hP w z)) (hu z).le)
    ⟨y, hy, hlt⟩).ne' hin

/-- **The spectral radius of `M_a` is the Perron–Frobenius dimension.**

Source: arXiv:2203.12563, line 1801: the eigenvalue `r_a` of the common positive eigenvector is
the spectral radius of the nonnegative matrix `M_a`. For a nonnegative integer representation of
a fusion ring on a nonempty set of blocks with the unit acting as the identity, it equals the
Perron–Frobenius dimension `d_a` of the fusion matrix `N_a`. -/
theorem IsNIMRep.spectralRadius_eq_perronFrobeniusDim [Nonempty κ] {N : ι → ι → ι → ℕ} {e : ι}
    {dual : ι → ι} (hN : IsFusionRing N e dual) {M : ι → κ → κ → ℕ} (hM : IsNIMRep N M)
    (hunit : ∀ x y, M e x y = if x = y then 1 else 0) (a : ι) :
    spectralRadius ℂ ((Matrix.of (M a)).map ((↑) : ℕ → ℂ)) =
      ENNReal.ofReal (perronFrobeniusDim N a) := by
  obtain ⟨v, hv, hev⟩ := hM.exists_pos_left_eigenvector hN hunit
  have hmap : (Matrix.of (M a)).map ((↑) : ℕ → ℂ) =
      ((Matrix.of (M a)).map ((↑) : ℕ → ℝ)).map ((↑) : ℝ → ℂ) := by
    ext x y; simp
  rw [hmap]
  refine Matrix.spectralRadius_map_ofReal_eq_of_pos_vecMul_eq (fun x y => by simp) hv ?_
  ext y
  simpa [Matrix.vecMul, dotProduct] using hev a y

variable {d : ℕ} {χ : ι → ℕ} {D : κ → ℕ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- **A left eigenvector of the multiplicities gives a symmetric state.**

Source: arXiv:2203.12563, lines 1803–1805: if `∑_α M_{a,α}^β v_α = r v_β`, then
`O_a ∑_α v_α ψ_{A_α} = ∑_α v_α ∑_β M_{a,α}^β ψ_{A_β} = r ∑_β v_β ψ_{A_β}`, at every positive
length. -/
theorem IsMPOSymmetricFamily.mpo_mulVec_sum_eq_smul {O : ∀ a, MPOTensor d (χ a)}
    {A : ∀ x, MPSTensor d (D x)} {M : ι → κ → κ → ℂ} (hsym : IsMPOSymmetricFamily O A M)
    {a : ι} {v : κ → ℂ} {r : ℂ} (hv : ∀ y, ∑ x, v x * M a x y = r * v y) {L : ℕ}
    (hL : 0 < L) :
    mpo (O a) L *ᵥ (fun σ : Fin L → Fin d => ∑ x, v x * mpv (A x) σ) =
      r • fun σ : Fin L → Fin d => ∑ x, v x * mpv (A x) σ := by
  have hψ : (fun σ : Fin L → Fin d => ∑ x, v x * mpv (A x) σ) =
      ∑ x, v x • fun σ : Fin L → Fin d => mpv (A x) σ := by
    funext σ; simp [Finset.sum_apply]
  rw [hψ, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, hsym.mulVec_eq_sum a _ hL, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hv]

/-- **Positive symmetric boundary state** (`symboundary`).

Source: arXiv:2203.12563, lines 1795–1805: for a family of blocks spanning a subspace invariant
under the matrix product operator algebra of a fusion category, there are positive weights
`v_x` such that `ψ = ∑_x v_x ψ_{A_x}` satisfies `O_a ψ = r_a ψ` for every label `a`, with
`r_a > 0`.

The algebra is a matrix product operator fusion algebra whose structure constants form a fusion
ring (`MPOTensor.IsFusionRing`), the fusion-ring content of the source's fusion category
(line 1236); the unit acts on the blocks as the identity, the unit constraint of the source's
module category; and the blocks are irreducible with a nonzero letter and have linearly independent
periodic vectors at one length, which the source's standing assumption of injective, asymptotically
orthogonal blocks (line 317) implies. The eigenvalue
`r_a` is the Perron–Frobenius dimension `d_a`, which is also the spectral radius of the
multiplicity matrix (`MPOTensor.IsNIMRep.spectralRadius_eq_perronFrobeniusDim`). The family is
nonempty, and the state `ψ` is nonzero at the length `L₀`. -/
theorem exists_pos_symmetric_boundary_state [Nonempty κ] {O : ∀ a, MPOTensor d (χ a)}
    {N : ι → ι → ι → ℕ} (hfus : IsMPOFusionAlgebra O N) {e : ι} {dual : ι → ι}
    (hN : IsFusionRing N e dual) {A : ∀ x, MPSTensor d (D x)} {M : ι → κ → κ → ℂ}
    (hsym : IsMPOSymmetricFamily O A M)
    (hunit : ∀ x y, M e x y = if x = y then 1 else 0) (hA : ∀ x, IsAdmissible (A x)) {L₀ : ℕ}
    (hli : LinearIndependent ℂ fun x => fun σ : Fin L₀ → Fin d => mpv (A x) σ) :
    ∃ v : κ → ℝ, (∀ x, 0 < v x) ∧
      (fun σ : Fin L₀ → Fin d => ∑ x, (v x : ℂ) * mpv (A x) σ) ≠ 0 ∧
      ∀ a, 0 < perronFrobeniusDim N a ∧
      ∀ L : ℕ, 0 < L →
        mpo (O a) L *ᵥ (fun σ : Fin L → Fin d => ∑ x, (v x : ℂ) * mpv (A x) σ) =
          (perronFrobeniusDim N a : ℂ) • fun σ : Fin L → Fin d => ∑ x, (v x : ℂ) * mpv (A x) σ := by
  obtain ⟨M', hMM', hM'⟩ := exists_isNIMRep_of_isMPOSymmetricFamily hfus hsym hA
    (pairwise_not_isGaugeRelated_of_linearIndependent hli)
  have hunit' : ∀ x y, M' e x y = if x = y then 1 else 0 := by
    intro x y
    have h := hunit x y
    rw [hMM'] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  obtain ⟨v, hv, hev⟩ := hM'.exists_pos_left_eigenvector hN hunit'
  refine ⟨v, hv, ?_, fun a => ⟨hN.perronFrobeniusDim_pos a, fun L hL => ?_⟩⟩
  · intro h0
    have hsum : ∑ x, (v x : ℂ) • (fun σ : Fin L₀ → Fin d => mpv (A x) σ) = 0 := by
      rw [← h0]; funext σ; simp [Finset.sum_apply]
    obtain ⟨x⟩ := ‹Nonempty κ›
    have := Fintype.linearIndependent_iff.1 hli _ hsum x
    exact (hv x).ne' (by exact_mod_cast this)
  refine hsym.mpo_mulVec_sum_eq_smul (fun y => ?_) hL
  simp_rw [hMM']
  exact_mod_cast hev a y

/-! ### Based-ring representation form -/

namespace FusionRing

/-- **Positive common right eigenvector of a based-ring matrix representation.**
Any unital ring homomorphism `ρ : F.Carrier →+* Matrix κ κ ℤ` whose basis images have nonnegative
entries admits a strictly positive vector `v : κ → ℝ` that is a simultaneous eigenvector of every
element `u : F.Carrier` with eigenvalue `F.perronFrobeniusDimHom u`.

Source: arXiv:2203.12563, lines 1801–1803, expressed in the based-ring matrix convention
`ρ(a)[y, x] = M_{a, x}^y`. -/
theorem exists_pos_mulVec_eq_perronFrobeniusDimHom (F : FusionRing ι)
    (ρ : F.Carrier →+* Matrix κ κ ℤ) (hnn : ∀ a x y, 0 ≤ ρ (F.basis a) y x) :
    ∃ v : κ → ℝ, (∀ x, 0 < v x) ∧
      ∀ u : F.Carrier, (ρ u).map ((↑) : ℤ → ℝ) *ᵥ v = F.perronFrobeniusDimHom u • v := by
  let M := F.nimRepOfRingHom ρ
  have hM : IsNIMRep F.constants M := F.isNIMRep_nimRepOfRingHom ρ hnn
  have hunit : ∀ x y, M F.unit x y = if x = y then 1 else 0 := F.nimRepOfRingHom_unit ρ hnn
  obtain ⟨v, hv, hev⟩ := hM.exists_pos_left_eigenvector F.laws hunit
  have hbasis : ∀ a, (ρ (F.basis a)).map ((↑) : ℤ → ℝ) *ᵥ v =
      F.perronFrobeniusDimHom (F.basis a) • v := by
    intro a
    ext y
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, F.perronFrobeniusDimHom_basis,
      ← hev a y]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.map_apply, F.nimRepOfRingHom_spec ρ hnn a, integerNIMRepMatrix]
    simp [M, mul_comm]
  refine ⟨v, hv, fun u ↦ ?_⟩
  rw [ringHom_apply ρ u, ringHom_apply F.perronFrobeniusDimHom u]
  have hmap : (∑ a, u a • ρ (F.basis a)).map ((↑) : ℤ → ℝ) =
      ∑ a, (u a : ℝ) • (ρ (F.basis a)).map ((↑) : ℤ → ℝ) := by
    ext y x
    rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id, smul_eq_mul]
  rw [hmap, Matrix.sum_mulVec, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_mulVec, hbasis a, smul_smul, zsmul_eq_mul]

/-- The spectral radius of each basis image of a nonnegative matrix representation of `F.Carrier`
on a nonempty block set equals the Perron–Frobenius dimension `F.perronFrobeniusDimHom (F.basis a)`.

Source: arXiv:2203.12563, line 1801. -/
theorem spectralRadius_eq_perronFrobeniusDimHom_basis [Nonempty κ] (F : FusionRing ι)
    (ρ : F.Carrier →+* Matrix κ κ ℤ) (hnn : ∀ a x y, 0 ≤ ρ (F.basis a) y x) (a : ι) :
    spectralRadius ℂ ((ρ (F.basis a)).map ((↑) : ℤ → ℂ)) =
      ENNReal.ofReal (F.perronFrobeniusDimHom (F.basis a)) := by
  let M := F.nimRepOfRingHom ρ
  have hM : IsNIMRep F.constants M := F.isNIMRep_nimRepOfRingHom ρ hnn
  have hunit : ∀ x y, M F.unit x y = if x = y then 1 else 0 := F.nimRepOfRingHom_unit ρ hnn
  have hmat : (ρ (F.basis a)).map ((↑) : ℤ → ℂ) =
      ((Matrix.of (M a)).map ((↑) : ℕ → ℂ))ᵀ := by
    ext y x
    rw [Matrix.map_apply, F.nimRepOfRingHom_spec ρ hnn a]
    simp [M, integerNIMRepMatrix]
  rw [hmat, Matrix.spectralRadius_transpose, F.perronFrobeniusDimHom_basis]
  exact hM.spectralRadius_eq_perronFrobeniusDim F.laws hunit a

end FusionRing

end MPOTensor
